module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.JModel.Theta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.SymPol.Polar

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.JModel

open BSDSpec.P8.VII BSD.Common Classes ZeroSections LocalZeros
open CategoryTheory Polynomial

set_option autoImplicit false

variable {K : Type} [Field K] (m : JModel K)
variable {S T : Type} [CommRing S] [CommRing T] {a : K →+* S} {b : K →+* T}
variable {F : Type} [Field F] [IsAlgClosed F] [Healthy F] {f : K →+* F}

def distinct (K : Type) [Field K] : (pair K).OpenSub :=
  nonvanishing ((pair K).mkFunc (fun p => (PairPt.s p)^2 - 4 * PairPt.t p)
    (fun i _ _ => by rw [map_sub, map_pow, map_mul, map_ofNat]; rfl))

def general : m.G.space.OpenSub :=
  have : AlgebraicGeometry.IsOpenImmersion ((distinct K).ι ≫ m.chart).scheme.left := by
    rw [Sch.scheme_comp, Over.comp_left]
    infer_instance
  .ofHom ((distinct K).ι ≫ m.chart)

lemma distinct_iff {d : PairPt F} {p q : Cpt F}
    (h : d.toClass = pt p + pt q) :
    (distinct K).contains (a := f) d ↔ p.x ≠ q.x := by
  have u := (pair_uv h).1
  have he : d.u = X ^ 2 - C (p.x + q.x) * X + C (p.x * q.x) := by
    rw [u, map_add, map_mul]
    ring
  change PairPt.quad d.s d.t = PairPt.quad (p.x + q.x) (p.x * q.x) at he
  have s : d.s = p.x + q.x := by simpa only [PairPt.quad_coeff_one, neg_inj] using congrArg (fun x => x.coeff 1) he
  have t : d.t = p.x * q.x := by simpa using congrArg (fun x => x.coeff 0) he
  simp [distinct, contains_nonvanishing, s, t, show
    (p.x + q.x)^2 - 4*(p.x*q.x) = (p.x-q.x)^2 by ring, sub_eq_zero]

lemma general_iff (x : m.G.pt f) : m.general.contains x ↔ General x := by
  constructor
  · rintro ⟨⟨d,hd⟩,rfl⟩
    change PairPt F at d
    obtain ⟨p,q,h⟩ := Multiset.card_eq_two.mp d.toClass_size
    have he : d.toClass = pt p + pt q := by
      rw [pt, pt, ← map_add, ← cl_rep d.toClass, h]
      rfl
    refine ⟨p, q, (distinct_iff he).mp hd, ?_⟩
    change _ = m.chart.app f d
    apply (m.iso f).injective
    rw [map_add, iso_ab, iso_ab, m.chart_iso, he]
  · rintro ⟨p,q,h,rfl⟩
    obtain ⟨d,he⟩ := (PairPt.range_toClass _).mpr (size_pair_x h)
    refine ⟨⟨d,(distinct_iff he).mpr h⟩, ?_⟩
    change m.HasPair _ _
    rwa [hasPair_field, map_add, iso_ab, iso_ab]

variable [Healthy K]

lemma simultaneous (x : m.G.pt f) : ∃ y, General y ∧ General (y + x) := by
  let v := m.general.bc f
  let A := m.av.bc f
  let T := (A.translate x).scheme.left
  have c (y : A.pts F) : A.space.support y ∈ v.opens ↔ General (f := f) y :=
    (v.contains_local y).symm.trans (m.general_iff _)
  obtain ⟨p, hp⟩ := Cpt.x_surjective (0 : F)
  obtain ⟨q, hq⟩ := Cpt.x_surjective (1 : F)
  have h : (v.opens : Set A.scheme.left).Nonempty :=
    ⟨_, (c _).mpr ⟨p,q,by simp [hp, hq],rfl⟩⟩
  have := A.integral_space
  obtain ⟨y, hy, hy'⟩ := DenseRange.exists_mem_open (Sch.dense_support (X := A.space))
    (v.opens.isOpen.inter (v.opens.isOpen.preimage T.continuous))
    (nonempty_preirreducible_inter v.opens.isOpen (v.opens.isOpen.preimage T.continuous)
      h (h.preimage T.surjective))
  refine ⟨y, (c _).mp hy, (c _).mp ?_⟩
  rwa [← A.translate_scheme]

/-- No nontrivial translation preserving the theta class. -/
lemma translate_eq {L : LineBundle m.G.space} {s : L.Section}
    (B : Boundary m.U s) {x : m.G.pt f}
    (hx : ((m.G.bc f).translate x).pullCls (L.bc f).cl = (L.bc f).cl) : x = 0 := by
  obtain ⟨y,h,h'⟩ := m.simultaneous x
  suffices y+x = y by simpa
  apply separate B h' h
  unfold shifted
  rw [(m.G.bc f).translate_add, ← Category.assoc, ← Sch.pullCls_pullCls, hx]

lemma ample {L : LineBundle m.G.space} {s : L.Section}
    (B : Boundary m.U s) : L.IsAmpleClosed := by
  -- As in ProjectiveSaw.projective_saw
  let Ω := AlgebraicClosure K
  let f := algebraMap K Ω
  apply LineBundle.IsAmpleClosed.of_bc f
  let A := m.av.bc f
  refine A.ample_ac (s.bc f) ?_ ?_ (A.cubical _)
  · have := Healthy.map f
    let p := Cpt.seed Ω
    let x : A.pts Ω := m.ab f p + m.ab f p
    refine ⟨_, ((s.bc f).basicOpen.contains_local x).mp ?_⟩
    change s.basicOpen.contains (a := f) (m.ab f p + m.ab f p)
    rw [Sch.OpenSub.contains_local, B.basic, ← m.U.contains_iff, m.contains, map_add, iso_ab]
    exact size_pair (flip_ne one_ne_zero).symm
  · have : s.basicOpen.obj.Aff := ⟨s.basicOpen.isAffineOpen_opens.mp
      (B.basic.symm ▸ m.U.isAffineOpen)⟩
    change (s.basicOpen.bc f).obj.Aff
    rw [Sch.OpenSub.obj_bc]
    infer_instance

theorem principal [CharZero K] :
    ∃ p : SymPol m.av, IsIso p.φ ∧ ∃ s : p.L.Section, Boundary m.U s := by
  have : AlgebraicGeometry.IsIntegral m.G.space.scheme.left := m.av.integral_space
  obtain ⟨L,s,B⟩ := exists_boundary m.U
  have symm : (-𝟙 m.G).space.pullCls L.cl = L.cl := by
    apply B.invariant
    · exact congrArg GS.NatHom.space (show (-𝟙 m.G) ≫ (-𝟙 m.G) = 𝟙 _ by simp)
    · intro E _ _ a x
      have := Healthy.map a
      change m.U.contains (-show m.G.pt a from x) → _
      rw [m.contains, m.contains, map_neg, size_neg]
      exact id
  obtain ⟨p,e⟩ := SymPol.of_line (A := m.av) L (m.ample B) symm
  let f := algebraMap K (AlgebraicClosure K)
  have := Healthy.map f
  have : Subsingleton (p.φ.app f).ker := by
    have k (x : (p.φ.app f).ker) : x.val = 0 := by
      have hx := (p.kernel f x.val).mp x.property
      rw [e] at hx
      exact m.translate_eq B hx
    exact ⟨fun x y => Subtype.ext ((k x).trans (k y).symm)⟩
  have hs : ∃ s : p.L.Section, Boundary m.U s := by rw [e]; exact ⟨s,B⟩
  refine ⟨p, p.iso_iff.mpr ?_, hs⟩
  rw [p.degree_eq f]
  exact Nat.card_unique

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.JModel
