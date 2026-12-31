module

public import OAI.NumberTheory.Langlands.AG.Ideal
public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.NormalChartedAPI
import OAI.NumberTheory.Langlands.AG.VLine.Clear
import OAI.NumberTheory.Langlands.AG.RowRing
import OAI.NumberTheory.Langlands.AG.Specializes
import OAI.NumberTheory.Langlands.AG.HeightTransport
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.QC.Line.PowSec

/-!
# Rows on normal charted spaces

Use a height-one membership obstruction on perfected normal rings to
detect extension: any obstruction forces negativity at *every* touch over
the corresponding root point. Conversely any cleared coefficient has a
rational order there; étale lifting lets us do these tests on charts.
-/

namespace OAI.NumberTheory.Langlands.AG.RowsBuild

open _root_.CategoryTheory Space QC TopologicalSpace

variable {k : Type} [Field k] {X : Space k} {G : GD X} {t : Parameter G}
  {x : X.Pt} {A : CommAlgCat.{0} k} {y : X A} {p : PrimeSpectrum A}

lemma open_point (h : Etale (ofPoint y)) : IsOpenMap (point y) := by
  rw [show point y = ptMap (ofPoint y) ∘ (ptSpec A).symm from
    funext fun q => by simp [ptMap_ofPoint]]
  exact (h.smooth.flat.isOpenMap h.smooth.locallyFinitePresentation).comp
    (ptSpec A).symm.isOpenMap

lemma section_ne (h : Etale (ofPoint y)) [Nontrivial A]
    {M : QC X} (s : M.Sec) (hd : Dense s.zeroSetᶜ) : s.eval y ≠ 0 := by
  obtain ⟨q, hq⟩ := (hd.preimage (open_point h)).nonempty
  exact fun e => hq (s.mem_zeroSet e q)

def Root (t : Parameter G) (y : X A) (p : PrimeSpectrum A) : Prop :=
  Minimal (fun q => t.val y ∈ q.asIdeal) p

section
variable [ChartDimAPI k]

lemma map_root (hx : Charted X) (hy : PQPChart (ofPoint y)) (hp : Root t y p) :
    t.RootPoint (point y p) := by
  let e := (ptSpec A).symm
  have f (q) : ptMap (ofPoint y) (e q) = point y q :=
    (ptMap_ofPoint ..).trans (congrArg _ ((ptSpec A).apply_symm_apply _))
  refine ⟨(t.point_zeroSet ..).mpr hp.1, fun x h le => ?_⟩
  have ho := hy.etale.smooth.flat.isOpenMap hy.etale.smooth.locallyFinitePresentation
  rw [← f] at le
  obtain ⟨z, hz, rfl⟩ := hy.charted.generalizing hx ho le
  obtain ⟨q, rfl⟩ := e.surjective z
  rw [f] at h ⊢
  have qp : q ≤ p := (PrimeSpectrum.le_iff_specializes ..).mpr
    (e.isInducing.specializes_iff.mp hz)
  rw [le_antisymm qp (hp.2 ((t.point_zeroSet ..).mp h) qp)]

variable [ChartedNormalizationAPI k]

lemma chart (hx : Charted X) (hn : NormalP X) (L : Line X) (hr : t.RootPoint x) :
    ∃ (A : CommAlgCat.{0} k) (y : X A) (p : PrimeSpectrum A), point y p = x ∧ Root t y p ∧
      Etale (ofPoint y) ∧ Nonempty (L.Frame y) ∧ RowRing A := by
  obtain ⟨A, y, hy, ⟨p, rfl⟩, he, hA⟩ := hx.row_ring hn L x
  obtain ⟨i, hi, le⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem _).mpr ((t.point_zeroSet ..).mp hr.1))
  let q : PrimeSpectrum A := ⟨i, hi.1.1⟩
  have hq : Root t y q :=
    ⟨(Ideal.span_singleton_le_iff_mem _).mp hi.1.2, fun r h => hi.2
      ⟨r.isPrime, (Ideal.span_singleton_le_iff_mem _).mpr h⟩⟩
  have := hx.t0
  exact ⟨A, y, q, hr.eq_of_le ((t.point_zeroSet ..).mpr hq.1)
    (((PrimeSpectrum.le_iff_specializes ..).mp le).map (continuous_point y)),
    hq, hy.etale, he, hA⟩

end

structure Probe (y : X A) (p : PrimeSpectrum A) (z : t.Touch) where
  V : ValEnv k
  e : z.A.Ext V
  f : A ⟶ V.R
  center : primeMap f (IsLocalRing.closedPoint _) = p
  eq : X.map f y = X.map e.r z.x

namespace Probe

variable {z : t.Touch} (P : Probe y p z)

lemma exists_probe (hy : Etale (ofPoint y)) (h : point y p = z.center) :
    Nonempty (Probe y p z) := by
  obtain ⟨V, e, f, hf, hh⟩ := z.A.etale_ext hy z.x ((ptSpec A).symm p)
    (by rw [ptMap_ofPoint, Homeomorph.apply_symm_apply]; exact h)
  exact ⟨⟨V, e, f, (ptSpec_point ..).symm.trans
    ((congrArg (ptSpec A) hh).trans ((ptSpec A).apply_symm_apply p)), hf⟩⟩

lemma t_one : P.V.Bears (t.val (X.map P.f y)) 1 := by
  rw [P.eq, ← t.map]
  exact ValEnv.Bears.ext ⟨z.hx, z.norm⟩ P.e

lemma one : P.V.Bears (P.f.hom (t.val y)) 1 :=
  show P.V.Bears (P.f (t.val y)) _ from by rw [t.map]; exact P.t_one

lemma clears {L : VLine t} {e : L.line.val.Frame y} {n : ℕ} {a : A}
    (hc : L.Clears e n a) :
    P.V.Bears (P.f.hom a) (z.val L.div + n) := by
  have v := hc.bears _ P.f P.eq (P.eq ▸ P.t_one)
  have he : z.val L.div = L.height _ (X.map P.e.r z.x) (by rw [← P.eq]; exact P.t_one.1) :=
    (VHeight.regular_ofDiv L.div).ext P.e z.x z.hx (by rw [← P.eq]; exact P.t_one.1)
  rwa [he, ← mul_one (n:ℝ)]

lemma zero {b : A} (hb : b ∉ p.asIdeal) : P.V.Bears (P.f.hom b) 0 :=
  .unit (by
    by_contra h
    exact hb (by rw [← P.center]; exact h))

lemma section_eval {L : Line X} (s : L.sheaf.Sec) (e : L.Frame y)
    {r : ℝ} (h : P.V.Bears (P.f.hom (e.coeff (s.eval y))) r) (d : L.Frame z.x) :
    z.A.Bears (d.coeff (s.eval z.x)) r := by
  let a := e.map P.f P.eq
  let b := d.map P.e.r rfl
  apply (ValEnv.Bears.ext_iff P.e).mp
  rw [← d.coeff_eval_map s P.e.r rfl]
  have hb : P.V.Bears (b.coeff a.vec) 0 := .unit (.of_mul_eq_one _ (b.coeff_mul_coeff a))
  have ha : P.V.Bears (a.coeff (s.eval _)) r := (e.coeff_eval_map s P.f P.eq).symm ▸ h
  have m := ha.mul hb
  rw [← b.coeff_smul, a.coeff_smul_vec, add_zero] at m
  exact m

end Probe

lemma order (h : RowRing A) (hp : Root t y p) (ht : t.val y ≠ 0) {a : A} (ha : a ≠ 0) :
    ∃ r : ℚ, ∀ (z : t.Touch) (P : Probe y p z), P.V.Bears (P.f.hom a) r := by
  obtain ⟨n, l, hn, b, hb, c, hc, e⟩ := h.relate ht ha p hp
  refine ⟨l / (n:ℚ), fun z P => ?_⟩
  push_cast
  refine ValEnv.Bears.of_pow hn (ValEnv.Bears.cancel ?_ (P.zero hb))
  rw [← map_pow, ← map_mul, e, map_mul, map_pow]
  exact (show P.V.Bears _ (l:ℝ) by simpa using P.one.pow l).mul (P.zero hc)

variable [ChartDimAPI k] [ChartedNormalizationAPI k]

lemma rational (hx : Charted X) (hn : NormalP X) (hd : Dense t.sec.zeroSetᶜ)
    (z : t.Touch) (hr : t.RootPoint z.center) (d : VDiv t) :
    ∃ q : ℚ, (q : ℝ) = z.val d := by
  obtain ⟨L, rfl⟩ := Quotient.exists_rep d
  obtain ⟨A, y, p, h, hp, hy, ⟨e⟩, hA⟩ := chart hx hn L.line.val hr
  obtain ⟨P⟩ := Probe.exists_probe hy h
  obtain ⟨n, a, hc⟩ := L.exists_clears e
  have := hA.domain
  have ht : t.val y ≠ 0 := section_ne hy _ hd
  obtain ⟨r, ho⟩ := order hA hp ht (hc.ne (fun h => ht h.eq_zero))
  refine ⟨r-n, ?_⟩
  push_cast
  exact sub_eq_iff_eq_add.mpr ((ho z P).unique (P.clears hc))

public theorem rootSec (k : Type) [Field k] [ChartDimAPI k] [ChartedNormalizationAPI k] :
    RootSecAPI k where
  sec_unique hr hx hn hd L s hs := by
    obtain ⟨A, y, p, h, hp, hy, ⟨e⟩, hA⟩ := chart hx hn L hr
    have := hA.domain
    have ha : e.coeff (s.eval y) ≠ 0 := fun he =>
      section_ne hy _ hs (e.coeff_injective (by rwa [e.coeff_zero]))
    obtain ⟨r, ho⟩ := order hA hp (section_ne hy _ hd) ha
    refine ⟨r, fun z hz => ?_⟩
    obtain ⟨P⟩ := Probe.exists_probe hy (h.trans hz.symm)
    exact P.section_eval s e (ho z P)

lemma detect (hx : Charted X) (hn : NormalP X) (hd : Dense t.sec.zeroSetᶜ) (d : VDiv t)
    (h : ∀ x, t.RootPoint x → ∃ z : t.Touch, z.center = x ∧ 0 ≤ z.val d) :
    d.Effective := by
  obtain ⟨L, rfl⟩ := Quotient.exists_rep d
  refine VLine.effective_of_local hn hd (L := L) fun x => ?_
  obtain ⟨A, y, hy, hx', ⟨e⟩, hA⟩ := hx.row_ring hn L.line.val x
  obtain ⟨n, a, hc⟩ := L.exists_clears e
  refine ⟨A, y, hy.etale, hx', e, hc.cancel ?_⟩
  by_contra ha
  have npos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
  have := hA.domain
  have ht : t.val y ≠ 0 := section_ne hy.etale _ hd
  obtain ⟨p, hp, b, hb, c, hc', eq⟩ := hA.obstruction (pow_ne_zero n ht) ha
  have hr : Root t y p := ⟨(p.isPrime.pow_mem_iff_mem n npos).mp hp.1,
    fun q hq => hp.2 ((q.isPrime.pow_mem_iff_mem n npos).mpr hq)⟩
  obtain ⟨z, hz, hd⟩ := h _ (map_root hx hy hr)
  obtain ⟨P⟩ := Probe.exists_probe hy.etale hz.symm
  have hneg : P.V.Bears (P.f.hom b) (-z.val L.div) := by
    refine ValEnv.Bears.cancel ?_ (P.clears hc)
    rw [mul_comm, ← map_mul, eq, map_mul, map_pow, neg_add_cancel_left]
    simpa using (P.one.pow n).mul (P.zero hc')
  have hb' : ¬ IsUnit (P.f.hom b) := by rw [← P.center] at hb; exact hb
  exact (neg_pos.mp (hneg.pos hb')).not_ge hd

omit [ChartedNormalizationAPI k] in
lemma finite (hx : Charted X) : {x | t.RootPoint x}.Finite := by
  have := hx.noetherian
  have := hx.t0
  have := hx.quasiSober
  obtain ⟨S, hf, hc, hi, eq⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    (t.sec.isClosed_zeroSet (Line.one X).isLine.isBundle)
  have : Finite S := hf
  let g (i : S) := (hi _ i.2).genericPoint
  refine (Set.finite_range g).subset (fun x (hr : t.RootPoint x) => ?_)
  obtain ⟨i, h, hi'⟩ := eq.le hr.1
  have hg := (hi i h).isGenericPoint_genericPoint (hc i h)
  exact ⟨⟨i, h⟩, hr.eq_of_le (eq.ge ⟨_, h, hg.mem⟩)
    (specializes_iff_mem_closure.mpr (hg.def.symm ▸ hi'))⟩

lemma ratio [TouchAPI k] (hx : Charted X) (hn : NormalP X) (hd : Dense t.sec.zeroSetᶜ)
    (hr : t.RootPoint x) (d : VDiv t) :
    ∃ (n : ℕ) (m : ℤ) (s : Set X.Pt), 0 < n ∧ IsOpen s ∧ x ∈ s ∧
      VDiv.onSet s (n • d - m • VDiv.scalar t) = 0 := by
  let S := {z | t.RootPoint z} \ {x}
  let s := (⋃ z ∈ S, closure {z})ᶜ
  have := hx.t0
  have hs : IsOpen s := ((finite hx).sdiff.isClosed_biUnion (fun _ _ => isClosed_closure)).isOpen_compl
  have hm : x ∈ s := fun h =>
    let ⟨_, hz, h⟩ := Set.mem_iUnion₂.mp h
    hz.2 (hr.eq_of_le hz.1.1 (specializes_iff_mem_closure.mpr h))
  let f := (X.onSet s).ι
  let u := t.over f
  let D : VDiv t →+ VDiv u := VDiv.onSet s
  have hf : OpenImm f := openImm_onSet hs
  have hx' := hx.openImm hf
  have hn' := hn.openImm hf
  have hu : u.sec.zeroSet = ptMap f ⁻¹' t.sec.zeroSet := t.sec.zeroSet_pull f
  have hd' : Dense u.sec.zeroSetᶜ := by rw [hu]; exact hd.preimage hf.isOpenMap
  have hg : u.Good := ⟨⟨hn'.reduced, hd'⟩, hn'.reduced, hd'⟩
  obtain ⟨p, hp⟩ := (range_ptMap_onSet s).ge hm
  have hpu : p ∈ u.sec.zeroSet := hu.ge (show ptMap f p ∈ _ from hp.symm ▸ hr.1)
  have hp' : u.RootPoint p := by
    refine ⟨hpu, fun q hq le => ?_⟩
    have lp : ptMap f q ≤ x := hp ▸ Specializes.map le (continuous_ptMap f)
    rw [hf.injective ((hr.eq_of_le (hu.le hq) lp).trans hp.symm)]
  have uniq q (hq : u.RootPoint q) : q = p := by
    have hr' : t.RootPoint (ptMap f q) := by
      refine ⟨hu.le hq.1, fun z hz le => ?_⟩
      obtain ⟨w, l, rfl⟩ := hx'.generalizing hx hf.isOpenMap le
      exact Specializes.map (hq.2 (hu.ge hz) l) (continuous_ptMap f)
    apply hf.injective
    rw [show ptMap f p = x from hp]
    by_contra ne
    exact ((range_ptMap_onSet s).le ⟨q, rfl⟩)
      (Set.mem_iUnion₂.mpr ⟨_, ⟨hr', ne⟩, subset_closure rfl⟩)
  obtain ⟨z, hz⟩ := Parameter.touch_at hx' hd' hpu
  have zero (d : VDiv u) (hv : z.val d = 0) : d = 0 :=
    (detect hx' hn' hd' d (fun q hq => ⟨z, hz.trans (uniq q hq).symm, hv.ge⟩)).salient
      (detect hx' hn' hd' (-d) (fun q hq =>
        ⟨z, hz.trans (uniq q hq).symm, by rw [map_neg, hv, neg_zero]⟩)) hg
  obtain ⟨r, eq⟩ := rational hx' hn' hd' z (hz.symm ▸ hp') (D d)
  refine ⟨r.den, r.num, s, r.den_pos, hs, hm, zero (D _) ?_⟩
  have hv : z.val (D (VDiv.scalar t)) = 1 :=
    (VDiv.eval_pull ..).trans ((VDiv.eval_scalar ..).trans z.norm)
  rw [map_sub, map_sub, map_nsmul, map_nsmul, map_zsmul, map_zsmul, hv, ← eq,
    nsmul_eq_mul, zsmul_eq_mul, mul_one, Rat.cast_def r,
    mul_div_cancel₀ _ (by exact_mod_cast r.den_pos.ne'), sub_self]

public theorem rows (k : Type) [Field k] [ChartDimAPI k] [ChartedNormalizationAPI k] [TouchAPI k] :
    RowsAPI k where
  ratio hr hx hn hd := ratio hx hn hd hr
  rows_exact {X G} t hx hn hd := by
    classical
    let S := {q | t.RootPoint q}
    have : Finite S := finite hx
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
    choose row eq using fun i => Parameter.touch_at hx hd (e.symm i).property.1
    refine ⟨{ ι := Fin n, row := row,
              rational := fun i => rational hx hn hd _ ((eq i).symm ▸ (e.symm i).property)
              detect := ?_ }, ?_⟩
    · intro d hv
      exact detect hx hn hd d fun x hr => ⟨row (e ⟨x, hr⟩), by simp [eq], hv _⟩
    · intro x
      change _ ↔ ∃ i, (row i).center = x
      refine ⟨fun hr => ⟨e ⟨x, hr⟩, by simp [eq]⟩, ?_⟩
      rintro ⟨i, rfl⟩
      rw [eq]
      exact (e.symm i).property

end OAI.NumberTheory.Langlands.AG.RowsBuild
