module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Difference
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Normal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjectiveSaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral

/-! # Presenting a group in model syntax -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data

open CategoryTheory BSD.Common

open AlgebraicGeometry LineBundle

variable {N : ℕ} {F : Type} [Field F]

/-! ### Recording homogeneous equations -/

section equations
open MvPolynomial

variable {X : Sch (Base N)} {L : LineBundle X} {ι : Type}

-- Separate equation components by rescaling a frame over a
-- Laurent polynomial ring.
open AddMonoidAlgebra in
private lemma component_equation (s : ι → L.Section) {p} (h : p ∈ equations s)
    (i : ℕ) (hi : i ∈ Finset.range (p.totalDegree + 1)) :
    homogeneousComponent i p ∈ equations s := by
  intro S _ f u
  let k := algebraMap S (AddMonoidAlgebra S ℤ)
  let t : (AddMonoidAlgebra S ℤ)ˣ :=
    ⟨.single 1 1,.single (-1) 1,by rw [single_mul_single,add_neg_cancel,mul_one]; rfl,
      by rw [single_mul_single,neg_add_cancel,mul_one]; rfl⟩
  let v := t⁻¹ • L.mapTotal k rfl u
  let y := eval₂Hom f (fun a => u.coord (s a))
  have e (j : ℕ) :
      eval₂Hom (k.comp f) (fun a => v.coord (s a)) (homogeneousComponent j p) =
        single (j:ℤ) (y (homogeneousComponent j p)) := by
    change eval₂ _ _ _ = _
    rw [← v.read_realize _ _ (homogeneousComponent_isHomogeneous ..),
      Total.smul_read, inv_inv, Total.map_read, Total.read_realize]
    let b := y (homogeneousComponent j p)
    change (single (1:ℤ) (1:S))^j * single 0 b = single _ b
    rw [single_pow,single_mul_single,add_zero,one_pow,one_mul,nsmul_one]
  have H := h v
  rw [← sum_homogeneousComponent p,map_sum] at H
  simp_rw [e] at H
  simpa only [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,coeff_single,AddMonoidAlgebra.coeff_zero,
    Finsupp.single_apply,Finsupp.coe_zero,Pi.zero_apply,Nat.cast_inj,Finset.sum_ite_eq',_root_.ite_eq_left hi] using
    congr(($H).coeff (i:ℤ))

private lemma code_vanishing (M : Data) {d} {p : MvPolynomial M.Ix (Base N)}
    (hp : p.IsHomogeneous d) :
    ∃ e, ∀ {S : Type} [CommRing S] (f : Base N →+* S) (v : M.Tuple S),
      M.eval e v = 0 ↔ eval₂Hom f v p = 0 := by
  classical
  obtain ⟨b,h⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers (N:ℤ))
    (fun m : p.support => p.coeff m)
  let c := algebraMap ℤ (Base N) b
  choose a ha using h
  choose w hw using surjective_powers _ M.surj_idx
  let s := p.support.attach.toList.map (fun m => (a m,w m))
  have hs : ofDegree d s = s := by
    apply List.filter_eq_self.mpr
    intro t ht
    obtain ⟨m,-,rfl⟩ := List.mem_map.mp ht
    exact decide_eq_true (by
      change (w m).length = d
      rw [← degree_powers M.idx,hw]
      exact (isHomogeneous_iff _ _).mp hp _ m.2)
  have poly : spell (algebraMap ℤ _) M.idx s = C c * p := by
    rw [spell_by,List.map_map, Finset.sum_map_toList]
    simp only [Function.comp_def,ha,hw,Algebra.smul_def,← C_mul_monomial,← Finset.mul_sum]
    rw [Finset.sum_attach _ (fun m => monomial m (AddMonoidAlgebra.coeff p m)), ← p.as_sum]
  refine ⟨(d,s),?_⟩
  intro S _ f v
  have eq : M.eval (d,s) v = f c * eval₂Hom f v p := by
    rw [← eval₂Hom_C f v,← map_mul,← poly,eval_spell]
    simp [eval,hs]
  rw [eq]
  exact ((IsLocalization.map_units (Base N) b).map f).mul_right_eq_zero

private lemma cut (M : Data) (s : M.Ix → L.Section) :
    ∃ es : List Equation, ∀ {S : Type} [CommRing S] (f : Base N →+* S) (v : M.Tuple S),
      (∀ e ∈ es, M.eval e v = 0) ↔ ∀ p ∈ equations s, eval₂Hom f v p = 0 := by
  let E := {p | p ∈ equations s ∧ ∃ d, p.IsHomogeneous d}
  have fg : (Ideal.span E).FG := IsNoetherian.noetherian _
  obtain ⟨t,ht,span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp fg
  change Ideal.span E = Ideal.span (t : Set _) at span
  choose w hw using fun p : t => M.code_vanishing (ht p.2).2.choose_spec
  refine ⟨t.attach.toList.map w,?_⟩
  intro S _ f v
  constructor
  · intro h p hp
    have incl : Ideal.span E ≤ RingHom.ker (eval₂Hom f v) := by
      rw [span]
      apply Ideal.span_le.mpr
      intro q hq
      exact (hw ⟨q,hq⟩ f v).mp (h _ (List.mem_map.mpr ⟨_,by simp,rfl⟩))
    rw [← sum_homogeneousComponent p,map_sum]
    exact Finset.sum_eq_zero fun i hi => incl (Ideal.subset_span
      ⟨component_equation s hp i hi,i,homogeneousComponent_isHomogeneous ..⟩)
  · intro h e he
    obtain ⟨p,-,rfl⟩ := List.mem_map.mp he
    exact (hw p f v).mpr (h _ (ht p.2).1)

private lemma model_cut [IsProper X.scheme.hom] (M : Data) (s : M.Ix → L.Section)
    (hs : Separates s) :
    ∃ es : List Equation, ∃ b : Shape {M with eqns := es} X,
      b.emb = Generated.toPS hs.generated := by
  obtain ⟨es,he⟩ := cut M s
  refine ⟨es,⟨_,hs.closed,?_⟩,rfl⟩
  intro S _ f v
  change _ ↔ _ ∧ ∀ e ∈ es, M.eval e v = 0
  rw [he f v]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨h.span,(hs.presents.mem_range h).mp ⟨x,rfl⟩⟩
  · rintro ⟨h,e⟩
    have coords := PS.Point.coords_mkPts v h
    obtain ⟨x,hx⟩ := (hs.presents.mem_range coords).mpr e
    exact ⟨x,hx.symm ▸ coords⟩

end equations

/-! ### Recording a morphism by finite polynomial charts -/

private lemma code_chart (M : Data) (p : M.Ix → MvPolynomial (M.Ix × M.Ix) (Base N))
    (hp : ∀ i, (p i).IsHomogeneous M.d) :
    ∃ c, ∀ i, M.polyChart (slot N) c i = p i := by
  choose s hs using fun i => spell_homogeneous ink_slot_surjective
    (M.surj_idx.prodMap M.surj_idx) (hp i)
  exact ⟨List.ofFn s, fun i => by rw [polyChart,fetch,hs]⟩

private lemma output_factors {R : Type} [CommRing R] {f : R →+* F} {X : Sch R} {L N P : LineBundle X} {I : Type}
    (e : (L * N).Iso P) (t : I → N.Section) (ht : Generated t) (x : X.pt f)
    (u : (L.fiber x).Frame) (v : (P.fiber x).Frame) :
    ∃ a : I → F, (∃ j, a j ≠ 0) ∧ ∀ j (s : L.Section),
      v.coord ((e.sections (s.mul (t j))).app x) = a j * u.coord (s.app x) := by
  obtain ⟨j,hj⟩ := Generated.exists_spansAt ht x
  let w : (N.fiber x).Frame := ⟨_,hj⟩
  let z := (u.mul w).map (e.app x)
  let r := (v.ratio z)⁻¹
  refine ⟨fun i => ↑r * w.coord ((t i).app x),⟨j,?_⟩,fun i s => ?_⟩
  · change ↑r * w.coord w.val ≠ 0
    simp
  · have h : z.coord ((e.sections (s.mul (t i))).app x) =
        u.coord (s.app x) * w.coord ((t i).app x) :=
      (LineMod.Frame.coord_map ..).trans (LineMod.Frame.coord_mul ..)
    conv => lhs; rw [← v.ratio_smul z]
    rw [LineMod.Frame.coord_smul,h]
    dsimp [r]
    ring

section charts

variable {M : Data} {X : Sch (Base N)} (b : M.Shape X) (u : X.prod X ⟶ X)

private def Covered (d : ℕ) (cs : List LC) : Prop :=
  ∀ {F : Type} [Field F] {f : Base N →+* F},
  let run := ({M with d := d} : Data).formula (f (slot N))
  ∀ {x y : X.pt f} {v w}, b.coords x v → b.coords y w →
    (∃ c ∈ cs, run c v w ≠ 0) ∧
    ∀ c ∈ cs, run c v w ≠ 0 → b.coords (u.app _ (x,y)) (run c v w)

private lemma chart_section (d : ℕ)
    (hr : ∀ s : (b.square ^ d).Section, ∃ p, ∃ hp : p.IsHomogeneous d,
      realize (exterior b.sections b.sections) p hp = s)
    (s : M.Ix → (b.square ^ d).Section) :
    ∃ c : LC, ∀ {F : Type} [Field F] {f : Base N →+* F}
       {x y : X.pt f} {v w} (hv : b.coords x v) (hw : b.coords y w) i,
      (cross (b.frame hv) (b.frame hw)).read (s i) =
        ({M with d := d} : Data).formula (f (slot N)) c v w i := by
  choose p hp h using fun i => hr (s i)
  let m : Data := {M with d := d}
  obtain ⟨c,hc⟩ := m.code_chart p hp
  refine ⟨c,?_⟩
  intro F _ f x y v w hv hw i
  rw [← h,Total.read_realize]
  simp only [cross_coord,b.frame_coord]
  rw [← hc]
  exact m.eval_polyChart ..

private lemma build_cover (d : ℕ)
    (hr : ∀ s : (b.square ^ d).Section, ∃ p, ∃ hp : p.IsHomogeneous d,
      realize (exterior b.sections b.sections) p hp = s)
    {I : Type} [Finite I] {P}
    (e : ((b.bundle.pull u) * P).Iso (b.square ^ d))
    (t : I → P.Section) (ht : Generated t) :
    ∃ cs, Covered b u d cs := by
  let := Fintype.ofFinite I
  choose c hc using fun j : I => chart_section b d hr
    (fun i => e.sections (((b.sections i).pull u).mul (t j)))
  refine ⟨Finset.univ.toList.map c,?_⟩
  unfold Covered
  intro F _ f run x y v w hv hw
  obtain ⟨z,hz⟩ := b.local_coords (u.app _ (x,y))
  obtain ⟨a,⟨j,hj⟩,h⟩ := output_factors e t ht (x,y) (b.frame hz).frame
    ((cross (b.frame hv) (b.frame hw)).pow d).frame
  have eq (j) : run (c j) v w = a j • z := by
    funext i
    change _ = a j * z i
    exact (hc j hv hw i).symm.trans ((h j ((b.sections i).pull u)).trans
      (congrArg _ (b.frame_coord hz i)))
  constructor
  · exact ⟨c j,List.mem_map.mpr ⟨j,by simp,rfl⟩,
      by rw [eq]; exact smul_ne_zero hj hz.ne⟩
  · intro k hk hn
    obtain ⟨r,-,rfl⟩ := List.mem_map.mp hk
    exact hz.aligned hn (by rw [eq]; exact align_of_smul _ _)

private lemma cover [AlgebraicGeometry.IsIntegral (X.prod X).scheme.left] :
    ∃ d cs, Covered b u d cs := by
  have := b.proper
  have : IsProper (X.prod X).scheme.hom := prod_proper
  have hs : Separates (exterior b.sections b.sections) :=
    b.separates.prod b.separates
  -- As in SeedMetric (Fraction construction), twisting gives generators.
  have aff := veryAmple_affineCover hs.isVeryAmpleClosed
  have hd : Sch.DivisorialFamily (fun _ : Unit => b.square) := fun x => ⟨(), aff x⟩
  let L := b.bundle.pull u
  obtain ⟨I,_,_,h⟩ := L⁻¹.eventually_covered hd
  obtain ⟨d,hr,t,ht⟩ := (hs.eventually_realize.and h).exists
  have e : Nonempty ((L * (L⁻¹ * b.square ^ d)).Iso (b.square ^ d)) :=
    LineBundle.cl_eq.mp (by simp)
  refine ⟨d, build_cover b u d hr e.some t (generated_iff_cover.mpr (fun p => ?_))⟩
  rw [← TopologicalSpace.Opens.mem_iSup, ← Sch.OpenSub.opens_iSup,ht,Sch.OpenSub.opens_top]
  trivial

end charts

/-! ### Presentation -/

variable {M : Data} {G : GS (Base N)}

/-- Projective over the base. -/
def Embeddable {R : Type} [CommRing R] (X : Sch R) : Prop :=
  ∃ n : ℕ, ∃ i : X ⟶ PS R (Fin (n+1)), IsClosedImmersion i.scheme.left

lemma Shape.embeddable {R : Type} [CommRing R] {X : Sch R} (b : M.Shape X) :
    Embeddable X := ⟨_,b.emb,b.closed⟩

lemma Embeddable.has_shape {X : Sch (Base N)} (h : Embeddable X) (g : ℕ) :
    ∃ M : Data, M.g = g ∧ Nonempty (M.Shape X) := by
  obtain ⟨n,i,hi⟩ := h
  have : IsProper X.scheme.hom := by rw [← Over.w i.scheme]; infer_instance
  let M : Data := ⟨n,g,[],[],0,[]⟩
  obtain ⟨_,b,_⟩ := model_cut M _
    (ps_separates.pull i ((Sch.mono_scheme_iff _).mp inferInstance))
  exact ⟨_,rfl,⟨b⟩⟩

variable [IsDomain (Base N)] [IsPrincipalIdealRing (Base N)]

private lemma origin_tuple (b : M.Shape G.space) :
    ∃ v, b.coords (0 : G.pt (.id (Base N))) v := by
  -- as in ModelExtension.pid_frame
  let x : PS.Point _ _ := b.emb.app _ (0 : G.pt (.id (Base N)))
  have : Module.Free (Base N) x.line := by infer_instance
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.mp this
  exact ⟨_,x.coords_frame (.ofEquiv e.symm)⟩

theorem present [G.IsSmooth] [G.GeomConnected] (hg : Embeddable G.space) (g : ℕ) :
    ∃ (M : Data) (T : Table) (b : M.Shape G.space),
      M.g = g ∧ M.Printed N T ∧ b.Matches T (slot N) := by
  obtain ⟨M,rfl,⟨b⟩⟩ := hg.has_shape g
  have : AlgebraicGeometry.IsIntegral (G.space.prod G.space).scheme.left :=
    (G.prod G).integral_of_smooth_conn
  let u := (GS.prodFst G G - GS.prodSnd G G).space
  obtain ⟨d,cs,h⟩ := cover b u
  obtain ⟨v,hv⟩ := origin_tuple b
  choose e he using fun i => ink_slot_surjective (v i)
  let T : Table := (List.ofFn e,cs)
  let M' := { M with
    origin := T.1.map (ink (N : ℚ)⁻¹)
    d := d
    charts := cs.map (chartQ N) }
  let b' : M'.Shape G.space := ⟨b.emb,b.closed,b.image⟩
  refine ⟨M',T,b',rfl,⟨rfl,rfl⟩,?_,?_,?_⟩
  · have : M'.start T (slot N) = v :=
      funext fun i => by rw [start,show T.1 = List.ofFn e from rfl,fetch e,he]
    rw [this]
    exact hv
  · intro F _ f v w hv hw
    obtain ⟨x,hx⟩ := (b.exists_coords f _).mpr hv
    obtain ⟨y,hy⟩ := (b.exists_coords f _).mpr hw
    exact (h hx hy).1
  · rintro F _ f x y v w z hx hy ⟨_,_,nz,c,hc,rfl⟩
    exact (h hx hy).2 c hc nz

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data
