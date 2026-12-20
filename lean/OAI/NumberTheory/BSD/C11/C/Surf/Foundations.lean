module

public import OAI.NumberTheory.BSD.C11.C.Curve.Setup
public import OAI.NumberTheory.BSD.AG.Rel.Relative
public import OAI.NumberTheory.BSD.AG.Rel.CurveRR
public import OAI.NumberTheory.BSD.AG.Rel.SurfaceRR
public import OAI.NumberTheory.BSD.AG.Rel.Serre
import OAI.NumberTheory.BSD.AG.Rel.FormCalc
import OAI.NumberTheory.BSD.C06.Lex.Inj
import OAI.NumberTheory.BSD.C12.Amp.Lex

import OAI.NumberTheory.BSD.C11.C.Gauge.Constant
import OAI.NumberTheory.BSD.C06.Lex.Biprod

/-!
# Geometry for path and square tests

Translate section detection, restriction and lifting on curves and surfaces
into facts about the codes and their ranks. Fills GaugeAPI and Weave.Geometry.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C11.Weave

open AG AuxGeom ShaFiniteness Stage HeckeWeil.AR Function Finset Filter
open scoped AuxFast

set_option maxHeartbeats 30000

lemma reduced [CurveRR] [Curve.CoordAPI] [Curve.ThetaAPI] [Basic]
    {H : Line M.sp} {d : ℤ} (h : Deg H d) (hd : 1 < d) (B : Finset Tors) :
    ∃ s ∈ Γ H, ∃ A : Finset Tors, (#A : ℤ) = d ∧
      (∀ r, s r = 0 ↔ r ∈ A) ∧ Disjoint B A := by
  obtain ⟨A,hA,hd,⟨e⟩⟩ := CurveRR.reduced h (by omega) B (.inr hd)
  refine ⟨_, ΓOn.iso (ΓOn.prod A (fun t _ => torsS_mem t)) e.symm, A,hA,fun r => ?_,hd⟩
  have hu : IsUnit e.symm.val := IsUnit.of_mul_eq_one _ e.val_symm_mul
  rw [Pi.mul_apply, values_apply, mul_eq_zero, or_iff_right (hu.map (atK _)).ne_zero,
    Finset.prod_apply, Finset.prod_eq_zero_iff]
  simp [torsS_eq_zero]

variable {C : Stage} {W : C.Obj}
variable {ι : Type} [Fintype ι] {G : Gauge W ι}

lemma pull_poincare_deg [Curve.CubeAPI] (y : (pow ι).K) (t : ι → Tors) (w : ι → ℤ) :
    Deg' (pair (track t w) (.const y)) 0 :=
  DegWith.pair_col_const (U := ⊤) ((pow ι).pt t) (t := y) (fun _ => trivial) w

lemma pull_deg [Curve.CubeAPI] {L : Line surf.sp} {D : FormMat}
    (h : Form L D) (t : basePt) (w : letterDir) :
    Deg (pull L t w) (val D w) :=
  h.col (pow_pt_mem t) w

lemma cut_form [Curve.CubeAPI] (t : basePt) (w : letterDir) :
    ∃ D, Form' (θ (Map.cut (surf.pt t) w)) D := by
  rw [Map.cut, ← θ_pull, sub_eq_add_neg, ← Map.const_neg, add_comm]
  exact ⟨_, (FormWith.theta_row _).translate (fun _ => trivial)⟩

section Detection

variable {X : Shape} {p : Map X (pow ι)} {σ : X.T → ι → Tors}
    {H : Line X.sp} {A : Finset X.T}

/-- A set of samples detects test-line fiber sections. -/
structure Samples (p : Map X (pow ι)) (σ : X.T → ι → Tors)
    (H : Line X.sp) (A : Finset X.T) : Prop where
  acts : p.Acts σ
  rigid : Rigid H
  sec : IsSec (queryLine p H)
  detect : ∀ (y : (pow ι).K) {f}, f ∈ Γ (fiber (queryLine p H) y) →
    (∀ t ∈ A, f t = 0) → f = 0

variable [Basic] [FibAPI] [Good X]

lemma Samples.pi_inj [DecidableEq A] (h : Samples p σ H A) :
    (VB.Hom.pi fun t : A => queryRead p H t (σ t)).Inj := by
  refine FibAPI.inj fun y => (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  apply h.sec.inj y
  rw [map_zero]
  refine h.detect y (h.sec.mem y v) (fun t ht => ?_)
  rw [← fib_queryRead h.rigid (h.acts t) y v ()]
  exact congrFun hv ⟨⟨t,ht⟩,()⟩

lemma Samples.ev_injective (h : Samples p σ H A) (G : Gauge W ι) :
    Injective (Obj.Hom.pi fun t : A =>
      (G.gauge _).hom ∘ₒ G.F.hom (queryRead p H t (σ t))) := by
  classical
  intro x y e
  refine G.F.hom_inj h.pi_inj (G.F.on_pi_ext fun t => ?_)
  rw [← Obj.Hom.comp_apply, ← Obj.Hom.comp_apply, ← LexMod.hom_comp, VB.proj_pi]
  exact (G.gauge _).bijective.1 (congrFun e t)

end Detection


section Curve

variable {H : Line M.sp} {d : ℤ} {t : ι → Tors} {w : ι → ℤ}
variable [Curve.CubeAPI]

lemma fiber_deg (h : Deg' H d) (t : ι → Tors) (w : ι → ℤ) (y : (pow ι).K) :
    Deg' (fiber (testLine t w H) y) d := by
  rw [fiber_testLine]
  simpa only [zero_add] using DegWith.add (pull_poincare_deg y t w) h

variable [Basic] [CurveRR] [Relative]

lemma sec_test (h : Deg' H d) (hd : 0 < d) (t : ι → Tors) (w : ι → ℤ) :
    IsSec (testLine t w H) :=
  Relative.isSec d fun y => CurveRR.finrank (fiber_deg h t w y) hd

lemma rank_test (h : Deg' H d) (hd : 0 < d) (t : ι → Tors) (w : ι → ℤ) :
    ((testVB t w H).rank : ℤ) = d := by
  rw [testVB, (sec_test h hd t w).rank 0]
  exact CurveRR.finrank (fiber_deg h t w 0) hd

lemma samples_test (h : Deg' H d) (hd : 0 < d) {A : Finset Tors} (hA : d < #A)
    (t : ι → Tors) (w : ι → ℤ) :
    Samples (track t w) (walk t w) H A :=
  ⟨acts_track t w, h.rigid, sec_test h hd t w,
    fun y _ hf => CurveRR.detect (fiber_deg h t w y) A hA hf⟩

variable [FibAPI]

set_option backward.isDefEq.respectTransparency false in
lemma joint_test (h : Deg' H d) (hd : 0 < d) {A : Finset Tors} (hA : d < #A)
    {p : Point (pow ι).sp} {x y}
    (he : ∀ r ∈ A, (readVB t w H r).fiber p x = (readVB t w H r).fiber p y) :
    x = y := by
  classical
  refine (samples_test h hd hA t w).pi_inj p ?_
  rw [VB.Hom.pi_fiber, VB.Hom.pi_fiber]
  exact congrArg _ (funext fun r : A => he _ r.property)

lemma lift_test (h : Deg' H d) (hd : 0 < d)
    {V : VB (pow ι).sp} (f : ∀ r, V ⟶ᵥ (taut (walk t w r)).vb)
    (hf : ∀ y x, (fun r => fib (f r) y x ()) ∈ Γ (fiber (testLine t w H) y)) :
    ∃ a : V ⟶ᵥ testVB t w H, ∀ r, (readVB t w H r).comp a = f r := by
  let g (r) : V ⟶ᵥ (atPt (testLine t w H) r).vb := (lineCast _ _).comp (f r)
  have eq (r y v) : fib (g r) y v () = fib (f r) y v () := by
    dsimp only [g]
    rw [fib_comp_apply,
      fib_lineCast (atPt_testLine t w H h.rigid r).symm]
  obtain ⟨a, ha⟩ := (sec_test h hd t w).lift g (by simp_rw [eq]; exact hf)
  exact ⟨a, fun r => FibAPI.ext fun y => LinearMap.ext fun v => funext fun () => by
    rw [fib_comp_apply, fib_readVB _ _ _ h.rigid, ha, eq]⟩

end Curve

lemma len_base {e : W.End} {f : G.F.Hom G.F} (he : G.Action e f) :
    len f.base.range = len e.range := by
  have he0 : (G.gauge 0).hom ∘ₒ f.on _ = e ∘ₒ (G.gauge 0).hom := he 0
  have eq := congrArg (fun g => len (Obj.Hom.range g)) he0
  dsimp only at eq
  rw [Obj.Hom.range, Obj.Hom.range, Obj.Hom.comp_map, Obj.Hom.comp_map,
    Obj.Hom.len_map_of_injective (G.gauge 0).bijective.1, Obj.Hom.map_top (G.gauge 0).hom,
    Obj.Hom.range_eq_top.mpr (G.gauge 0).bijective.2, taut_zero] at eq
  exact eq

lemma pow_hasLines [Serre] : (pow ι).sp.HasLines := by
  classical
  intro V
  obtain ⟨n,r,f,h⟩ := ((Serre.standard ι).embed V).exists
  exact ⟨_,r,f,h⟩

public theorem foundations [Curve.CubeAPI] [Serre] [Basic] [CurveRR] [Relative] [FibAPI] :
    GaugeAPI where
  fiber_testLine_deg := fiber_deg
  isSec_testLine := sec_test
  rank_testVB := rank_test
  readVB_joint h hd _ hA _ _ _ _ _ he := joint_test h hd hA he
  lift_readVB h hd _ _ _ f := lift_test h hd f
  ev_injective G _ _ h hd _ hA t w := (samples_test h hd hA t w).ev_injective G
  action_len he h V := by
    rw [← len_base he, mul_comm]
    exact h.homRank pow_hasLines _ (.ofVB V)

section Square

variable {L : Line surf.sp} {D : FormMat} {G : Gauge W (Fin 2)}

lemma fiber_path (L : Line surf.sp) (t : basePt) (w : letterDir) (y : surf.K) :
    fiber (testLine t w (pull L t w)) y = (fiber (squareLine L) y).pull (track t w).hom := by
  rw [fiber_testLine, squareLine, fiber_queryLine, Line.add_pull, pair_pull,
    Map.const_comp]
  rfl

variable [Curve.CubeAPI]

lemma fiber_form (h : Form L D) (y : surf.K) :
    Form' (fiber (squareLine L) y) D := by
  have h' : Form' (pair .id (.const y)) 0 := FormWith.poincare fun _ => trivial
  rw [squareLine, fiber_queryLine]
  simpa only [zero_add] using FormWith.add h' h.form'

variable [Basic] [SurfaceRR] [Relative]

lemma sec_square (h : Form L D) (hd : Big D) : IsSec (squareLine L) :=
  Relative.isSec _ fun y => SurfaceRR.finrank (fiber_form h y) hd.posDef

lemma rank_square (h : Form L D) (hd : Big D) : ((sec (squareLine L)).rank : ℤ) = D.det := by
  rw [(sec_square h hd).rank 0]
  exact SurfaceRR.finrank (fiber_form h 0) hd.posDef

variable [GaugeAPI]

lemma square_len [FibAPI] (h : Form L D) (hd : Big D) :
    ∃ B : Finset basePt, ∀ A, B ⊆ A →
      ∀ {C : Stage} [C.Strict] {W : C.Obj} (G : Gauge W (Fin 2)), G.F.Exact →
        len (squareCode G L A) = W.vol * D.det := by
  obtain ⟨B,hB⟩ := Relative.finite _ (sec_square h hd)
  refine ⟨B,fun A hBA C _ W G hx => ?_⟩
  have hs : Samples .id id L A := ⟨Map.Acts.id, h.rigid, sec_square h hd,
    fun y _ hf hz => hB y hf fun t ht => hz t (hBA ht)⟩
  rw [← rank_square h hd, Int.cast_natCast, ← Gauge.vol_on hx]
  exact Obj.Hom.len_map_of_injective (hs.ev_injective G) ⊤

lemma square_to_test (h : Form L D) (hd : Big D)
    (t : basePt) {w : letterDir} (hw : w ≠ 0) :
    ∃ a : sec (squareLine L) ⟶ᵥ testVB t w (pull L t w),
      ∀ r, (readVB t w (pull L t w) r).comp a =
        queryRead .id L (walk t w r) (walk t w r) := by
  refine GaugeAPI.lift_readVB (pull_deg h t w).deg' (hd.val_pos hw) _ fun y x => ?_
  have ha (t) : Map.id (surf.pt t) = surf.pt t := rfl
  simp_rw [fib_queryRead h.rigid (ha _)]
  rw [fiber_path]
  exact Γ.pull ((sec_square h hd).mem y x) (acts_track t w)

lemma square_path (h : Form L D) (hd : Big D) {z : basePt → W}
    (hz : FromSquare G L z) (t : basePt) {w : letterDir} (hw : w ≠ 0) :
    (fun r => z (walk t w r)) ∈ G.pool t w (pull L t w) := by
  obtain ⟨v,hv⟩ := hz
  obtain ⟨a,ha⟩ := square_to_test h hd t hw
  refine Gauge.mem_pool.mpr ⟨G.F.hom a v, fun r => ?_⟩
  rw [← hv, squareRead, ← ha, LexMod.hom_comp]
  rfl

variable [FibAPI]

lemma test_lift (hx : G.F.Exact) (h : Form L D) (hd : Big D)
    (t : basePt) {w : letterDir} (hw : Prim w)
    {E} (he : Form' (θ (Map.cut (surf.pt t) w)) E) (hde : Big (D - E))
    (x : Tors → W) (hx' : x ∈ G.pool t w (pull L t w)) :
    ∃ z, FromSquare G L z ∧ ∀ r, z (walk t w r) = x r := by
  obtain ⟨a,ha⟩ := square_to_test h hd t hw.ne_zero
  have d := pull_deg h t w
  have s := GaugeAPI.isSec_testLine d.deg' (hd.val_pos hw.ne_zero) t w
  have surj : a.Surj := by
    refine FibAPI.surj fun y v => ?_
    have hf := s.mem y v
    rw [fiber_path] at hf
    obtain ⟨g,hg,eq⟩ := SurfaceRR.extend hw t (FormWith.sub (fiber_form h y) he)
      hde.posDef hf
    rw [← (sec_square h hd).range y] at hg
    obtain ⟨u,rfl⟩ := hg
    refine ⟨u,s.inj y (funext fun r => ?_)⟩
    rw [← fib_readVB _ _ _ d.rigid _ _ _ (), ← fib_comp_apply, ha]
    exact (fib_queryRead h.rigid (Map.Acts.id _) y u ()).trans (eq r)
  obtain ⟨v,hv⟩ := Gauge.mem_pool.mp hx'
  obtain ⟨u,rfl⟩ := hx.hom_surj surj v
  refine ⟨fun t => squareRead G L t u, ⟨u,fun _ => rfl⟩, fun r => ?_⟩
  change squareRead G L (walk t w r) u = _
  rw [← hv, squareRead, ← ha, LexMod.hom_comp]
  rfl

lemma path_lift (hx : G.F.Exact)
    (t : basePt) {w : letterDir} (hw : Prim w) :
    ∀ᶠ m in atTop, ∀ x ∈ G.pool t w (pull (formLine (box m m)) t w),
      ∃ z, FromSquare G (formLine (box m m)) z ∧ ∀ r, z (walk t w r) = x r := by
  obtain ⟨E,hE⟩ := cut_form t w
  filter_upwards [eventually_box_big (M := 0) (by simp), eventually_box_big hE.symm.neg]
    with m h h'
  exact test_lift hx (form_formLine (box_symm m m)) (by simpa using h m le_rfl m le_rfl)
    t hw hE (by rw [sub_eq_add_neg]; exact h' m le_rfl m le_rfl)

public theorem geometry [CurveRR] [Curve.CoordAPI] [Curve.ThetaAPI] :
    Geometry where
  deg_add := DegWith.add
  deg_sub := DegWith.sub
  form_sub := FormWith.sub
  pull_deg := pull_deg
  reduced := reduced
  square_len := square_len
  square_path h hd _ _ _ _ hz t _ hw := square_path h hd hz t hw
  path_lift hx t _ hw := path_lift hx t hw
  constant hi hg h _ _ hH hd _ hA t := Gauge.constant t hi hg h hH.deg' hd hA

end Square
end OAI.NumberTheory.BSD.C11.Weave
