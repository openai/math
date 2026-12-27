module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Cord
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProjectiveSaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Ample
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Ribbon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Genus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeComplex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Gauge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.FramesRep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW
open BSD.Common


namespace StringBase
open CategoryTheory LineBundle

variable {K : Type} [Field K]

-- degree on a degree-one line. Similarly for a section.
lemma involution {X : Sch K} [X.IsCurve] (f : X ⟶ X) (hf : f ≫ f = 𝟙 X)
    (x : X.pts K) (hx : f.onPts K x = x) :
    f.curveDegree = 1 ∧ f.ramification x = 1 := by
  constructor
  · have h := (pointLine x).degree_pull (f ≫ f)
    rw [Sch.NatHom.curveDegree_comp, hf] at h
    change (pointLine x).degree = _ at h
    rw [pointLine_degree, mul_one] at h
    have : f.curveDegree * f.curveDegree = 1 := by exact_mod_cast h.symm
    exact (mul_eq_one.mp this).1
  · have h := (pointSection x).order_pull (f ≫ f) x
    rw [Sch.NatHom.ramification_comp, hx, hf] at h
    change (pointSection x).order x = (pointSection x).order x * _ at h
    rw [pointSection_order, one_mul] at h
    exact (mul_eq_one.mp h.symm).1

variable (E : AV K) [E.space.IsCurve]

abbrev O : E.pts K := 0
abbrev point : LineBundle E.space := pointLine (O E)
abbrev germ : (point E).Section := pointSection (X := E.space) (O E)

lemma exists_P : ∃ P : Biext E.toGS E.toGS, P.line.cl = E.crossCls (point E).cl :=
  (Biext.exists_iff _).mpr (E.cubical _).biPrimitive

def P : Biext E.toGS E.toGS := (exists_P E).choose

lemma P_cl : (P E).line.cl = E.crossCls (point E).cl := (exists_P E).choose_spec

abbrev L := (P E).ribbon
abbrev V (n : ℕ) := ((L E)^n).Section
abbrev cost := (P E).rate

lemma P_symmetric : E.swapCls E.toGS (P E).line.cl = (P E).line.cl := by
  rw [P_cl, GS.swap_cross]

lemma shifted {F : Type} [Field F] [IsAlgClosed F] (f : K →+* F)
    (n : ℕ) (t : (E.bc f).pts F) (ht : (2*n) • t = 0) :
    let m := ((cost E).bc f).pow n
    ∃ e, (m.pull (GS.Var.gen _ + GS.Var.const t).mor).Matches m e := by
  refine ((P E).bc f).rate_shift ?_ n t ht
  have h := GS.bcCls_swap f (P E).line.cl
  rw [P_symmetric] at h
  exact h.symm

open GS.Var

abbrev X := gen E.toGS
abbrev minus := (-(X E)).mor

lemma invol : (minus E).curveDegree = 1 ∧ (minus E).ramification (O E) = 1 :=
  involution (minus E) (by ext S _ f x; exact @neg_neg (E.pt f) _ x) (O E) (neg_zero (G := E.pts K))

lemma L_cl : (L E).cl = (point E).cl + (minus E).pullCls (point E).cl := by
  change pairCls (X E) (X E) (P E).line.cl = _
  rw [P_cl, (E.cubical _).diagonal, GS.zero_pullCls_local, smul_zero, sub_zero]
  rfl

lemma degree : (L E).degree = 2 := by
  have h : (L E).cl = ((point E) * (point E).pull (minus E)).cl := L_cl E
  rw [(cl_eq.mp h).some.degree_eq, degree_mul, degree_pull, (invol E).1, pointLine_degree]
  norm_num

-- Pairing ±.
lemma L_pair (r : E.pts K) :
    (((point E).pull (const r+X E).mor) *
      ((point E).pull (const r-X E).mor)).cl = ((L E)^1).cl := by
  rw [cl_mul, cl_pow, one_smul, L_cl]
  change (const r+X E).pullCls (point E).cl + (const r-X E).pullCls (point E).cl = _
  rw [(E.cubical _).parallelogram, GS.zero_pullCls_local, GS.const_pullCls,
    smul_zero, zero_add, sub_zero]
  rfl

def pencil (r : E.pts K) : V E 1 :=
  (cl_eq.mp (L_pair E r)).some.sections (((germ E).pull _).mul ((germ E).pull _))

lemma pencil_order : (pencil E 0).order (O E) = 2 := by
  rw [pencil, Iso.order_sections, Section.order_mul, map_zero, zero_add, zero_sub]
  change (germ E).order _ + ((germ E).pull (minus E)).order _ = _
  rw [Section.order_pull, (invol E).2, show (minus E).onPts K (O E) = O E from neg_zero (G := E.pts K),
    pointSection_order, mul_one, one_add_one_eq_two]

lemma germ_vanish {F : Type} [Field F] {f : K →+* F} (x : E.pt f) :
    (germ E).app x = 0 ↔ x = 0 :=
  (pointSection_zero (X := E.space) _ x).trans (by
    change x = E.map f (f := .id K) (g := f) rfl 0 ↔ _; rw [map_zero])

lemma pencil_vanish (r : E.pts K) {F : Type} [Field F] {f : K →+* F} (x : E.pt f) :
    (pencil E r).app x = 0 ↔ x = -E.map f rfl r ∨ x = E.map f rfl r := by
  rw [pencil, Iso.sections_app, LinearEquiv.map_eq_zero_iff]
  change LineMod.tmul ((germ E).app (E.map f rfl r + x)) ((germ E).app (E.map f rfl r - x)) = 0 ↔ _
  rw [LineMod.tmul_eq_zero, germ_vanish, germ_vanish, sub_eq_zero, eq_comm (a := E.map f rfl r),
    add_comm, add_eq_zero_iff_eq_neg]

private lemma pencil_vanish_at_point (r x : E.pts K) :
    (pencil E r).app x = 0 ↔ x = -r ∨ x = r := by
  refine (pencil_vanish E r x).trans ?_
  exact Iff.of_eq (congrArg (fun y : E.pts K => x = -y ∨ x = y) (E.map_id r))

lemma third {r : E.pts K} (nr : r ≠ O E) : ∃ τ : V E 2, τ.order (O E) = 1 ∧ τ.app r = 0 := by
  obtain ⟨M, ⟨e⟩⟩ := exists_residual ((L E)^2) (point E)
  have hd := e.degree_eq
  rw [degree_mul, degree_pow, degree, pointLine_degree] at hd
  have v := veryAmple_of_degree (L := M) (by rw [E.genus_eq_one]; omega)
  obtain ⟨u, hr, h⟩ := v.exists_sep nr
  refine ⟨e.sections ((germ E).mul u), ?_, ?_⟩
  · rw [Iso.order_sections, Section.order_mul, Section.order_eq_zero.mpr h,
      pointSection_order, add_zero]
  · rw [Iso.sections_app, LinearEquiv.map_eq_zero_iff]
    exact (LineMod.tmul_eq_zero ..).mpr (Or.inr hr)

-- By Riemann-Roch the pencil section cutting out ±r maps to a
-- multiple of itself under negation; metric compatibility gives even size.
lemma pencil_reflect (r : E.pts K) (hr : r ≠ 0) {F : Type} [NormedField F]
    {f : K →+* F} (x : E.pt f) :
    ((cost E).pow 1).pay (-x) (pencil E r) =
      ((cost E).pow 1).pay x (pencil E r) := by
  obtain ⟨e, h⟩ := (P E).rate_neg
  let M := (L E)^1
  let s := pencil E r
  let t := (e.pow 1).sections (s.pull _)
  have ht (y : E.pt f) : ((cost E).pow 1).pay y t = ((cost E).pow 1).pay (-y) s :=
    (h.pow 1).pay y _
  have hs : s ≠ 0 := fun hs => by
    have hx := (pencil_vanish_at_point E r (O E)).mp (by rw [show pencil E r = 0 from hs]; rfl)
    simp [O, hr, eq_comm] at hx
  let k : M.Section →ₗ[K] M.fiber r := M.evalSection r
  let v : k.ker := ⟨s, (pencil_vanish_at_point ..).mpr (Or.inr rfl)⟩
  have nv : v ≠ 0 := fun eq => hs (congrArg Subtype.val eq)
  have nt : t ∈ k.ker := by
    change t.app r = 0
    rw [show t.app r = (e.pow 1).app r (s.app (-r)) from rfl]
    rw [show s.app (-r) = 0 from
      (pencil_vanish_at_point ..).mpr (Or.inl rfl)]
    exact map_zero ((e.pow 1).app r)
  have d : Module.finrank K k.ker = 1 := by
    have n : k (pencil E 0) ≠ 0 := fun h => by
      have := (pencil_vanish_at_point E 0 r).mp h
      simp [hr] at this
    have : Nontrivial k.ker := ⟨_, _, nv⟩
    have : Nontrivial k.range := ⟨k.rangeRestrict (pencil E 0), 0, fun h => n (congrArg Subtype.val h)⟩
    have deg : M.degree = 2 := by simp [M, degree_pow, degree]
    have g := E.genus_eq_one
    have := Module.finrank_pos (R := K) (M := k.ker)
    have := Module.finrank_pos (R := K) (M := k.range)
    have := M.finrank_large (by omega)
    have := k.finrank_range_add_finrank_ker
    omega
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' v nv).mp d ⟨t, nt⟩
  have ht' : t = a • s := congrArg Subtype.val ha.symm
  let S := (cost E).pow 1
  have hx (y : E.pt f) : S.pay (-y) s = ‖f a‖ * S.pay y s := by
    rw [← ht, ht', Price.pay_smul]
  have h₁ := hx x
  have h₂ := hx (-x)
  rw [neg_neg] at h₂
  change S.pay (-x) s = S.pay x s
  apply mul_left_cancel₀ (show 1+‖f a‖ ≠ 0 by positivity)
  linear_combination h₁ - h₂

lemma sigma_ne (r : E.pts K) (hr : addOrderOf r = 0)
    {F : Type} [Field F] {f : K →+* F} (x : E.pt f) (hx : IsOfFinAddOrder x) :
    (pencil E r).app x ≠ 0 := by
  intro h
  have : IsOfFinAddOrder (E.map f (g := f) rfl r) := by
    rcases (pencil_vanish ..).mp h with rfl | rfl
    · exact hx.of_neg
    · exact hx
  obtain ⟨n, hn, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp this
  refine addOrderOf_eq_zero_iff.mp hr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ?_⟩)
  exact E.map_injective_ff (ff_field f) rfl (by
    rw [map_nsmul, map_zero]
    exact h)

structure Kit where
  θ : V E 1
  σ : V E 1
  τ : V E 2
  θ_order : θ.order (O E) = 2
  θ_only {F : Type} [Field F] {f : K →+* F} (x : E.pt f) :
    θ.app x = 0 ↔ x = 0
  τ_order : τ.order (O E) = 1
  σ_ne {F : Type} [Field F] {f : K →+* F} (x : E.pt f) : IsOfFinAddOrder x → σ.app x ≠ 0
  σ_zero {F : Type} [NormedField F] (f : K →+* F) :
    ((cost E).pow 1).pay (0 : E.pt f) σ = 1
  σ_even {F : Type} [NormedField F] {f : K →+* F} (x : E.pt f) :
    ((cost E).pow 1).pay (-x) σ = ((cost E).pow 1).pay x σ

lemma exists_kit {r : E.pts K} (hr : addOrderOf r = 0) :
    ∃ k : Kit E, k.σ.app r = 0 ∧ k.τ.app r = 0 := by
  have nr : r ≠ 0 := fun he => addOrderOf_eq_zero_iff.mp hr (he.symm ▸ IsOfFinAddOrder.zero)
  obtain ⟨τ, ht, htr⟩ := third E nr
  obtain ⟨a, ha, ha0⟩ := (P E).rate_normalize (pencil E r) (sigma_ne E r hr _ .zero)
  let σ := a • pencil E r
  have σ_ne {F : Type} [Field F] {f : K →+* F} (x : E.pt f) (hx : IsOfFinAddOrder x) :
      σ.app x ≠ 0 := by
    unfold σ
    rw [Section.smul_app]
    exact smul_ne_zero (show f a ≠ 0 by simpa using ha) (sigma_ne E r hr x hx)
  have hσr : σ.app r = 0 := by
    have : (pencil E r).app r = 0 := (pencil_vanish_at_point ..).mpr (Or.inr rfl)
    unfold σ
    rw [Section.smul_app, this, smul_zero]
  refine ⟨⟨pencil E 0, σ, τ, pencil_order E, ?_, ht, σ_ne, ha0, ?_⟩, hσr, htr⟩
  · intro F _ f x
    refine (pencil_vanish E 0 x).trans ?_
    let g : E.pts K →+ E.pt f := E.map f rfl
    change (x = -g 0 ∨ x = g 0) ↔ x = 0
    rw [map_zero, neg_zero, or_self]
  · intro F _ f x
    unfold σ
    rw [Price.pay_smul, Price.pay_smul, pencil_reflect E r nr]

namespace Kit
variable {E} (k : Kit E)

lemma generated : Generated (fun b : Bool => if b then k.θ else k.σ) := by
  apply Generated.of_field
  intro F _ f x
  change E.pt f at x
  by_cases h : x = 0
  · exact ⟨false, k.σ_ne x (h.symm ▸ IsOfFinAddOrder.zero)⟩
  · exact ⟨true, (k.θ_only x).not.mpr h⟩

lemma bound (D : Album K) :
    ∃ c : D.V →₀ ℝ, ∀ (i) (x : E.pt (D.embed i)),
      let b := Real.exp (c (D.v i))
      let t := ((cost E).pow 1).pay x k.θ
      let s := ((cost E).pow 1).pay x k.σ
      t ≤ b ∧ s ≤ b ∧ ((cost E).pow 2).pay x k.τ ≤ b ∧ b⁻¹ ≤ max t s := by
  obtain ⟨a, ha⟩ := (P E).rate_upper k.θ D
  obtain ⟨b, hb⟩ := (P E).rate_upper k.σ D
  obtain ⟨c, hc⟩ := (P E).rate_upper k.τ D
  obtain ⟨d, hd⟩ := (P E).rate_lower k.generated D
  refine ⟨(a ⊔ b) ⊔ (c ⊔ d), ?_⟩
  intro i x
  dsimp only
  simp only [Finsupp.sup_apply]
  refine ⟨(ha i x).trans (Real.exp_le_exp.mpr (le_sup_of_le_left le_sup_left)),
    (hb i x).trans (Real.exp_le_exp.mpr (le_sup_of_le_left le_sup_right)),
    (hc i x).trans (Real.exp_le_exp.mpr (le_sup_of_le_right le_sup_left)), ?_⟩
  obtain ⟨j, h⟩ := hd i x
  rw [← Real.exp_neg]
  exact (Real.exp_le_exp.mpr (neg_le_neg (le_sup_of_le_right le_sup_right))).trans
    (h.trans (by cases j; exact le_max_right ..; exact le_max_left ..))

end Kit
end StringBase


namespace Span
open CategoryTheory LineBundle

variable {K : Type} [CommRing K] {X Y : Sch K}
variable {R : Type} [CommRing R] {f : K →+* R}

def root (X : Sch K) : X ⟶ Sch.spec (.id K) :=
  ⟨fun f _ => ⟨f, rfl⟩, fun _ k _ => Subtype.ext k.symm⟩

def held (X : Sch K) (y : Y.pt (.id K)) : X ⟶ Y :=
  root X ≫ Y.ofPt y

def rail (X : Sch K) (y : Y.pt (.id K)) : X ⟶ X.prod Y :=
  Sch.prodLift (𝟙 _) (held X y)

variable (M : LineBundle X) (N : LineBundle Y)

abbrev box : LineBundle (X.prod Y) :=
  M.pull (Sch.prodFst ..) * N.pull (Sch.prodSnd ..)

variable {M N} (a : M.Total f) (b : N.Total f)

def pair : (box M N).Total f := ⟨(a.point, b.point), a.frame.mul b.frame⟩

variable (w : N.Total (.id K))

def heldIso (X : Sch K) : (N.pull (held X w.point)).Iso 1 :=
  (N.trivializeOfPt w.point w.frame).pull (root X)

lemma heldIso_map (x : X.pt f) :
    (N.mapTotal f rfl w).frame.map ((heldIso w X).app x) = LineMod.Frame.o :=
  LineMod.Frame.ext (N.mapTotal f rfl w).frame.coord_val

def railIso (M : LineBundle X) : ((box M N).pull (rail X w.point)).Iso M :=
  ((Iso.refl M).tensor (heldIso w X)).trans (.rid M)

lemma railIso_map :
    (pair a (N.mapTotal f rfl w)).frame.map ((railIso w M).app a.point) = a.frame := by
  change ((a.frame.mul _).map (LineMod.tcongr (.refl ..) ((heldIso w X).app a.point))).map
    (LineMod.rid _) = _
  rw [LineMod.Frame.map_tcongr, LineMod.Frame.map_refl]
  erw [heldIso_map w a.point, LineMod.Frame.map_rid]

/-- Slice on the right by expressing in the given frame. -/
def right : (box M N).Section →ₗ[K] M.Section :=
  (railIso w M).sections.toLinearMap.comp ((box M N).pullSection _)

variable (s : (box M N).Section)

lemma coord_right :
    a.coord (right w s) = (pair a (N.mapTotal f rfl w)).coord s := by
  change a.frame.coord (((railIso w M).app _) _) = _
  rw [← railIso_map a w]
  exact LineMod.Frame.coord_map ..

lemma coord_right_base (v : M.Total (.id K)) :
    v.coord (right w s) = (pair v w).coord s := by rw [coord_right, mapTotal_id]

def rev : Y.prod X ⟶ X.prod Y :=
  Sch.prodLift (Sch.prodSnd ..) (Sch.prodFst ..)

def flip : (box N M).Section :=
  let e : ((box M N).pull rev).Iso (box N M) :=
    Iso.comm (M.pull (Sch.prodSnd ..)) (N.pull (Sch.prodFst ..))
  e.sections (s.pull rev)

lemma coord_flip :
    (pair b a).coord (flip s) = (pair a b).coord s := by
  change (b.frame.mul a.frame).coord (LineMod.comm _ _ (s.app (pair a b).point)) = _
  rw [← LineMod.Frame.map_comm]
  exact LineMod.Frame.coord_map ..

variable (v : M.Total (.id K))

def left : N.Section := right v (flip s)

lemma left_right : w.coord (left s v) = v.coord (right w s) := by
  rw [left, coord_right_base, coord_right_base, coord_flip]

abbrev price (m : M.Price) (n : N.Price) : (box M N).Price :=
  (m.pull (Sch.prodFst ..)).mul (n.pull (Sch.prodSnd ..))

variable {F : Type} [NormedField F] {X Y : Sch F}
variable {M : LineBundle X} {N : LineBundle Y}

lemma pay_right (m : M.Price) (n : N.Price) (x : X.pt (.id F))
    (w : N.Total (.id F)) (s : (box M N).Section) :
    m.pay x (right w s) * n w.point w.frame.val =
      (price m n).pay (f := .id F) (x, w.point) s := by
  let v : M.Total (.id F) := ⟨x, Classical.ofNonempty⟩
  rw [Price.pay_frame _ _ _ v.frame,
    (price m n).pay_frame _ _ (v.frame.mul w.frame)]
  change ‖v.coord _‖ * _ * _ = ‖(pair v w).coord _‖ * ((m x).mul (n w.point)) (v.frame.mul w.frame).val
  rw [coord_right_base, mul_assoc, LineMod.Frame.val_mul, LineMod.Price.mul_tmul]

variable {X Y : Sch ℂ} {M : LineBundle X} {N : LineBundle Y}

/-- After cutting by a vector-space dual to sections on X,
we simply read off a section on Y. -/
lemma cut [X.IsCurve] (s : (box M N).Section) (ℓ : Module.Dual ℂ M.Section) :
    ∃ t : N.Section, ∀ w : N.Total (.id ℂ), w.coord t = ℓ (right w s) := by
  let G := Submodule.span ℂ (Set.range
    (fun v : M.Total (.id ℂ) => (v.coordLinear : Module.Dual ℂ M.Section)))
  have hz : G.dualCoannihilator = ⊥ := by
    refine eq_bot_iff.mpr fun t ht => Section.ext_points fun x => ?_
    let v : M.Total (.id ℂ) := ⟨x, Classical.ofNonempty⟩
    exact v.frame.coord.map_eq_zero_iff.mp ((Submodule.mem_dualCoannihilator _).mp ht _
      (Submodule.subset_span ⟨v, rfl⟩))
  have eq : G = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := G), hz,
      Submodule.dualAnnihilator_bot]
  have : ℓ ∈ G := eq.symm ▸ Submodule.mem_top
  induction this using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨v, rfl⟩ := h
    exact ⟨left s v, fun w => left_right ..⟩
  | zero => exact ⟨0, fun _ => by simp⟩
  | add _ _ _ _ u t =>
    exact ⟨u.choose+t.choose, fun _ => by simp [u.choose_spec, t.choose_spec]⟩
  | smul c _ _ u =>
    exact ⟨c • u.choose, fun _ => by simp [u.choose_spec]⟩

variable {A B : LineBundle X} {p q : X.prod Y ⟶ X}
variable {a : A.Price} {b : B.Price} {m : M.Price} {n : N.Price}

/-- Shear slices as a linear family, preserving pointwise products exactly,
with regular dependence witnessed by testing linear functionals. -/
lemma family [X.IsCurve]
    (h : ∃ e, ((a.pull p).mul (b.pull q)).Matches (price m n) e)
    (t : B.Section) :
    ∃ R : N.Total (.id ℂ) → (A.Section →ₗ[ℂ] M.Section),
      (∀ w s (x : X.pt (.id ℂ)), m.pay x (R w s) * n w.point w.frame.val =
        a.pay (p.onPts ℂ (x, w.point)) s * b.pay (q.onPts ℂ (x, w.point)) t) ∧
      (∀ s (ℓ : Module.Dual ℂ M.Section),
         ∃ v : N.Section, ∀ w, w.coord v = ℓ (R w s)) := by
  obtain ⟨e, h⟩ := h
  let G := (Section.mulLinear.flip (t.pull q)).comp (A.pullSection p)
  let H := e.sections.toLinearMap.comp G
  refine ⟨fun w => (right w).comp H, ?_, fun s ℓ => cut (H s) ℓ⟩
  intro w s x
  exact (pay_right ..).trans ((h.pay ..).trans (Price.pay_mul ..))

end Span

namespace StringAir

open scoped Analytic
open Faltings.Theta LineBundle ComplexConjugate CategoryTheory

variable {A : AV ℚ} (P : Biext A.toGS A.toGS)
local notation "f" => algebraMap ℚ ℂ

/-- Re-center a Gaussian frame about any point on any complex line. -/
lemma centered (x : A.LieOver ℂ) :
    ∃ h : ℝ, ∀ o : A.pts ℂ, ∃ w : ℂ → (P.ribbon.bc f).Total (.id ℂ),
      (∀ z, (w z).point = o + A.expOver ℂ (z • x)) ∧
      (∀ z, P.rate.bc f (w z).point (w z).frame.val = Real.exp (-h * ‖z‖^2)) ∧
      (∀ n (s : ((P.ribbon.bc f)^n).Section) z,
        AnalyticAt ℂ (fun u => (w u).read s) z) := by
  obtain ⟨G⟩ := exists_gauge P
  refine ⟨(G.H x x).re, ?_⟩
  intro o
  obtain ⟨y, rfl⟩ := A.surjective_expOver_complex o
  let p (z : ℂ) := y + z • x
  have hp (z) : AnalyticAt ℂ p z :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  -- Correct the constant and mixed terms by holomorphic exponentials.
  let b (z : ℂ) := G.H y y + z * (G.H x y + conj (G.H y x))
  let u (z : ℂ) := eu (b z) • G.f (p z) (p z)
  have hu (z) : Plot P u z :=
    Plot.smul ((G.global _).comp ((hp z).prod (hp z)))
      (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).cexp
  have cost (z) : P.logNorm f (u z) = -(G.H x x).re * ‖z‖^2 := by
    simp [u, p, b, Complex.norm_exp, G.norm, G.left, G.right', ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    ring
  let Y := A.expOver ℂ
  let d := GS.Var.pair (GS.Var.gen A.toGS) (GS.Var.gen A.toGS)
  have square := Props.frame_pb P.line d
  choose w hw hw' using fun z => square.lift (P.frame (u z)) (Y (p z)) (by
    change (P.frame _).point = (Y (p z), Y (p z))
    simp [P.point_frame, u, Y])
  refine ⟨w, fun z => (hw' z).trans (map_add Y _ _), ?_, ?_⟩
  · intro z
    have h := P.price_frame (u z)
    rw [← hw z, cost] at h
    exact h
  · intro n s z
    let L := P.ribbon.bc f
    have h : L.frames.AnalyticPtAt («f» := .id ℂ) w z := by
      suffices (Props.frames (P.line.pull d)).AnalyticPtAt w z from this
      rw [square.analyticPtAt_iff]
      simp only [hw, hw']
      exact ⟨(hu z).app P.framesIso.hom, (A.analyticPtAt_expOver _).comp (hp z)⟩
    let e : L.frames ⟶ (GS.Ga ℂ).space :=
      { app := fun _ v => v.read s
        naturality := fun i h v => v.map_read i h s }
    exact (GS.Ga.analyticPtAt_iff _).mp (h.app e)

local notation "B" => A.toGS.bc f
local notation "X" => GS.space B
local notation "G" => P.bc f
local notation "L" => Biext.ribbon G

abbrev V (n : ℕ) := (L^n).Section

abbrev size {n} (s : V P n) (x : (B).pts ℂ) : ℝ := ((G).rate.pow n).pay x s

/-- Entire theta representatives and movement. In the second assertion
the family is holomorphic in the usual finite-dimensional sense, stated
coefficient-by-coefficient to avoid any choice of norms. -/
lemma shear [(B).space.IsCurve] (x : A.LieOver ℂ) :
    ∃ h : ℝ, ∀ o : (B).pts ℂ,
      let y (z : ℂ) := o + A.expOver ℂ (z • x)
      (∀ n (s : V P n), ∃ F : ℂ → ℂ, (∀ z, AnalyticAt ℂ F z) ∧
        ∀ z, ‖F z‖ = size P s (y z) * Real.exp (h * n * ‖z‖^2)) ∧
      ∀ (a p b : ℕ), a = p*b → ∀ t : V P b,
        ∃ R : ℂ → (V P a →ₗ[ℂ] V P (a+b)),
          (∀ s (ℓ : Module.Dual ℂ (V P (a+b))) z, AnalyticAt ℂ (fun u => ℓ (R u s)) z) ∧
          ∀ z s v, size P (R z s) v =
            size P s (v - y z) * size P t (v + p • y z) *
              Real.exp (h * ↑(a + p^2*b : ℕ) * ‖z‖^2) := by
  obtain ⟨h, k⟩ := centered P x
  refine ⟨h, ?_⟩
  intro o y
  obtain ⟨w, hy, hp, hw⟩ := k o
  change ℂ → (L).Total (.id ℂ) at w
  change ∀ z, (w z).point = y z at hy
  change ∀ z, (G).rate (w z).point (w z).frame.val = _ at hp
  have twist (n : ℕ) (z : ℂ) (r : ℝ) : r =
      r * ((G).rate (w z).point (w z).frame.val)^n * Real.exp (h * n * ‖z‖^2) := by
    rw [hp, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    convert (mul_one r).symm using 2
    rw [Real.exp_eq_one_iff]
    ring
  constructor
  · intro n s
    refine ⟨_, hw n s, fun z => ?_⟩
    rw [← hy, size, (G).rate.pay_read]
    exact twist ..
  intro a p b hab t
  let u : (B).Var ((X).prod X) := .ofMor (Sch.prodFst ..)
  let v : (B).Var ((X).prod X) := .ofMor (Sch.prodSnd ..)
  let n := a+p^2*b
  obtain ⟨R, hR, hol⟩ := Span.family (m := (G).rate.pow (a+b)) (n := (G).rate.pow n)
    ((G).rate_shear u v hab) t
  refine ⟨fun z => R ((w z).pow n), ?_, ?_⟩
  · intro s ℓ z
    obtain ⟨s', hs'⟩ := hol s ℓ
    simp only [← hs']
    exact hw n s' z
  intro z s q
  rw [← hy]
  refine (twist n z _).trans ?_
  refine congrArg (· * _) ?_
  rw [← LineMod.Price.pow_tpow, ← LineMod.Frame.val_pow]
  exact hR ((w z).pow n) s q

end StringAir

/-! ## Assembling the Cord -/

namespace StringImpl
open LineBundle Filter

abbrev kit := (StringBase.exists_kit curve.toAV exists_point.choose_spec).choose
abbrev P := StringBase.P curve.toAV
abbrev M := P.ribbon
abbrev cost := P.rate

lemma lower {X : Sch ℚ} {M : LineBundle X}
    (s : (M^1).Section) : ∃ t : M.Section, t.pow 1 = s := by
  obtain ⟨t, ht⟩ := (Iso.lid M).symm.sections.surjective s
  refine ⟨t, Eq.trans ?_ ht⟩
  ext
  rfl

lemma zoom_exists (m : ℕ) :
    ∃ e, ((cost.pow 1).pull (mult₀ m)).Matches (cost.pow (m^2)) e := by
  rw [← Price.cl_eq]
  change (((cost.pull (mult₀ m)).pow 1)).cl = _
  rw [Price.cl_pow, one_smul]
  exact Price.cl_eq.mpr (P.rate_zoom m)

local instance cord : Cord where
  line := M
  theta := kit.θ
  sigma := (lower kit.σ).choose
  tau := kit.τ
  zoom m := (zoom_exists m).choose
  fee {K} _ _ {n} s x := ((cost.bc (algebraMap ℚ K)).pow n).pay x s

section

variable (K : Type) [Field K] [Algebra ℚ K]
local notation "ι" => algebraMap ℚ K

abbrev rates (n : ℕ) : ((L K)^n).Price := (cost.bc ι).pow n

lemma sigma_eq : (σ K).pow 1 = kit.σ.bc ι :=
  congrArg (fun s => s.bc ι) (lower kit.σ).choose_spec

abbrev Clear {x : T K} {n : ℕ} (u : Shift n x) :=
  ((rates K n).pull _).Matches (rates K n) u

lemma clear_raise {x : T K} {n : ℕ} {u : Shift n x} (hu : Clear K u) (S : ℕ) :
    Clear K (u.raise S) :=
  let p := (cost.bc ι).matches_powMul n S
  (p.symm.pull _).trans ((hu.pow S).trans p)

lemma clear_bc {x : T K} {n : ℕ} {u : Shift n x} (hu : Clear K u)
    {F : Type} [Field F] (e : K →+* F) :
    let _ := (e.comp ι).toAlgebra
    ∃ v : Shift n (liftT e x), Clear F v ∧ ∀ s, (shift u s).bc e = shift v (s.bc e) := by
  intro _
  let H (f : Quiver.Hom (E F).space (E F).space) :=
    ∃ v, ((rates F n).pull f).Matches (rates F n) v ∧
      ∀ s, (shift u s).bc e = v.sections ((s.bc e).pull f)
  change H ((E F).translate (liftT e x))
  have ht : ((E K).translate x).bc e = (E F).translate (liftT e x) :=
    (E K).translate_bc x e
  rw [← ht]
  exact ⟨_, hu.bc e, fun _ => rfl⟩

variable [IsAlgClosed K]

lemma slide {x : T K} {n : ℕ} (hx : (2*n) • x = 0) :
    ∃ e : Shift n x, Clear K e :=
  StringBase.shifted curve.toAV ι n x hx

lemma rigged : Rigged K := by
  have h₀ : curve.space.bcPoint ι (0 : curve.pts ℚ) = (0 : T K) :=
    map_zero (curve.map ι rfl)
  have hs (x : T K) : (σ K).app x = 0 ↔ (kit.σ.bc ι).app x = 0 := by
    rw [← sigma_eq, ← Section.one_le_order_iff, ← Section.one_le_order_iff, Section.order_pow,
      Nat.cast_one, one_mul]
  refine ⟨(M.degree_bc ι).trans (StringBase.degree _), ?_, ?_, ?_, ?_, ?_, fun hx => ⟨(slide K hx).choose⟩⟩
  · rw [← h₀]
    exact (kit.θ.order_bc ι _).trans kit.θ_order
  · rw [← h₀]
    exact (kit.τ.order_bc ι _).trans kit.τ_order
  · rw [hs]
    change (kit.σ.bc ι).app (curve.space.bcPoint ι exists_point.choose) = 0
    rw [← Section.one_le_order_iff, Section.order_bc, Section.one_le_order_iff]
    exact (StringBase.exists_kit curve.toAV exists_point.choose_spec).choose_spec.1
  · change (kit.τ.bc ι).app (curve.space.bcPoint ι exists_point.choose) = 0
    rw [← Section.one_le_order_iff, Section.order_bc, Section.one_le_order_iff]
    exact (StringBase.exists_kit curve.toAV exists_point.choose_spec).choose_spec.2
  · intro x hx e
    exact kit.σ_ne (f := ι) x hx ((hs x).mp e)

end

section

variable {K : Type} [NontriviallyNormedField K] [Algebra ℚ K]
local notation "ι" => algebraMap ℚ K

lemma stamp_eq (x : T K) :
    stamp x = (cost.pow 1).pay (f := ι) x kit.σ := by
  rw [stamp, sigma_eq]; rfl

lemma one : stamp (0 : T K) = 1 := by rw [stamp_eq]; exact kit.σ_zero _

lemma cap {b : ℝ} (h : ∀ x : curve.pt ι,
    let t := (cost.pow 1).pay x kit.θ
    let s := (cost.pow 1).pay x kit.σ
    t ≤ b ∧ s ≤ b ∧ (cost.pow 2).pay x kit.τ ≤ b ∧ b⁻¹ ≤ max t s) :
    Cap K b := by
  have hs (x : T K) : stamp x ≤ b := (stamp_eq x).trans_le (h x).2.1
  exact ⟨one.symm.trans_le (hs (0 : T K)), fun x => (h x).1,
    hs, fun x => (h x).2.2.1, fun x => by rw [stamp_eq]; exact (h x).2.2.2⟩

lemma same {x : T K} {n : ℕ} {u : Shift n x} (hu : Clear K u) : Same u := by
  intro s y
  refine (hu.pay y _).trans (((rates K n).pay_pull ..).trans ?_)
  rw [GS.translate_app]
  simp
  rfl

lemma tight [Venue K] : Tight K := by
  refine ⟨?_, one, ?_, ?_, ?_, ?_⟩
  · intro u
    exact ⟨_, ((cost.bc ι) u.point).frame_pos u.frame,
      fun s => (cost.bc ι).pay_read _ u s⟩
  · intro n s
    exact (P.bc ι).rate_bound s (.id K)
  · intro m s x
    exact ((zoom_exists m).choose_spec.bc ι).pay x (s.pull (mult K m))
  · intro n x hx
    obtain ⟨e, h⟩ := slide K hx
    exact ⟨e, same h⟩
  · obtain ⟨_, h⟩ := kit.bound (Album.single ι Unit)
    exact ⟨_, cap (h ())⟩

end

-- Cf. the albums in BlochBoundedImpl and Theta.Scale.
def primes : Album ℚ where
  V := Nat.Primes
  I := Nat.Primes
  v := id
  F := Cp
  embed p := algebraMap ℚ _
  add_bound := ⟨0, fun _ x y => by simpa using IsUltrametricDist.norm_add_le_max x y⟩
  const_bound a := by
    by_cases ha : a = 0
    · exact ⟨0, by simp [ha]⟩
    have e : ∀ᶠ p : Nat.Primes in cofinite, ‖algebraMap ℚ ℚ_[p] a‖ = 1 :=
      FPlace.eventually_norm_eq_one ha
    refine ⟨Finsupp.ofSupportFinite (fun p => Real.log ‖algebraMap ℚ ℚ_[p] a‖)
      (show ∀ᶠ p : Nat.Primes in cofinite, _ = 0 from e.mono fun p hp =>
        by rw [hp, Real.log_one]), fun p => ?_⟩
    rw [IsScalarTower.algebraMap_apply ℚ ℚ_[p] (Cp p), norm_algebraMap']
    exact (Real.exp_log (norm_pos_iff.mpr ((map_ne_zero _).mpr ha))).symm.le

lemma good : ∀ᶠ p in cofinite, Cap (Cp p) 1 := by
  obtain ⟨c, h⟩ := kit.bound primes
  have hc : ∀ᶠ p in cofinite, c p = 0 := c.hasFiniteSupport
  refine hc.mono fun p hp => ?_
  rw [← Real.exp_zero, ← hp]
  exact cap (h p)

lemma sound : ∃ c, Entire c ∧ Shear c := by
  have : (curve.toGS.bc (algebraMap ℚ ℂ)).space.IsCurve := inferInstanceAs (E ℂ).space.IsCurve
  obtain ⟨c, h⟩ := StringAir.shear P (z.symm 1)
  have ex (u : ℂ) : expC u = curve.expOver ℂ (u • z.symm 1) := by
    rw [expC_apply, ← map_smul, smul_eq_mul, mul_one]
  refine ⟨c, ?_, ?_⟩
  · intro n s x
    obtain ⟨F, hF, hy⟩ := (h x).1 n s
    refine ⟨F, hF, fun u => ?_⟩
    rw [hy, ex, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rfl
  · intro a b p hab t
    obtain ⟨R, hR, hy⟩ := (h 0).2 a p b hab t
    refine ⟨R, hR, fun u s x => ?_⟩
    rw [ex, ← zero_add (curve.expOver ℂ (u • z.symm 1))]
    exact hy u s x

public theorem tuned : ∃ c : Cord, @Tuned c :=
  ⟨cord, {
    rig := rigged
    tight := fun _ _ _ _ => tight
    good := good
    even := fun x => by rw [stamp_eq, stamp_eq]; exact kit.σ_even _
    sound := sound
    beamed := by
      intro x n hx
      obtain ⟨u, hu⟩ := slide Ω hx
      refine ⟨u, ?_⟩
      intro K _ _ e _ S
      obtain ⟨v, hv, h⟩ := clear_bc Ω (clear_raise Ω hu S) e
      exact ⟨v, same hv, h⟩ }⟩

end StringImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW
