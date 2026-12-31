module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Parcel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Session
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Atlas.Geometry

/-!
# Sounding the soft solver

Use the solver signature (response estimates) to put the soft field into
the hard-mode calculation. In particular build a pp deck, with control
of the shifted potential and spin terms. For this we retain an affine
term in the pairing and transverse metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Band Tempo

open ZoomCalc hiding box
open scoped Matrix ComplexConjugate Jazz
open Filter R Ricci Horn
open Ell Ell.Mer

variable [Request] [Design] [Block]

omit [Request] [Design] [Block] in
private lemma back {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A]
    {p} {x y : A} (h : Price p (x-y)) (g : Price p y) : Price p x := by simpa using h.add g

private lemma affine_price {p} {x : KV 2} (h : Price p x) : Price p (Soft.affine x) := by
  unfold Soft.affine; tune_price [h]; price []

section
open Atlas
variable [Geometry] {x : KV 2} (h : Price DVal x)
include h

private lemma fiber_small (i : Fin 2) : Price DVal (Atlas.fiber x i i) := by
  have t := Geometry.fiber_tilt h i
  rw [← sub_add_cancel (Atlas.fiber x i i) (2*sZ*K.real (T.tilt i)*x 0)]
  tune_price [t,sZ_high.price,h]
  tune_time

private lemma fiber_cross : Price DVal (Atlas.fiber x 0 1 - 1) := by
  have t := Geometry.fiber_pair h
  rw [← sub_sub] at t
  exact back (t.mono (by tune_time)) (affine_price h)

private lemma factor_small : Price DVal (Atlas.factor x - 1) := by
  have t := Geometry.factor_affine h
  rw [← sub_sub] at t
  exact back (t.mono (by tune_time)) (affine_price h)

private lemma rough_ref : Price DVal (Soft.ref x - Soft.eta) := by
  have d (i) : Price DVal (Atlas.fiber x i i - 0) := by simpa using fiber_small h i
  have e : Price DVal (Atlas.fiber x 1 0 - 1) := by
    rw [show Atlas.fiber x 1 0 = Atlas.fiber x 0 1 from
      congrArg (fun m => m 0 1) (fiber_symmetric x)]
    exact fiber_cross h
  simp only [Soft.ref,atX,Atlas.metric,bot2_stack2]
  have z : Price DVal ((0:K)-0) := by rw [sub_self]; exact Price.zero
  intro a b
  fin_cases a <;> fin_cases b
  exact d 0
  exact fiber_cross h
  exact z
  exact z
  exact e
  exact d 1
  exact z
  exact z
  exact z
  exact z
  exact factor_small h
  exact z
  exact z
  exact z
  exact z
  exact factor_small h

end

variable [Radii.Spec] [Arts] [Ridge]

/-- The soft response over one ring. -/
structure Backbeat (j : Center) (w : ℝ) (zone : Set (KV 2)) (M : Tune)
    (p : Pitch) (g : ProfileM) : Prop where
  floor : Floor w zone
  state : Soft.Local j w zone g
  tune : M.Good
  pitch : Price 0 p
  reading : Price 0 (Soft.reading j g)
  sig : Soft.Signature j g M.shapes (M.currents j) p

omit [Ridge] in
lemma Broadcast.flat : Broadcast 0 eta (fun _ _ => Soft.eta) := by
  intro Z z ψ a b
  rw [pow_zero,one_mul]
  exact R.r_apply _ z _

namespace Backbeat

variable {j w zone M p g} (h : Backbeat j w zone M p g)

local notation "δ" => Tune.detune M j g
local notation "Y" => Soft.here j g
local notation "G" => listen (steady j g)

include h

section
variable [IntegrationTheory] [Soft.LogTheory]

lemma on : On δ := ⟨h.reading.add h.tune.price_bias⟩

lemma unshifted {Z} (z : Price 0 Z) (i) :
    Price 0 (Soft.potential i (Y Z)) :=
  back (back ((Tune.optic_shift h.sig z i).mono (by tune_time))
    (h.tune.price_optic h.pitch i z)) (h.on.size i)

end

section
variable [Atlas.Geometry]

lemma rough {Z} (z : Z ∈ zone) : Price DVal (Y Z - Soft.eta) :=
  have a : Price DVal (Soft.here j Soft.ref Z - Soft.eta) :=
    rough_ref (Soft.halo_price j (h.floor.outer z))
  by simpa using ((h.state.rough _ z).mono (by tune_time)).add a

lemma cost : Fee zone 0 (steady j g) :=
  fun _ z _ => back ((h.rough z).mono (by tune_time)) Soft.eta_price

variable [FourierTheory]

lemma cast : Broadcast 0 G (steady j g) :=
  cable_listen h.floor (cable_steady h.state) h.cost

lemma near : Price DVal (G - eta) := by
  simpa using ((h.cast.sub Broadcast.flat).cost (p:=DVal)).mpr
    (fun _ z _ => h.rough (h.floor.collar z))

lemma slow : Slow G where
  toPoise := eta_slow.toPoise.perturb ⟨_,by tune_time,h.near⟩
  symm := h.cast.symm h.floor (cable_steady h.state)
  fixed a b := by
    refine stationary.mpr fun Z ψ => ?_
    by_cases z : Z ∈ collar
    · rw [h.cast.plain z,h.cast.plain z]
      rfl
    · rw [(G a b).off z]
      rfl

end

omit h [Radii.Spec] [Arts] in
lemma at_center : Y 0 = g (loc j) := by simp [Soft.here,place]

lemma side {Z} (z : Price 0 Z) (i a) :
    Price (2*hVal) (Y Z (ux i) (mer a)) := by
  have t := h.sig.affine_value z (ux i) (mer a)
      (.inl (by cases i using both <;> cases a using both <;> decide))
  rwa [show Soft.eta (ux i) (mer a) = 0 from
        by cases i using both <;> cases a using both <;> rfl, mul_zero, sub_zero] at t

variable (i : Fin 2)
local notation "u" => ux i
local notation "v" => vx i
local notation "L" => lift i G

omit h

omit [Arts] [Ridge] [Radii.Spec] [Request] [Design] [Block] in
private lemma uv : Soft.NotSquare u v := .inl (by cases i using both <;> decide)

omit [Arts] [Ridge] [Radii.Spec] [Request] [Design] [Block] in
private lemma mm (a b) : Soft.NotSquare (mer a) (mer b) := .inr (by cases a using both <;> decide)

omit [Arts] [Ridge] [Radii.Spec] in
private lemma eta_uv : Soft.eta u v = 1 := by cases i using both <;> rfl

omit [Arts] [Ridge] [Radii.Spec] in
private lemma eta_mm (a b) : Soft.eta (mer a) (mer b) = (1:KMat 2 2) a b := by
  cases a using both <;> cases b using both <;> rfl

private abbrev coeff : K := K.real (2 * Real.sqrt 3 / 9)

variable (j g) in
private def pair := r (Y 0 u v) + r (rZ * coeff) * coord 0

variable (j g) in
private def skew : Scr :=
  Matrix.of fun a b => r (Y 0 (mer a) (mer b) - Y 0 u v * Soft.eta (mer a) (mer b))

local notation "P" => pair j g i
local notation "E" => skew j g i

private lemma pair_val {Z} (z : Z ∈ collar) (ψ) :
    P Z ψ = KC.ofK (Y 0 u v + rZ*Soft.affine Z) := by
  simp [pair,coeff,Soft.affine,z,mul_assoc]

private lemma fixed : Chord 0 P := by unfold pair; tune_play []

private lemma real : Echo false false P := by unfold pair; tune_play []

private lemma common (a b) : E a b ∈ R.c.range := ⟨_,rfl⟩

include h

private lemma skew_symm : (E).IsSymm := by
  ext1 a b
  simp only [skew,Matrix.transpose_apply,Matrix.of_apply]
  rw [(h.state.symm 0 (h.floor.small _ .zero)).apply, Soft.eta_symm.apply]

private lemma skew_price : Price (2*hVal) E := by
  intro a b
  let k := 1+Soft.affine (place j 0)
  have b₁ : Price (2*hVal) (Y 0 u v - k) := by
    simpa only [eta_uv,mul_one] using h.sig.affine_value .zero _ _ (uv i)
  have b₂ : Price (2*hVal) (Y 0 (mer a) (mer b) - k * Soft.eta (mer a) (mer b)) :=
    h.sig.affine_value .zero _ _ (mm a b)
  rw [skew,Matrix.of_apply,
      ← sub_sub_sub_cancel_right _ _ (k * Soft.eta (mer a) (mer b)), ← sub_mul]
  tune_price [b₁,b₂,Soft.eta_price]
  tune_time

variable [Atlas.Geometry]

private lemma flat : Price (hVal+εVal) (P-1) := by
  rw [pair, add_sub_right_comm, ← map_one r, ← map_sub]
  have b : Price DVal (Y 0 u v - 1) := by
    rw [← eta_uv i]
    exact h.rough (h.floor.small _ .zero) _ _
  unfold coeff
  tune_price [b]
  tune_time

variable [FourierTheory]

omit h [Atlas.Geometry] [FourierTheory] in
private lemma Luv : L u v = G u v := by
  rw [lift_apply,wire_u,wire_v,← map_mul,
      inv_mul_cancel₀ (mon_pos hVal).ne',map_one,one_mul]

private lemma pair_fit : Price (2*hVal+εVal) (Solo.p i L - P) := by
  refine price_of (fun Z z ψ => ?_)
  rw [R.sub_apply,Solo.p,Luv,h.cast.plain z,pair_val i z,← KC.ofK_sub,
      at_center,steady,← sub_sub]
  exact Price.ofK (by
    simpa only [eta_uv,mul_one] using h.sig.affine_variation (Zone.price z) _ _ (uv i))

private lemma pane_fit : Price (2*hVal+εVal) (pane L - P • 1 - E) := by
  rw [pane_lift]
  intro a b
  refine price_of (fun Z z ψ => ?_)
  have e : (1:Scr) a b = r (Soft.eta (mer a) (mer b)) := by
    rw [eta_mm,Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  rw [Matrix.sub_apply,Matrix.sub_apply,pane_apply,Matrix.smul_apply,smul_eq_mul,e,
      skew,Matrix.of_apply,R.sub_apply,R.sub_apply,R.mul_apply,h.cast.plain z,steady,
      pair_val i z,R.r_apply _ z,R.r_apply _ z,← KC.ofK_mul,← KC.ofK_sub,← KC.ofK_sub,
      at_center]
  apply Price.ofK
  convert h.sig.affine_variation (Zone.price z) _ _ (mm a b) using 1
  ring

private lemma cross (k a) : Price (2*hVal) (G (ux k) (mer a)) := by
  refine price_of (fun Z z ψ => ?_)
  rw [h.cast.plain z]
  exact Price.ofK (h.side (Zone.price z) _ _)

private lemma shift : Price hVal (Solo.b i L) := by
  intro a
  rw [Solo.b,lift_um]
  tune_price [h.cross i a]
  tune_time

private lemma vm (a) : Price (2*hVal+εVal) (L v (mer a)) := by
  rw [lift_vm]
  have c : Price (2*hVal) (G v (mer a)) := h.cross i.rev a
  tune_price [c]
  tune_time

private lemma vv : Price (2*hVal+εVal) (L v v) := by
  have t := h.near v v
  rw [Matrix.sub_apply,show eta v v = 0 by
       cases i using both <;> rw [eta_apply, ite_eq_right (by decide)],sub_zero] at t
  rw [lift_apply,wire_v]
  tune_price [t]; tune_time

private lemma uu {Z} (z : Z ∈ collar) (ψ) :
    L u u Z ψ = KC.ofK ((-2)*Soft.potential i (Y Z)) := by
  rw [lift_apply,wire_u,R.mul_apply,R.mul_apply,R.r_apply _ z,
      h.cast.plain z,steady,← KC.ofK_mul,← KC.ofK_mul,Soft.potential]
  change KC.ofK (hZ⁻¹*hZ⁻¹*Y Z u u) =
      KC.ofK (-2 * (-Y Z u u / (2*hZ^2)))
  congr 1
  ring

variable [IntegrationTheory] [Soft.LogTheory]

private lemma uu_price : Price 0 (L u u) := by
  refine price_of fun Z z ψ => ?_
  rw [h.uu i z]
  tune_price [h.unshifted (Zone.price z) i]
  tune_time

private lemma boosted : Slow L := by
  have C := lift_symm h.slow.symm i
  apply slow_lift h.slow
  intro a b
  cases a using frameCases i <;> cases b using frameCases i
  · exact h.uu_price i
  · rw [Luv]; exact h.slow.price _ _
  · exact (h.shift i _).mono (by tune_time)
  · rw [C.apply, Luv]; exact h.slow.price _ _
  · exact (h.vv i).mono (by tune_time)
  · exact (h.vm i _).mono (by tune_time)
  · rw [C.apply]; exact (h.shift i _).mono (by tune_time)
  · rw [C.apply]; exact (h.vm i _).mono (by tune_time)
  · rw [lift_apply,wire_m,wire_m]; simpa using h.slow.price _ _

variable [ArcTheory] [ElemTheory]
local notation "J" a:arg => fog (Tune.current M j i a)
local notation "c₃" => (2*hZ^3)

omit h [Soft.LogTheory] [Ridge] [Atlas.Geometry] in
private lemma relate {x : R} {f : KV 2 → K}
    (e : ∀ Z ∈ collar, ∀ ψ, x Z ψ = KC.ofK (f Z))
    (a) {Z} (z : Z ∈ collar) (ψ) :
    dz a x Z ψ = KC.ofK (difZ f Z (tip a)) := by
  have s : ∀ᶠ t in nhdsZ Z, t ∈ collar :=
    (eventually_high_nhdsZ τVal).mono fun _ l => Zone.thick z l.price
  have hol : HolAt f Z :=
    ((x.at_sheet Z ψ).linear KC.reₗ).congr (s.mono fun _ l => (congrArg KC.re (e _ l ψ)).trans
      (KC.ofK_re _))
  rw [dz_apply]
  exact (((hol.hasDifZ _).linear (Algebra.linearMap K KC)).congr
    (s.mono fun _ l => (e _ l ψ).symm)).difZ

private lemma dz_mix (s a) : Price (3*hVal+0.8*τVal)
    (dz s (G u (mer a) + r c₃ * J a)) := by
  refine price_of fun Z z ψ => ?_
  let f t := Y t (Soft.fiber i) (mer a) + c₃ * Soft.field (M.currents j i a) t
  rw [relate (f:=f) ?_ _ z]
  · exact (h.sig.spin (Zone.price z) i a (show Price 0 (tip s) by tune_play [])).ofK
  · intro t l k
    rw [R.add_apply,h.cast.plain l,R.mul_apply,R.r_apply _ l,
        h.tune.fog_current _ _ _ l,← KC.ofK_mul,← KC.ofK_add]
    rfl

local notation "D" => peak j δ i
local notation "b₀" => r (τZ^3 * (-2)*hZ^2)

private lemma spin_one (s a) : Price (2*hVal+3.8*τVal)
    ((D) (mer s) (Solo.b i L a) - b₀ * dz s (J a)) := by
  have t := h.dz_mix i s a
  rw [map_add,Derivation.leibniz, dz_r, smul_zero, add_zero,smul_eq_mul] at t
  rw [Solo.b,peak_m,lift_um,Derivation.leibniz,dz_r,smul_zero,add_zero,smul_eq_mul]
  rw [show τZ^3 * (-2)*hZ^2 = -(τZ^3 * (hZ⁻¹*c₃)) by
        rw [show hZ^3 = hZ*hZ^2 by ring, mul_left_comm hZ⁻¹,
            inv_mul_cancel_left₀ (mon_pos hVal).ne']; ring,
      map_neg,map_mul,map_mul,neg_mul,sub_neg_eq_add,
      mul_assoc _ (_ * _) _,mul_assoc (r hZ⁻¹),← mul_add,← mul_add]
  tune_price [t]; tune_time

omit h [Soft.LogTheory] [Atlas.Geometry] in
private lemma affine (a b) : (D) a ((D) b P) = 0 := by
  rw [peak,kit_eq,kit_eq,pair]
  simp only [map_add, Derivation.leibniz, stroke_coord,stroke_r, smul_eq_mul,
    mul_zero, zero_add,add_zero]

local notation "N" => Solo.prepare i L P E

private lemma spin : Price (2*hVal+3.8*τVal)
    (Solo.rotation (D) i N - b₀ * M.curl j i) := by
  rw [Solo.rotation,Solo.prep_b,Tune.curl,mul_sub,sub_sub_sub_comm]
  exact (h.spin_one i 0 1).sub (h.spin_one i 1 0)

private lemma tilt : Price (2*εVal)
    (N u u - (-2) * (M.potential p i + r (δ i))) := by
  refine price_of fun Z z ψ => ?_
  have t := Tune.optic_shift h.sig (Zone.price z) i
  rw [R.sub_apply,R.mul_apply,R.add_apply,Solo.prep_u,frame_u,
      h.uu i z,h.tune.potential_apply p i z,R.r_apply _ z,
      neg_apply,ofNat_apply _ z]
  rw [show (-2:KC) = KC.ofK (-2) from by simp,← KC.ofK_add,← KC.ofK_mul,← KC.ofK_sub,
      ← mul_sub,add_comm (M.optic ..),← sub_sub]
  tune_price [t]; tune_time

variable [Ridge.Valid]

private lemma db (s a) : Price (2*hVal) ((D) (mer s) (Solo.b i L a)) :=
  back ((h.spin_one i s a).mono (by tune_time)) (by tune_price [h.tune]; tune_time)

private lemma matches_model (F X) :
    (Session.mk (j:=j) M G δ F X).Matches p i N := by
  have fit := Solo.prep_match (h.boosted i) (h.flat i) (h.skew_price i)
    (h.pair_fit i) (h.vv i) (h.vm i) (h.pane_fit i)
  exact {
    lifted := h.boosted i
    near := fit
    real := Solo.prep_paired (echo_lift h.cast.real i) (real i)
      (fun a b => by rw [skew, Matrix.of_apply]; tune_play [])
    deck := Solo.prep_deck (h.boosted i) (h.on.peak_sound j i)
      (fun x t => (peak_v _ _ _ _).trans (main_v_zero t ..))
      (h.flat i) (h.skew_price i) (h.shift i) (h.db i)
      (fixed i) (affine i) (h.skew_symm i) (common i) fit
    spin := h.spin i
    tilt := h.tilt i
  }

theorem ready (F X) :
    (Session.mk (j:=j) M G δ F X).Ready p :=
  fun k => ⟨_,h.matches_model k F X⟩

end Backbeat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac
