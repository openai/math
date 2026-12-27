module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.AirTail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Recenter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Temperature
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ambient.Gaussian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Disp

/-!
# Active readings and tail control for active systems

* Split readings: orthogonality from label variance.
* Gaussian tails of the active templates against the origin.
* For any capped system after recentering, control by a three-shear swap.

These are finite estimates independent of any calibration.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.World

open H.Row

variable {S : World}

namespace Flight

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

@[expose] def Controlled (x y : S.Flight X) (K : ℝ) : Prop :=
  x.air.Controlled y.air K

namespace Controlled

variable {x y z : S.Flight X} {u v : S.Flight Y} {K L : ℝ}

lemma air (h : x.Controlled y K) : x.air.Controlled y.air K := h

lemma mono (h : x.Controlled y K) (e : K ≤ L) : x.Controlled y L := h.air.mono e

lemma refl (x : S.Flight X) : x.Controlled x 0 := Air.Controlled.refl _

lemma symm (h : x.Controlled y K) : y.Controlled x K := h.air.symm

lemma trans (h : x.Controlled y K) (k : y.Controlled z L) :
    x.Controlled z (2 * (K + L)) := h.air.trans k

lemma perm (h : x.Controlled y K) (e : X ≃ Y) :
    (e ◂ₛ x).Controlled (e ◂ₛ y) K :=
  h.air.perm _

lemma ten_left (h : u.Controlled v K) (x : S.Flight X) :
    (x ⊗ₛ u).Controlled (x ⊗ₛ v) K :=
  (h.air.ten_left x.air).perm _

lemma ten_right (h : x.Controlled y K) (u : S.Flight Y) :
    (x ⊗ₛ u).Controlled (y ⊗ₛ u) K :=
  (h.air.ten_right u.air).perm _

lemma ten (h : x.Controlled y K) (k : u.Controlled v L) :
    (x ⊗ₛ u).Controlled (y ⊗ₛ v) (2 * (K + L)) :=
  (h.ten_right _).trans (k.ten_left _)

lemma of_ten (h : (x ⊗ₛ u).Controlled (y ⊗ₛ v) K) :
    x.Controlled y K := by
  have a := h.air.perm (Block.join _ X Y).symm
  rw [air_ten,air_ten,Air.perm_symm_perm,Air.perm_symm_perm] at a
  exact a.of_ten

end Controlled
end Flight

/-! ## Gaussian -/

section Gaussian
open H2 ProbabilityTheory MeasureTheory

def gaussCo : ℝ := √(∫ t, t^4 ∂gaussianReal 0 1)

lemma gaussCo_nonneg : 0 ≤ gaussCo := Real.sqrt_nonneg _

private lemma gauss_spill {e : Env} {A : Slot} [Live A]
    {x y : Cloud e A} {d s : ℝ} (hs : 0 ≤ s)
    (h : disp y x = gaussianReal 0 (d^2).toNNReal) :
    s * Cloud.spill s x y ≤ gaussCo * d^2 := by
  apply le_of_sq_le_sq _ (mul_nonneg gaussCo_nonneg (sq_nonneg _))
  unfold Cloud.spill gaussCo
  have m : (gaussianReal 0 1).map (fun x => d*x) = gaussianReal 0 (d^2).toNNReal := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one,Real.toNNReal_of_nonneg (sq_nonneg d)]
  rw [mul_pow,mul_pow, ←(near (shift s y) _).disp_sq, sup_comm,disp_shift_left,disp_sup_shift,h,←m,
    integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop),Real.sq_sqrt (by positivity),
    ← integral_const_mul, ← integral_mul_const]
  refine integral_mono_of_nonneg (.of_forall fun _ => by positivity)
    (Integrable.mul_const ?_ _) (.of_forall fun t => ?_)
  · simpa [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
      (memLp_id_gaussianReal' (μ:=0) (v:=1) _ (by norm_num)).integrable_norm_pow' (p:=4)
  · change s^2 * _ ≤ t^4 * _
    rw [←mul_pow,show t^4 * (d^2)^2 = ((d*t)^2)^2 by ring]
    apply pow_le_pow_left₀ (mul_nonneg hs (sub_nonneg.mpr (le_max_right ..)))
    rcases max_choice (d*t) s with k | k <;> rw [k] <;> nlinarith [sq_nonneg (d*t-s)]

private lemma gauss_tail (a : Ambient) (A : Slot) [Live A] {s : ℝ} (hs : 0 ≤ s)
    (l u r t : ℝ) :
    s * Core.tail s (a.ghz A l u) (a.ghz A r t) ≤
      gaussCo * dist (a.ghz A l u) (a.ghz A r t)^2 := by
  rw [Core.tail,mul_max_of_nonneg _ _ hs]
  refine max_le (gauss_spill hs ?_) (gauss_spill hs (a.disp_ghz ..))
  rw [a.disp_ghz,dist_comm]

variable (S) in
lemma controlled_breeze (X : Type) [Finite X] [Nonempty X] (s t : ℝ) :
    (S.breeze X s).Controlled (S.breeze X t)
      (gaussCo * dist (S.breeze X s) (S.breeze X t)^2) := by
  rw [breeze_eq,breeze_eq,dist_flight,mul_pow,mul_left_comm]
  intro u hu
  rw [air_flight,air_flight,Air.tail_core]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (gauss_tail _ _ (div_nonneg hu.le S.μ_pos.le) ..) (sq_nonneg _))
  exact le_of_eq (by field_simp [S.μ_pos.ne'])

variable (S) in
lemma controlled_breeze_zero (X : Type) [Finite X] [Nonempty X] {t : ℝ} (ht : 0 ≤ t) :
    (S.breeze X t).Controlled 0 (gaussCo * (t^2 * Info.bits X)) := by
  have h := S.controlled_breeze X t 0
  rwa [S.dist_breeze_sq X ht le_rfl,breeze_zero,sub_zero] at h

end Gaussian

/-! ## Three-shear swap -/

variable {X : Type} [Finite X] [AddCommGroup X]

namespace Flight

lemma schema {x c h : S.Flight X} {K : ℝ} (hc : h.Controlled c K)
    (hl : shear id ◂ₛ (x ⊗ₛ c) = x ⊗ₛ c) (hu : shear id ◂ₛ (h ⊗ₛ x) = h ⊗ₛ x)
    (hn : Equiv.neg X ◂ₛ c = c) :
    x.Controlled c (4*K) := by
  let e := Equiv.prodComm X X
  let f := (shear (id : X → X)).symm
  let g := (e.trans (shear id)).trans e
  have l : f ◂ₛ (x ⊗ₛ c) = x ⊗ₛ c := by
    nth_rw 1 [←hl]
    exact perm_symm_perm ..
  have u : g ◂ₛ (x ⊗ₛ h) = x ⊗ₛ h := by
    rw [perm_trans,perm_trans,ten_swap,hu,ten_swap]
  have s : f ◂ₛ g ◂ₛ (x ⊗ₛ c) = c ⊗ₛ x := by
    have p : (f.trans g).trans f = e.trans ((Equiv.neg X).prodCongr (.refl X)) := by
      ext ⟨i,j⟩ <;> simp [f,g,e]
    rw [←l,←perm_trans g,←perm_trans f]
    rw [Equiv.trans_assoc] at p
    rw [p,perm_trans,ten_swap,perm_prodCongr,hn,perm_refl]
  have k := (hc.ten_left x).perm g
  rw [u] at k
  replace k := ((hc.symm.ten_left x).trans k).perm f
  rw [l,s] at k
  exact k.of_ten.mono (by linarith)

end Flight

namespace Sky

variable {t : ℝ}

lemma Push.recenter {Y : Type} [Finite Y] [AddCommGroup Y] {x : S.Sky X} {y : S.Sky Y}
    (f : X →+ Y) (h : x.Push f y) (hx : x.Caps 0 t) (hy : y.Caps 0 t) :
    shear f ◂ₛ (x.recenter t ⊗ₛ y.recenter t) = x.recenter t ⊗ₛ y.recenter t := by
  rw [←recenter_ten hx hy]
  exact (recenter_perm (shearAdd f) (hx.ten hy)).symm.trans (congrArg (·.recenter t) h)

theorem controlled_recenter {x : S.Sky X} (h : x.Caps 0 t) :
    (x.recenter t).Controlled 0 (4 * (gaussCo * (t^2 * Info.bits X))) := by
  apply Flight.schema (S.controlled_breeze_zero X h.le) _ _ (Flight.perm_zero _)
  · have k := (lower_iff_push.mp h.lower).recenter (AddMonoidHom.id X) h
      (caps_beacon le_rfl h.le)
    rw [recenter_beacon S X le_rfl h.le,breeze_zero] at k
    exact k
  · have k := (upper_iff_push.mp h.upper).recenter (AddMonoidHom.id X)
      (caps_beacon h.le le_rfl) h
    rw [recenter_beacon S X h.le le_rfl] at k
    exact k

end Sky

end BSD.Ad.World

namespace BSD.Ad.World

open H.Row Flight

/-! ## Orthogonal split readings

We use the active ray reading a label obtained by splitting off one
factor. Two readings are orthogonal if the labels can be independently
shifted. In the proof, we tensor on a spectator to disentangle the
readings.
-/

section
variable (S : World) {X Y L : Type}
    [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite L] [Nonempty L]

/-- Read the second label of a product splitting. -/
@[expose] def focus (e : X ≃ L × Y) (s : ℝ) : S.Flight X :=
  e.symm ◂ₛ ((0 : S.Flight L) ⊗ₛ S.breeze Y s)

@[simp] lemma focus_zero (e : X ≃ L × Y) : S.focus e 0 = 0 := by simp [focus]

lemma dist_focus (e : X ≃ L × Y) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (S.focus e s) (S.focus e t) ^ 2 = (s-t)^2 * Info.bits Y := by
  simp [focus,dist_breeze_sq _ _ hs ht]

lemma controlled_focus (e : X ≃ L × Y) {t : ℝ} (ht : 0 ≤ t) :
    (S.focus e t).Controlled 0 (gaussCo * (t^2 * Info.bits Y)) := by
  simpa [focus] using
    (((S.controlled_breeze_zero Y ht).ten_left (0 : S.Flight L)).perm e.symm)

lemma focus_pristine {t : ℝ} (ht : 0 ≤ t)
    (g : Equiv.Perm (X × Y)) (h : ∀ p, (g p).2 = p.2) :
    g ◂ₛ ((0 : S.Flight X) ⊗ₛ S.breeze Y t) = (0 : S.Flight X) ⊗ₛ S.breeze Y t := by
  rw [←breeze_zero,breeze_eq,breeze_eq,mul_zero,ten_flight,perm_flight]
  congr 1
  have k := S.a.control_ghzL (S.rated_fullReg Y) (S.rated_fullReg X) le_rfl le_rfl
    (mul_nonneg S.k_pos.le ht)
    (((Block.join _ X Y).trans (Block.letters _ g)).trans (Block.join _ X Y).symm)
    (fun i p => funext fun _ => h _)
  rw [Core.perm_trans,Core.perm_trans] at k
  nth_rw 2 [← k]
  simp

variable {Z : Type} [Finite Z] [Nonempty Z]

lemma perm_focus {t : ℝ} (ht : 0 ≤ t) (d : X ≃ L × Y) (e : Z ≃ L × Y)
    (g : X ≃ Z) (h : ∀ p, (e (g p)).2 = (d p).2) :
    g ◂ₛ S.focus d t = S.focus e t := by
  apply (isometry_perm e).injective
  rw [focus,focus,perm_perm_symm,←perm_trans,←perm_trans]
  exact S.focus_pristine ht _ (fun p => by simp [h])

@[expose] def focusMore (Z : Type) (e : X ≃ L × Y) :
    Z × X ≃ (Z × L) × Y :=
  ((Equiv.refl Z).prodCongr e).trans (Equiv.prodAssoc ..).symm

lemma focus_more (e : X ≃ L × Y) (t : ℝ) :
    (0 : S.Flight Z) ⊗ₛ S.focus e t = S.focus (focusMore Z e) t := by
  unfold focus focusMore
  nth_rw 1 [← ten_zero_zero (X:=Z) (Y:=L) (S:=S)]
  simp [-ten_zero_zero,perm_trans,ten_assoc,perm_prodCongr]

private def focusFirst (e : X ≃ L × Y) :
    Y × X ≃ (Y × L) × Y :=
  (Equiv.prodComm ..).trans ((e.trans (Equiv.prodComm ..)).prodCongr (.refl _))

private lemma focus_first (e : X ≃ L × Y) (t : ℝ) :
    S.focus (focusFirst e) t = S.breeze Y t ⊗ₛ (0 : S.Flight X) := by
  unfold focus focusFirst
  simp [perm_trans,perm_prodCongr,ten_swap]

end

lemma focus_ortho (S : World) {X L Y : Type} [Finite X] [Nonempty X]
    [Finite L] [Nonempty L] [Finite Y] [AddCommGroup Y] {t : ℝ} (ht : 0 ≤ t)
    (d e : X ≃ L × Y)
    (h : ∀ y : Y, ∃ p : Equiv.Perm X,
      (∀ x, (d (p x)).2 = (d x).2) ∧ (∀ x, (e (p x)).2 = (e x).2 + y)) :
    dist (S.focus e t) (S.focus d t) ^ 2 = 2 * dist (S.focus d t) 0 ^ 2 := by
  choose p hd he using h
  let g (q : Y × X) := ((e q.2).2,p q.1 q.2)
  have hg : Function.Injective g := by
    rintro ⟨y,x⟩ ⟨z,w⟩ hh
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hh
    have k : (e x).2 + y = (e w).2 + z := by rw [←he,←he,h₂]
    rw [h₁] at k
    obtain rfl := add_left_cancel k
    exact Prod.ext rfl ((p y).injective h₂)
  let f := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
  have l := S.perm_focus ht (focusMore Y d) (focusMore Y d) f (fun q => hd _ _)
  have r := S.perm_focus ht (focusMore Y e) (focusFirst e) f (fun _ => rfl)
  rw [←dist_ten_left (0 : S.Flight Y),focus_more,focus_more,←dist_perm f,l,r,
    focus_first,←focus_more,dist_sq_ten,dist_comm 0 (S.focus d t),←breeze_zero,
    ←focus_zero S d,S.dist_focus d ht le_rfl,S.dist_breeze_sq Y ht le_rfl,two_mul]

theorem focus_shear (S : World) {X L Y Z : Type} [Finite X] [AddCommGroup X]
    [Finite L] [Nonempty L] [Finite Y] [AddCommGroup Y] [Finite Z] [AddCommGroup Z]
    {t : ℝ} (ht : 0 ≤ t) (e : X ≃ L × Y) (f : Z →+ X)
    (h : ∀ y : Y, ∃ z : Z, ∀ x, (e (x + f z)).2 = (e x).2 + y) :
    dist (shear f ◂ₛ ((0 : S.Flight Z) ⊗ₛ S.focus e t))
      ((0 : S.Flight Z) ⊗ₛ S.focus e t) ^ 2 =
        2 * dist (S.focus e t) 0 ^ 2 := by
  let d := focusMore Z e
  have u : shear f ◂ₛ S.focus d t = S.focus ((shear f).symm.trans d) t := by
    simp [focus,perm_trans]
  rw [←dist_ten_left (0 : S.Flight Z) (S.focus e t),ten_zero_zero,focus_more,u]
  apply S.focus_ortho ht
  intro y
  obtain ⟨z,hz⟩ := h y
  refine ⟨(Equiv.addRight z).prodCongr (.refl X), fun _ => rfl, fun ⟨i,x⟩ => ?_⟩
  change (e (x + f (i + z))).2 = (e (x + f i)).2 + y
  rw [map_add f,←add_assoc,hz]

end BSD.Ad.World

end OAI.NumberTheory.BirchSwinnertonDyer
