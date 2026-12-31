module

public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Definition
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Operations on incompressible motions

We use pointwise-in-time operations even to implement concatenation:
each motion in a concatenation stands still outside its time slot.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

open Set Filter
open scoped ContDiff Topology
namespace VolumePreserving.Motion
open scoped FastNormed FastVector

variable {F G : Motion}

theorem bijective (F : Motion) (t) : Function.Bijective (F t) :=
  ⟨fun _ _ h => by simpa using congrArg (F.symm t) h, fun x => ⟨_, F.apply_symm_apply t x⟩⟩

theorem symm_eq_of_eq {t s : ℝ} (h : F t = G s) :
    F.symm t = G.symm s := by
  funext x
  apply (F.bijective t).1
  rw [F.apply_symm_apply, h, G.apply_symm_apply]

@[ext]
theorem ext (h : ∀ t x, F t x = G t x) : F = G := by
  have f : F.toFun = G.toFun := funext fun t => funext (h t)
  have g : F.invFun = G.invFun := funext fun t => symm_eq_of_eq (congrFun f t)
  cases F; cases G; congr

/-- The identity motion. -/
def refl : Motion where
  toFun _ := id
  invFun _ := id
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  smooth := contDiff_snd
  smooth_inv := contDiff_snd
  det _ _ := by rw [fderiv_id]; exact LinearMap.det_id

instance : Inhabited Motion := ⟨refl⟩

/-- Pointwise composition, second motion after first. -/
def trans (F G : Motion) : Motion where
  toFun t := G t ∘ F t
  invFun t := F.symm t ∘ G.symm t
  left_inv t x := by simp
  right_inv t x := by simp
  smooth := G.smooth.comp (contDiff_fst.prodMk F.smooth)
  smooth_inv := F.symm.smooth.comp (contDiff_fst.prodMk G.symm.smooth)
  det t x := by
    rw [det_fderiv_comp (G.diff t _) (F.diff t _), F.det, G.det, one_mul]

/-- Smooth time reparametrization. -/
def reparam (F : Motion) (p : ℝ → ℝ) (h : ContDiff ℝ ∞ p) : Motion where
  toFun t := F (p t)
  invFun t := F.symm (p t)
  left_inv _ := F.symm_apply_apply _
  right_inv _ := F.apply_symm_apply _
  smooth := F.smooth.comp ((h.comp contDiff_fst).prodMk contDiff_snd)
  smooth_inv := F.symm.smooth.comp ((h.comp contDiff_fst).prodMk contDiff_snd)
  det _ := F.det _

/-- Stationary motion at a given time. -/
def freeze (F : Motion) (t : ℝ) := F.reparam (fun _ => t) contDiff_const

/-- Fit the unit time interval into a slot with these endpoints (if `t₀ ≠ t₁`). -/
def slot (F : Motion) (t₀ t₁ : ℝ) :=
  F.reparam (fun t => (t - t₀) / (t₁ - t₀)) ((contDiff_id.sub contDiff_const).div_const _)

/-- Traverse the interval in reverse order, starting at identity. -/
def back (F : Motion) (a b : ℝ) :=
  (F.symm.freeze b).trans (F.reparam (fun t => a + b - t) (contDiff_const.sub contDiff_id))

/-- Reverse a unit-time move. -/
def reverse (F : Motion) := F.back 0 1

section
variable (F G)

@[simp] theorem refl_apply (t : ℝ) (x : R3) : refl t x = x := rfl
@[simp] theorem symm_refl : refl.symm = refl := rfl

@[simp] theorem trans_apply (t : ℝ) (x : R3) : F.trans G t x = G t (F t x) := rfl
@[simp] theorem symm_trans : (F.trans G).symm = G.symm.trans F.symm := rfl

@[simp] theorem reparam_apply (p h) (t : ℝ) : F.reparam p h t = F (p t) := rfl
@[simp] theorem symm_reparam (p h) : (F.reparam p h).symm = F.symm.reparam p h := rfl

@[simp] theorem freeze_apply (t₀ t : ℝ) : F.freeze t₀ t = F t₀ := rfl
@[simp] theorem symm_freeze (t₀ : ℝ) : (F.freeze t₀).symm = F.symm.freeze t₀ := rfl

@[simp] theorem slot_apply (t₀ t₁ t : ℝ) :
    F.slot t₀ t₁ t = F ((t - t₀) / (t₁ - t₀)) := rfl
@[simp] theorem symm_slot (t₀ t₁ : ℝ) : (F.slot t₀ t₁).symm = F.symm.slot t₀ t₁ := rfl

theorem back_apply (a b t : ℝ) (x : R3) :
    F.back a b t x = F (a + b - t) (F.symm b x) := rfl

theorem reverse_apply (t : ℝ) (x : R3) :
    F.reverse t x = F (1 - t) (F.symm 1 x) := by rw [reverse, back_apply, zero_add]

end

/-! ## Support -/

variable {S S' : Set R3}

theorem SupportedIn.mono (h : F.SupportedIn S) (hs : S ⊆ S') :
    F.SupportedIn S' := fun t x hx => h t x (mt (@hs x) hx)

theorem SupportedIn.symm (h : F.SupportedIn S) : F.symm.SupportedIn S := by
  intro t x hx
  apply (F.bijective t).1
  rw [F.apply_symm_apply, h t x hx]

theorem SupportedIn.mapsTo (h : F.SupportedIn S) (t : ℝ) : MapsTo (F t) S S := by
  intro x hx
  by_contra he
  rw [← F.symm_apply_apply t x, h.symm t _ he] at hx
  exact he hx

/-- Closed ball support is equivalent to open ball support. -/
theorem SupportedIn.ball_of_closedBall {x : R3} {r : ℝ}
    (h : F.SupportedIn (Metric.closedBall x r)) : F.SupportedIn (Metric.ball x r) := by
  intro t
  have e : EqOn (F t) id (Metric.closedBall x r)ᶜ := fun _ hx => h _ _ hx
  have k := e.closure (F.smooth_at t).continuous continuous_id
  rw [closure_compl, interior_closedBall'] at k
  exact fun _ hx => k hx

theorem SupportedIn.D (h : F.SupportedIn S) (hS : IsClosed S) (t : ℝ) {x} (hx : x ∉ S) :
    F.D t x = 1 := by
  have e : F t =ᶠ[𝓝 x] id := (hS.isOpen_compl.eventually_mem hx).mono fun _ => h t _
  exact e.fderiv_eq.trans fderiv_id

theorem supportedIn_refl : refl.SupportedIn S := fun _ _ _ => rfl

theorem SupportedIn.trans (h : F.SupportedIn S) (g : G.SupportedIn S) :
    (F.trans G).SupportedIn S := by
  intro t x hx
  rw [trans_apply, h t x hx, g t x hx]

theorem SupportedIn.reparam (h : F.SupportedIn S) (p hp) :
    (F.reparam p hp).SupportedIn S := fun _ => h _

theorem SupportedIn.freeze (h : F.SupportedIn S) (t) :
    (F.freeze t).SupportedIn S := fun _ => h _

theorem SupportedIn.slot (h : F.SupportedIn S) (a b) :
    (F.slot a b).SupportedIn S := fun _ => h _

theorem SupportedIn.back (h : F.SupportedIn S) (a b : ℝ) : (F.back a b).SupportedIn S :=
  (h.symm.freeze b).trans (h.reparam _ _)

theorem SupportedIn.reverse (h : F.SupportedIn S) : F.reverse.SupportedIn S := h.back 0 1

/-! ## Endpoints -/

section
variable {a b c t : ℝ}

theorem refl_isMove : refl.IsMove a b := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem IsMove.symm (h : F.IsMove a b) : F.symm.IsMove a b where
  start t ht := symm_eq_of_eq (G := refl) (s := t) (h.start t ht)
  stop t ht := symm_eq_of_eq (h.stop t ht)

/-- Set aside extra time before and after. -/
theorem IsMove.enlarge {a' b'} (h : F.IsMove a b) (ha : a' ≤ a) (hb : b ≤ b') :
    F.IsMove a' b' where
  start t ht := h.start t (ht.trans ha)
  stop t ht := (h.stop t (hb.trans ht)).trans (h.stop _ hb).symm

theorem IsMove.trans (h : F.IsMove a b) (g : G.IsMove a b) : (F.trans G).IsMove a b where
  start t ht := by funext x; rw [trans_apply, h.start t ht, g.start t ht]; rfl
  stop t ht := by funext x; rw [trans_apply, trans_apply, h.stop t ht, g.stop t ht]

/-- Concatenation is simply pointwise composition. -/
theorem IsMove.seq (h : F.IsMove a b) (g : G.IsMove b c) (hab : a ≤ b) (hbc : b ≤ c) :
    (F.trans G).IsMove a c :=
  (h.enlarge le_rfl hbc).trans (g.enlarge hab le_rfl)

theorem IsMove.left (h : G.IsMove b c) (F : Motion) (ht : t ≤ b) :
    F.trans G t = F t := by funext x; rw [trans_apply, h.start t ht]; rfl

theorem IsMove.right (h : F.IsMove a b) (G : Motion) (ht : b ≤ t) :
    F.trans G t = G t ∘ F b := by funext x; rw [trans_apply, h.stop t ht]; rfl

theorem IsMove.back_end (h : F.IsMove a b) : F.back a b b = F.symm b := by
  funext x; rw [back_apply, add_sub_cancel_right, h.start _ le_rfl]; rfl

theorem IsMove.back (h : F.IsMove a b) : (F.back a b).IsMove a b where
  start t ht := by
    have ht' : b ≤ a + b - t := (le_sub_iff_add_le').mpr (add_le_add_left ht b)
    funext x; rw [back_apply, h.stop _ ht', F.apply_symm_apply]; rfl
  stop t ht := by
    have ht' : a + b - t ≤ a := sub_le_iff_le_add.mpr (add_le_add_right ht a)
    funext x; rw [h.back_end, back_apply, h.start _ ht']; rfl

end

theorem IsMove.reverse_one (h : F.IsMove) : F.reverse 1 = F.symm 1 := h.back_end
theorem IsMove.reverse (h : F.IsMove) : F.reverse.IsMove := h.back

theorem IsMove.before {a b : ℝ} (h : F.IsMove) (hab : a < b) {t} (ht : t ≤ a) :
    F.slot a b t = id :=
  h.start _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hab.le))

theorem IsMove.after {a b : ℝ} (h : F.IsMove) (hab : a < b) {t} (ht : b ≤ t) :
    F.slot a b t = F 1 :=
  h.stop _ ((one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub ht le_rfl))

theorem IsMove.slot {a b : ℝ} (h : F.IsMove) (hab : a < b) : (F.slot a b).IsMove a b :=
  ⟨fun _ => h.before hab, fun _ ht => (h.after hab ht).trans (h.after hab le_rfl).symm⟩

/-! ## Velocity -/

theorem smooth_time (F : Motion) (x : R3) : ContDiff ℝ ∞ (fun t => F t x) :=
  F.smooth.comp (contDiff_id.prodMk contDiff_const)

/-- ODE of a motion. -/
theorem hasDerivAt (F : Motion) (t : ℝ) (x : R3) :
    HasDerivAt (fun s => F s x) (F.velocity t (F t x)) t := by
  simp only [velocity, symm_apply_apply]
  exact ((F.smooth_time x).differentiable (by simp) _).hasDerivAt

theorem smooth_velocity (F : Motion) :
    ContDiff ℝ ∞ (Function.uncurry F.velocity) := by
  let f : ℝ × R3 → ℝ → R3 := fun p t => F t (F.symm p.1 p.2)
  have hf : ContDiff ℝ ∞ (Function.uncurry f) :=
    F.smooth.comp (contDiff_snd.prodMk (F.symm.smooth.comp contDiff_fst))
  exact (hf.fderiv contDiff_fst (n := ∞) (by simp)).clm_apply contDiff_const

theorem SupportedIn.velocity (h : F.SupportedIn S) (t : ℝ) {x : R3} (hx : x ∉ S) :
    F.velocity t x = 0 := by
  simp only [Motion.velocity, h.symm t x hx, fun s => h s x hx, deriv_const]

@[simp] theorem velocity_freeze (F : Motion) (t₀ t : ℝ) (x : R3) :
    (F.freeze t₀).velocity t x = 0 :=
  deriv_const _ _

theorem velocity_reparam (F : Motion) (p hp) (t : ℝ) (x : R3) :
    (F.reparam p hp).velocity t x = deriv p t • F.velocity (p t) x := by
  have h := (F.hasDerivAt (p t) (F.symm (p t) x)).scomp t
    (hp.differentiable (by simp) t).hasDerivAt
  rw [F.apply_symm_apply] at h
  exact h.deriv

theorem velocity_slot (F : Motion) (a b t : ℝ) (x : R3) :
    (F.slot a b).velocity t x =
      (1 / (b - a)) • F.velocity ((t - a) / (b - a)) x := by
  simp only [slot, velocity_reparam]
  simp

theorem velocity_freeze_trans (F G : Motion) (t₀ t : ℝ) :
    ((F.freeze t₀).trans G).velocity t = G.velocity t := by
  funext x
  simp [velocity]

theorem velocity_back (F : Motion) (a b t : ℝ) :
    (F.back a b).velocity t = -F.velocity (a + b - t) := by
  funext x
  rw [back, velocity_freeze_trans, velocity_reparam]
  simp

theorem velocity_reverse (F : Motion) (t : ℝ) (x : R3) :
    F.reverse.velocity t x = -F.velocity (1 - t) x := by simp [reverse, velocity_back]

/-- Agreement on a time slab implies agreement of velocities, including at endpoints. -/
theorem velocity_congr {I : Set ℝ} {t : ℝ} (ht : t ∈ I) (hu : UniqueDiffWithinAt ℝ I t)
    (h : ∀ s ∈ I, F s = G s) : F.velocity t = G.velocity t := by
  funext x
  obtain ⟨y, rfl⟩ := (F.bijective t).2 x
  have hf := (F.hasDerivAt t y).hasDerivWithinAt (s := I)
  have hg := (G.hasDerivAt t y).hasDerivWithinAt (s := I)
  have e := hu.eq_deriv _ hf (hg.congr (fun s hs => congrFun (h s hs) _) (congrFun (h t ht) _))
  exact e.trans <| by rw [h t ht]

section
variable {a b c t : ℝ}

theorem IsMove.velocity_left (h : G.IsMove b c) (F : Motion) (ht : t ≤ b) :
    (F.trans G).velocity t = F.velocity t :=
  velocity_congr (show t ∈ Iic b from ht) (uniqueDiffOn_Iic b _ ht) (fun _ => h.left F)

theorem IsMove.velocity_right (h : F.IsMove a b) (G : Motion) (ht : b ≤ t) :
    (F.trans G).velocity t = G.velocity t :=
  (velocity_congr (show t ∈ Ici b from ht) (uniqueDiffOn_Ici b _ ht)
    (G := (F.freeze b).trans G) (fun _ => h.right G)).trans (velocity_freeze_trans ..)

theorem velocity_refl (t : ℝ) : refl.velocity t = 0 :=
  funext (velocity_freeze refl t t)

theorem IsMove.velocity_start (h : F.IsMove a b) (t : ℝ) (ht : t ≤ a) :
    F.velocity t = 0 :=
  (h.velocity_left refl ht).trans (velocity_refl t)

theorem IsMove.velocity_stop (h : F.IsMove a b) (t : ℝ) (ht : b ≤ t) :
    F.velocity t = 0 :=
  (h.velocity_right refl ht).trans (velocity_refl t)

theorem IsMove.velocity_seq (h : F.IsMove a b) (g : G.IsMove b c) (t : ℝ) :
    (F.trans G).velocity t = F.velocity t + G.velocity t := by
  rcases le_total t b with ht | ht
  · rw [g.velocity_left F ht, g.velocity_start t ht, add_zero]
  · rw [h.velocity_right G ht, h.velocity_stop t ht, zero_add]

end

/-! ## Linear coordinate changes -/

section
variable {a b : ℝ} (F : Motion) (L : R3 ≃L[ℝ] R3)

theorem fderiv_conjugation (t : ℝ) (x : R3) :
    fderiv ℝ (L ∘ F t ∘ L.symm) x = L.toContinuousLinearMap ∘L
      fderiv ℝ (F t) (L.symm x) ∘L L.symm.toContinuousLinearMap :=
  (L.hasFDerivAt.comp x ((F.diff t _).hasFDerivAt.comp x L.symm.hasFDerivAt)).fderiv

/-- Conjugate by an arbitrary invertible linear map. -/
def conjugate : Motion where
  toFun t := L ∘ F t ∘ L.symm
  invFun t := L ∘ F.symm t ∘ L.symm
  left_inv _ _ := by simp
  right_inv _ _ := by simp
  smooth := L.contDiff.comp (F.smooth.comp
    (contDiff_fst.prodMk (L.symm.contDiff.comp contDiff_snd)))
  smooth_inv := L.contDiff.comp (F.symm.smooth.comp
    (contDiff_fst.prodMk (L.symm.contDiff.comp contDiff_snd)))
  det t x := by
    rw [fderiv_conjugation]
    exact (LinearMap.det_conj (fderiv ℝ (F t) (L.symm x)).toLinearMap L.toLinearEquiv).trans
      (F.det ..)

theorem conjugate_apply (t x) : F.conjugate L t x = L (F t (L.symm x)) := rfl

theorem velocity_conjugate (t : ℝ) (x : R3) :
    (F.conjugate L).velocity t x = L (F.velocity t (L.symm x)) := by
  have e : (F.conjugate L).symm = F.symm.conjugate L := rfl
  simp only [velocity, conjugate_apply, e, ContinuousLinearEquiv.symm_apply_apply]
  exact (L.hasFDerivAt.comp_hasDerivAt t
    ((F.smooth_time _).differentiable (by simp) t).hasDerivAt).deriv

variable {F}

theorem IsMove.conjugate (h : F.IsMove a b) : (F.conjugate L).IsMove a b where
  start t ht := by funext x; simp [conjugate_apply, h.start t ht]
  stop t ht := by funext x; simp [conjugate_apply, h.stop t ht]

theorem SupportedIn.conjugate {s} (h : F.SupportedIn s) :
    (F.conjugate L).SupportedIn (L '' s) := by
  intro t x hx
  rw [conjugate_apply, h, L.apply_symm_apply]
  exact fun hm => hx ⟨_, hm, L.apply_symm_apply x⟩

end

/-! ## Dilation -/

/-- Scale the spatial coordinates by `c`. At scale zero this returns the identity. -/
def dilate (F : Motion) (c : ℝ) : Motion :=
  if hc : c = 0 then refl else F.conjugate (Units.mk0 c hc • ContinuousLinearEquiv.refl ℝ R3)

theorem dilate_apply (F : Motion) {c : ℝ} (hc : c ≠ 0) (t : ℝ) (x : R3) :
    F.dilate c t x = c • F t (c⁻¹ • x) := by rw [dilate, dite_eq_right hc]; rfl

@[simp] theorem symm_dilate (F : Motion) (c : ℝ) :
    (F.dilate c).symm = F.symm.dilate c := by unfold dilate; split <;> rfl

theorem velocity_dilate (F : Motion) {c : ℝ} (hc : c ≠ 0) (t : ℝ) (x : R3) :
    (F.dilate c).velocity t x = c • F.velocity t (c⁻¹ • x) := by
  rw [dilate, dite_eq_right hc, velocity_conjugate]; rfl

theorem IsMove.dilate {a b : ℝ} (h : F.IsMove a b) (c : ℝ) : (F.dilate c).IsMove a b := by
  rw [Motion.dilate]; split
  · exact refl_isMove
  · exact h.conjugate _

theorem SupportedIn.dilate (h : F.SupportedIn S) (c : ℝ) :
    (F.dilate c).SupportedIn ((fun x => c • x) '' S) := by
  rw [Motion.dilate]; split
  · exact supportedIn_refl
  · exact h.conjugate _

theorem SupportedIn.dilate_ball {r c : ℝ} (h : F.SupportedIn (Metric.ball 0 r)) (hc : 0 < c) :
    (F.dilate c).SupportedIn (Metric.ball 0 (c * r)) := by
  apply (h.dilate c).mono
  rintro _ ⟨x, hx, rfl⟩
  simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc] at *
  exact mul_lt_mul_of_pos_left hx hc

/-! ## Orthogonal coordinates -/

section
variable (F : Motion) (O : R3 ≃ₗᵢ[ℝ] R3)

/-- Conjugate a motion by a fixed orthogonal map. -/
def conjOrtho : Motion := F.conjugate O.toContinuousLinearEquiv

theorem conjOrtho_apply (t : ℝ) (x : R3) :
    F.conjOrtho O t x = O (F t (O.symm x)) := rfl

theorem symm_conjOrtho : (F.conjOrtho O).symm = F.symm.conjOrtho O := rfl

theorem velocity_conjOrtho (t : ℝ) (x : R3) :
    (F.conjOrtho O).velocity t x = O (F.velocity t (O.symm x)) :=
  velocity_conjugate F O.toContinuousLinearEquiv t x

theorem conjOrtho_refl : F.conjOrtho (.refl ℝ R3) = F := Motion.ext fun _ _ => rfl

theorem conjOrtho_dilate (c : ℝ) :
    (F.dilate c).conjOrtho O = (F.conjOrtho O).dilate c := by
  apply Motion.ext
  intro t x
  by_cases hc : c = 0
  · simp [dilate, hc, conjOrtho_apply]
  rw [conjOrtho_apply, dilate_apply _ hc, map_smul, dilate_apply _ hc,
    conjOrtho_apply, map_smul]

variable {F}

theorem IsMove.conjOrtho {a b : ℝ} (h : F.IsMove a b) : (F.conjOrtho O).IsMove a b :=
  h.conjugate _

theorem SupportedIn.conjOrtho {s : Set R3} (h : F.SupportedIn s) :
    (F.conjOrtho O).SupportedIn (O '' s) :=
  h.conjugate O.toContinuousLinearEquiv

end

/-! ## Translated coordinates -/

section

/-- Constant-in-time translation. -/
def translate (c : R3) : Motion where
  toFun _ x := x + c
  invFun _ y := y - c
  left_inv _ _ := add_sub_cancel_right _ _
  right_inv _ _ := sub_add_cancel _ _
  smooth := contDiff_snd.add contDiff_const
  smooth_inv := contDiff_snd.sub contDiff_const
  det _ x := by simp; exact LinearMap.det_id

/-- Conjugate by translation. -/
def shifted (F : Motion) (c : R3) :=
  ((translate c).symm.trans F).trans (translate c)

theorem shifted_apply (F : Motion) (c t x) :
    F.shifted c t x = F t (x - c) + c := rfl

variable {F : Motion} {t : ℝ} {c : R3}

theorem symm_shifted (F : Motion) (c) : (F.shifted c).symm = F.symm.shifted c := rfl

theorem shifted_id (h : F t = id) (c) : F.shifted c t = id := by
  funext x; rw [shifted_apply, h, id_eq, sub_add_cancel, id_eq]

theorem IsMove.shifted {a b : ℝ} (h : F.IsMove a b) (c : R3) : (F.shifted c).IsMove a b where
  start t ht := shifted_id (h.start t ht) _
  stop t ht := by funext x; rw [shifted_apply, shifted_apply, h.stop _ ht]

theorem SupportedIn.shifted {A B} (h : F.SupportedIn A)
    (hc : MapsTo (· + c) A B) : (F.shifted c).SupportedIn B := by
  intro t x hx
  have hn : x - c ∉ A := fun h => hx (sub_add_cancel x c ▸ hc h)
  rw [shifted_apply, h t _ hn, sub_add_cancel]

theorem velocity_shifted (F : Motion) (c t x) :
    (F.shifted c).velocity t x = F.velocity t (x - c) := by
  simp [velocity, symm_shifted, shifted_apply]

end

/-! ## Tangential maps -/

section
variable (F G) (t : ℝ) (x : R3)

@[simp] theorem det_D : (F.D t x).det = 1 := F.det ..

@[simp] theorem det_B : (F.B t x).det = 1 := det_D ..

@[simp] theorem B_mul_D : F.B t x * F.D t x = 1 := by
  have h := fderiv_comp x (F.symm.diff t (F t x)) (F.diff t x)
  rw [show F.symm t ∘ F t = id from funext (F.symm_apply_apply t), fderiv_id] at h
  exact h.symm

@[simp] theorem D_symm_apply : F.symm.D t (F t x) = F.B t x := rfl

@[simp] theorem B_symm_apply : F.symm.B t (F t x) = F.D t x := by simp [B]

@[simp] theorem D_mul_B : F.D t x * F.B t x = 1 := by
  simpa only [D_symm_apply, B_symm_apply] using F.symm.B_mul_D t (F t x)

@[simp] theorem B_D_apply (v : R3) : F.B t x (F.D t x v) = v := by
  change (F.B t x * F.D t x) v = _
  rw [B_mul_D]
  rfl

@[simp] theorem D_B_apply (v : R3) : F.D t x (F.B t x v) = v := by
  change (F.D t x * F.B t x) v = _
  rw [D_mul_B]
  rfl

@[simp] theorem inverse_D : (F.D t x).inverse = F.B t x :=
  ContinuousLinearMap.inverse_eq (F.D_mul_B t x) (F.B_mul_D t x)

@[simp] theorem inverse_B : (F.B t x).inverse = F.D t x :=
  ContinuousLinearMap.inverse_eq (F.B_mul_D t x) (F.D_mul_B t x)

@[simp] theorem D_refl : refl.D t x = 1 := fderiv_id

@[simp] theorem B_refl : refl.B t x = 1 := D_refl ..

theorem D_trans : (F.trans G).D t x = G.D t (F t x) * F.D t x :=
  fderiv_comp x (G.diff t _) (F.diff t _)

theorem B_trans : (F.trans G).B t x = F.B t x * G.B t (F t x) := by
  rw [B, symm_trans, D_trans, trans_apply, symm_apply_apply, D_symm_apply, D_symm_apply]

theorem D_dilate {c : ℝ} (hc : c ≠ 0) :
    (F.dilate c).D t x = F.D t (c⁻¹ • x) := by
  rw [D, funext (F.dilate_apply hc t)]
  refine ((F.diff t (c⁻¹ • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul c⁻¹)).const_smul c |>.fderiv.trans ?_
  ext y; simp [D, smul_inv_smul₀ hc]

theorem B_dilate {c : ℝ} (hc : c ≠ 0) :
    (F.dilate c).B t x = F.B t (c⁻¹ • x) := by
  rw [← inverse_D, D_dilate _ _ _ hc, inverse_D]

theorem smooth_D : ContDiff ℝ ∞ (Function.uncurry F.D) := by
  let f : ℝ × R3 → R3 → R3 := fun p y => F p.1 y
  have hf : ContDiff ℝ ∞ (Function.uncurry f) :=
    F.smooth.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact hf.fderiv contDiff_snd (by simp)

theorem smooth_B : ContDiff ℝ ∞ (Function.uncurry F.B) :=
  F.symm.smooth_D.comp (contDiff_fst.prodMk F.smooth)

theorem smooth_velocity_at : ContDiff ℝ ∞ (F.velocity t) :=
  F.smooth_velocity.comp (contDiff_const.prodMk contDiff_id)

/-- The spatial differential satisfies the deformation-gradient equation. -/
theorem hasDerivAt_D :
    HasDerivAt (fun s => F.D s x) (fderiv ℝ (F.velocity t) (F t x) * F.D t x) t :=
  hasDerivAt_deformation F.smooth F.smooth_velocity F.hasDerivAt t x

/-- Evolution equation for the inverse differential (differentiate `B * D = 1`). -/
theorem hasDerivAt_B :
    HasDerivAt (fun s => F.B s x) (-(F.B t x * fderiv ℝ (F.velocity t) (F t x))) t := by
  let b := deriv (fun s => F.B s x) t
  let a := fderiv ℝ (F.velocity t) (F t x)
  have hs : ContDiff ℝ ∞ (fun s => F.B s x) :=
    F.smooth_B.comp (contDiff_id.prodMk contDiff_const)
  have hb : HasDerivAt (fun s => F.B s x) b t :=
    (hs.differentiable (by simp) t).hasDerivAt
  have h : HasDerivAt (fun s => F.B s x * F.D s x)
      (b * F.D t x + F.B t x * (a * F.D t x)) t := hb.mul (F.hasDerivAt_D t x)
  simp only [B_mul_D, ← mul_assoc, ← add_mul] at h
  have he : b = -(F.B t x * a) := by
    rw [eq_neg_iff_add_eq_zero, ← mul_one (b + _), ← F.D_mul_B t x,
      ← mul_assoc, h.unique (hasDerivAt_const ..), zero_mul]
  rwa [he] at hb

end

/-! ## Concatenation of moves

`chain T f n` plays the moves `f 0`, ..., `f (n-1)` in succession, starting
at the identity at time `T 0`. The intended hypotheses are collected in
`IsChain`, which just says each step is a move and the times are increasing.
-/

/-- Play the motions in consecutive slots. -/
def chain (T : ℕ → ℝ) (f : ℕ → Motion) : ℕ → Motion
  | 0 => refl
  | j + 1 => (chain T f j).trans ((f j).slot (T j) (T (j + 1)))

/-- Cumulative endpoint motion (constant in time). -/
def endpoints (f : ℕ → Motion) : ℕ → Motion
  | 0 => refl
  | j + 1 => (endpoints f j).trans ((f j).freeze 1)

structure IsChain (T : ℕ → ℝ) (f : ℕ → Motion) (n : ℕ) : Prop where
  lt : ∀ j < n, T j < T (j + 1)
  move : ∀ j < n, (f j).IsMove

variable {T : ℕ → ℝ} {f : ℕ → Motion} {n i j : ℕ} {t : ℝ}

theorem endpoints_const (f : ℕ → Motion) (n : ℕ) (a b : ℝ) :
    endpoints f n a = endpoints f n b := by
  induction n with
  | zero => rfl
  | succ n ih => funext x; simp only [endpoints, trans_apply, freeze_apply]; rw [ih]

@[simp] theorem freeze_endpoints (f : ℕ → Motion) (n : ℕ) (a : ℝ) :
    (endpoints f n).freeze a = endpoints f n :=
  Motion.ext fun t => congrFun (endpoints_const _ _ _ t)

namespace IsChain

theorem mono (h : IsChain T f n) (hj : j ≤ n) : IsChain T f j :=
  ⟨fun k hk => h.lt k (hk.trans_le hj), fun k hk => h.move k (hk.trans_le hj)⟩

theorem le (h : IsChain T f n) (hij : i ≤ j) (hj : j ≤ n) : T i ≤ T j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (h.lt j hj).le

theorem after (h : IsChain T f n) (ht : T n ≤ t) :
    chain T f n t = endpoints f n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := Nat.lt_succ_self n
    funext x
    rw [chain, trans_apply, ih (h.mono hn.le) ((h.lt n hn).le.trans ht),
      (h.move n hn).after (h.lt n hn) ht]
    rfl

theorem prefix_eq (h : IsChain T f n) (hj : j ≤ n) (ht : t ≤ T j) :
    chain T f n t = chain T f j t := by
  induction n, hj using Nat.le_induction with
  | base => rfl
  | succ n hj ih =>
    have hn := Nat.lt_succ_self n
    rw [chain, ((h.move n hn).slot (h.lt n hn)).left _ (ht.trans (h.le hj hn.le)),
      ih (h.mono hn.le)]

theorem before (h : IsChain T f n) (ht : t ≤ T 0) : chain T f n t = id :=
  h.prefix_eq (Nat.zero_le _) ht

theorem at_node (h : IsChain T f n) (hj : j ≤ n) :
    chain T f n (T j) = endpoints f j 0 := by
  rw [h.prefix_eq hj le_rfl, (h.mono hj).after le_rfl, endpoints_const _ _ _ 0]

theorem on (h : IsChain T f n) (hj : j < n) (ht : t ∈ Icc (T j) (T (j + 1))) :
    chain T f n t =
      (endpoints f j).trans ((f j).slot (T j) (T (j + 1))) t := by
  funext x
  rw [h.prefix_eq hj ht.2, chain, trans_apply, trans_apply, (h.mono hj.le).after ht.1]

theorem velocity (h : IsChain T f n) (hj : j < n)
    (ht : t ∈ Icc (T j) (T (j + 1))) (x : R3) :
    (chain T f n).velocity t x =
      (1 / (T (j + 1) - T j)) • (f j).velocity ((t - T j) / (T (j + 1) - T j)) x := by
  rw [velocity_congr ht (uniqueDiffOn_Icc (h.lt j hj) _ ht) (fun _ => h.on hj),
    ← freeze_endpoints f j 0, velocity_freeze_trans, velocity_slot]

theorem isMove (h : IsChain T f n) (h0 : 0 ≤ T 0) (hn : T n ≤ 1) :
    (chain T f n).IsMove where
  start _ ht := h.before (ht.trans h0)
  stop _ ht := by rw [h.after hn, h.after (hn.trans ht)]; exact endpoints_const ..

end IsChain

theorem supportedIn_chain (h : ∀ j < n, (f j).SupportedIn S) :
    (chain T f n).SupportedIn S := by
  induction n with
  | zero => exact supportedIn_refl
  | succ n ih =>
    exact (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))).trans
      ((h n (Nat.lt_succ_self n)).slot _ _)

/-- Before, after, or in a slot of the concatenation. -/
theorem chain_cases (T : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    t ≤ T 0 ∨ T n ≤ t ∨ ∃ j < n, t ∈ Icc (T j) (T (j + 1)) := by
  induction n with
  | zero => exact (le_total t _).imp_right Or.inl
  | succ n ih =>
    rcases ih with h | h | ⟨j, hj, h⟩
    · exact .inl h
    · exact .inr ((le_total (T (n + 1)) t).imp_right fun ht =>
        ⟨n, Nat.lt_succ_self n, h, ht⟩)
    · exact .inr (.inr ⟨j, Nat.lt_succ_of_lt hj, h⟩)

end VolumePreserving.Motion

end

end OAI.Analysis.IncompressibleFlow
