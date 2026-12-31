module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Stripe.Vision.Radiate
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Stretch

/-!
# Deck shifts on a pair
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven.Stripe

open Studio Filter Function
open scoped _root_.Topology Classical
open Finset Octave.Tile

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K]
  {F : Oven K} [F.Oiled] {O : Octave K F.v} (S : Stripe O)
  {s s' : F.Axis → ℝ} {t t' : F.Axis → WithTop ℝ}
  {i j k l : F.Axis} {a b r u : ℝ}

variable (α ζ : F.Axis)

def raisePair : Stripe O :=
  ⟨fun i => if i = α.val ∨ i = ζ.val then (S.tile i).shift 1 else S.tile i⟩

theorem raised_band (A) : (S.raisePair α ζ).band A = S.band A :=
  prod_congr rfl fun _ _ => by simp only [raisePair]; split <;> simp

section
omit [F.Oiled]

theorem raised_here (h : i = α ∨ i = ζ) :
    (S.raisePair α ζ).tile i = (S.tile i).shift 1 :=
  ite_eq_left (h.imp (congrArg Subtype.val) (congrArg Subtype.val))

theorem raised_away (h : i ≠ α ∧ i ≠ ζ) :
    (S.raisePair α ζ).tile i = S.tile i :=
  ite_eq_right (by simpa only [←Subtype.ext_iff,not_or] using h)

variable (O)

theorem factor_gt : 1 < (O.p : ℝ) := by exact_mod_cast O.higher

def widen (i : F.Axis) : ℝ ≃o ℝ :=
  if i = α ∨ i = ζ then OrderIso.mulLeft₀ _ (zero_lt_one.trans (factor_gt O))
  else OrderIso.refl _

def pre := Equiv.piCongrRight fun i => (widen O α ζ i).toEquiv
def tip := Equiv.piCongrRight fun i => (widen O α ζ i).withTopCongr.toEquiv

theorem pre_eq (s) : pre O α ζ s = stretch α ζ O.p s := by
  funext i; change widen O α ζ i (s i) = _
  by_cases h : i = α ∨ i = ζ
  · rw [widen,ite_eq_left h, OrderIso.mulLeft₀_apply,stretch_here h]
  rw [widen,ite_eq_right h,stretch_away (not_or.mp h)]
  rfl

theorem tip_lt (s t i) :
    (pre O α ζ s i : WithTop ℝ) < tip O α ζ t i ↔ (s i : WithTop ℝ) < t i :=
  (widen O α ζ i).withTopCongr.lt_iff_lt (x := ↑(s i)) (y := t i)

theorem pre_le (s t i) :
    pre O α ζ s i ≤ pre O α ζ t i ↔ s i ≤ t i :=
  (widen O α ζ i).le_iff_le

theorem border_widen (s t) :
    stretch α ζ (O.p : ℝ) ⁻¹' border (pre O α ζ s) (tip O α ζ t) =
    border s t := by
  ext x
  rw [Set.mem_preimage,← pre_eq]
  simp only [border,Set.mem_ofPred_eq,tip_lt, pre_le]

@[simp] theorem active_tip (t) : F.active (tip O α ζ t) = F.active t :=
  F.active_eq (F.active_z t) (F.active_sub t) fun i => by
    rw [mem_active]
    exact (widen O α ζ i).withTopCongr.injective.eq_iff (a := t i) (b := ⊤)

theorem tip_top : tip O α ζ ⊤ = ⊤ :=
  funext fun i => (widen O α ζ i).withTopCongr.map_top

variable {O}

private theorem tab_widen (i : F.Axis) (b) :
    (S.raisePair α ζ).tab i ((widen O α ζ i).withTopCongr b) = S.tab i b := by
  cases b with
  | top =>
    rw [OrderIso.map_top]
    unfold tab
    exact Eq.trans (show _ = (0:ℝ) from rfl) (show (0:ℝ) = _ from rfl)
  | coe b =>
    change widen O α ζ i b * ((S.raisePair α ζ).tile i).mass - _ = b * (S.tile i).mass - _
    by_cases h : i = α ∨ i = ζ
    · rw [raised_here _ _ _ h,widen,ite_eq_left h, OrderIso.mulLeft₀_apply,
        mul_comm (O.p:ℝ),mul_assoc,mass_shift]
    rw [raised_away _ _ _ (not_or.mp h),widen,ite_eq_right h]
    rfl

private theorem rib_widen (i : F.Axis) (a) (b : WithTop ℝ) :
    (S.raisePair α ζ).rib i (widen O α ζ i a) ((widen O α ζ i).withTopCongr b) = S.rib i a b := by
  rw [rib,rib, tab_widen, post,post]
  by_cases h : i = α ∨ i = ζ
  · rw [raised_here _ _ _ h,widen,ite_eq_left h,OrderIso.mulLeft₀_apply,post_shift]
  rw [raised_away _ _ _ (not_or.mp h),widen,ite_eq_right h]
  rfl

theorem twist_widen (s t) :
    (S.raisePair α ζ).twist (pre O α ζ s) (tip O α ζ t) = S.twist s t :=
  sum_congr rfl fun _ _ => rib_widen ..

end

theorem block_widen (s t) :
    (S.raisePair α ζ).block (pre O α ζ s) (tip O α ζ t) = S.block s t := by
  unfold block pane all; rw [active_tip,twist_widen,raised_band]

theorem cell_widen (s t) :
    (S.raisePair α ζ).cell (pre O α ζ s) (tip O α ζ t) = S.cell s t := by
  simp [cell, Live, tip_lt, block_widen]

theorem whole_widen : (S.raisePair α ζ).whole = S.whole := by
  unfold whole quarter
  rw [← (pre O α ζ).iSup_comp]
  apply iSup_congr
  intro s
  simpa only [tip_top] using S.block_widen α ζ s ⊤

theorem rope_widen (r u : ℝ)
    (h : ∀ A d, (S.raisePair α ζ).link A d i j u = S.link A d i j r) :
    (S.raisePair α ζ).rope i j u = S.rope i j r := by
  unfold rope; split
  · rfl
  rw [← (pre O α ζ).iSup_comp]
  apply iSup_congr; intro s
  have h' := S.twist_widen α ζ s ⊤
  rw [tip_top] at h'
  unfold knot net all
  rw [h', h, raised_band]

theorem rope_pair :
    (S.raisePair α ζ).rope α ζ (O.p*r) = S.rope α ζ r := by
  apply rope_widen; intro A d
  unfold link
  rw [raised_here _ _ _ (.inl rfl), raised_here _ _ _ (.inr rfl), cable_shift]

theorem rope_else (hi : i ≠ α ∧ i ≠ ζ) (hj : j ≠ α ∧ j ≠ ζ) :
    (S.raisePair α ζ).rope i j r = S.rope i j r := by
  apply rope_widen; intro A d
  unfold link; rw [raised_away _ _ _ hi,raised_away _ _ _ hj]

namespace Vision

variable {S} {X : Type} [AddCommGroup X] [Module F.target.R X]
  (V : S.Vision X)

def widened : (S.raisePair α ζ).Vision X where
  incl := V.incl
  inj := V.inj
  image := V.image.trans (S.whole_widen α ζ).symm
  film := V.film.push _ (cont_stretch α ζ O.p)
  frame s t x := by
    change V.film.On x (stretch α ζ (O.p:ℝ) ⁻¹' _) ↔ V.incl x ∈ _
    obtain ⟨_,rfl⟩ := (pre O α ζ).surjective s
    obtain ⟨_,rfl⟩ := (tip O α ζ).surjective t
    rw [border_widen,V.frame,cell_widen]

variable [Loc F.target X]

theorem wide (n : ℕ) : Nonempty (Stretch V.ray α ζ ((O.p:ℝ)^n)) := by
  induction n generalizing S with
  | zero =>
    rw [pow_zero]
    refine ⟨V.ray,le_rfl,?_,by simp,fun _ _ _ => rfl⟩
    intro s
    have : stretch α ζ (1 : ℝ) = id := by funext x i; simp [stretch]
    rw [this,Set.preimage_id]
  | succ n ih =>
    obtain ⟨T⟩ := ih (V.widened α ζ)
    refine ⟨T.sys,one_le_pow₀ (factor_gt O).le,?_,?_,?_⟩
    · intro s
      rw [T.cut]
      change V.film.cut (stretch _ _ _ ⁻¹' _) = V.film.cut _
      rw [← Set.preimage_comp]
      congr 2; funext x i
      simp only [Function.comp_apply,stretch]; split
      · rw [pow_succ,mul_assoc]
      rfl
    · intro r
      rw [pow_succ,mul_assoc,T.here]
      exact congrArg V.panel (S.rope_pair α ζ)
    · intro i j hi hj r
      rw [T.away hi hj]
      exact congrArg V.panel (S.rope_else α ζ hi hj)

theorem broad (h : 6 ≤ Fintype.card F.Axis) (p : Injective (fun x : F.Y => O.p • x)) :
    V.ray.Broad := by
  have q (n : ℕ) : Injective (fun x : F.Y => (O.p^n) • x) := by
    induction n with
    | zero => simp [Injective]
    | succ n ih =>
      intro x y e
      dsimp only at e
      rw [pow_succ,mul_smul,mul_smul] at e
      exact p (ih e)
  intro u
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt u (factor_gt O)
  refine ⟨O.p^n, by simpa using hn.le, h, O.odd.pow, ?_, ?_⟩
  · intro x y e
    exact V.inj (q n (by dsimp only at e ⊢; rw [← map_nsmul,←map_nsmul,e]))
  · intro i j _
    rw [Nat.cast_pow]
    exact V.wide i j n

end Vision

end Oven.Stripe
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
