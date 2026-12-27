module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Drama.Rays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.FrostLens

/-!
# Leaf, triangle and reversal on tight slots
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Refinement P2

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ}

open BSDSpec.Timepiece.Comb Trio Ramp Filter

namespace Drama

variable [R.World] (A : Drama R z c p n) {K : Type} (charts : K → Fob p)
variable {f g h : ℕ → Prof p} {r s t : ℝ}

def needle (e : Bool ↪ Axis z) (k : Bool → K) (hf : Tight f r) :
    A.Needle charts :=
  ⟨e, k, r, A.slot charts e k f r hf, f, hf, A.slot_match charts e k hf⟩

theorem slot_flip (e : Bool ↪ Axis z) (k : Bool → K) (hf : Tight f r) (hg : Tight g s)
    (hfg : ∀ᶠ l in atTop, ∀ σ, g l (σ⁻¹) = f l σ) :
    (A.slot charts e k f r hf).Flip (A.slot charts (yx.trans e) (k ∘ yx) g s hg) :=
  (A.needle charts e k hf).flip (A.needle charts _ _ hg) rfl rfl hfg

theorem slot_leaf (e e' : Bool ↪ Axis z) (k k' : Bool → K) (hf : Tight f r) (hg : Tight g s)
    (ha : e' false = e true)
    (hk : (charts (k' false)).wet R = (charts (k true)).wet R)
    (hne : e false ≠ e' true) :
    Leaf (A.slot charts e k f r hf) (A.slot charts e' k' g s hg) :=
  (A.needle charts e k hf).commute (A.needle charts e' k' hg)
    (i := false) (j := true) ha.symm hk.symm hne

variable (e : Tri ↪ Axis z) (k : Tri → K)

private theorem place (i : Bool ↪ Tri) (hf : Tight f r) :
    (A.needle charts (i.trans e) (k ∘ i) hf).Setting
      (AxBlock.of e) (paints R (charts ∘ k)) i :=
  ⟨small_tri _, fun _ => rfl, fun _ => rfl⟩

theorem slot_triangle_of_ice (hf : Tight f r) (hg : Tight g s) (hh : Tight h t)
    (htri : ∀ S : Tri → Seg,
      let F := charts ∘ k
      let T := State.canvas (paints R F) S
      let B := AxBlock.of e
      A.ice B 0 2 (F 0) (F 2) h T ≤ A.ice B 0 1 (F 0) (F 1) f T ⊔ A.ice B 1 2 (F 1) (F 2) g T) :
    Triangle (A.slot charts (xy.trans e) (k ∘ xy) f r hf)
      (A.slot charts (yz.trans e) (k ∘ yz) g s hg)
      (A.slot charts (xz.trans e) (k ∘ xz) h t hh) := by
  let u := (place A charts e k xy hf).ride false
  let v := (place A charts e k yz hg).ride true
  let w := (place A charts e k xz hh).ride false
  have ne : (0 : Tri) ≠ 2 := by decide
  exact u.triangle v rfl ne w (fun b d => htri (parcel b d)) 0 0 0

theorem slot_triangle (hf : Tight f r) (hg : Tight g s) (hh : Tight h t)
    (htri : ∀ᶠ l in atTop, ∀ σ τ, 0 < f l σ → 0 < g l τ → f l σ + g l τ ≤ h l (σ * τ)) :
    Triangle (A.slot charts (xy.trans e) (k ∘ xy) f r hf)
      (A.slot charts (yz.trans e) (k ∘ yz) g s hg)
      (A.slot charts (xz.trans e) (k ∘ xz) h t hh) := by
  apply A.slot_triangle_of_ice
  intro S F T B
  have depth (i : Tri) : (T.rim i).depth =
      ((F i).kappa R * (S i).w) • (F i).rate :=
    State.depth_canvas S rfl
  exact A.ice_triangle B _ _ _ (by decide) (by decide) (by decide)
    (State.canvas_live _ _) (depth 0) (depth 1) (depth 2) hf hg hh htri

end Drama

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
