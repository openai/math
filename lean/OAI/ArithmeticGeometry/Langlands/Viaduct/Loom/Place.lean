module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Leg
import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Coupler
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.Port.Joint

/-! # Finite support among a sleeve of positions

`Placed`: finite dependence, quantified over further transports.
In particular cuts created on a tensor pair of positions depend only on
those two here (`Placed.pair`). For cuts on disjoint positions,
a coupled move that acts as left inclusion on x but right inclusion on y
gives the rank independence identity (`Placed.disjoint`).
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Loom

open NumberTheory.Langlands

open scoped Ac
open Badge Grid

set_option autoImplicit false

variable {W : Ac.{0}} [Tensor W] {L B : WireSys W} {X Y : W}

open Filter

theorem emb_one (j : B.Emb L) (h : B.mass X = 1) : L.mass X = 1 := (j.mass_eq X).symm.trans h

theorem tensor_one (hx : B.mass X = 1) (hy : B.mass Y = 1) :
    B.mass (X ⊗ₒ Y) = 1 := by rw [B.mass_tensor, hx, hy, one_mul]

theorem emb_eval {ι : Type} (j : B.Emb L) (p : Expr ι) (x : ι → B.pred X) :
    j (p.eval x) = p.eval (fun i => j (x i)) := by
  induction p with
  | var => rfl
  | top => exact j.app_top
  | bot => exact j.app_bot
  | sup p q hp hq => rw [Expr.eval, Expr.eval, j.app_sup, hp, hq]
  | inf p q hp hq => rw [Expr.eval, Expr.eval, j.app_inf, hp, hq]

variable {ι κ : Type} {R : ι → W}

/-- Depends on finitely many positions among `s`, in the sense that upon
transport along a port, one need only know where they went. -/
def Placed (u : Sleeve R X) (s : Set ι) (x : B.pred X) : Prop :=
  ∀ᶠ k : Finset ι in atTop, ∀ ⦃Y : W⦄ (p q : Port X Y),
    (∀ i ∈ k, i ∈ s → (u.p i).trans p = (u.p i).trans q) →
    B.ten.port p x = B.ten.port q x

namespace Placed

variable {u : Sleeve R X} {s t : Set ι} {x y : B.pred X}

theorem mono (hs : s ⊆ t) (h : Placed u s x) : Placed u t x := by
  filter_upwards [h] with k hk Y p q hp
  exact hk p q fun i hi hm => hp i hi (hs hm)

theorem emb (h : Placed u s x) (j : B.Emb L) : Placed u s (j x) := by
  filter_upwards [h] with k hk Y p q hp
  rw [← emb_port, ← emb_port, hk p q hp]

theorem eval {f : κ → B.pred X} (w : Expr κ) (h : ∀ a, Placed u s (f a)) :
    Placed u s (w.eval f) := by
  induction w with
  | var a => exact h a
  | top => exact Eventually.of_forall fun _ _ _ _ _ => by simp
  | bot => exact Eventually.of_forall fun _ _ _ _ _ => by simp
  | sup p q hp hq | inf p q hp hq =>
    filter_upwards [hp, hq] with k h₁ h₂ Y r t hr
    simp [h₁ r t hr, h₂ r t hr]

theorem single (u : Sleeve R X) (i) (z : B.pred (R i)) :
    Placed u {i} (B.ten.port (u.p i) z) := by
  classical
  filter_upwards [eventually_ge_atTop ({i} : Finset _)] with k hk Y p q hp
  rw [← TensorPP.port_trans, ← TensorPP.port_trans, hp i (hk (by simp)) rfl]

theorem pair (i j : ι) (p : Port (R i ⊗ₒ R j) X)
    (hi : (Port.inl ..).trans p = u.p i) (hj : (Port.inr ..).trans p = u.p j)
    (hm : B.mass (R j) = 1) (z : B.pred (R i ⊗ₒ R j)) :
    Placed u {i, j} (B.ten.port p z) := by
  classical
  filter_upwards [eventually_ge_atTop ({i, j} : Finset _)] with k hk Y r t hr
  rw [← TensorPP.port_trans, ← TensorPP.port_trans]
  apply dist_eq_zero.mp
  rw [← mul_one (dist _ _), ← hm, ← B.dist_cyl,
    ← TensorPP.port_inl, ← TensorPP.port_inl,
    ← TensorPP.port_trans, ← TensorPP.port_trans,
    Port.joint_trans_inl (p.trans r) (p.trans t), dist_self]
  · rw [← Port.trans_assoc, ← Port.trans_assoc, hi]
    exact hr i (hk (by simp)) (by simp)
  · rw [← Port.trans_assoc, ← Port.trans_assoc, hj]
    exact hr j (hk (by simp)) (by simp)

theorem disjoint [B.Independent] (hx : Placed u s x) (hy : Placed u t y)
    (hm : B.mass X = 1) (hd : Disjoint s t) :
    rk (x ⊓ y) = rk x * rk y := by
  classical
  unfold Placed at hx hy
  obtain ⟨k, hk, hk'⟩ := (hx.and hy).exists
  obtain ⟨p, hp, hq⟩ := coupler u u (k.filter (· ∈ t))
  rw [← rk_port_one p hm (tensor_one hm hm) (x ⊓ y), TensorPP.port_inf,
    hk p (.inl ..), hk' p (.inr ..), TensorPP.port_inl, TensorPP.port_inr]
  · exact B.rk_rect ..
  · exact fun i hi ht => hp i (Finset.mem_filter.mpr ⟨hi, ht⟩)
  · exact fun i _ hs => hq i (fun hi => Set.disjoint_left.mp hd hs (Finset.mem_filter.mp hi).2)

end Placed

variable {C : κ → W} (u : Sleeve R X) (v : Sleeve C Y)

def combine : Sleeve (Sum.elim R C) (X ⊗ₒ Y) where
  p
    | .inl i => (u.p i).trans (.inl ..)
    | .inr i => (v.p i).trans (.inr ..)
  apart := by
    have h (i j) : ((u.p i).trans (.inl X Y)).Apart ((v.p j).trans (.inr X Y)) :=
      (.through (.both ..) ⟨_, rfl⟩ ⟨_, rfl⟩)
    rintro (i|i) (j|j) he
    · exact (u.apart (fun hij => he (congrArg _ hij))).post (.inl ..)
    · exact h ..
    · exact (h ..).symm
    · exact (v.apart (fun hij => he (congrArg _ hij))).post (.inr ..)

theorem placed_tensor (i j) (z : B.pred (R i ⊗ₒ C j)) (hm : B.mass (C j) = 1) :
    Placed (combine u v) {.inl i, .inr j} (B.ten.port ((u.p i).tensor (v.p j)) z) :=
  .pair (u := combine u v) (.inl i) (.inr j) ((u.p i).tensor (v.p j))
    (Port.inl_trans_tensor ..) (Port.inr_trans_tensor ..) hm _

end OAI.ArithmeticGeometry.Langlands.Viaduct.Loom
