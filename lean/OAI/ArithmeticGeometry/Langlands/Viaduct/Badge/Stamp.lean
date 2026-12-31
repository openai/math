module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Leg
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.PP.IsoMore
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Stamping through ports
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open NumberTheory.Langlands

open scoped Ac
open Filter

variable {W : Ac.{0}} [Tensor W]

variable {R R' C C' X Y : W} {B L : WireSys W} {j : B.Emb L} {k : ℝ}

/-- Cap tested right here. -/
def Seal (j : B.Emb L) (w : L.pred R) (k : ℝ) : Prop :=
  ∀ x : B.pred R, k * rk (j x ⊓ w) ≤ rk x

variable {w : L.pred R}

lemma Seal.move (h : Seal j w k) (e : IsoA R R') :
    Seal j (L.map e.hom w) k := by
  intro x
  obtain ⟨z, rfl⟩ : ∃ z, B.map e.hom z = x := ⟨_, B.map_hom_inv e x⟩
  rw [j.app_map, ← L.map_hom_inf, L.rk_map_hom, B.rk_map_hom]
  exact h _

lemma Seal.drop {Z} (hz : B.mass Z = 1) (h : Seal j (L.ten.cyl Z w) k) :
    Seal j w k := by
  intro x
  have a := h (B.ten.cyl Z x)
  rwa [j.app_cyl, ← L.ten.cyl_inf, L.rk_cyl, B.rk_cyl, ← j.mass_eq, hz, mul_one, mul_one] at a

lemma Capped.seal (h : Capped j w k) (p : Port R R') :
    Seal j (L.ten.port p w) k := by
  cases p with
  | mk Y e =>
    rw [L.ten.port_mk]
    exact Seal.move (h Y) e

lemma Capped.port (h : Capped j w k) (p : Port R R') :
    Capped j (L.ten.port p w) k := by
  intro Y
  rw [← L.ten.port_inl, ← L.ten.port_trans]
  exact h.seal _

lemma Seal.unmove (e : IsoA R R') (h : Seal j (L.map e.hom w) k) :
    Seal j w k := by
  have h' := h.move e.symm
  rwa [IsoA.symm_hom, L.map_inv_hom] at h'

lemma Seal.cof {Z} (hz : B.mass Z = 1) (e : IsoA (X ⊗ₒ Z) Y)
    (h : Seal j (L.ten.cyl Y w) k) :
    Seal j (L.ten.cyl X w) k := by
  apply Seal.drop hz
  apply Seal.unmove (tAssoc ..)
  rw [L.ten.cyl_assoc]
  apply Seal.unmove ((tLeft R).iso e)
  rw [← L.ten.cyl_iso e w] at h
  exact h

variable (p : Port R R') (q : Port C C')
variable (r : B.mass R = 1) (c : B.mass C = 1)
  (r' : B.mass R' = 1) (c' : B.mass C' = 1)
variable {ε : ℝ} {P : B.pred (R ⊗ₒ C)}

include r c r' c'

lemma Tagged.port (h : Tagged j ε P) :
    Tagged j ε (B.ten.port (p.tensor q) P) := by
  obtain ⟨w, k, a, b, s, D, g⟩ := h
  refine ⟨_, _, a, b.port p, ?_, L.ten.port q D, ?_⟩
  · rwa [rk_port_one p (by rwa [← j.mass_eq]) (by rwa [← j.mass_eq])]
  · rw [defect, emb_port, ← port_rect, ← L.ten.port_inf,
      rk_port_one _ (by simp [r, c]) (by simp [r', c']),
      rk_port_one q (by rwa [← j.mass_eq]) (by rwa [← j.mass_eq])]

    rw [rk_port_one _ (by rw [← j.mass_eq]; simp [r, c]) (by rw [← j.mass_eq]; simp [r', c'])]
    exact g

lemma Flickers.port (h : Flickers j P) :
    Flickers j (B.ten.port (p.tensor q) P) := by
  intro ε he
  obtain ⟨P', a, b⟩ := h ε he
  exact ⟨_, a.port p q r c r' c',
    by rwa [dist_port_one _ (by simp [r, c]) (by simp [r', c'])]⟩

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge
