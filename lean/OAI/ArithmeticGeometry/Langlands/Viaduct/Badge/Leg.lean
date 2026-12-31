module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Sleeve
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.Port.TensorLaws

/-!
# Placement in one grid
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open NumberTheory.Langlands

open scoped Ac
open Filter

variable {W : Ac.{0}} [Tensor W]

open Grid

variable {X Y X' Y' : W} {B L : WireSys W}

lemma rk_port_one (p : Port X Y) (mx : B.mass X = 1) (my : B.mass Y = 1)
    (a : B.pred X) : rk (B.ten.port p a) = rk a := by
  cases p with
  | mk Z f =>
    have mz := (B.mass_iso f).trans my
    rw [B.mass_tensor, mx, one_mul] at mz
    rw [B.ten.port_mk, B.rk_map_hom, B.rk_cyl, mz, mul_one]

lemma dist_port_one (p : Port X Y) (mx : B.mass X = 1) (my : B.mass Y = 1)
    (a b : B.pred X) : dist (B.ten.port p a) (B.ten.port p b) = dist a b := by
  cases p with
  | mk Z f =>
    have mz := (B.mass_iso f).trans my
    rw [B.mass_tensor, mx, one_mul] at mz
    rw [B.ten.port_mk, B.ten.port_mk, B.dist_map_hom, B.dist_cyl, mz, mul_one]

lemma emb_port (j : B.Emb L) (p : Port X Y) (a : B.pred X) :
    j (B.ten.port p a) = L.ten.port p (j a) := by
  cases p; rw [B.ten.port_mk, L.ten.port_mk, j.app_map, j.app_cyl]

variable (B)

lemma port_cyl (p : Port X X') (q : Port Y Y') (a : B.pred X) :
    B.ten.port (p.tensor q) (B.ten.cyl Y a) = B.ten.cyl Y' (B.ten.port p a) := by
  rw [← B.ten.port_inl, ← B.ten.port_trans, Port.inl_trans_tensor, B.ten.port_trans,
    B.ten.port_inl]

lemma port_lcyl (p : Port X X') (q : Port Y Y') (a : B.pred Y) :
    B.ten.port (p.tensor q) (B.ten.lcyl X a) = B.ten.lcyl X' (B.ten.port q a) := by
  rw [← B.ten.port_inr, ← B.ten.port_trans, Port.inr_trans_tensor, B.ten.port_trans,
    B.ten.port_inr]

lemma port_rect (p : Port X X') (q : Port Y Y') (a : B.pred X) (b : B.pred Y) :
    B.ten.port (p.tensor q) (B.ten.rect a b) =
      B.ten.rect (B.ten.port p a) (B.ten.port q b) := by
  rw [TensorPP.rect, TensorPP.rect, B.ten.port_inf, port_cyl, port_lcyl]

lemma port_eval {α : Type} (p : Port X Y) (w : Expr α) (a : α → B.pred X) :
    B.ten.port p (w.eval a) = w.eval (fun i => B.ten.port p (a i)) := by
  induction w <;> simp [*]

variable {ι κ : Type} {R : ι → W} {C : κ → W} (P : ∀ i j, B.pred (R i ⊗ₒ C j))
  (u : Sleeve R X) (v : Sleeve C Y) (p : Port X X') (q : Port Y Y')

lemma port_grid (e : ι × κ) :
    B.ten.port (p.tensor q) (grid B P u v e) = grid B P (u.post p) (v.post q) e := by
  rw [grid, ← B.ten.port_trans, Port.tensor_trans_tensor]
  rfl

lemma rk_grid_post (mx : B.mass X = 1) (my : B.mass Y = 1)
    (mx' : B.mass X' = 1) (my' : B.mass Y' = 1) (w : Expr (ι × κ)) :
    rk (w.eval (grid B P (u.post p) (v.post q))) = rk (w.eval (grid B P u v)) := by
  rw [← rk_port_one (p.tensor q) (by simp [mx, my]) (by simp [mx', my']), port_eval]
  simp_rw [port_grid]

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge
