module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Sleeve
import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Leg
import OAI.ArithmeticGeometry.Langlands.Viaduct.Loom.Anchor
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Column shadows

Collision identity: tests sharing a row and involving the edge and block-only
cuts in arbitrary finite meets are independent across blocks.

Use varying pins with approximating edges, not pinning the limiting edge.
Along these pins the tests are shadowed by varying low cuts on the block
alone, and thus the independence identity holds in the limit.
-/

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Coda

open NumberTheory.Langlands

open scoped Ac
open Badge

variable {W : Ac.{0}} [Tensor W] {B : WireSys W}

variable {L : WireSys W} {j : B.Emb L} {R D E : W}
open Filter Topology

/-- Light-edge probes with arbitrary unary (block-only) cuts. -/
public inductive Probe (p : Button B) (D : W) : B.pred (p.R ⊗ₒ D) → Prop
| block (x : B.pred D) : Probe p D (B.ten.lcyl p.R x)
| ray (q : Port p.C D) : Probe p D (B.ten.port ((Port.refl _).tensor q) p.P)
| inf {x y} (hx : Probe p D x) (hy : Probe p D y) : Probe p D (x ⊓ y)

structure Pin (j : B.Emb L) (R : W) where
  mr : B.mass R = 1
  w : L.pred R
  k : ℝ
  nn : 0 ≤ k
  cap : Capped j w k

namespace Pin
open Loom

variable (p : Pin j R) (x x' : B.pred (R ⊗ₒ D)) (y y' : L.pred D)

def δ : ℝ := defect j p.w p.k x y

include p in
lemma ml : L.mass R = 1 := by rw [← j.mass_eq, p.mr]

lemma sat : p.k * rk p.w ≤ 1 := by
  simpa [p.mr, L.rk_cyl] using p.cap (tUnit W) ⊤

lemma eq : p.δ x y = slack (L.ten.cyl D p.w) p.k (j x) (L.ten.lcyl R y) := by
  rw [δ, defect, slack, ink, L.rk_lcyl, p.ml, one_mul, j.rk_app,
    TensorPP.rect, inf_left_comm]

lemma port (q : Port D E) (d : B.mass D = 1) (e : B.mass E = 1) :
    p.δ (B.ten.port ((Port.refl R).tensor q) x) (L.ten.port q y) = p.δ x y := by
  have u : B.mass (R ⊗ₒ D) = 1 := by simp [p.mr, d]
  have v : B.mass (R ⊗ₒ E) = 1 := by simp [p.mr, e]
  rw [δ, defect, rk_port_one _ u v, rk_port_one q (by rwa [← j.mass_eq]) (by rwa [← j.mass_eq]),
    emb_port]
  have w := port_rect L (Port.refl R) q p.w y
  rw [L.ten.port_refl] at w
  rw [← w, ← L.ten.port_inf, rk_port_one _ (by rwa [← j.mass_eq]) (by rwa [← j.mass_eq])]
  rfl

variable [L.Independent]

lemma bounds : |rk x - rk y| ≤ p.δ x y := by
  rw [p.eq, ← j.rk_app x, ← show rk (L.ten.lcyl R y) = rk y by rw [L.rk_lcyl, p.ml, one_mul]]
  apply abs_sub_le_slack p.nn
  · rw [ink, inf_comm, j.rk_app]
    exact p.cap D x
  · rw [ink, ← TensorPP.rect, L.rk_rect, L.rk_lcyl, p.ml, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right p.sat (L.rk_nonneg _)

lemma nonneg : 0 ≤ p.δ x y := (abs_nonneg _).trans (p.bounds x y)

lemma sub : p.δ (x ⊓ x') (y ⊓ y') ≤ p.δ x y + p.δ x' y' := by
  refine (le_add_of_nonneg_left (p.nonneg (x ⊔ x') (y ⊔ y'))).trans ?_
  simp only [p.eq, j.app_sup, j.app_inf, ← L.ten.port_inr, L.ten.port_sup, L.ten.port_inf]
  exact slack_submod _ p.nn _ _ _ _

lemma exact_block (u : B.pred D) :
    p.δ (B.ten.lcyl R u) (j u) = 2 * (1 - p.k * rk p.w) * rk u := by
  rw [δ, defect, B.rk_lcyl, p.mr, j.app_lcyl]
  rw [inf_eq_right.mpr (show L.ten.rect p.w (j u) ≤ _ from inf_le_right),
    L.rk_rect, j.rk_app]
  ring

end Pin

open scoped RankMetric

def Casts (p : ℕ → Pin j R) (x : B.pred (R ⊗ₒ D)) (y : ℕ → L.pred D) : Prop :=
  ∃ z : ℕ → B.pred (R ⊗ₒ D), Tendsto z atTop (𝓝 x) ∧
    Tendsto (fun n => (p n).δ (z n) (y n)) atTop (𝓝 0)

namespace Casts

variable {p : ℕ → Pin j R} {x x' : B.pred (R ⊗ₒ D)} {y y' : ℕ → L.pred D}

lemma port (h : Casts p x y) (q : Port D E) (d : B.mass D = 1) (e : B.mass E = 1) :
    Casts p (B.ten.port ((Port.refl R).tensor q) x) (fun n => L.ten.port q (y n)) := by
  obtain ⟨z, u, v⟩ := h
  have i : Isometry (B.ten.port ((Port.refl R).tensor q)) :=
    isometry_iff_dist_eq.mpr (dist_port_one _ (by simp [(p 0).mr, d]) (by simp [(p 0).mr, e]))
  exact ⟨_, (i.continuous.tendsto _).comp u, v.congr (fun n => ((p n).port _ _ q d e).symm)⟩

variable [L.Independent]

lemma inf (h : Casts p x y) (h' : Casts p x' y') : Casts p (x ⊓ x') (fun n => y n ⊓ y' n) := by
  obtain ⟨_, u, v⟩ := h
  obtain ⟨_, u', v'⟩ := h'
  exact ⟨_, u.inf_nhds u', squeeze_zero (fun n => (p n).nonneg _ _) (fun n => (p n).sub ..)
    (zero_add (0 : ℝ) ▸ v.add v')⟩

lemma shadow (h : Casts p x y) :
    Tendsto (fun n => rk (y n)) atTop (𝓝 (rk x)) := by
  obtain ⟨_, u, v⟩ := h
  exact ((continuous_rk.tendsto _).comp u).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (p n).bounds _ _) v)

end Casts

variable [L.Independent] {b : Button B}

def Shrinks (p : ℕ → Pin j R) : Prop := Tendsto (fun n => 1 - (p n).k * rk (p n).w) atTop (𝓝 0)

lemma flicker (h : Flickers j b.P) : ∃ p : ℕ → Pin j b.R, Shrinks p ∧ ∃ y, Casts p b.P y := by
  obtain ⟨u, -, upos, t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose p z y h₁ h₂ h₃ using show ∀ n, ∃ (p : Pin j b.R), ∃ z y, 1 - p.k * rk p.w ≤ u n ∧
      dist z b.P ≤ u n ∧ p.δ z y ≤ u n from fun n => by
    obtain ⟨z, ⟨w, k, c, d, e, y, f⟩, g⟩ := h _ (upos n)
    exact ⟨⟨b.massR, w, k, c, d⟩, z, y, sub_le_comm.mp e, g, f⟩
  exact ⟨p, squeeze_zero (fun n => sub_nonneg.mpr (p n).sat) h₁ t, y, z,
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) h₂ t),
    squeeze_zero (fun n => (p n).nonneg _ _) h₃ t⟩

lemma Probe.casts (d : B.mass D = 1) {p : ℕ → Pin j b.R} (s : Shrinks p) (k : ∃ y, Casts p b.P y)
    {x} (h : Probe b D x) : ∃ y, Casts p x y := by
  induction h with
  | block u =>
    refine ⟨fun _ => j u, _, tendsto_const_nhds, ?_⟩
    unfold Shrinks at s
    simpa only [Pin.exact_block, mul_zero, zero_mul] using (s.const_mul 2).mul_const (rk u)
  | ray q =>
    obtain ⟨_, hy⟩ := k
    exact ⟨_, hy.port q b.massC d⟩
  | inf _ _ ih jh =>
    obtain ⟨_, u⟩ := ih
    obtain ⟨_, v⟩ := jh
    exact ⟨_, u.inf v⟩

/-- Row collision identity. -/
public theorem Probe.collision (h : Flickers j b.P) (d : B.mass D = 1) (e : B.mass E = 1)
    {x x'} (hx : Probe b D x) (hx' : Probe b E x') :
    rk (B.ten.port ((Port.refl b.R).tensor (.inl D E)) x ⊓
      B.ten.port ((Port.refl b.R).tensor (.inr D E)) x') = rk x * rk x' := by
  obtain ⟨p, s, k⟩ := flicker h
  obtain ⟨_, u⟩ := hx.casts d s k
  obtain ⟨_, v⟩ := hx'.casts e s k
  have m : B.mass (D ⊗ₒ E) = 1 := by simp [d, e]
  apply tendsto_nhds_unique ((u.port (.inl D E) d m).inf (v.port (.inr D E) e m)).shadow
  refine (u.shadow.mul v.shadow).congr fun n => ?_
  rw [L.ten.port_inl, L.ten.port_inr, ← TensorPP.rect, L.rk_rect]

end OAI.ArithmeticGeometry.Langlands.Viaduct.Coda
