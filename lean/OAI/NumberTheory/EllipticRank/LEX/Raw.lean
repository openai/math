module

public import OAI.NumberTheory.EllipticRank.LEX.Mix
public import OAI.NumberTheory.RankCircuits.Flow.Motion

/-! Normalized raw chart prices. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

attribute [local instance] Kit.flow_laws

lemma Spot.rate_eq (p : E.Spot) : E.flow.e p.bundle * (E.D / E.Z) = p.e :=
  congrArg (· * _) (Kit.e_eq (E.kit.box p.st))

namespace Chart
variable (c : E.Chart) (v : E.Mode) (u : ℝ)
  {T X : Test (E.port v) E.Ω} {A : Type}

@[simp] lemma q_zero : c.q v u 0 = 0 := by
  simp [q]

lemma mono (h : T ≤ X) : c.q v u T ≤ c.q v u X :=
  div_le_div_of_nonneg_right
    (c.ctx.Q_mono _ _ (Test.pull_mono (Test.dil_mono _ E.D_pos.le h) _)) E.Z_pos.le

lemma dil (T : Exact E.Ω) {r : ℝ} (h : 0 ≤ r) :
    c.q none (r*u) (T.dil r) = r * c.q none u T := by
  rw [q, q, mul_div_assoc', ← Kit.cold_scale _ _ _ h]
  rw [← Test.dil]
  simp only [Test.pull_dil, Test.dil_dil, mul_comm E.D r,
    mul_left_comm E.D r]
  rfl

lemma stitch {Y : Exact E.Ω} (b) (h : X.Stitch Y T) :
    c.q v (u+b) T ≤ c.q v u X + c.q none b Y := by
  unfold q; rw [mul_add, ← add_div]
  exact div_le_div_of_nonneg_right
    (Kit.Q_stitch c.ctx v ((h.dil E.D_pos.le).pull _) _ _) E.Z_pos.le

def e (f : E.Ω → A) := c.ctx.ent (f ∘ c.emb) * (E.D / E.Z)

lemma convex (f : E.Ω → A) (T) :
    ConvexOn ℝ Set.univ (fun d => c.q v u (T + .exact d f)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ p s hp hs h
  obtain rfl := eq_sub_of_add_eq h
  unfold q
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ E.Z_pos.le
  let a : c.ctx.I → ℝ := fun _ => E.D * u
  simp only [Test.add_dil, Test.add_pull, Test.exact_dil, Test.exact_pull,
    mul_add E.D, mul_left_comm E.D (1-s), mul_left_comm E.D s]
  change c.ctx.Q v a _ ≤ _
  conv_lhs => rw [show a = (1-s) • a + s • a by rw [← add_smul, sub_add_cancel, one_smul]]
  exact Kit.Q_mix c.ctx v ⟨hs,sub_nonneg.mp hp⟩ (.add (.refl _)
    (.read (.exact _) _ _ _)) _ _

lemma cap (f : E.Ω → A) (T) {d} (h : u ≤ d) :
    c.q v u (T + .exact d f) ≤ c.q v u T + (d-u) * c.e f := by
  let x := E.D * d - E.D * u
  unfold q e
  rw [show (d-u) * (_ * _) = (x * c.ctx.ent (f ∘ c.emb)) / E.Z by dsimp [x]; ring, ← add_div]
  simp only [Test.add_dil, Test.add_pull, Test.exact_dil, Test.exact_pull]
  apply div_le_div_of_nonneg_right _ E.Z_pos.le
  apply c.ctx.Q_add_le _ _ _ le_rfl (sub_nonneg.mpr (mul_le_mul_of_nonneg_left h E.D_pos.le))
  rw [Test.exact_shift, show E.D*d + -x = E.D*u by dsimp [x]; ring]
  exact (c.ctx.le_reveals (fun _ => le_rfl) (by simp)).trans Test.snd_le

lemma saturated (f : E.Ω → A) (T) {d z r} (h : u < d) (hz : d ≤ z) (cap : c.e f ≤ r)
    (sat : c.q v u T + (d-u)*r ≤ c.q v u (T + .exact d f)) :
    c.q v u (T + .exact z f) = c.q v u T + (z-u)*r := by
  refine le_antisymm ((c.cap _ _ _ _ (h.le.trans hz)).trans (by
    gcongr; exact sub_nonneg.mpr (h.le.trans hz))) ?_
  rcases hz.eq_or_lt with rfl | lt
  · exact sat
  have i := (c.convex v u f T).slope_mono_adjacent trivial trivial h lt
  have j : r ≤ (c.q v u (T + .exact d f) - c.q v u (T + .exact u f)) / (d-u) := by
    apply (le_div_iff₀ (sub_pos.mpr h)).mpr
    linarith only [sat, c.cap v u f T le_rfl]
  have k := (le_div_iff₀ (sub_pos.mpr lt)).mp (j.trans i)
  linarith only [sat, k]

/-- At varying starts, evaluated after charging the forward shifts. -/
def atQ (s : E.Spot → ℝ) (T : Test (E.port v) E.Ω) : ℝ :=
  c.ctx.Q v (fun i => E.D * s i.val) ((T.dil E.D).pull c.emb) / E.Z

@[simp] lemma atQ_const (T) : c.atQ v (fun _ => u) T = c.q v u T := rfl

lemma ready (T) {s : E.Spot → ℝ} (h : ∀ p ∈ c, u ≤ s p) :
    c.q v u (T + ∑ p ∈ c, Test.exact (s p) p.sym) =
      c.atQ v s T + ∑ p ∈ c, (s p - u) * p.e := by
  have reveals :
      ∑ p ∈ c, Test.exact (E.D * s p) (p.sym ∘ c.emb) =
      c.ctx.reveals (P := E.port v) (fun i => E.D * s i.val) := by
    rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show p.val.sym ∘ c.emb = c.ctx.sym p from funext (Chart.emb_at p.2)]
    rfl
  simp only [q, Test.add_dil, Test.sum_dil, Test.exact_dil,
    Test.add_pull, Test.sum_pull, Test.exact_pull, reveals]
  have l : (fun _ : c.ctx.I => E.D*u) ≤ (fun i => E.D*s i.val) :=
    fun i => mul_le_mul_of_nonneg_left (h _ i.2) E.D_pos.le
  rw [Kit.ready c.ctx v l, add_div,
    Finset.sum_div, ← Finset.sum_attach c]
  unfold atQ
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← i.val.rate_eq]
  change (_ * E.flow.e i.val.bundle) / _ = _
  ring

lemma single_price (p : E.Spot) {d} (h : u ≤ d) :
    q {p} v u (.exact d p.sym) = (d-u) * p.e := by
  simpa using ready {p} v u 0 (s := fun _ => d) (fun _ _ => h)

end Chart
end Env
end OAI.NumberTheory.EllipticRank.LEX
