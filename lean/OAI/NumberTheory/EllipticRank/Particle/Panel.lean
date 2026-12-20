module
public import OAI.NumberTheory.EllipticRank.Particle.Certificate
public import OAI.NumberTheory.EllipticRank.Particle.Design

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

namespace Game

variable (g : Game)

abbrev Panel := g.V → g.Tape

def sight (y : g.Panel) (t : ℕ) (b : g.S) (u : g.V) : g.Lots :=
  fun i => y (g.line b u i) t i

def exhibit (y : g.Panel) (t : ℕ) (b : g.S) (u : g.V) : g.Plan :=
  joint (g.sight y t b u)

abbrev through (v : g.V) (i) (b) := (g.visit b i).symm v

@[simp] theorem line_through v i b :
    g.line b (g.through v i b) i = v := g.ray_at ..

theorem install {H B} (can : g.Can B H)
    {K : Type} [Fintype K] (F : ℕ → g.S → g.V → K → g.Row → ℝ)
    (y : g.Panel) (v : g.V) (hv : y v = g.x) :
    ∃ z : g.Panel, (∀ u, u ≠ v → z u = y u) ∧
      g.Cert B ((Fintype.card g.S * Fintype.card K + 1)*H) (z v) ∧
      ∀ t, t < g.R → ∀ b u k,
        (g.exhibit z t b u).eval (F t b u k) =
        (g.exhibit y t b u).eval (F t b u k) := by
  obtain ⟨x,c,e⟩ := can (fun bk : g.S × K => fun t i c =>
    let u := g.through v i bk.1
    (g.exhibit y t bk.1 u).eval
      (fun a => (F t bk.1 u bk.2) (Function.update a i c)))

  let z := Function.update y v x
  have zv : z v = x := Function.update_self ..
  have off u (h : u ≠ v) : z u = y u := Function.update_of_ne h ..
  refine ⟨z,off,by rw [zv, ← Fintype.card_prod]; exact c,?_⟩
  intro t ht b u k
  unfold exhibit
  by_cases h : ∀ i, g.line b u i ≠ v
  · have : g.sight z t b u = g.sight y t b u := by
      funext i; unfold sight; rw [off _ (h i)]
    rw [this]
  push Not at h
  obtain ⟨i,h⟩ := h
  have huo : u = g.through v i b :=
    (g.visit b i).injective (h.trans (g.line_through ..).symm)
  have hxy j (hne : j ≠ i) : g.sight z t b u j = g.sight y t b u j := by
    unfold sight
    rw [off _ (fun hh => hne (g.line_inj b u (hh.trans h.symm)))]
  rw [resample _ _ i hxy]
  conv => rhs; rw [resample _ (g.sight y t b u) i (fun _ _ => rfl)]
  have hzx : g.sight z t b u i = x t i := by rw [sight,h,zv]
  have hyx : g.sight y t b u i = g.x t i := by rw [sight,h,hv]
  rw [hzx,hyx,huo]
  exact e t ht i (b,k)

/-- Error in conditional attack probability at vertex on slope. -/
def err (y : g.Panel) t v i b c :=
  g.Q (g.sight y t b (g.through v i b)) i c - g.q t i c

def cross (y : g.Panel) t v i b d :=
  (y v t i).eval (fun c => g.err y t v i b c * g.err y t v i d c)

theorem cross_comm (y : g.Panel) t v i b d :
    g.cross y t v i b d = g.cross y t v i d b :=
  (y v t i).congr (fun _ _ => mul_comm ..)

def polar (y : g.Panel) t (b : g.S) (u : g.V) (i : g.I) (d : g.S) (a : g.Row) :=
  (g.hit i a - g.q t i (a i)) * g.err y t (g.line b u i) i d (a i)

theorem eval_polar (y : g.Panel) t v i b d :
    (g.exhibit y t b (g.through v i b)).eval (g.polar y t b (g.through v i b) i d) =
      g.cross y t v i b d := by
  unfold exhibit polar
  rw [resample _ (g.sight y _ _ _) i (fun _ _ => rfl)]
  have : g.sight y t b (g.through v i b) i = y v t i := by rw [sight,line_through]
  simp only [this,Function.update_self,line_through,eval_mul_right,
    FMeasure.eval_sub,FProb.eval_const]
  rfl

def Diagonal (y : g.Panel) :=
  ∀ t, t < g.R → ∀ v i b d, b ≠ d → g.cross y t v i b d = 0

theorem polar_step (y z : g.Panel) (p : g.V)
    (off : ∀ v, v ≠ p → z v = y v)
    (diag : g.Diagonal y)
    (keep : ∀ t, t < g.R → ∀ b u i d,
      (g.exhibit z t b u).eval (g.polar y t b u i d) =
        (g.exhibit y t b u).eval (g.polar y t b u i d)) :
    g.Diagonal z := by
  intro t ht v i
  have one (b d) (ne : b ≠ d) (h : ∀ j, j ≠ i → g.ray v i d j ≠ p) :
      g.cross z t v i b d = 0 := by
    have e : g.err z t v i d = g.err y t v i d := by
      unfold err
      rw [g.eq_Q _ (g.sight y t d (g.through v i d)) i]
      intro j hj
      unfold sight
      rw [off (g.line d (g.through v i d) j) (h j hj)]
    have e' : g.polar z t b (g.through v i b) i d = g.polar y t b (g.through v i b) i d := by
      unfold polar; rw [line_through,e]
    rw [← eval_polar,e',keep _ ht, eval_polar]
    exact diag t ht v i b d ne
  intro b d ne
  by_cases h : ∀ j, j ≠ i → g.ray v i d j ≠ p
  · exact one b d ne h
  push Not at h
  obtain ⟨j,_,h⟩ := h
  rw [cross_comm]
  refine one d b ne.symm (fun k kn hk => kn (g.ray_inj v i b ?_))
  rw [g.incident v i ne (hk.trans h.symm),ray_at]

def vertexWidth (d H : ℕ) := (g.R^2 * (d + g.n*g.R^2) + 1)*H

def Tested {K : Type} (F : ℕ → K → g.Row → ℝ) (y : g.Panel) :=
  ∀ t, t < g.R → ∀ b u k,
    (g.exhibit y t b u).eval (F t k) = (g.dense t).eval (F t k)

/-- Coverage and exact line tests. -/
theorem panel {H B} (can : g.Can B H)
    {K : Type} [Fintype K] (F : ℕ → K → g.Row → ℝ) :
    ∃ y : g.Panel,
      g.Diagonal y ∧ g.Tested F y ∧
      ∀ v, g.Cert B (g.vertexWidth (Fintype.card K) H) (y v) := by
  let cert := g.Cert B (g.vertexWidth (Fintype.card K) H)
  suffices ∀ s : Finset g.V, ∃ y : g.Panel,
      g.Diagonal y ∧ g.Tested F y ∧
      (∀ v ∈ s, cert (y v)) ∧ (∀ v ∉ s, y v = g.x) from
    let ⟨_,d,t,c,_⟩ := this univ
    ⟨_,d,t,fun v => c v (mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => g.x, ?_,fun _ _ _ _ _ => rfl,by simp,fun _ _ => rfl⟩
    intro t ht v i b d ne
    unfold cross
    unfold err sight q; simp
  | @insert p s hp ih =>
    obtain ⟨y,diag,test,c,pre⟩ := ih
    obtain ⟨z,off,a,k⟩ := g.install can (fun t b u (j : K ⊕ g.I × g.S) =>
      j.elim (F t) (fun id => g.polar y t b u id.1 id.2)) y p (pre p hp)
    rw [Fintype.card_sum,Fintype.card_prod,card_S] at a
    refine ⟨z,g.polar_step y z p off diag
      (fun t ht b u i d => k t ht b u (.inr (i,d))),
      fun t ht b u j => (k t ht b u (.inl j)).trans (test t ht b u j), ?_,?_⟩
    · intro v hv
      obtain rfl|h := mem_insert.mp hv
      · exact a
      · rw [off _ (by rintro rfl; contradiction)]
        exact c v h
    · intro v hv
      simp only [mem_insert,not_or] at hv
      rw [off v hv.1,pre v hv.2]
