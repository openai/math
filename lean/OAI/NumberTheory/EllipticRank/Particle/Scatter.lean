module
public import OAI.NumberTheory.EllipticRank.Particle.Energy

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

namespace Game

variable (g : Game)

private def entry (i : g.I) (c : g.C) (a : g.Row) :=
  if a i = c then g.hit i a else 0

private theorem formula (s : Finset g.C) (P : g.Plan)
    (h : ∀ a ∈ P.supp, ∀ i, a i ∈ s)
    (w : g.Cost) :
    P.eval (g.incur w) =
      ∑ i, ∑ c ∈ s, P.eval (g.entry i c) * w i c := by
  have e : P.eval (g.incur w) =
      P.eval (fun a => ∑ i, ∑ c ∈ s, g.entry i c a * w i c) := by
    refine P.congr fun a ha => sum_congr rfl (fun i _ => ?_)
    simp [entry,h a ha]
  rw [e]
  simp only [FMeasure.eval_sum,eval_mul_right]

variable {K : Type} [Fintype K]

theorem scatter (F : K → g.Row → ℝ)
    (P : g.Plan) (s : Finset g.C)
    (h : ∀ a ∈ P.supp, ∀ i, a i ∈ s) :
    ∃ D : g.Plan,
      D.supp.card ≤ Fintype.card K + g.n*s.card + 1 ∧
      (∀ k, D.eval (F k) = P.eval (F k)) ∧
      ∀ w, D.eval (g.incur w) = P.eval (g.incur w) := by
  obtain ⟨D,sub,num,e⟩ := thin P (fun k : K ⊕ (g.I × s) =>
    k.elim F (fun p => g.entry p.1 p.2))
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_coe] at num

  refine ⟨D,num,fun k => e (.inl k),fun w => ?_⟩
  rw [g.formula s D (fun a ha => h a (sub ha)), g.formula s P h]
  exact sum_congr rfl fun i _ => sum_congr rfl fun c hc =>
    congrArg (· * w i c) (e (.inr (i,⟨c,hc⟩)))

def keys (y : g.Panel) (t : ℕ) : Finset g.C :=
  univ.biUnion fun vi : g.V × g.I => (y vi.1 t vi.2).supp

theorem keys_pool (y : g.Panel) t :
    ∀ a ∈ (g.pool y t).supp, ∀ i, a i ∈ g.keys y t := by
  refine on_supp _ fun f hf => ?_
  rw [eval_pool, ← (fair g.S).eval_zero]
  refine (fair g.S).congr fun b _ => ?_
  rw [← (fair g.V).eval_zero]
  refine (fair g.V).congr fun u _ => ?_
  rw [← (g.exhibit y t b u).eval_zero]
  exact (g.exhibit y t b u).congr fun a ha => hf a fun i => mem_biUnion.mpr
    ⟨(g.line b u i,i),mem_univ _, supported (g.sight y t b u) i a ha⟩

theorem card_keys {B N} {y : g.Panel} (h : ∀ v, g.Cert B N (y v))
    {t} (ht : t < g.R) :
    (g.keys y t).card ≤ (g.R^6*g.n)*N := by
  unfold n
  rw [← card_V, ← Fintype.card_prod, ← card_univ]
  exact card_biUnion_le_card_mul _ _ _ (fun vi _ => (h vi.1).1 _ ht vi.2)

omit [Fintype K] in
theorem tested_pool {F : ℕ → K → g.Row → ℝ} {y : g.Panel} (h : g.Tested F y)
    {t} (ht : t < g.R) (k) :
    (g.pool y t).eval (F t k) = (g.dense t).eval (F t k) := by
  rw [eval_pool]
  simp [h t ht]

def rowWidth (d H : ℕ) :=
  d + g.n*(g.R^6*g.n*g.vertexWidth d H) + 1

def docketWidth (d H : ℕ) :=
  g.R^6*g.vertexWidth d H + g.R*g.rowWidth d H

theorem present {B H} (can : g.Can B H) (F : ℕ → K → g.Row → ℝ) :
    ∃ D : ℕ → g.Plan,
      (∀ t, t < g.R → (D t).supp.card ≤ g.rowWidth (Fintype.card K) H) ∧
      (∀ t, t < g.R → ∀ k, (D t).eval (F t k) = (g.dense t).eval (F t k)) ∧
      ∃ d : Finset g.Row,
        d.card ≤ g.docketWidth (Fintype.card K) H ∧
        ∀ w, g.Box w → (∀ a ∈ d, g.Claim w a) →
          (1+g.e) * ∑ t ∈ range g.R, (D t).eval (g.rival w) ≤ g.R*B + g.n*g.M := by
  obtain ⟨y,diag,test,c⟩ := g.panel can F
  choose d sd low using fun v => (c v).2
  choose D size f e using fun t => g.scatter (F t) _ _ (g.keys_pool y t)
  have width t (ht : t < g.R) :
      (D t).supp.card ≤ g.rowWidth (Fintype.card K) H := by
    refine (size t).trans ?_
    unfold rowWidth
    gcongr
    exact g.card_keys c ht
  refine ⟨D,width,fun t ht k => (f t k).trans (g.tested_pool test ht k),
    univ.biUnion d ∪ (range g.R).biUnion (fun t => (D t).supp),?_,?_⟩
  · refine (card_union_le ..).trans (Nat.add_le_add ?_ ?_)
    · rw [← card_V, ← card_univ]
      exact card_biUnion_le_card_mul _ _ _ (fun v _ => sd v)
    · simpa using card_biUnion_le_card_mul _ _ _ (fun t ht => width t (mem_range.mp ht))
  intro w hw hd
  refine le_trans ?_ (g.exposure y diag hw (fun v =>
    low v w hw fun a ha => hd a
      (mem_union_left _ (mem_biUnion.mpr ⟨v,mem_univ _,ha⟩))))
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [← e, ← FMeasure.eval_mul]
  exact (D t).mono_on fun a ha => hd a
    (mem_union_right _ (mem_biUnion.mpr ⟨t,ht,ha⟩))
