module

public import OAI.NumberTheory.Langlands.GenerationGraph
public import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.SbDist
import OAI.NumberTheory.Langlands.PreRange

/-! # Recipes for arrow transport

A recipe presents an arrow on wires by PP approximations to its graph.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac

variable {C D E : Ac.{0}}

/-- Sequential recipe for an arrow. -/
structure Recipe (X Y : C) where
  α : ℕ → C
  β : ℕ → C
  cond (i : ℕ) : Mor (bip X Y) (α i)
  sub (i : ℕ) : Mor (β i) (α i)

variable [Abel D] [Measured D] [Abel E] [Measured E]
  {X Y : C} {F : AF C D} {G : AF C E}
  {r : Recipe X Y} {f : Mor (F X) (F Y)} {g : Mor (G X) (G Y)}

namespace Recipe

open Filter Topology

@[expose] def error (r : Recipe X Y) (F : AF C D)
    (f : Mor (F X) (F Y)) (i : ℕ) : ℝ :=
  (len D).sbDist (F.preRange (r.cond i) (r.sub i)) (F.graphSb f)

@[expose] def Takes (r : Recipe X Y) (F : AF C D)
    (f : Mor (F X) (F Y)) : Prop :=
  Tendsto (r.error F f) atTop (𝓝 0)

theorem Takes.approx (h : r.Takes F f) : F.Approximable (F.graphSb f) := by
  intro ε hε
  obtain ⟨i, hi⟩ := (h.eventually (gt_mem_nhds hε)).exists
  exact ⟨_, _, r.cond i, r.sub i, hi⟩

theorem takes_iff : r.Takes F f ↔ Tendsto
    (fun i => F.preRange (r.cond i) (r.sub i)) atTop (𝓝 (F.graphSb f)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Sb.dist_eq]
  rfl

theorem Takes.unique {f' : Mor (F X) (F Y)} (h : r.Takes F f) (h' : r.Takes F f') : f = f' :=
  F.graphSb_inj.mp (tendsto_nhds_unique (takes_iff.mp h) (takes_iff.mp h'))

theorem exists_recipe (h : F.Approximable (F.graphSb f)) : ∃ r : Recipe X Y, r.Takes F f := by
  obtain ⟨ε, -, hε, hl⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose β α a b h using fun i => h (ε i) (hε i)
  let r : Recipe X Y := ⟨α, β, a, b⟩
  refine ⟨r, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun i => ?_) (fun i => (h i).le)⟩
  exact (len D).sbDist_nonneg _ _

private theorem iso_sbDist {U V : D} (e : IsoA U V) (p q : Sb U) :
    (len D).sbDist (e.hom.push p) (e.hom.push q) = (len D).sbDist p q := by
  refine le_antisymm ((len D).sbDist_push ..) ?_
  have h := (len D).sbDist_push e.inv (e.hom.push p) (e.hom.push q)
  rw [← Mor.seq_push, ← Mor.seq_push, IsoA.hom_inv] at h
  simpa using h

variable {u : AF D E}

private theorem tr (r : Recipe X Y) {s : ℝ} (hu : u.Scales s) (e : AI (F.seq u) G)
    (comm : u.map f ≫ₐ (e.app Y).hom = (e.app X).hom ≫ₐ g) :
    r.error G g = fun i => s * r.error F f i := by
  funext i
  have hp : (e.app (bip X Y)).hom.push (u.sub (F.preRange (r.cond i) (r.sub i))) =
      G.preRange (r.cond i) (r.sub i) := by
    rw [hu.exact.sub_preRange]
    refine le_antisymm (Mor.sends_iff_push.mp (e.hom.sends_preRange _ _)) ?_
    rw [(e.app _).push_eq_pull]
    exact e.inv.sends_preRange _ _
  rw [error, error, ← hp, ← AF.transport_graphSb hu.exact e comm,
      iso_sbDist, hu.sbDist_mul]

theorem Takes.forward {s : ℝ} (h : r.Takes F f) (hu : u.Scales s) (e : AI (F.seq u) G)
    (comm : u.map f ≫ₐ (e.app Y).hom = (e.app X).hom ≫ₐ g) : r.Takes G g := by
  unfold Takes at *
  rw [tr _ hu e comm]
  simpa only [mul_zero] using h.const_mul s

theorem Takes.reflect (h : r.Takes G g) (hu : u.Scales 1) (e : AI (F.seq u) G)
    (comm : u.map f ≫ₐ (e.app Y).hom = (e.app X).hom ≫ₐ g) : r.Takes F f := by
  simpa only [Takes, tr _ hu e comm, one_mul] using h

end Recipe
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
