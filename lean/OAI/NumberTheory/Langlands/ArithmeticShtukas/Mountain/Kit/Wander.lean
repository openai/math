module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Dispatch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Stipple

/-!
# Connectivity of valid kits

One can traverse all kits by edges (in either direction).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Kit

open Set

private lemma skirt {s t : Set ℕ} (hs : s.Infinite) (ht : t.Infinite) :
    ∃ p, (s \ p).Infinite ∧ (t \ p).Infinite ∧ p.Infinite := by
  let a := (Knapsack.halve s).1
  let b := (Knapsack.halve s).2
  obtain ⟨ha,hb,ua,ub,g⟩ := Knapsack.halve_spec hs
  have e : ((t \ a) ∪ (t \ b)).Infinite :=
    ht.mono fun i hi => by
      by_cases h : i ∈ a
      · exact Or.inr ⟨hi, disjoint_left.mp g h⟩
      exact Or.inl ⟨hi,h⟩
  rcases infinite_union.mp e with ta|tb
  · exact ⟨a,hb.mono (fun _ m => ⟨ub m, disjoint_left.mp g.symm m⟩),ta,ha⟩
  exact ⟨b,ha.mono (fun _ m => ⟨ua m, disjoint_left.mp g m⟩),tb,hb⟩

private lemma usable {k : Kit} (u : k.Fits) : Stipple.Usable k.rolesSeed k.rolesTest :=
  ⟨u.rolesSeed,u.rolesTest,u.roles_disjoint,u.roles_room⟩

private def label (k : Kit) (a b : Set ℕ) : Kit := {k with rolesSeed := a, rolesTest := b}

private lemma relabel {k : Kit} (u : k.Fits) {a b} (h : Stipple.Usable a b) :
    (label k a b).Fits :=
  ⟨h.left,h.right,h.disjoint,h.spare,u.seed,u.test,u.disjoint,u.room⟩

variable (P : Kit → Prop)
    (step : ∀ ⦃k j : Kit⦄, k.Edge j →
      k.seed = j.seed ∨ k.rolesSeed = j.rolesSeed → (P k ↔ P j))
include step

private lemma labels {k j : Kit} (u : k.Fits) (v : j.Fits) :
    P k ↔ P (label k j.rolesSeed j.rolesTest) := by
  refine Stipple.connected (fun a b => P (label k a b)) ?_ (usable u) (usable v)
  intro a b c d ha hc ac bd
  exact step ⟨relabel u ha, relabel u hc, ac, subset_rfl,
    ha.right.mono (subset_inter subset_rfl bd)⟩ (Or.inl rfl)

private def base (k : Kit) (s t : Set ℕ) : Kit :=
  {k with seed := .mk s, test := .mk t}

omit step in
private lemma base_fit {k : Kit} (u : k.Fits) {s t : Set ℕ}
    (hs : s.Infinite) (ht : t.Infinite) (d : Disjoint s t) (r : (s ∪ t)ᶜ.Nonempty) :
    (base k s t).Fits :=
  ⟨u.rolesSeed,u.rolesTest,u.roles_disjoint,u.roles_room,hs,ht,d,r⟩

private lemma lanes_one {k : Kit} (u : k.Fits) {p : Set ℕ}
    (a : (k.seed.lanes \ p).Infinite) (hp : p.Infinite) :
    P k ↔ P (base k pᶜ (Knapsack.halve p).1) := by
  obtain ⟨hl,hr,sl,sr,d⟩ := Knapsack.halve_spec hp
  obtain ⟨i,h⟩ := hr.nonempty
  have ready {s} (hs : s.Infinite) (sp : s ⊆ pᶜ) : (base k s (Knapsack.halve p).1).Fits :=
    base_fit u hs hl (disjoint_left.mpr fun _ x y => sp x (sl y)) ⟨i,fun e =>
      e.elim (fun e => sp e (sr h)) (disjoint_left.mp d.symm h)⟩
  have m := ready a (fun _ h => h.2)
  have v := ready (s := pᶜ) (a.mono (fun _ h => h.2)) subset_rfl
  have g := u.rolesTest.mono (subset_inter subset_rfl subset_rfl)
  exact (step ⟨m, u, subset_rfl, sdiff_subset, g⟩ (Or.inr rfl)).symm.trans
    (step ⟨m, v, subset_rfl, (fun _ h => h.2), g⟩ (Or.inr rfl))

lemma wander {k j : Kit} (u : k.Fits) (v : j.Fits) : P k ↔ P j := by
  obtain ⟨_,a,b,h⟩ := skirt u.seed v.seed
  exact ((labels P step u v).trans
    (lanes_one P step (relabel u (usable v)) a h)).trans (lanes_one P step v b h).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Kit
