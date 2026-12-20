module

public import OAI.NumberTheory.EllipticRank.LEX.Canvas

/-! Construction of split keys. -/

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

variable {n : ℕ} {a : E.Key} {k : E.Kind} {f : E.Ω → E.Arg k} {s : Set E.Root}

namespace Levels

def embed (x : E.Levels n) : E.Ω
  | .root r => x.1 r
  | .key a =>
      if h : a.n < n then x.2 ⟨a.n,h⟩ a.kind a.name else Classical.ofNonempty

lemma left (x : E.Levels n) : levels n (embed x) = x := by
  refine Prod.ext rfl ?_
  funext i k name
  exact dite_eq_left i.isLt

lemma right (ω : E.Ω) (p : E.Spot) (h : p.level ≤ n) :
    p.sym (embed (levels n ω)) = p.sym ω := by
  cases p with
  | root => rfl
  | key a => exact dite_eq_left (show a.n < n from h)

end Levels

lemma Name.arg_inj {x y : E.Name n k} (h : (Key.mk n k x).arg = (Key.mk n k y).arg) :
    x = y := by
  apply (Name.equiv _ _).injective
  funext a
  have g := congrFun h (Levels.embed a)
  change Name.equiv _ _ x (levels _ _) = Name.equiv _ _ y (levels _ _) at g
  rwa [Levels.left] at g

lemma Uses.exists_key {c : E.Chart} (h : Uses c f) :
    ∃ n, ∃ name, (Key.mk n k name).arg = f := by
  let n := c.sup Spot.level
  refine ⟨n, (Name.equiv n k).symm (f ∘ Levels.embed), ?_⟩
  funext ω
  change Name.equiv n k ((Name.equiv n k).symm _) _ = f _
  rw [Equiv.apply_symm_apply]
  exact h fun p m => Levels.right _ _ (Finset.le_sup m)

lemma On.exists_first (h : On s f) (u : ∃ x y, f x ≠ f y) : ∃ n, ∃ name, First f n name := by
  classical
  obtain ⟨_, _, _, h⟩ := h
  have e := h.exists_key
  obtain ⟨name,e'⟩ := Nat.find_spec e
  exact ⟨_,name,u,e', fun _ _ t => Nat.find_min' e ⟨_,t⟩⟩

lemma First.split_eq {name} (h : First f n name) :
    E.split k f = (Key.mk n k name).pad := by
  have u : ∃ n, ∃ name, First f n name := ⟨_,_,h⟩
  unfold split
  rw [dite_eq_left u]
  suffices ∀ m name', First f m name' →
      (Key.mk m k name').pad = (Key.mk n k name).pad from
    this _ _ u.choose_spec.choose_spec
  intro m name' j
  obtain rfl : n = m := le_antisymm (h.2.2 _ _ j.2.1) (j.2.2 _ _ h.2.1)
  obtain rfl : name' = name := Name.arg_inj (j.2.1.trans h.2.1.symm)
  rfl

lemma split_of_const (c : ∀ x y, f x = f y) :
    E.split k f = fun _ => Classical.ofNonempty :=
  dite_eq_right (by rintro ⟨_,_,⟨x,y,n⟩,_⟩; exact n (c x y))

lemma On.key_canvas (h : On s a.arg) (leg : a.Legal) :
    ∀ᶠ c in Env.canvas s, Spot.key a ∈ c := by
  classical
  obtain ⟨c,g,w,t⟩ := h
  exact ((g.insert_key leg t).canvas w.insert_key).mono fun _ l =>
    l (Finset.mem_insert_self ..)

lemma On.pad (h : On s a.arg) (leg : a.Legal) : On s a.pad :=
  On.iff_canvas.mpr ((h.key_canvas leg).mono fun _ m => Uses.pad m)

/-- A splittable argument. -/
structure Enabled (k : E.Kind) (f : E.Ω → E.Arg k) : Prop where
  support : On Set.univ f
  legal (n name) : First f n name → (Key.mk n k name).Legal

lemma On.split (h : On s f) (e : Enabled k f) : On s (E.split k f) := by
  by_cases c : ∀ x y, f x = f y
  · rw [split_of_const c]; exact On.const _
  push Not at c
  obtain ⟨n, name, j⟩ := h.exists_first c
  rw [j.split_eq]
  exact On.pad (by rw [j.2.1]; exact h) (e.legal _ _ j)

lemma Enabled.key_charts (h : Enabled k f) {name} (j : First f n name) :
    ∀ᶠ c in E.charts, Spot.key ⟨n,k,name⟩ ∈ c := by
  rw [← canvas_univ]
  exact On.key_canvas (by rw [j.2.1]; exact h.support) (h.legal _ _ j)

end Env
end OAI.NumberTheory.EllipticRank.LEX
