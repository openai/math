module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Reach

/-!
# Connectors persist under plate transformations
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open scoped Ac

variable {O : Arith} {I : O.B → Type} {x y : Run I}
variable {h : Hub O} {H : h.R.G} {s : Tile.Sheet h.F I H}
variable {A B : O.B}

namespace Reach

variable (hs : Reach x h @s)
include hs

theorem sends (f : Mor A B) (i : I A) (j : I B)
    (a : x.W.map f (x.seed i) ≤ x.seed j) :
    (Tile.plates h.F H).map f (s i) ≤ s j := by
  induction hs with
  | start => exact a
  | annex _ C ih => exact (Tile.regular_annex _ _ C).sends f ih
  | back _ _ hf _ ih => exact (Tile.regular_back _ hf).sends f ih
  | send _ _ hf _ ih => exact (Tile.regular_send _ hf).sends f ih
  | merge _ _ ih jh =>
    rw [Tile.map_merge]
    exact Tile.merge_mono _ ih jh
  | limit L _ ht ih => exact L.mono (L.map f (ht i)) (ht j) ih

theorem le {i j : I A} (a : x.seed i ≤ x.seed j) : s i ≤ s j := by
  simpa using hs.sends (aid A) i j (by simpa using a)

theorem cyl (B : O.B) (i : I A) (j : I (A ⊗ₒ B))
    (a : x.W.ten.cyl B (x.seed i) = x.seed j) :
    (Tile.ten h.F H).cyl B (s i) = s j := by
  induction hs with
  | start => exact a
  | annex _ C ih =>
    rw [← (Tile.regular_annex _ _ C).cyl, ih]
  | back _ _ hf _ ih =>
    rw [← (Tile.regular_back _ hf).cyl, ih]
  | send _ _ hf _ ih =>
    rw [← (Tile.regular_send _ hf).cyl, ih]
  | merge _ _ ih jh => rw [Tile.cyl_merge, ih, jh]
  | limit L _ ht ih => exact L.eq (L.cyl B (ht i)) (ht j) ih

theorem lcyl (B : O.B) (i : I A) (j : I (B ⊗ₒ A))
    (a : x.W.ten.lcyl B (x.seed i) = x.seed j) :
    (Tile.ten h.F H).lcyl B (s i) = s j := by
  induction hs with
  | start => exact a
  | annex _ C ih =>
    rw [← (Tile.regular_annex _ _ C).lcyl, ih]
  | back _ _ hf _ ih =>
    rw [← (Tile.regular_back _ hf).lcyl, ih]
  | send _ _ hf _ ih =>
    rw [← (Tile.regular_send _ hf).lcyl, ih]
  | merge _ _ ih jh => rw [Tile.lcyl_merge, ih, jh]
  | limit L _ ht ih => exact L.eq (L.lcyl B (ht i)) (ht j) ih

theorem old (p : Arith.Bundle.Cut A) (i : I A)
    (a : x.old x.gen A p = x.seed i) : h.old H A p = s i := by
  induction hs with
  | start => exact a
  | annex _ _ ih =>
    dsimp only
    rw [← ih]
    exact ((Tile.regular_annex ..).castIn _).symm
  | back _ _ hf _ ih =>
    dsimp only
    rw [← ih]
    exact ((Tile.regular_back _ hf).castIn _).symm
  | send _ _ hf _ ih =>
    dsimp only
    rw [← ih]
    exact ((Tile.regular_send _ hf).castIn _).symm
  | merge _ _ ih jh =>
    dsimp only
    rw [← ih, ← jh]
    exact (Tile.merge_castIn ..).symm
  | limit L _ ht ih => exact L.eq (L.old A p) (ht i) ih

variable {i j m n : I A}
variable (a : x.seed i ⊓ x.seed j = x.seed m) (b : x.seed i ⊔ x.seed j = x.seed n)
include a b

private theorem diamond_iff : s i ⊓ s j = s m ↔ s i ⊔ s j = s n := by
  have p : x.plan i + x.plan j = x.plan n + x.plan m := by
    unfold Run.plan
    rw [← a, ← b, rk_sup_add_rk_inf]
  have r : rk (s i ⊔ s j) + rk (s i ⊓ s j) = rk (s n) + rk (s m) := by
    rw [rk_sup_add_rk_inf, hs.good.rank, hs.good.rank, hs.good.rank, hs.good.rank,
      ← mul_add, ← mul_add, p]
  have hm : s m ≤ s i ⊓ s j := le_inf (hs.le (a.ge.trans inf_le_left)) (hs.le (a.ge.trans inf_le_right))
  have hn : s i ⊔ s j ≤ s n := sup_le (hs.le (le_sup_left.trans b.le)) (hs.le (le_sup_right.trans b.le))
  constructor <;> intro e <;> rw [e] at r
  · exact hn.eq_or_lt.resolve_right (fun h => (rk_strictMono h).ne (add_right_cancel r))
  · symm
    exact hm.eq_or_lt.resolve_right (fun h => (rk_strictMono h).ne (add_left_cancel r).symm)

theorem diamond : s i ⊓ s j = s m ∧ s i ⊔ s j = s n := by
  induction hs with
  | start => exact ⟨a, b⟩
  | annex _ _ ih =>
    dsimp only
    rw [← Tile.annex_inf, ← Tile.annex_sup, ih.1, ih.2]
    exact ⟨rfl, rfl⟩
  | back hs f hf hr ih =>
    rw [← (hs.back f hf hr).diamond_iff a b, and_self]
    dsimp only [Tile.back]
    rw [← Mor.pull_inf, ih.1]
  | send hs f hf hk ih =>
    rw [(hs.send f hf hk).diamond_iff a b, and_self]
    dsimp only [Tile.send]
    rw [← Mor.push_sup, ih.2]
  | merge _ _ ih jh =>
    dsimp only
    rw [← Tile.merge_inf, ← Tile.merge_sup, ih.1, jh.1, ih.2, jh.2]
    exact ⟨rfl, rfl⟩
  | limit L _ ht ih =>
    exact ⟨L.eq (L.inf (ht i) (ht j)) (ht m) (fun i => (ih i).1),
      L.eq (L.sup (ht i) (ht j)) (ht n) (fun i => (ih i).2)⟩

end Reach

theorem Run.To.continues (g : x.To y) : Continues x.seed y.seed where
  rank i := congrArg (fun r : Tile.Plan I => r i) g.plan_eq
  sends := g.sends
  diamond _ _ _ _ := g.diamond
  cyl := g.cyl
  lcyl := g.lcyl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
end

/-!
# Keeping seed diagrams on exit
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open Arith

variable {O : Arith} {I : O.B → Type}

namespace Exit

variable {x y : Run I} {k : Hub O} (t : Exit y k)

theorem continues : Continues y.seed t.seed where
  rank i := by rw [← t.e.rk_app, t.eq]
  sends f i j h := by rwa [← t.e.app_le_app, t.e.app_map, t.eq, t.eq]
  diamond i j m n a b := by
    constructor
    · apply t.e.injective
      rw [t.e.app_inf, t.eq, t.eq, t.eq, a]
    · apply t.e.injective
      rw [t.e.app_sup, t.eq, t.eq, t.eq, b]
  cyl _ i j h := by
    apply t.e.injective
    rw [t.e.app_cyl, t.eq, t.eq, h]
  lcyl _ i j h := by
    apply t.e.injective
    rw [t.e.app_lcyl, t.eq, t.eq, h]

theorem solves (g : x.To y) :
    Solves x.m x.H x.seed k.m t.seed where
  toContinues := g.continues.trans t.continues
  strong := k.strong
  clear i := by
    rw [Bundle.Clear, ← t.d, t.eq]
    exact y.valid.clear i
  old i p hp := by
    apply t.e.injective
    rw [t.old, t.eq]
    exact g.old p i hp

end Exit

theorem seedAPI_of_escapes
    (E : ∀ {O : Arith} [Full O] [Trimmed O], Resources O → Escapes (fun _ : Hub O => True)) :
    SeedAPI := by
  constructor
  intro O R _ _ _ _ h I m hm H s hs
  let x : Run I := { R := R, m := m, strong := hm, H := H, seed := s, valid := hs }
  obtain ⟨y, -, hy, k, ⟨t⟩⟩ := E h x trivial
  exact ⟨k.R, k.full, k.trim, k.m, t.seed, t.solves hy⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
