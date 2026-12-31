module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Layout

/-!
# Pair PP rigidity

All unary wire and column predicates link in a PP bridge, from spike
hits in any layout and amplification in a donor layout.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Layout

open ED Script

variable {P V X Y : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
  [Division] [TorsionData]
variable [AddCommGroup X] [Module K0 X] [AddCommGroup Y] [Module K0 Y]
variable (F : Layout P V X)

def cash (p : Box) : Coin P V :=
  ⟨⟨false, embed p false, p true, none⟩, fun _ => by rintro ⟨⟩⟩

lemma cash_pole (p : Box) : (cash (P:=P) (V:=V) p).1.pole = embed p := by
  funext i; cases i <;> rfl

omit [Module K0 X] in
lemma cash_eq (p : Box) (s : ℝ) :
    F.lot s (cash p) = solo (F.wire (p + tile 0 (both s)) : Set X) := by
  change solo (F.W ((cash (V:=V) p).1.pad s) : Set X) = _
  have hp : (cash (P:=P) (V:=V) p).1.pad s = embed (p + tile 0 (both s)) := by
    rw [Block.pad, cash_pole]
    ext i
    simp [embed, tile, Poles.strip_eq]
  rw [hp]; rfl

/-- Increase a block's pole context. -/
def pay (ε : ℝ) (c : Coin P V) : Coin P V :=
  ⟨{ c.1 with p := c.1.p + Poles.strip ε, box := c.1.box + (ε, 0) }, c.2⟩

omit [Module K0 X] in
lemma lot_pay (ε s : ℝ) (c : Coin P V) :
    F.lot s (pay ε c) = F.lot (ε+s) c := by
  have h : (pay ε c).1.pad s = c.1.pad (ε+s) := by
    ext i
    by_cases hi : i = c.1.axis <;>
      simp [Block.pad_apply, Block.pole, pay, hi, map_add, add_assoc]
    simp [Poles.strip_eq]
  unfold lot token allowed
  rw [h]
  rfl

def cashQuery (p : Box) : Challenge P V :=
  Query.atom K0 _ (cash p)

def addNoise (q : Challenge P V) : Noise → Challenge P V
  | [] => q
  | p::L => Query.add (cashQuery p) (addNoise q L)

def prepaid (q : Challenge P V) (ε : ℝ) : Challenge P V :=
  { q with block := fun i => pay ε (q.block i) }

lemma prepaid_run (q : Challenge P V) (ε s : ℝ) :
    (prepaid q ε).run (F.lot s) = q.run (F.lot (ε+s)) := by
  change q.run (fun b => F.lot s (pay ε b)) = _
  exact congrArg _ (funext (F.lot_pay ε s))

variable {F} {a : Carpet K0 X} {h : V → ℝ} {f : ℝ}

lemma Sound.noisy (g : F.Sound a h f) (q : Challenge P V) (L : Noise) (ε s : ℝ) :
    (addNoise (prepaid q ε) L).run (F.lot s) =
      solo (↑(g.pool q (ε+s) ⊔ (L.pad s).wire F.wire) : Set X) := by
  induction L with
  | nil =>
    rw [addNoise, prepaid_run, g.run]
    simp [Noise.pad, Noise.wire]
  | cons p L ih =>
    have hc : (cashQuery p).run (F.lot s) = solo (F.wire (p + tile 0 (both s)) : Set X) := by
      refine Eq.trans (b := F.lot s (cash p)) ?_ (F.cash_eq ..)
      exact Query.atom_run K0 (F.lot s) (cash p)
    rw [addNoise, Query.add_run, hc, ih, ← Carpet.solo_sup,
      sup_left_comm]
    rfl

/-- Race for the part of the noisy image inside one square. -/
lemma race (h : V → ℝ) (q : Challenge P V) (L : Noise) (ε : ℝ) (t : Place) (δ : ℝ) :
    ∃ c : Champ P V, c.t = t ∧ (∀ i, (c.block i).Valid) ∧
      (c.block c.sel.1).col = none ∧ (c.block c.sel.1).pole = embed (tile t (both δ)) ∧
      ∀ {Y : Type} [AddCommGroup Y] [Module K0 Y] {F : Layout P V Y}
        {b : Carpet K0 Y} {f} (g : F.Sound b h f) s,
        c.prize (F.token s) = solo (↑(F.wire (tile t (both (δ+s))) ⊓
          (g.pool q (ε+s) ⊔ (L.pad s).wire F.wire)) : Set Y) := by
  let p := tile t (both δ)
  obtain ⟨c, ht, hb, hsel, hpr⟩ := contest (addNoise (prepaid q ε) L) false
    (embed p false) (p true) t
  refine ⟨c, ht, hb, by rw [hsel], by rw [hsel]; exact cash_pole p, ?_⟩
  intro Y _ _ F b f g s
  rw [hpr]
  change (addNoise (prepaid q ε) L).run (F.lot s) ∩ F.lot s (cash p) = _
  rw [g.noisy, F.cash_eq, tile_add, add_zero, Set.inter_comm]
  rfl

omit [Division] [TorsionData] in
lemma prize_exists (c : Champ P V) (s : ℝ) {S : AddSubgroup X}
    (e : c.prize (F.token s) = solo (S : Set X)) (hn : S ≠ ⊥) :
    ∃ x, c.Solves (F.token s) x ∧ x c.sel ≠ 0 := by
  rw [Champ.nz, e, ← solo_bot]
  exact fun h => hn (le_bot_iff.mp (solo_le.mp h))

namespace Donor
variable (g : F.Donor a h)

lemma fills (q : Challenge P V) : Fills a F.wire (g.toSound.pool q) where
  film := g.toSound.film
  nice := g.toSound.pool_nice ..
  mono := g.toSound.pool_mono ..
  amplify L t {δ} hd hn := by
    obtain ⟨c, _, hb, hcol, hpole, hpr⟩ := race h q L 0 t δ
    obtain ⟨D, hD, hwin⟩ := g.amplify c t _ hd hb hcol hpole (by
      apply prize_exists c 0 (hpr g.toSound 0)
      simpa [Noise.pad_zero])
    refine ⟨D, hD, fun s hs => ?_⟩
    have hw := hwin s hs
    rw [hpr g.toSound s, zero_add, solo_le] at hw
    exact fun _ hx => (hw hx).2

variable {G : Layout P V Y} {d : Carpet K0 Y}
include g

/-- Spike transfer. -/
theorem spike (k : G.Sound d h f) (hit : ∀ c, F.Triggered c → G.Hit c) :
    ∃ b : Bridge a d f, F.Links G b := by
  refine Query.bridge_of_lower (g.toSound.goodLot 0) (k.goodLot 0) (fun c => ?_) ?_
  · rw [g.toSound.rankLot, k.rankLot, mul_one]
  intro q
  rw [g.toSound.run, k.run]
  obtain ⟨t, r, hr, hb⟩ := g.pool_bound q
  apply (g.fills q).lower hr hb k.film (k.pool_nice q) (k.pool_mono q) (k.pool_tendsto q)
  intro u L ε hn s hs
  obtain ⟨c, ht, hb', hcol, hpole, hpr⟩ := race h q L ε u 0
  have trig : F.Triggered c := by
    refine ⟨⟨hb', hcol, ?_⟩, ?_⟩
    · rw [hpole, ht]
      ext; simp [embed, tile, Poles.point_eq]
    · intro s hs
      exact prize_exists _ _ (hpr g.toSound s) (by rw [zero_add]; exact hn s hs)
  have hw := hit _ trig s hs
  rw [hpr k s, ht, zero_add, solo_le] at hw
  exact fun _ hx => (hw hx).2

end Donor
end OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Layout
