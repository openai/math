module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Contest
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.FillNoise

/-!
# Pair layout

A layout describes wires and unary lines (column predicates) in a pair
of axes. Donor layout has an amplification property for prescriptions
with positive scalar output. Only need trigger hit (for a box-point
prescription) in recipient layouts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike

open ED Script
open Filter Topology

structure Layout (P V X : Type) [AddCommGroup X] where
  W : (Bool → P) → AddSubgroup X
  Γ : Bool → (l : Lens V) → (Bool → P) → Set (l.Index → X)

variable {P V X Y : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
variable [AddCommGroup X] [Module K0 X] [AddCommGroup Y] [Module K0 Y]

def embed (p : Box) : Bool → P := fun i => Poles.box (p i)

def fat (p : Bool → P) (s : ℝ) := p + fun _ => Poles.strip s

def charge (h : V → ℝ) (i : Bool) (l : Lens V) : Bool → P :=
  Pi.single i (Poles.strip (l.cost h))

namespace Layout
variable (F : Layout P V X)

def wire (p : Box) := F.W (embed p)
abbrev token := allowed F.W F.Γ

variable [Division] [TorsionData]

abbrev Coin (P V : Type) := {b : Block P V // b.Valid}

abbrev lot (s : ℝ) (c : Coin P V) := F.token s c.1

abbrev Triggered (c : Champ P V) := c.Triggered F.W F.Γ

structure Sound (a : Carpet K0 X) (h : V → ℝ) (f : ℝ) : Prop where
  nonneg : 0 ≤ f
  nice (p) : a.Nice (F.W p)
  size (p) : a.size (F.W p) = Poles.vol p * f
  good (i) {l : Lens V} (hl : l.Valid) (p) : a.Good (F.Γ i l p)
  rank (i) {l : Lens V} (hl : l.Valid) (p) :
    a.rank (F.Γ i l p) = Poles.vol (p - charge h i l) * f
  meet (p q) : F.wire (p ⊓ q) = F.wire p ⊓ F.wire q
  w_fat (p) : Monotone (fun s => F.W (fat p s))
  col_fat (i) {l : Lens V} (hl : l.Valid) (p) : Monotone (fun s => F.Γ i l (fat p s))

/-- Fill designated output at each positive padding. -/
def Hit (c : Champ P V) : Prop :=
  ∀ s > 0, solo (F.wire (tile c.t (both s)) : Set X) ⊆ c.prize (F.token s)

structure Donor (a : Carpet K0 X) (h : V → ℝ) : Prop extends F.Sound a h 1 where
  mono : Monotone F.W
  stable {p x} (k : K0) : x ∈ F.W p → k • x ∈ F.W p
  bound {i l p x} : l.Valid → x ∈ F.Γ i l p → ∀ j, x j ∈ F.W p
  amplify (c : Champ P V) (t : Place) (δ : ℝ) : 0 < δ →
    (∀ i, (c.block i).Valid) → (c.block c.sel.1).col = none →
    (c.block c.sel.1).pole = embed (tile t (both δ)) →
    (∃ x, c.Solves (F.token 0) x ∧ x c.sel ≠ 0) →
    ∃ D, Amplifies a F.wire D t δ ∧
      ∀ s > 0, solo ((F.wire (tile 0 (both s))).map D : Set X) ⊆ c.prize (F.token s)

/-- Bridge covers unary blocks. -/
def Links (G : Layout P V Y) {a : Carpet K0 X} {d : Carpet K0 Y}
    {f : ℝ} (b : Bridge a d f) : Prop :=
  ∀ c : Coin P V, b.Rel (F.lot 0 c) (G.lot 0 c)

/-- Bridge covers all, including non-box poles. -/
structure Full (G : Layout P V Y) {a : Carpet K0 X} {d : Carpet K0 Y}
    {f : ℝ} (b : Bridge a d f) : Prop where
  wire (p) : b.Pair (F.W p) (G.W p)
  col (i) {l : Lens V} (hl : l.Valid) (p) : b.Rel (F.Γ i l p) (G.Γ i l p)

variable {F} {a : Carpet K0 X} {h : V → ℝ} {f : ℝ}

namespace Sound
variable (g : F.Sound a h f)
include g

lemma film : Film a F.wire f where
  nonneg := g.nonneg
  meet := g.meet
  nice _ := g.nice _
  size p := by
    rw [wire, g.size]
    simp [Poles.vol_eq_prod, embed, Poles.width_box, Poles.width_pair]

lemma goodLot (s : ℝ) (b : Coin P V) : a.Good (F.lot s b) := by
  rcases b with ⟨⟨i, p, r, _ | l⟩, hb⟩
  · exact g.nice _
  · exact g.good _ (hb _ rfl) _

lemma rankLot (s : ℝ) (b : Coin P V) :
    a.rank (F.lot s b) = Poles.vol (b.1.pad s -
      b.1.col.elim 0 (charge h b.1.axis)) * f := by
  rcases b with ⟨⟨i, p, r, _ | l⟩, hb⟩
  · simp only [Option.elim_none, sub_zero]
    exact g.size _
  · exact g.rank _ (hb _ rfl) _

lemma monoLot (b : Coin P V) : Monotone (fun s => F.lot s b) := by
  intro s t le
  rcases b with ⟨⟨i, p, r, _ | l⟩, hb⟩
  · exact solo_le.mpr (g.w_fat _ le)
  · exact g.col_fat _ (hb _ rfl) _ le

lemma contLot (b : Coin P V) : Continuous (fun s => a.rank (F.lot s b)) := by
  simp_rw [g.rankLot, Poles.vol_eq_prod]
  simp [Block.pad_apply]
  fun_prop

def pool (q : Challenge P V) (s : ℝ) : AddSubgroup X where
  carrier := {x | (fun _ => x) ∈ q.run (F.lot s)}
  zero_mem' := (q.run_good (g.goodLot s)).zero_mem
  add_mem' hx hy := (q.run_good (g.goodLot s)).add_mem hx hy
  neg_mem' hx := (q.run_good (g.goodLot s)).neg_mem hx

variable (q : Challenge P V)

lemma run : ∀ s, q.run (F.lot s) = solo (g.pool q s : Set X) := by
  intro s; ext x
  exact (show x = fun _ => x () by funext ⟨⟩; rfl) ▸ Iff.rfl

lemma pool_mono : Monotone (g.pool q) :=
  fun _ _ h _ hx => q.mono (fun b => g.monoLot b h) hx

lemma pool_nice (s) : a.Nice (g.pool q s) := by
  rw [Carpet.Nice, ← g.run]
  exact q.run_good (g.goodLot s)

lemma pool_tendsto :
    Tendsto (fun s => a.size (g.pool q s)) (𝓝[>] 0) (𝓝 (a.size (g.pool q 0))) := by
  let t (s : ℝ) := F.lot (max s 0)
  have ht (b) : a.Over (𝓝[>] (0:ℝ)) (F.lot 0 b) (fun s => t s b) := {
    good := g.goodLot _ _
    valid _ := g.goodLot _ _
    le _ := g.monoLot _ (le_max_right ..)
    tendsto := by
      have hs : Tendsto (fun s : ℝ => max s 0) (𝓝[>] 0) (𝓝 0) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds
        simpa using ((continuous_id.max (continuous_const (y := (0:ℝ)))).tendsto 0)
      exact ((g.contLot b).tendsto 0).comp hs }
  simp_rw [Carpet.size, ←g.run]
  apply (q.over ht).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  simp [t, max_eq_left hs.le]

end Sound

namespace Donor
variable (g : F.Donor a h)
include g

lemma boundLot (s : ℝ) (b : Coin P V) {x} (hx : x ∈ F.lot s b) (j) :
    x j ∈ F.W (b.1.pad s) := by
  rcases b with ⟨⟨i, p, r, _ | l⟩, hb⟩
  · rcases j with ⟨⟩; exact hx
  · exact g.bound (hb _ rfl) hx j

lemma pool_bound (q : Challenge P V) :
    ∃ (t : Place) (r : ℝ), 0 < r ∧ g.toSound.pool q 0 ≤ F.wire (tile t (both r)) := by
  obtain ⟨p, hp⟩ := (Set.finite_range (fun i => (q.block i).1.pad 0)).bddAbove
  let c (i) := Poles.cover (p i)
  let t : Place := fun i => -(c i).2
  obtain ⟨r₀, hr⟩ := (Set.finite_range (fun i => (c i).1 - t i)).bddAbove
  obtain ⟨r, h0, h1⟩ := (show ∃ r, (0:ℝ) < r ∧ r₀ ≤ r from
    ⟨_, lt_max_of_lt_left zero_lt_one, le_max_right ..⟩)
  refine ⟨t, r, h0, ?_⟩
  refine le_trans (b := F.W p) ?_ (g.mono (show p ≤ embed (tile t (both r)) from ?_))
  · rintro z ⟨x, ⟨hx, _⟩, he⟩
    let := Fintype.ofFinite q.Var
    rw [← show q.output.write x () = z from congrFun he (), Pen.write_sum]
    apply AddSubgroup.sum_mem
    intro j _
    exact g.stable _ (g.mono (hp ⟨j.1, rfl⟩) (g.boundLot _ _ (hx j.1) j.2))
  · intro i
    apply (Poles.cover_le ..).mp
    exact ⟨by
      have hi : (c i).1 - t i ≤ r := le_trans (hr ⟨i, rfl⟩) h1
      exact le_add_of_sub_left_le hi, by simp [tile, t, c]⟩

end Donor

end Layout
end OAI.NumberTheory.Langlands.BlochKato.TP.Spike
