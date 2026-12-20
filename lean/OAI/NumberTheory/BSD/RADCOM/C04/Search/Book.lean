module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Leaf
import OAI.NumberTheory.HeckeWeil.Money

/-! Single-factor deterministic interface.

A *book* specifies placements of central intervals, probes, markers, etc.,
for **one factor** at a time. Placements are envisioned on the cut lattice,
not the tuple. At each axis there are *positions* (for allocating trials).
Per position there is an *extra* label role. The selected label (one per axis)
gets its own role. A *frame* specifies block, bin and labeling.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped BigOperators

variable {g n k : ℕ}

abbrev Hist (k l : ℕ) := Fin l → Fin k

abbrev Serial (n : ℕ) := Fin (Nn n ^ 10)
abbrev Desk (n k : ℕ) (i : Axis g) := Lex (Hist k i.val) ×ₗ Serial n
abbrev Pos (n k : ℕ) (i : Axis g) := Fin k ×ₗ Desk n k i

abbrev Addrs (g n k : ℕ) := (i : Axis g) × Pos n k i

namespace Pos

variable {i : Axis g}

def block (p : Pos n k i) := (ofLex p).1

def atDesk (b : Fin k) (d : Desk n k i) : Pos n k i := toLex (b, d)

def hist (p : Pos n k i) := ofLex (ofLex (ofLex p).2).1

def serial (p : Pos n k i) := (ofLex (ofLex p).2).2

def mk (i : Axis g) (b : Fin k) (x : Hist k i.val) (s : Serial n) : Pos n k i :=
  atDesk b (toLex (toLex x, s))

lemma block_mono : Monotone (block (n := n) (k := k) (i := i)) :=
  fun _ _ => Prod.Lex.monotone_fst _ _

end Pos

lemma Env.desk_size (h : Env g n k) (i : Axis g) :
    (Fintype.card (Desk n k i) : ℝ) ≤ T g n ^ (0.2 : ℝ) := by
  simp only [Desk, Hist, Serial, Fintype.card_lex, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, cast_Nn]
  money only [h.bank, h.T_lo, h.N_lo, i.isLt]

lemma Env.pos_size (h : Env g n k) (i : Axis g) :
    (Fintype.card (Pos n k i) : ℝ) ≤ T g n ^ (0.3 : ℝ) := by
  unfold Pos
  rw [Fintype.card_lex, Fintype.card_prod, Fintype.card_fin]
  money only [h.rich, h.desk_size i]

lemma card_sigma {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    {c : ℝ} (b : ∀ i, (Fintype.card (X i) : ℝ) ≤ c) :
    (Fintype.card (Sigma X) : ℝ) ≤ Fintype.card ι * c := by
  rw [Fintype.card_sigma, Nat.cast_sum]
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => b i)

lemma Env.addr_size (h : Env g n k) :
    (Fintype.card (Addrs g n k) : ℝ) ≤ T g n ^ 6 := by
  apply (card_sigma h.pos_size).trans
  unfold OAI.NumberTheory.BSD.RADCOM.Find.Axis
  rw [Fintype.card_fin]
  money only [h.bank]

abbrev Role (n k : ℕ) (i : Axis g) := Option (Pos n k i)

abbrev Blocks (g k : ℕ) := Axis g → Fin k
abbrev Perms (g n : ℕ) := (i : Axis g) → Equiv.Perm (Lab n i)

structure Frame (g n k : ℕ) where
  bin : Bin n
  block : Blocks g k
  role : (i : Axis g) → Role n k i → Lab n i

namespace Frame

variable (r : Frame g n k)

def lab : Labs g n := fun i => r.role i none

def extra (i : Axis g) (p : Pos n k i) : Lab n i := r.role i (some p)

def Valid : Prop := ∀ i, Function.Injective (r.role i)

/-- Agreement at an axis (excluding bin). -/
def At (s : Frame g n k) (i : Axis g) : Prop :=
  r.block i = s.block i ∧ r.role i = s.role i

/-- Agreement up to, not including, axis number l. -/
def Before (s : Frame g n k) (l : ℕ) : Prop :=
  (0 < l → r.bin = s.bin) ∧ (∀ i : Axis g, i.val < l → r.At s i)

def perm (σ : Perms g n) : Frame g n k :=
  { r with role := fun i => σ i ∘ r.role i }

lemma Valid.perm {r : Frame g n k} (h : r.Valid) (σ) : (r.perm σ).Valid :=
  fun i => (σ i).injective.comp (h i)

open Classical in
def roles (n k : ℕ) (i : Axis g) : Role n k i → Lab n i :=
  if e : Nonempty (Role n k i ↪ Lab n i) then ⇑(Classical.choice e)
  else fun _ => ⟨0, cnt_pos ..⟩

def canonical (b : Bin n) (d : Blocks g k) (σ : Perms g n) : Frame g n k :=
  ⟨b, d, fun i => σ i ∘ roles n k i⟩

end Frame

lemma Env.cnt_lo (h : Env g n k) (i : Axis g) :
    T g n ^ 2 ≤ cnt g n i := by
  cases i using Fin.cases
  · rw [cast_cnt_zero]
    money only [h.N_huge]
  · rw [cast_cnt_succ]
    money only [h.N_huge]

lemma Env.roles_inj (h : Env g n k) (i : Axis g) :
    Function.Injective (Frame.roles n k i) := by
  have ex : Nonempty (Role n k i ↪ Lab n i) := by
    apply Function.Embedding.nonempty_of_card_le
    unfold Role Lab
    rw [Fintype.card_option, Fintype.card_fin]
    money only [h.pos_size i, h.cnt_lo i, h.T_huge]
  rw [Frame.roles, dite_eq_left ex]
  exact (Classical.choice ex).injective

lemma Env.valid (h : Env g n k) (b : Bin n) (d : Blocks g k) (σ) :
    (Frame.canonical b d σ).Valid :=
  fun i => (σ i).injective.comp (h.roles_inj i)

lemma Env.relabel (h : Env g n k) {r : Frame g n k} (v : r.Valid)
    (f : Frame g n k → ℝ) :
    𝔼 σ, f (r.perm σ) = 𝔼 σ, f (Frame.canonical r.bin r.block σ) := by
  choose τ e using fun i => Equiv.Perm.exists_extending_pair _ _ (h.roles_inj i) (v i)
  apply Fintype.expect_equiv (Equiv.mulRight (τ : Perms g n))
  intro σ
  unfold Frame.perm Frame.canonical
  congr 2
  funext i p
  change σ i (r.role i p) = σ i (τ i (Frame.roles _ _ _ p))
  rw [e]

abbrev Draw (g n k : ℕ) := (Bin n × Blocks g k) × Perms g n

def Draw.frame (d : Draw g n k) : Frame g n k :=
  .canonical d.1.1 d.1.2 d.2

lemma Env.draw (h : Env g n k) (d : Draw g n k) : d.frame.Valid :=
  h.valid _ _ _

/-- Specifications of probes demanded of a frame. -/
abbrev Demand (g n k : ℕ) :=
  (i : Axis g) → Pos n k i → Lab n i → Prop

structure Demand.Fits (D : Demand g n k) (r : Frame g n k) : Prop where
  le {i p a} : D i p a → p.block ≤ r.block i
  role {i p a} : D i p a → a = r.extra i p ∨ a = r.lab i
  first {i p q a b} : D i p a → D i q b → p < q → a = r.extra i p
  unique {i p a b} : D i p a → D i p b → a = b

structure Book (L : Type 1) (g n k : ℕ) where
  central : Frame g n k → Cells g k → Step L
  info : (i : Axis g) → Pos n k i → ℝ
  probe : Frame g n k → (i : Axis g) → Pos n k i → Lab n i → Sensor L Unit
  marker : Frame g n k → Bin n → Step L

namespace Book

variable {L : Type 1} (B : Book L g n k)

structure Local (B : Book L g n k) : Prop where
  probe {r s : Frame g n k} {i p} :
    r.Before s i.val → (∀ q < p, r.extra i q = s.extra i q) →
    ∀ a, B.probe r i p a = B.probe s i p a
  marker {r s : Frame g n k} :
    r.At s 0 → B.marker r = B.marker s

variable [RankLat L]

/-- Expected tax. -/
def yield (j : Scale g) (rent : L → ℝ) : ℝ :=
  𝔼 d : Draw g n k, tax n j rent (B.central d.frame)

variable [FlagTheory.{1}]

structure Run (B : Book L g n k) (j : Scale g) (f : Target g n L)
    (r : Frame g n k) (D : Demand g n k) (t : Finset (Step L)) : Prop where
  tracks : Tracks t (Set.range (f r.lab r.bin))
  -- central intervals
  central (x) : B.central r x ∈ t
  inj : Function.Injective (B.central r)
  solid (x m) : (B.central r x).Solid (f r.lab r.bin m) (credit g x)
  -- probes
  probes {i p a} : D i p a → (B.probe r i p a).OnTape (fun _ => t)
  apart {i i' p q a b} : D i p a → D i' q b → (⟨i,p⟩ : Addrs g n k) ≠ ⟨i',q⟩ →
    (B.probe r i p a).Apart (B.probe r i' q b)
  power {i p a} : D i p a →
    beta n k j ^ 2 * (B.probe r i p a).energy = 2 * B.info i p
  yes {i p a} : D i p a → a = r.lab i → ∀ m, (B.probe r i p a).Solid (f r.lab r.bin m)
  same {i p a} : D i p a → a = r.lab i →
    ∀ m m', (B.probe r i p a).Same (f r.lab r.bin m) (f r.lab r.bin m')
  no {i p a} : D i p a → a = r.extra i p → ∀ m, (B.probe r i p a).Dark (f r.lab r.bin m)
  -- markers
  markers (b) : B.marker r b ∈ t
  separate {i p a} : D i p a → ∀ x b, ((B.probe r i p a).slot x).Apart (B.marker r b)
  signal (b) : (1/2)^2 * (B.marker r b).rank ∈ Set.Icc (T g n ^ (-0.3 : ℝ)) 1
  lit (b) : r.bin ≤ b → ∀ m, (B.marker r b).Solid (f r.lab r.bin m) (1/2)
  dim (b) : ¬ r.bin ≤ b → ∀ m, (B.marker r b).Dark (f r.lab r.bin m)

structure Ok (B : Book L g n k) (j : Scale g) (f : Target g n L) : Prop
    extends Local B where
  upper (i p) : B.info i p ≤ T g n ^ (2.5 : ℝ)
  lower (i b) : (1 - δ k 0.9) * η k * K n j i ≤ ∑ d, B.info i (.atDesk b d)
  runs {r : Frame g n k} {D : Demand g n k} :
    r.Valid → D.Fits r → ∃ t, B.Run j f r D t

lemma Ok.valid {B : Book L g n k} {j : Scale g} {f} (h : B.Ok j f)
    {r : Frame g n k} (v : r.Valid) (x) : (B.central r x).Valid := by
  let D : Demand g n k := fun _ _ _ => False
  have fits : D.Fits r := ⟨fun h => h.elim, fun h => h.elim, fun h => h.elim, fun h => h.elim⟩
  obtain ⟨t, run⟩ := h.runs v fits
  exact run.tracks.step (run.central x)

end Book
end OAI.NumberTheory.BSD.RADCOM.Find.Search
