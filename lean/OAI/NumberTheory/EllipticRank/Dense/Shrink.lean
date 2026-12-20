module
public import OAI.NumberTheory.EllipticRank.Dense.Split
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {s : Obs G}
variable {X Y Z : C.Obj} {I J : NSA.Obj.{0}} [G.Small I] [G.Small J]

namespace Dense

/-- Stores matrices for each depth `d` (restrict to words of length `d`). -/
abbrev Letter := List Bool → List Bool → ℤ

/-- Infinite rectangle of letters; we read only prefixes. -/
abbrev Sheet := ℕ → ℕ → Letter

/-- Extract a subletter. -/
def bit (A : Letter) (s t : Bool) : Letter := fun i j => A (s :: i) (t :: j)
@[internal] def hbit (A : Hy Letter) (s t : Bool) : Hy Letter :=
  ★(bit A s t)

def parity (n : ℕ) : Bool := n % 2 == 1

/-- Peel a bit: replace each letter by its four subletters. -/
def unfoldBit (A : Sheet) : Sheet :=
  fun i j => bit (A (i/2) (j/2)) (parity i) (parity j)

/-- Compress a row and a column child. Row/column point sets taken consecutive
from 0. `z=0` samples infinity; otherwise `z-1`. -/
def packBit (m n t z : ℕ) (A B : Sheet) : Sheet :=
  let U : Sheet := fun i j =>
    (A m j - (i : ℤ) • A i j) + (t : ℤ) • (B i n - ((m + j : ℕ) : ℤ) • B i j)
  let V : Sheet := fun i j => A i j + (t : ℤ) • B i j
  if z = 0 then V else U + ((z-1 : ℕ) : ℤ) • V

@[internal] def letter (A : Hy Sheet) (i j : ℕˢ) : Hy Letter := ★(A i j)
@[internal] def expandSheet (A : Hy Sheet) : Hy Sheet := ★(unfoldBit A)
@[internal] def shrinkSheet (m n t z : ℕˢ) (A B : Hy Sheet) : Hy Sheet :=
  ★(packBit m n t z A B)

@[internal] def scaleLetter (t : ℤˢ) (a : Hy Letter) : Hy Letter := ★(t • a)

/-- Map reading letters as arrows at each depth. -/
structure Runner (X Y : C.Obj) where
  read : ℕˢ → Hy Letter → X ⟶ₕ Y
  legal : Legal read

attribute [legal] Runner.legal
namespace Runner
variable (R : Runner X Y)

/-- Reading laws including twofold recovery from the four subletters. -/
structure Rules (k : ℕˢ) : Prop where
  zero (A) : R.read 0 A = 0
  add {d} (hd : d ≤ k) (A B) : R.read d (A + B) = R.read d A + R.read d B
  scale {d} (hd : d ≤ k) (t : G.Integer) (A) :
    R.read d (scaleLetter t A) = t • R.read d A
  recovery {d} (hd : d < k) :
    ∃ (inlet : Bool → Bool → (X ⟶ₕ X)) (outlet : Bool → Bool → (Y ⟶ₕ Y)), ∀ (a b : Bool) (A : Hy Letter),
      twin (fun s t => R.read d (hbit A s t)) (inlet b) (outlet a) =
        if a = b then R.read (d+1) A else 0

/-- Read the `m`-by-`n` prefix as a matrix. -/
def block (d m n : ℕˢ) [G.Small (HFin m)] [G.Small (HFin n)] (A : Hy Sheet) :
    X.pow (HFin n) ⟶ₕ Y.pow (HFin m) :=
  Hom.matrix fun i j => R.read d (letter A (hval i) (hval j))

@[legal] lemma legal_block : Legal R.block := by unfold block; legal

variable {R} {k d m n : ℕˢ}

@[simp] lemma block_entry [G.Small (HFin m)] [G.Small (HFin n)] (A : Hy Sheet) (i j) :
    (R.block d m n A).entry i j = R.read d (letter A (hval i) (hval j)) :=
  Hom.entry_matrix ..

/-- Rank of reading of the rectangular prefix. -/
def score (R : Runner X Y) (d m n : ℕˢ) (hm : G.Mod m) (hn : G.Mod n)
    (A : Hy Sheet) : G.R :=
  have := Scale.small_hFin hm
  have := Scale.small_hFin hn
  (R.block d m n A).rank

@[legal] lemma legal_score : Legal R.score := by unfold score; legal

lemma nonneg (hm : G.Mod m) (hn : G.Mod n) (A : Hy Sheet) :
    0 ≤ R.score d m n hm hn A := Hom.rank_nonneg _

lemma score_zero (h : R.Rules k) (hm : G.Mod m) (hn : G.Mod n) (A : Hy Sheet) :
    R.score 0 m n hm hn A = 0 := by
  have := Scale.small_hFin hm
  have := Scale.small_hFin hn
  unfold score
  have hz : R.block 0 m n A = 0 := Hom.entry_ext (fun i j => by simp [h.zero])
  dsimp only
  rw [hz,Hom.rank,Sub.dim_eq_zero]
  ext; simp [Hom.mem_range]; exact eq_comm

/-- Peeling a bit and doubling the prefix dimensions at least doubles score. -/
lemma score_double
    (h : R.Rules k) (hd : d < k) (hm : G.Mod m) (hn : G.Mod n)
    {m' n' : ℕˢ} (hm' : G.Mod m') (hn' : G.Mod n') (me : 2*m ≤ m') (ne : 2*n ≤ n')
    (A : Hy Sheet) :
    2 * R.score (d+1) m n hm hn A ≤ R.score d m' n' hm' hn' (expandSheet A) := by

  have := Scale.small_hFin hm
  have := Scale.small_hFin hn
  have := Scale.small_hFin hm'
  have := Scale.small_hFin hn'
  obtain ⟨inlet,outlet,recov⟩ := h.recovery hd
  have pair (a b : ℕˢ) (hab : 2*a ≤ b) (s : Bool) :
      ∃ r : HFin a ⟶ᵢ HFin b, ∀ i, hval (r i) = 2*hval i + ★(s.toNat) := by
    cases s <;> standardize with hab <;> push_cast at hab
    · exact ⟨fun i => ⟨_,by simp; omega⟩,fun _ => rfl⟩
    · exact ⟨fun i => ⟨_,by simp; omega⟩,fun _ => rfl⟩
  choose r hr using pair m m' me
  choose c hc using pair n n' ne
  rw [two_mul]
  refine double_bit _ _ (fun s i => r s i) (fun s i => c s i)
    inlet outlet ?_ (by intro; legal) (by intro; legal)
  intro a b i j
  have g (s t : Bool) :
      letter (expandSheet A) (hval (r s i)) (hval (c t j)) =
      hbit (letter A (hval i) (hval j)) s t := by
    rw [hr,hc]
    cases s <;> cases t <;> standardize <;>
      simp [unfoldBit,parity,Nat.mul_add_div]
  simp_rw [block_entry, g]
  exact recov ..

end Runner
end Dense
end OAI.NumberTheory.RankCircuits.HX
