module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.TierSolve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.TierNat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Cut
public import Mathlib.Data.Fin.Tuple.Sort

/-!
More array lemmas in the tier calculus; location and sorting.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open Reflex Function

lemma Board.thin_fin {b : Board} {n} (size : n ≤ b.L) : Thin (b.H^4) (Fin n) :=
  Thin.fin (size.trans b.wide_gt.le)

namespace Source

variable {Ω I J α : Type} {b : Board} {s : Source b Ω}
variable {t u v d e : ℕ}

lemma Amt.fixed (s : Source b Ω) (x : I → ℕ) (h : ∀ i, x i ≤ b.L) :
    s.Amt 0 1 (fun _ ↦ x) :=
  (s.const x).amt1 (fun _ ↦ h)

lemma Reg.indexVal {n} [Finite I] {x : Ω → I → Fin n}
    (hx : s.Reg t x)
    (hI : Nat.card I ≤ b.L := by board_size)
    (hn : n ≤ b.L := by board_size) :
    s.Amt (t+2) 1 (fun ω i ↦ (x ω i).val) :=
  ((hx.out (Board.thin_fin hn)).each Wired.finVal).amt1
    fun _ _ ↦ le_trans (Fin.isLt _).le hn


lemma Got.index {n} [Finite I] {x : Ω → I → Fin n}
    (hx : s.Got t (fun ω i ↦ (x ω i).val))
    (hI : Nat.card I ≤ b.L := by board_size)
    (hn : n ≤ b.L := by board_size) :
    s.Reg (t+2) x :=
  hx.parse Fin.val Fin.val_injective
    (Fits.nat fun i ↦ (Fin.isLt i).trans_le (hn.trans b.wide_gt.le))

lemma Amt.guess {x : Ω → I → ℕ} (hx : s.Amt t d x) (J α) :
    (s.guess J α).Amt t d (fun p ↦ x p.1) :=
  ⟨hx.got.guess J α, fun _ _ ↦ hx.bound _ _⟩

section Cuts
variable [Fintype I] [LinearOrder I] {K : Type} [Finite K]
variable {f : Ω → K × I → ℕ}

lemma Amt.starts (hf : s.Amt t d f)
    (hd : d+1 ≤ 2^20 := by decide)
    (hI : Nat.card I ≤ b.L := by board_size)
    (both : Nat.card (K × I) ≤ b.L := by board_size) :
    s.Amt (t+1) (d+1) (fun ω (p : K × I) ↦ start (fun i ↦ f ω (p.1,i)) p.2) := by
  let := Fintype.ofFinite K
  refine ⟨?_, fun ω p ↦ Board.cap_sum_lt _ (fun _ ↦ hf.bound _ _) _
    ((Finset.card_le_univ _).trans (Board.card_as_nat hI))⟩
  change s.Got (t+1) (fun ω (p : K × I) ↦ start (fun i ↦ f ω (p.1,i)) p.2)
  have each (k) := (Reads.wired (fun ω k i ↦ f ω (k,i)) (Wired.id.app k)).trans
    (Honors.nat_prefix ((hf.rowSum hd hI both).wide hd k)).reads
  refine (hf.got.curry.step ((Reads.pi_const each).mono ?_)).uncurry
  rw [zero_add, Nat.mul_comm _ (Fintype.card I), ← Nat.mul_assoc, ← Fintype.card_prod]
  exact b.tier_low (Board.card_as_nat both) (by board_size)

lemma Amt.locate [Finite J]
    {r : Ω → J → K} {p : Ω → J → ℕ}
    (hf : s.Amt t d f) (hr : s.Reg u r) (hp : s.Amt v e p)
    (hd : d+2 ≤ 2^20 := by decide) (he : e ≤ 2^20 := by decide)
    (hI : Nat.card I ≤ b.M := by board_size)
    (hK : Nat.card K ≤ b.L := by board_size)
    (both : Nat.card (K × I) ≤ b.L := by board_size)
    (hJ : Nat.card J ≤ b.L := by board_size) :
    s.Reg (max (max t u) v + 20)
      (fun ω j ↦ Reflex.locate (fun i ↦ f ω (r ω j,i)) (p ω j)) := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    exact (((s.static (fun _ ↦ (none : Option I))).up).cong (fun _ _ ↦ Subsingleton.elim ..))
  | inr h =>
    let i0 := h.some
    let Z := Option I
    have guess := s.guess_y J Z
    have idx := guess.map (fun z ↦ z.getD i0)
    have pair := (hr.guess J Z).pair idx
    have count := (hf.rowSum (by omega)).gather hr (by omega)
    have len := (hf.guess J Z).gather pair (by omega)
    have lo := ((hf.starts (by omega)).guess J Z).gather pair (by omega)
    have hi := lo.add len (by omega) (by omega)
    have far := (count.le hp (by omega) he).guess J Z
    have lower := lo.le (hp.guess J Z) (by omega) he
    have upper := (hp.guess J Z).lt hi he (by omega)

    have ok := (guess.test Option.isSome).select (lower.binary upper (· && ·)) far
      (fun _ ↦ b.bool4.fits _)
    refine (solve _ ok ((s.guess J Z).const (fun _ ↦ true)) ?_).up
    intro ω a
    rw [funext_iff, Eq.comm (a:=a),funext_iff]
    apply forall_congr'
    intro j
    dsimp only
    split <;> simp only [Bool.and_eq_true,decide_eq_true_eq]
    all_goals
      rename_i g
      revert g
      cases a j <;> simp [locate_none,locate_some]

lemma Amt.findCut [Finite J]
    {size : Ω → I → ℕ} {p : Ω → J → ℕ}
    (hf : s.Amt t d size) (hp : s.Amt u e p)
    (hd : d+2 ≤ 2^20 := by decide) (he : e ≤ 2^20 := by decide)
    (hI : Nat.card I ≤ b.M := by board_size)
    (hJ : Nat.card J ≤ b.L := by board_size) :
    s.Reg (max t u + 20)
      (fun ω j ↦ Reflex.locate (size ω) (p ω j)) :=
  ((hf.reindex Prod.snd).locate (s.static fun _ ↦ ()) hp hd he hI).up

end Cuts

namespace StableSort

variable {n : ℕ}

def code (x : Fin n → ℕ) (i : Fin n) := x i * n + i.val
def sorted (x : Fin n → ℕ) := Tuple.sort (code x)

lemma inj (x : Fin n → ℕ) : Injective (code x) := by
  intro i j h
  have g (k) : code x k % n = k.val := by simp [code,Nat.add_mod,Nat.mod_eq_of_lt k.2]
  exact Fin.ext (by rw [← g, ← g,h])

lemma first {a b : ℕ} {i j : Fin n} (h : a*n+i.val ≤ b*n+j.val) : a ≤ b := by
  by_contra! hl
  have := Nat.mul_le_mul_right n hl
  rw [Nat.succ_mul] at this
  omega

lemma mono (x : Fin n → ℕ) : Monotone (fun i ↦ x (sorted x i)) :=
  fun _ _ h ↦ first (Tuple.monotone_sort (code x) h)

lemma unique (x : Fin n → ℕ) (a : Fin n → Fin n) :
    StrictMono (code x ∘ a) ↔ a = sorted x := by
  have h : StrictMono (code x ∘ sorted x) :=
    (Tuple.monotone_sort _).strictMono_of_injective ((inj x).comp (sorted x).injective)
  constructor
  · intro g
    have ha : Injective a := g.injective.of_comp
    have hs : Surjective a := Finite.surjective_of_injective ha
    have := (g.range_inj_of_wellFoundedLT h).mp (by simp [Set.range_comp, hs.range_eq])
    exact funext fun i ↦ inj x (congrFun this i)
  · rintro rfl; exact h

end StableSort

lemma Amt.sorted {n} {x : Ω → Fin n → ℕ} (hx : s.Amt t d x)
    (hd : d+3 ≤ 2^20 := by decide) (hn : n ≤ b.L := by board_size) :
    s.Reg (t+20) (fun ω ↦ ⇑(StableSort.sorted (x ω))) := by
  cases n with
  | zero => exact ((s.static id).up).cong (fun _ i ↦ i.elim0)
  | succ n =>
    have hn' : n ≤ b.L := by omega
    let A := Fin (n+1)
    have idx := Amt.fixed s (Fin.val (n := n+1)) (fun i ↦ i.2.le.trans hn)
    have code := (hx.mul (s.numeral (n+1)) (by omega)).add idx (by omega)
    have y := (code.guess A A).gather (s.guess_y A A) (by omega)
    have ok := (y.reindex Fin.castSucc).lt (y.reindex Fin.succ) (by omega) (by omega)
    refine (solve _ ok ((s.guess A A).const (fun _ ↦ true)) ?_).up
    intro ω a
    rw [← StableSort.unique, Fin.strictMono_iff_lt_succ, funext_iff]
    simp only [comp_apply,decide_eq_true_eq,StableSort.code]


lemma Reg.bitwise {n} [Finite I] [Finite α] {x y z : Ω → I → α}
    (hx : s.Reg t x) (hy : s.Reg u y)
    (bits : α → Fin n → Bool) (inj : Injective bits) (f : Bool → Bool → Bool)
    (ok : ∀ ω i j, f (bits (x ω i) j) (bits (y ω i) j) = bits (z ω i) j)
    (hn : n ≤ b.H := by board_size)
    (hI : Nat.card I ≤ b.L := by board_size)
    (hα : Nat.card α ≤ b.L := by board_size) :
    s.Reg (max t u + 7) z := by
  have one (j) := (hx.test (bits · j)).binary (hy.test (bits · j)) f
  have all := Got.pi one
  have got : s.Got (max t u + 5) (fun ω i ↦ bits (z ω i)) :=
    (((all.uncurry.reindex Prod.swap).curry).up).cong
      (fun _ ↦ funext fun _ ↦ funext fun _ ↦ ok ..)
  exact got.parse bits inj (((Box.bits n).thin.mono (hn.trans b.H4)).fits bits)

/-- Collapsing booleans. -/
lemma Got.allFlags [Fintype I] {x : Ω → I → Bool} (hx : s.Got t x)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Got (t+8) (fun ω ↦ decide (∀ i, x ω i)) := by
  have test := (hx.unary (!·)).toNat.sum.compare (s.numeral 0)
  refine ((test.app ()).up).cong (fun ω ↦ ?_)
  apply Bool.eq_iff_iff.mpr
  simp

end Source
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress
