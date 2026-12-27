module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.CompressTier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim

/-!
# Arrays at tier cost

See `Source.Got` for the tier budget used here.
Array operations with size ≤ b.L and width ≤ b.H^4 bits.

A **register** array means value type finite with size ≤ L; each
entry observed via a standard rank function num. Use
`hx : s.Reg t x` for such (size conditions are side goals, not part
of the judgement). For general arrays (viewed), keep `s.Got t x`.
Both support the term style with dot operations.

* register LUT: .map
* register lookup: .gather
* register to Got: .got for number, or .emit for another view
* Got to register: .reg for number, or .parse from injective coding
* register pairs, branches, equality
* general arrays: lookup, branching, equality, boolean ops

See TierNat for nat operations. TierSolve for nondeterministic recovery.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

namespace Board

lemma H4 (b : Board) : b.H ≤ b.H^4 := Nat.le_self_pow (by decide) _

lemma H2_le_H4 (b : Board) : b.H + b.H ≤ b.H^4 := by
  rw [← Nat.mul_two, show 4 = 1+3 from rfl, pow_add, pow_one]
  exact Nat.mul_le_mul_left _ (b.H_big.trans (Nat.le_self_pow (by decide) _))

variable {b : Board} {α : Type}

lemma numBit [Finite α] (size : Nat.card α ≤ b.L) (x : α) : num x < 2^b.H :=
  (num_lt x).trans (size.trans_lt b.bits)

lemma numWide [Finite α] (size : Nat.card α ≤ b.L) (x : α) : num x < b.wide :=
  (num_lt x).trans (size.trans_lt b.wide_gt)

lemma fits_num [Finite α] (size : Nat.card α ≤ b.L) :
    Fits b.H (@num α) := Fits.nat (numBit size)


lemma fits_num' [Finite α] (size : Nat.card α ≤ b.L) :
    Fits (b.H^4) (@num α) := (fits_num size).mono b.H4

lemma bool4 (b : Board) : Thin (b.H^4) Bool :=
  Thin.bool.mono ((b.one 1).trans b.H4)

/-- Fits pair of numbers when domain cardinalities fit. -/
lemma fits_pair {β : Type} [Finite α] [Finite β] (sa : Nat.card α ≤ b.L) (sb : Nat.card β ≤ b.L) :
    Fits (b.H^4) (fun p : α × β => (num p.1, num p.2)) :=
  (((fits_num sa).pull Prod.fst).pair ((fits_num sb).pull Prod.snd)).mono b.H2_le_H4

lemma lookup_cost {m n : ℕ} (hm : m ≤ b.L) (hn : n ≤ b.L) :
    65536*(b.H+2)^2*(b.H^4+1)*(m+n) ≤ b.tier 0 := by
  rw [Nat.mul_comm]
  refine (Nat.mul_le_mul_right _ (show m+n ≤ b.L*2 by omega)).trans ?_
  rw [Nat.mul_assoc]
  exact b.tier_low le_rfl (by board_size)

lemma countBits [Fintype α] (sa : Nat.card α ≤ b.L) : Fintype.card α ≤ 2^b.H :=
  (card_as_nat sa).trans b.bits.le

end Board
namespace Source

variable {b : Board} {Ω I J α β : Type} {s : Source b Ω} {t u v : ℕ}

section
variable [View α] {a : Ω → J → α} {x : Ω → I → J}
variable [Finite I] [Finite J]


lemma Got.lookup [View J] (ha : s.Got t a) (hx : s.Got u x) (wj : Thin (b.H^4) J)
    (wa : Fits (b.H^4) (Function.uncurry a))
    (hI : Nat.card I ≤ b.L := by board_size)
    (hJ : Nat.card J ≤ b.L := by board_size) :
    s.Got (max t u + 2) (fun ω i => a ω (x ω i)) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  exact (ha.pair hx).step
    ((Honors.lookup wj wa x (Board.countBits hI) (Board.countBits hJ)).reads.mono
      (Board.lookup_cost (Board.card_as_nat hI) (Board.card_as_nat hJ)))

lemma Got.gather (ha : s.Got t a) (hx : s.Reg u x)
    (wa : Fits (b.H^4) (Function.uncurry a))
    (hI : Nat.card I ≤ b.L := by board_size)
    (hJ : Nat.card J ≤ b.L := by board_size) :
    s.Got (max t u + 2) (fun ω i => a ω (x ω i)) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  exact (ha.pair hx.got).step
    ((Reads.lookup_nat num num_inj (Board.numWide hJ) wa x
      (Board.countBits hI) (Board.countBits hJ)).mono
      (Board.lookup_cost (Board.card_as_nat hI) (Board.card_as_nat hJ)))

end


variable [Finite I]

section
variable [Finite α] {x : Ω → I → α}

lemma Reg.gather [Finite J] {a : Ω → J → α} {x : Ω → I → J}
    (ha : s.Reg t a) (hx : s.Reg u x)
    (hI : Nat.card I ≤ b.L := by board_size)
    (hJ : Nat.card J ≤ b.L := by board_size)
    (sα : Nat.card α ≤ b.L := by board_size) :
    s.Reg (max t u + 2) (fun ω i => a ω (x ω i)) :=
  ha.got.gather hx ((Board.fits_num' sα).pull (Function.uncurry a)) hI hJ

lemma Reg.emit [View β] (hx : s.Reg t x) (f : α → β) (wf : Fits (b.H^4) f)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sα : Nat.card α ≤ b.L := by board_size) :
    s.Got (t+2) (fun ω i => f (x ω i)) :=
  ((s.const f).gather hx (wf.pull Prod.snd) hI sα).up

lemma Reg.out [View α] (hx : s.Reg t x) (w : Thin (b.H^4) α)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sα : Nat.card α ≤ b.L := by board_size) :
    s.Got (t+2) x :=
  hx.emit id w hI sα

lemma Reg.map [Finite β] (hx : s.Reg t x) (f : α → β)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sα : Nat.card α ≤ b.L := by board_size)
    (sβ : Nat.card β ≤ b.L := by board_size) :
    s.Reg (t+2) (fun ω i => f (x ω i)) :=
  hx.emit _ ((Board.fits_num' sβ).pull f) hI sα

lemma Got.toReg [View α] (hx : s.Got t x) (w : Thin (b.H^4) α)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sα : Nat.card α ≤ b.L := by board_size) :
    s.Reg (t+2) x :=
  ((s.const num).lookup hx w ((Board.fits_num' sα).pull Prod.snd) hI sα).up


lemma Got.parse [View β] (e : α → β) (hx : s.Got t (fun ω i => e (x ω i)))
    (he : Function.Injective e) (w : Fits (b.H^4) e)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sα : Nat.card α ≤ b.L := by board_size) :
    s.Reg (t+2) x := by
  let := View.comap e he
  refine Got.toReg ?_ (Fits.of_comap e he w) hI sα
  refine Tests.weaken hx.reads fun _ h => ⟨fun ω k => ?_, fun _ k => k⟩
  refine (Fake.sees_pi ..).mpr fun i => ?_
  rintro _ ⟨q,qobs,rfl⟩
  exact (h ω k).app i q qobs

lemma Reg.pair [Finite β] {y : Ω → I → β} (hx : s.Reg t x) (hy : s.Reg u y)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sα : Nat.card α ≤ b.L := by board_size)
    (sβ : Nat.card β ≤ b.L := by board_size)
    (sprod : Nat.card (α × β) ≤ b.L := by board_size) :
    s.Reg (max t u + 3) (fun ω i => (x ω i, y ω i)) := by
  refine (hx.got.zip hy.got).parse (fun p => (num p.1, num p.2)) ?_ (Board.fits_pair sα sβ) hI sprod
  exact fun _ _ h =>
    Prod.ext (num_inj (congrArg Prod.fst h)) (num_inj (congrArg Prod.snd h))

lemma Reg.test (hx : s.Reg t x) (f : α → Bool)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sα : Nat.card α ≤ b.L := by board_size) :
    s.Got (t+2) (fun ω i => f (x ω i)) := hx.emit f (b.bool4.fits f) hI sα


lemma Reg.reflect [Finite β] {y : Ω → I → β} (e : β → α) (hy : s.Reg t (fun ω i => e (y ω i)))
    (he : Function.Injective e)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sα : Nat.card α ≤ b.L := by board_size)
    (sβ : Nat.card β ≤ b.L := by board_size) :
    s.Reg (t+2) y :=
  hy.got.parse (num ∘ e) (num_inj.comp he) ((Board.fits_num' sα).pull e) hI sβ
end

lemma Got.asBool {x : Ω → I → Bool} (hx : s.Got t x)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Reg (t+2) x :=
  hx.toReg b.bool4 hI

lemma Got.unary {x : Ω → I → Bool} (hx : s.Got t x) (f : Bool → Bool)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Got (t+1) (fun ω i => f (x ω i)) :=
  hx.each_step (fun _ => (Honors.unary f _).reads)

lemma Got.binary {x y : Ω → I → Bool} (hx : s.Got t x) (hy : s.Got u y) (f : Bool → Bool → Bool)
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Got (max t u + 2) (fun ω i => f (x ω i) (y ω i)) :=
  (hx.zip hy).each_step (fun _ => (Honors.binary (Function.uncurry f) _).reads)


variable {x y : Ω → I → α} {p : Ω → I → Bool}

lemma Got.select [View α] (hp : s.Got v p) (hx : s.Got t x) (hy : s.Got u y)
    (w : ∀ i, Fits (b.H^4) (Sum.elim (fun ω => x ω i) (fun ω => y ω i)))
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Got (max v (max t u) + 3) (fun ω i => if p ω i then x ω i else y ω i) :=
  ((hp.zip (hx.zip hy)).each_step (fun i => (Honors.ite _ (w i)).reads)).up

lemma Got.compare [View α] [DecidableEq α] (hx : s.Got t x) (hy : s.Got u y)
    (w : ∀ i, Fits (b.H^4) (Sum.elim (fun ω => x ω i) (fun ω => y ω i)))
    (hI : Nat.card I ≤ b.L := by board_size) :
    s.Got (max t u + 2) (fun ω i => decide (x ω i = y ω i)) :=
  (hx.zip hy).each_step (fun i => (Honors.eq (w i)).reads)

/-- Register branch; mask is Got array of Bool. -/
lemma Reg.branch [Finite α] (hx : s.Reg t x) (hy : s.Reg u y) (hp : s.Got v p)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sα : Nat.card α ≤ b.L := by board_size) :
    s.Reg (max v (max t u) + 3) (fun ω i => if p ω i then x ω i else y ω i) := by
  apply (hp.select hx.got hy.got ?_).cong
  · intro ω; funext i; dsimp; split <;> rfl
  · intro i; apply Fits.nat
    rintro (ω|ω) <;> exact Board.numWide sα _


lemma Reg.compare [Finite α] [DecidableEq α] (hx : s.Reg t x) (hy : s.Reg u y)
    (hI : Nat.card I ≤ b.L := by board_size)
    (sα : Nat.card α ≤ b.L := by board_size) :
    s.Got (max t u + 2) (fun ω i => decide (x ω i = y ω i)) := by
  apply (hx.got.compare hy.got ?_).cong
  · intro ω; funext i; simp [num_inj.eq_iff]
  · intro i; apply Fits.nat
    rintro (ω|ω) <;> exact Board.numWide sα _

/-! Worked example: follow displacements in a small additive group. -/

example [Finite J] {G : Type} [Finite G] [Add G]
    (mI : Nat.card I ≤ b.M) (mJ : Nat.card J ≤ b.M) (mG : Nat.card G ≤ b.K)
    (x : Ω → I → J) (g : Ω → I → G) (h : Ω → J → G) :
    Reads (b.tier 32)
      (fun ω => (fun i => (num (x ω i), num (g ω i)), fun j => num (h ω j)))
      (fun ω i => num (g ω i + h ω (x ω i))) := by
  let s := Source.of b (fun ω => (fun i => (num (x ω i), num (g ω i)), fun j => num (h ω j)))
  change s.Reg 32 _
  have hx := s.input.fst.zip_fst.reg
  have hg := s.input.fst.zip_snd.reg
  have hh := s.input.snd.reg
  have next := hh.gather hx
  exact ((hg.pair next).map fun p => p.1 + p.2).up

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Source
