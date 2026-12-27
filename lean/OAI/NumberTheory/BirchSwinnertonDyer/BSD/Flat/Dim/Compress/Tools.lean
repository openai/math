module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Access
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.TierNat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Append
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Seat

/-!
# Circuit tools for execution

* packaging and boolean choices
* seating
* scalar charges (integers)
* summing lane statistics.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical
open Rows RowAPI

namespace Source
variable {b : Board} {Ω : Type} {s : Source b Ω} {t u d e : ℕ}
variable {I X Y L : Type}

section
variable [Finite I] [Finite X] [Finite Y]

lemma Reg.bundle {x : Ω → I → X → Y}
    (h : ∀ j, s.Reg t (fun ω i => x ω i j))
    (hI : Nat.card I ≤ b.L := by board_size)
    (sX : Nat.card X ≤ b.H := by board_size)
    (sY : Nat.card Y ≤ b.L := by board_size)
    (whole : Nat.card (X → Y) ≤ b.L := by board_size) :
    s.Reg (t+3) x := by
  refine (Got.inner fun j => (h j).got).parse (fun a j => num (a j)) ?_ ?_ hI whole
  · exact fun _ _ h => funext fun j => num_inj (congrFun h j)
  · let := Fintype.ofFinite X
    refine (Fits.pi fun j => (Board.fits_num sY).pull (fun a : X → Y => a j)).mono ?_
    simp
    exact (Nat.mul_le_mul_right _ (Board.card_as_nat sX)).trans
      (by rw [← pow_two]; exact Nat.pow_le_pow_right (b.one 1) (by decide))

lemma Got.chooseReg {p : Ω → Bool} (hp : s.Got t p)
    {x : Bool → Ω → I → X} (h : ∀ b, s.Reg u (x b))
    (hI : Nat.card I ≤ b.L := by board_size)
    (sX : Nat.card X ≤ b.L := by board_size) :
    s.Reg (max t u + 3) (fun ω => x (p ω) ω) := by
  refine ((h true).branch (h false) (hp.repeatOn I)).up.cong ?_
  intro ω i; cases p ω <;> rfl

end

lemma Got.chooseRows [Finite X] [Finite Y] [Rows L X] [Rows L Y] [AddGroup L] [Finite L]
    {p : Ω → Bool} (hp : s.Got t p)
    {x : Bool → Ω → X → Y} (h : ∀ b, s.Got u (fun ω => rows L (x b ω)))
    (sX : Nat.card (Row L X) ≤ b.L := by board_size)
    (sY : Nat.card (Row L Y) ≤ b.L := by board_size)
    (sL : Nat.card L ≤ b.W 256 := by board_size) :
    s.Got (max t u + 4) (fun ω => rows L (x (p ω) ω)) := by
  refine ((h true).reps.branch (h false).reps (hp.repeatOn _)).got.up.cong ?_
  intro ω; cases p ω <;> rfl


/-! ## Seating -/
section
variable [Finite I] [Finite X] [Finite Y]

lemma Reg.seatAmt {x : Ω → I → X} (hx : s.Reg t x)
    (sI : Nat.card I ≤ b.L := by board_size)
    (sX : Nat.card X ≤ b.L := by board_size) :
    s.Amt (t+2) 1 (fun ω i => Seat.number (x ω i)) :=
  (hx.number Seat.number fun _ => (Seat.number_lt _).le.trans sX).amt1
    fun _ _ => (Seat.number_lt _).le.trans sX

lemma Reg.sort {f : Ω → X → Y} (hf : s.Reg t f)
    (sX : Nat.card X ≤ b.L := by board_size)
    (sY : Nat.card Y ≤ b.L := by board_size) :
    s.Reg (t+16) (fun ω i => Seat.sort (f ω) i) := by
  let D := Fin (Nat.card X)
  let J := { pair : D × D // pair.1.1 + 1 = pair.2.1 }
  let a (j : J) := j.1.1
  let c (j : J) := j.1.2
  have sJ : Nat.card J ≤ b.L :=
    (Nat.card_le_card_of_injective a (by
      rintro ⟨⟨i,j⟩,h⟩ ⟨⟨k,l⟩,h'⟩ e
      cases show i = k from e
      exact Subtype.ext (Prod.ext rfl (Fin.ext (h.symm.trans h'))))).trans (by board_size)
  have x := s.guess_y D X
  have ix := x.seatAmt
  have ox := ((hf.guess D X).gather x).seatAmt
  have oi := ox.reindex a
  have oj := ox.reindex c
  have read := (oi.lt oj).binary
    ((oi.compare oj).binary ((ix.reindex a).lt (ix.reindex c)) (· && ·)) (· || ·)
  refine (solve _ read ((s.guess D X).const (fun _ => true)) ?_).up
  intro ω g
  rw [← Seat.next_iff,funext_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h i j hij => h ⟨(i,j),hij⟩, fun h z => h _ _ z.2⟩

lemma Reg.slot {f : Ω → X → Y} (hf : s.Reg t f) (k : ℕ)
    (sX : Nat.card X ≤ b.L := by board_size)
    (sY : Nat.card Y ≤ b.L := by board_size)
    (sk : Nat.card (Fin (k+1)) ≤ b.L := by board_size) :
    s.Reg (t+22) (fun ω => Seat.slot (f ω) k) :=
  hf.sort.inverse.map (fun i => (⟨i.1%(k+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (k+1)))

lemma Got.pos [Rows L X] [Rows L Y] [AddGroup L]
    {f : Ω → X → Y} (hf : s.Got t (fun ω => rows L (f ω))) (k : ℕ)
    (sX : Nat.card (Row L X) ≤ b.W 16500 := by board_size)
    (sY : Nat.card (Row L Y) ≤ b.W 16500 := by board_size)
    (sk : Nat.card (Fin (k+1)) ≤ b.H := by board_size) :
    s.Got (t+26) (fun ω => rows L (Seat.pos L k (f ω))) := by
  refine (hf.reps.tag (hf.reps.rows.slot k)).got.up.cong ?_
  intro ω; funext i
  unfold RowAPI.rows Seat.pos; rw [row_pair]
  rfl
end


/-! ## Integer charges -/

abbrev Coin (s : Source b Ω) (t d : ℕ) (x : Ω → ℕ) : Prop :=
  s.Amt t d (fun ω (_ : Unit) => x ω)

structure Pay (s : Source b Ω) (t d : ℕ) (x : Ω → ℤ) : Prop where
  pos : s.Coin t d (fun ω => (x ω).toNat)
  neg : s.Coin t d (fun ω => (-x ω).toNat)

lemma fixedCoin (s : Source b Ω) {n : ℕ} (hn : n < 2 ^ b.H) :
    s.Coin 0 1 (fun _ => n) :=
  (s.const _).amt fun _ _ => hn.trans_eq b.cap_one.symm

variable {x y : Ω → ℤ}

namespace Pay
lemma up (hx : s.Pay t d x) (tu : t ≤ u := by tier_le) (de : d ≤ e := by tier_le) :
    s.Pay u e x := ⟨hx.pos.up tu de,hx.neg.up tu de⟩

lemma cong (hx : s.Pay t d x) (h : ∀ ω, x ω = y ω) : s.Pay t d y := (funext h) ▸ hx

lemma got (hx : s.Pay t d x) : s.Got (t+1) x :=
  Tests.weaken (((hx.pos.got.app ()).pair (hx.neg.got.app ())).up
    (by simp : max t t + 1 ≤ t+1)).reads fun _ h =>
      ⟨by rintro ω k _ ⟨q,r,rfl⟩; exact h ω k q r, fun _ => id⟩

lemma nat {n : Ω → ℕ} (hn : s.Coin t d n) :
    s.Pay t d (fun ω => n ω) := by
  have z : s.Coin t d (fun _ => 0) :=
    ((s.const _).up (Nat.zero_le _)).amt fun _ _ => b.cap_pos _
  exact ⟨hn.cong (by simp), z.cong (by intros; dsimp only; omega)⟩

lemma diff {n m : Ω → ℕ} (hn : s.Coin t d n) (hm : s.Coin u e m)
    (hd : d ≤ 2^20 := by decide) (he : e ≤ 2^20 := by decide) :
    s.Pay (max t u + 2) (max d e) (fun ω => (n ω : ℤ) - m ω) :=
  ⟨(hn.sub hm hd he).up.cong (by intros; dsimp only; omega),
   (hm.sub hn he hd).up.cong (by intros; dsimp only; omega)⟩

lemma add (hx : s.Pay t d x) (hy : s.Pay u e y)
    (h : max d e + 1 ≤ 2^20 := by decide) :
    s.Pay (max t u + 4) (max d e + 1) (fun ω => x ω + y ω) := by
  have hd : d ≤ 2^20 := by omega
  have he : e ≤ 2^20 := by omega
  have p := hx.pos.add hy.pos hd he
  have m := hx.neg.add hy.neg hd he
  have v := diff p m h h
  exact v.up.cong
    (by intros; dsimp only; omega)

lemma test (hx : s.Pay t d x) {n : ℕ} (hn : n < 2 ^ b.H)
    (hd : d ≤ 2^20 := by decide) :
    s.Got (t+4) (fun ω => decide ((x ω).natAbs ≤ n)) := by
  have hp := hx.pos.le (s.fixedCoin hn) hd
  have hm := hx.neg.le (s.fixedCoin hn) hd
  refine ((hp.binary hm (· && ·)).app ()).up.cong fun ω => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega
end Pay


/-! ## Trial-statistic totals -/

lemma Got.sumRows {p : Params} [Rows p.Low X] [Fintype X] {a : Ω → X → ℕ}
    (h : s.Got t (fun ω (r : Row p.Low X) => ∑ l, a ω (Rows.pair r l)))
    (bound : ∀ ω x, a ω x < 2 ^ b.H)
    (sX : Nat.card (Row p.Low X) ≤ b.L := by board_size)
    (sL : Nat.card p.Low ≤ b.L := by board_size) :
    s.Coin (t+1) 3 (fun ω => ∑ x, a ω x) := by
  let := Fintype.ofFinite (Row p.Low X)
  have ha := h.amt (fun _ _ => Board.cap_sum_lt _ (fun _ =>
    (bound ..).trans_eq b.cap_one.symm) _ (by simpa using Board.card_as_nat sL))
  exact ha.sum.cong fun _ _ => sum_pair p.Low _
end Source

/-! ## Support bounds -/

namespace Support
variable {A B I : Type} {S : Set A} {n k : ℕ}

lemma up (h : Support S n) (l : n ≤ k) : Support S k := ⟨h.finite,h.card.trans l⟩

lemma mono {U : Set A} (h : Support S n) (hu : U ⊆ S) : Support U n := by
  let := h.finite.fintype
  exact ⟨h.finite.subset hu,
    (Nat.card_le_card_of_injective _ (Set.inclusion_injective hu)).trans h.card⟩

lemma all [Finite A] (h : Nat.card A ≤ n) : Support S n :=
  ⟨Set.toFinite _, (Nat.card_le_card_of_injective _ Subtype.val_injective).trans h⟩

lemma cover [Finite B] (f : B → A) (h : ∀ x ∈ S, ∃ y, f y = x) (b : Nat.card B ≤ n) :
    Support S n := by
  refine mono (S := Set.range f) ?_ (fun x hx => h x hx)
  exact ⟨Set.finite_range f, (Nat.card_le_card_of_surjective _
    (Set.rangeFactorization_surjective (f:=f))).trans b⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Support
