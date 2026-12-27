module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params.Result
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.TierSolve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.TierNat

/-!
# Checkability of plate types

In the completion lemma for fake tests, we may get extra plays
(our argument will ensure they contribute correctly). But we must
at least guarantee they have well-typed outputs. We work out that
the full type of valid plates is cheaply checkable, including e.g.
checking traffic.

Checkability for an encoding is in the fake-oracle model:
can test such that every successful fake sees a genuine encoding;
tests agree when matching actual codes. We also bound the log-cardinality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical

structure Checkable {α β : Type} [View β] (c : ℕ) (f : α → β) : Prop where
  finite : Finite α
  card : Nat.card α ≤ 2 ^ c
  check {Ω : Type} (y : Ω → α) : ImageCheck c f y

variable {b : Board} {t u : ℕ}

namespace Checkable
variable {α β γ δ : Type} [View β] [View δ] {c d : ℕ} {f : α → β}

lemma mono (h : Checkable c f) (le : c ≤ d) : Checkable d f :=
  ⟨h.finite, h.card.trans (Nat.pow_le_pow_right (by decide) le), fun y => (h.check y).mono le⟩

lemma up (h : Checkable (b.tier t) f) (le : t ≤ u := by tier_le) : Checkable (b.tier u) f :=
  h.mono (b.tier_mono le)

lemma prod (h : Checkable c f) {g : γ → δ} (k : Checkable d g) :
    Checkable (c+d) (Prod.map f g) := by
  have := h.finite
  have := k.finite
  refine ⟨inferInstance, ?_, fun y => (h.check (fun ω => (y ω).1)).pair (k.check (fun ω => (y ω).2))⟩
  rw [Nat.card_prod,pow_add]
  exact Nat.mul_le_mul h.card k.card


lemma pair (h : Checkable (b.tier t) f) {g : γ → δ} (k : Checkable (b.tier u) g) :
    Checkable (b.tier (max t u + 1)) (Prod.map f g) :=
  (h.prod k).mono (b.tier_add t u)

lemma pi (h : Checkable c f) (I : Type) [Fintype I] :
    Checkable (Fintype.card I * c) (fun x : I → α => fun i => f (x i)) := by
  have := h.finite
  refine ⟨inferInstance, ?_, fun y => ImageCheck.pi (fun i => h.check (fun ω => y ω i))⟩
  rw [Nat.card_fun,Nat.mul_comm, pow_mul, Nat.card_eq_fintype_card (α := I)]
  exact Nat.pow_le_pow_left h.card _

lemma array (h : Checkable c f) (b : Board) (I : Type) [Fintype I]
    (hI : Nat.card I ≤ b.L := by board_size)
    (hc : c ≤ b.W 127 := by board_size) :
    Checkable (b.tier 0) (fun x : I → α => fun i => f (x i)) :=
  (h.pi I).mono (b.tier_low (Board.card_as_nat hI) hc)

lemma index {n w : ℕ} (e : α ≃ Fin n) (hn : n < 2^w) :
    Checkable (64*(w+1)) (fun a => (e a).val) :=
  ⟨Finite.of_equiv _ e.symm,
   (Nat.card_congr e).trans_le (by
     rw [Nat.card_fin]
     exact hn.le.trans (Nat.pow_le_pow_right (by decide) (by omega))),
   ImageCheck.index e hn⟩

lemma fin {n w : ℕ} (hn : n < 2^w) :
    Checkable (64*(w+1)) (Fin.val (n := n)) :=
  index (.refl _) hn


lemma restrict (h : Checkable c f) (e : γ → α) (inj : Function.Injective e)
    {test : α → δ} (read : Reads d f test) (value : δ)
    (ok : ∀ y, test (e y) = value)
    (sound : ∀ a, test a = value → ∃ y, f a = f (e y)) :
    Checkable (c+d) (fun x => f (e x)) := by
  have := h.finite
  refine ⟨Finite.of_injective e inj,
    (Nat.card_le_card_of_injective e inj).trans (h.card.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))), ?_⟩
  intro Ω y
  exact ImageCheck.restrict e y (h.check _) _ (read.map (Wired.id.pair (.const value)))
    sound (fun _ => ok _)

lemma via [View α] (h : Checkable c f)
    (sees : ∀ {Ω : Type} (g : Fake Ω) (y : Ω → α) (a : α),
      g.Sees (fun ω => f (y ω)) (f a) ↔ g.Sees y a) :
    Checkable c (id : α → α) where
  finite := h.finite
  card := h.card
  check y := Tests.weaken (h.check y) fun _ ⟨a,h⟩ =>
    ⟨⟨a,(sees _ _ _).mp h⟩, fun _ => (sees _ _ _).mpr⟩

/-! ## Exponents -/

namespace Signed
variable {n : ℕ}
abbrev Box (n : ℕ) := Fin (n+1) × Fin (n+1)

def pack (x : Params.ExpRange n) : Box n :=
  let hx := x.2
  (⟨x.1.toNat,by have := hx.2; omega⟩,⟨(-x.1).toNat,by have := hx.1; omega⟩)


def test (x : Box n) := x.1.val - (x.1.val - x.2.val)

lemma code (hn : n+1 < 2^b.H) :
    Checkable (b.tier 20) (fun x : Params.ExpRange n => (x.1.toNat, (-x.1).toNat)) := by
  have k := (fin hn).prod (fin hn)
  have budget : 64*(b.H+1) + 64*(b.H+1) ≤ b.tier 0 := by
    simpa only [Nat.one_mul] using b.tier_low (show 1 ≤ b.L by board_size)
      (show 64*(b.H+1) + 64*(b.H+1) ≤ b.W 127 by board_size)
  let z := Source.of b (fun x : Box n => (x.1.val,x.2.val))
  have a : z.Amt 0 1 (fun x (_ : Unit) => x.1.val) :=
    (z.input.fst.repeatOn Unit).amt fun x _ =>
      x.1.isLt.trans (by rwa [b.cap_one])
  have d : z.Amt 0 1 (fun x (_ : Unit) => x.2.val) :=
    (z.input.snd.repeatOn Unit).amt fun x _ =>
      x.2.isLt.trans (by rwa [b.cap_one])
  have h : z.Got 4 test := (a.sub (a.sub d)).got.app ()
  refine ((k.mono budget).restrict pack ?_ h.reads 0 ?_ ?_).mono
    ((b.tier_add 0 4).trans (b.tier_mono (by decide)))
  · intro x y he
    have ha := congrArg (fun p => p.1.val) he
    have hd := congrArg (fun p => p.2.val) he
    dsimp [pack] at ha hd
    exact Subtype.ext (by omega)
  · intro x
    dsimp [test,pack]
    omega
  · rintro ⟨⟨a,ha⟩,⟨d,hd⟩⟩ e
    refine ⟨⟨(a:ℤ) - d, by constructor <;> omega⟩, ?_⟩
    dsimp [test] at e
    apply Prod.ext <;> dsimp [pack] <;> omega

end Signed

lemma exponent {n : ℕ} (hn : n+1 < 2^b.H) :
    Checkable (b.tier 20) (id : Params.ExpRange n → _) := by
  apply (Signed.code hn).via
  intro Ω g y a
  constructor
  · rintro h _ ⟨_,⟨s,hs,rfl⟩,rfl⟩; exact h s hs
  · intro h s hs; exact h _ ⟨_,⟨s,hs,rfl⟩,rfl⟩

end Checkable


namespace Source
variable {Ω I R : Type} {s : Source b Ω} [Fintype I] [Fintype R] [DecidableEq R]

def hist (f : I → R) (r : R) := Finset.card (Finset.univ.filter (fun i => f i = r))

omit [Fintype R] in
lemma hist_pos (f : I → R) (r : R) : 0 < hist f r ↔ ∃ i, f i = r := by
  simp [hist, Finset.card_pos, Finset.Nonempty]

omit [Fintype R] in
lemma hist_one (f : I → R) (r : R) : hist f r = 1 ↔ ∃! i, f i = r := by
  simp [hist, Finset.card_eq_one, Finset.ext_iff]
  exact ⟨fun ⟨i,h⟩ => ⟨i,(h i).mpr rfl, fun j => (h j).mp⟩,
    fun ⟨i,hi,h⟩ => ⟨i, fun j => ⟨h j,fun e => e.symm ▸ hi⟩⟩⟩

lemma Reg.histogram {x : Ω → I → R} (hx : s.Reg t x)
    (sR : Nat.card R ≤ b.L := by board_size)
    (both : Nat.card (I ⊕ R) ≤ b.L := by board_size) :
    s.Amt (t+3) 2 (fun ω => hist (x ω)) := by
  let rank := Sum.elim (@num I) (fun r : R => Nat.card I + num r)
  let := LinearOrder.lift' rank (by
    rintro (i|r) (j|s) h <;> dsimp only [rank, Sum.elim_inl, Sum.elim_inr] at h
    · rw [num_inj h]
    · have := num_lt i; omega
    · have := num_lt j; omega
    · rw [num_inj (Nat.add_left_cancel h)])
  have lr (i : I) (r : R) : Sum.inl i < Sum.inr r :=
    (num_lt i).trans_le (Nat.le_add_right _ (num r))
  have tag : s.Reg (t+1) (fun ω => Sum.elim (x ω) id) :=
    (Reg.split (z := fun ω => Sum.elim (x ω) id) hx (s.static id)).up
  have one : s.Amt 0 1 (fun _ => Sum.elim (fun _ : I => 1) (fun _ : R => 0)) :=
    (s.const _).amt1 (by rintro _ (_|_) <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> board_size)
  refine ((one.segmented tag).reindex Sum.inr).up.cong ?_
  intro ω r
  simp [Finset.sum_filter, hist, lr]

end Source

/-- Room on the board for public computations with plate fields. -/
structure PlateRoom (p : Params) (b : Board) : Prop where
  low : Nat.card p.Low ≤ b.K
  port : Nat.card p.Port ≤ b.H
  var : p.q * p.wordMax + 1 ≤ b.L
  total : p.q * p.statMax + 1 ≤ b.L
  header : 2^p.headerBits ≤ b.L
  factor : 2^(p.s+5) ≤ b.L
  vol : p.T * p.P < 2^b.H
  inExp : p.S^2 + 1 < 2^b.H
  outExp : 10*p.c*p.E + 1 < 2^b.H

structure PlateSize (b : Board) (A V P : Type) : Prop where
  tasks : Nat.card A ≤ b.W 16440
  vars : Nat.card V ≤ b.W 16440
  pins : Nat.card P ≤ b.W 16440

namespace Typecheck
variable (p : Params) (A V P : Type)

/-- Relaxed plate type: only field caps. -/
abbrev Fields :=
  (V → Fin (p.q * p.wordMax + 1)) ×
  (A → Fin (2^p.headerBits)) ×
  (A → p.Port → Fin (p.q * p.statMax + 1)) ×
  (A → p.Port → Option (V ⊕ P)) ×
  (A → p.Port → p.Low)

variable {p A V P}
def plate (x : Fields p A V P) : Plate p A V P where
  width v := x.1 v
  header a := x.2.1 a
  total a i := x.2.2.1 a i
  ref := x.2.2.2.1
  shift := x.2.2.2.2

variable [Fintype A]


def fields (x : Plate.Typed p A V P) : Fields p A V P :=
  ((fun v => ⟨x.1.width v, Nat.lt_succ_of_le (x.2.width v)⟩),
   (fun a => ⟨x.1.header a, x.2.header a⟩),
   (fun a i => ⟨x.1.total a i, Nat.lt_succ_of_le (x.2.total a i)⟩),
   x.1.ref,x.1.shift)

lemma plate_fields (x : Plate.Typed p A V P) : plate (fields x) = x.val := rfl

def test (m : Plate p A V P) :=
  (decide (2^(p.s+5) * (∑ a, ∑ r, m.traffic a r) ≤ p.T * p.P),
   (fun v => decide (0 < Source.hist (Function.uncurry m.ref) (some (.inl v)))),
   (fun i => Source.hist (Function.uncurry m.ref) (some (.inr i))))

lemma test_ok (tasks : Fintype.card A * p.q * hpow p.n (15/100) ≤ p.T * p.P)
    (x : Fields p A V P) :
    test (plate x) = (true,(fun _ => true),(fun _ => 1)) ↔ (plate x).Valid := by
  simp only [test, Prod.mk.injEq, funext_iff, decide_eq_true_eq,
    Source.hist_pos, Source.hist_one, Function.uncurry]
  constructor
  · rintro ⟨t,v,i⟩
    exact ⟨tasks,
      (fun v => Nat.le_of_lt_succ (x.1 v).isLt),
      (fun a => (x.2.1 a).isLt),
      (fun a i => Nat.le_of_lt_succ (x.2.2.1 a i).isLt),
      (fun h => Prod.exists.mp (v h)), i, t⟩
  · intro g
    exact ⟨g.traffic, fun h => Prod.exists.mpr (g.has_var h), g.has_pin⟩


open Source Checkable

variable [Fintype V] [Fintype P]
variable (room : PlateRoom p b) (size : PlateSize b A V P)
include room size

lemma coarse :
    Checkable (b.tier 4) (fun x : Fields p A V P => (plate x).code) := by
  obtain ⟨_,_,_⟩ := size
  obtain ⟨l,i,w,t,h,_⟩ := room
  have a := (fin (w.trans_lt b.bits)).array b V
  have g := (fin (h.trans_lt b.bits)).array b A
  have u := ((fin (t.trans_lt b.bits)).pi p.Port).array b A
  have r : Fintype.card (Option (V ⊕ P)) ≤ b.L := by board_size
  have q : Fintype.card p.Low ≤ b.L := by board_size
  have e := ((index (Fintype.equivFin _) (r.trans_lt b.bits)).pi p.Port).array b A
  have f := ((index (Fintype.equivFin _) (q.trans_lt b.bits)).pi p.Port).array b A
  exact a.pair (g.pair (u.pair (e.pair f)))

lemma read :
    Reads (b.tier 100) (fun x : Fields p A V P => (plate x).code) (fun x => test (plate x)) := by
  obtain ⟨_,_,_⟩ := size
  obtain ⟨l,i,w,_,_,factor,vol,_⟩ := room
  let z := Source.of b (fun x : Fields p A V P => (plate x).code)
  change z.Got 100 _
  have width := z.input.fst.amt1 (fun x v => (x.1 v).isLt.le.trans w)
  let ref x := Function.uncurry (plate (p := p) (A := A) (V := V) (P := P) x).ref
  have rr : Fintype.card (Option (V ⊕ P)) ≤ b.L := by board_size
  have r : z.Reg 2 ref :=
    z.input.snd.snd.snd.fst.uncurry.parse (fun a => (Fintype.equivFin _ a).val)
      (Fin.val_injective.comp (Fintype.equivFin _).injective)
      (Fits.nat (fun a => (Fintype.equivFin _ a).isLt.trans (rr.trans_lt b.wide_gt)))
  have freq := r.histogram
  have hv := (z.numeral 0).lt (freq.reindex (fun v => some (.inl v)))
  have hi := (freq.reindex (fun i => some (.inr i))).got
  let weight (x : Fields p A V P) : Option (V ⊕ P) → ℕ
    | some (.inl v) => (plate x).width v
    | _ => 0
  have hw : z.Amt 0 1 weight := by
    constructor
    · let f (a : V → ℕ) : Option (V ⊕ P) → ℕ
        | some (.inl v) => a v
        | _ => 0
      exact width.got.map (f := f) (Wired.pi (fun
        | some (.inl v) => Wired.id.app v
        | some (.inr _) => Wired.const 0
        | none => Wired.const 0))
    · intro x o
      cases o with
      | none => exact b.cap_pos _
      | some t =>
        cases t with
        | inl v => exact width.bound _ _
        | inr _ => exact b.cap_pos _
  have traffic : z.Amt 4 1 (fun x => Function.uncurry (plate x).traffic) :=
    hw.gather r
  have lim : z.Amt 0 1 (fun _ (_ : Unit) => p.T*p.P) :=
    (z.const _).amt fun _ _ => by rwa [b.cap_one]
  have ht := (((z.numeral _ factor).mul traffic.rowSum.sum).le lim).app ()
  exact (ht.pair (hv.pair hi)).up

lemma plate_check (tasks : Fintype.card A * p.q * hpow p.n (15/100) ≤ p.T * p.P) :
    Checkable (b.tier 101) (id : Plate.Typed p A V P → _) := by
  have k : Checkable (b.tier 101) (fun x : Plate.Typed p A V P => x.1.code) := by
    refine ((coarse room size).restrict fields
      (fun _ _ h => Subtype.ext (congrArg plate h))
      (read room size) _
      (fun x => (test_ok tasks (fields x)).mpr x.2)
      (fun a h => ⟨⟨plate a,(test_ok tasks a).mp h⟩,rfl⟩)).mono (b.tier_add 4 100)
  apply k.via
  intro Ω g y a
  constructor
  · rintro h _ ⟨_,⟨s,hs,rfl⟩,rfl⟩; exact h s hs
  · intro h s hs; exact h _ ⟨_,⟨s,hs,rfl⟩,rfl⟩

lemma output_check (tasks : Fintype.card A * p.q * hpow p.n (15/100) ≤ p.T * p.P) :
    Checkable (b.tier 103) (id : p.InExp × p.OutExp × Plate.Typed p A V P → _) :=
  (exponent room.inExp).pair ((exponent room.outExp).pair (plate_check room size tasks))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Typecheck
