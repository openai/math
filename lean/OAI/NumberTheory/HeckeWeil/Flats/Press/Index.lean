module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Compressed
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Prefix
public import OAI.NumberTheory.HeckeWeil.Flats.Press.File

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit Classical

variable {c : Scale}

namespace Format

variable (f : Format c)

/-- Cable family by base and outgoing direction. -/
@[oom_inline] abbrev Arc := f.B × f.D

/-- Claimed width totals per arc. -/
@[oom_inline] abbrev Totals := Form c f.B f.D

/-- One offset per outgoing direction. -/
@[oom_inline] abbrev Locator := f.D → Span f.X (f.loadCap + 1)

/-- Extended header. -/
@[oom_inline] abbrev Front := Header f × f.Totals

end Format

/-- Static parameters of indexing; `p` where to put the offset file. -/
structure Index (f : Format c) where
  s : Stock f
  w : Weight
  p : Placement c f.B

namespace Index

/-- Encode offsets. -/
def enc (f : Format c) : f.Locator ↪ Word c :=
  (file_encode (short_of_width _ _ (by oom))).some

/-- Decode offsets. -/
def dec (f : Format c) := Function.invFun (enc f)

lemma dec_enc (f : Format c) (l : f.Locator) : dec f (enc f l) = l :=
  Function.leftInverse_invFun (enc f).injective _

variable {f : Format c} (k : Index f)

/-- Cable width from metadata (clipped). -/
def len (m : Word c) (d : f.D) : Fin (f.loadCap + 1) :=
  ⟨min ((k.s.gate m).w (d, false)) f.loadCap, by omega⟩

/-- Widths by lane on arc (clipped). -/
def stripe (b : f.File) (e : f.Arc) (i : f.X) := k.len (b (e.1, i)) e.2

/-- Canonical offset file. -/
def offsets (b : f.File) : f.File :=
  fun z => enc f (fun d => spool (k.stripe b (z.1, d)) z.2)

/-- Canonical totals. -/
def totals (b : f.File) : f.Totals := fill c fun z d => (k.len (b z) d).val

lemma totals_eq (b : f.File) (v : f.B) (d : f.D) :
    (k.totals b v d).val = ∑ i, (k.len (b (v, i)) d).val :=
  fill_eq _ _ _ _ (by oom)

/-- Final exponent window. -/
def window (a : Header f) : Prop :=
  a.exponent.val.natAbs < aim c + target c

/-- Canonical indexing within window. -/
def fit (a : Header f) (b : f.File) (t : f.Totals) (z : f.File) : Prop :=
  window a ∧ z = k.offsets b ∧ t = k.totals b

/-- Tape for offset file. -/
def tape := k.p.tape k.s.o

/-- Indexed row stage. -/
abbrev stage : Stage c where
  Public := f.Front
  Local := f.File × f.File
  view u := (k.s.tape.get u, k.tape.get u)
  ok a b := k.s.Valid k.w (target c) a.1 b.1 ∧ k.fit a.1 b.1 a.2 b.2
  value a b := k.s.value a.1 b.1

/-- A valid indexed leaf. -/
structure Point where
  front : f.Front
  files : f.File × f.File
  ok : k.stage.ok front files

/-- Single lane's check and contribution to reported totals. -/
def check (i : f.X) (m l z y : Word c) : Mark f.D :=
  (z = enc f (fun d => spool.step i (dec f y d) (k.len l d)),
    fun d => (k.len m d).val)

/-- Lane mark on actual files. -/
def checks (b z : f.File) (v : f.B) (i : f.X) :=
  k.check i (b (v, i)) (b (v, spool.prev i)) (z (v, i)) (z (v, spool.prev i))

lemma spec (b z : f.File) (t : f.Totals) :
    (∀ v, Claims (k.checks b z v) (t v)) ↔ z = k.offsets b ∧ t = k.totals b := by
  rw [claims_iff _ (k.totals b) (k.totals_eq b)]
  refine and_congr_left' ?_
  rw [Prod.forall]
  simp only [checks, check]
  constructor
  · intro h
    funext ⟨v, i⟩
    have e (d) := spool.unique (k.stripe b (v, d)) (fun i => dec f (z (v, i)) d)
      (fun i => by rw [h v i, dec_enc]; rfl) (spool.prev i)
    rw [h v i]
    exact congrArg (enc f) (funext fun d => by rw [e]; exact spool.step_eq ..)
  · rintro rfl v i
    simp only [offsets, dec_enc]
    exact congrArg (enc f) (funext fun d => (spool.step_eq ..).symm)

/-- Lap on two chunks (row metadata and offsets). -/
def test (_ : Unit) (i : f.X) (box : Bool → Bits c.q) : Mark f.D :=
  k.check i (k.s.o.see (box false) i) (k.s.o.see (box false) (spool.prev i))
    (k.s.o.see (box true) i) (k.s.o.see (box true) (spool.prev i))

lemma test_read (a : Unit) (i : f.X) (label : Bool → c.Size) :
    Read (fun x => k.test a i (x ∘ label)) (fun _ => probe c) :=
  ((((k.s.o.read (label false) i).pair (k.s.o.read _ _)).pair
    ((k.s.o.read _ _).pair (k.s.o.read _ _))).map
      (fun p => k.check i p.1.1 p.1.2 p.2.1 p.2.2)).le fun _ => by oom

/-- Chunks for indexing jobs. -/
def src (v : f.B) (b : Bool) := if b then k.p.loc v else k.s.p.loc v

/-- Protocol: one job per base verifies canonical extension; public window filter. -/
abbrev draft (w : Validator c Unit Bool f.D) :
    Draft (k.s.stage k.w (target c)) k.stage where
  Seed := f.Totals
  Secret := f.File
  Index := f.B
  tape := k.tape
  need := w.Need k.test
  valid := k.fit
  info := Prod.mk
  hide := Prod.mk
  jobs a t := (window a, w.jobs (fun _ => ()) t k.src)

variable (w : Validator c Unit Bool f.D)

lemma gates : Gates (k.draft w).plan (charge c - 1) := by
  change Gates (fun p : Header f × f.Totals =>
    ((p.1, p.2), window p.1, w.jobs (fun _ => ()) p.2 k.src)) _
  wire [window, w.jobs_gates (I := f.B) (by oom) (by oom)]; oom

lemma advance {n} (hn : n < c.p) (start : k.p.start = floorAt c n) :
    Advance (k.s.stage k.w (target c)) k.stage n 1 := by
  obtain ⟨w, hw⟩ := Validator.build k.test k.test_read (by oom) (by oom) (by oom) (by oom) hn
  refine ⟨k.draft w, {
    width_le := show width f.Totals ≤ _ from by oom
    count := show Nat.card f.B ≤ _ from by oom
    before := ?_
    after := start ▸ k.p.after k.s.o
    dict := hw
    gates := by rw [one_mul]; exact k.gates _
    view _ := rfl
    ok _ _ _ _ := And.intro
    load := ?_
    test := ?_
    near := ?_
  }⟩
  · rw [show floorAt c (n + 1) = k.p.start + strip c by rw [start]; simp [floorAt, add_mul]]
    exact k.p.before k.s.o
  · intro a b t z p _ _
    change (∑ v, (w.job () (t v) (k.src v)).uses p) ≤ _
    simp only [Validator.uses, Fintype.sum_bool, src, ite_true, ite_false, Bool.false_eq_true,
      sum_add_distrib]
    exact (add_le_add (k.p.charge p) (k.s.p.charge p)).trans (by oom)
  · intro a u t d x _ need
    change w.Need k.test d at need
    change audit d x u (window a, w.jobs (fun _ => ()) t k.src) =
      yes (k.fit a (k.s.tape.get u) t (k.tape.get u))
    rw [audit_eq, need.eval _ _ _ _ _ (k.checks (k.s.tape.get u) (k.tape.get u))
      (fun _ _ => rfl), spec, ← yes_and]
    rfl
  · intro a b x ok
    simp only [Draft.pay, draft, fit]
    by_cases h : window a
    · simp only [h, true_and, ite_and, sum_ite_eq', mem_univ, ↓reduceIte]
      exact Near.refl _
    · simp only [h, false_and, ite_false, sum_const_zero]
      exact Stock.Valid.far ok _ (not_lt.mp h)

/-- Claimed arc width. -/
def claim (a : f.Front) (e : f.Arc) := (a.2 e.1 e.2).val

/-- Total claimed width. -/
def total (a : f.Front) := ∑ e, claim a e

namespace Point

variable {k : Index f} (x : k.Point)

/-- Indexed leaf's row. -/
def row : f.Row := k.s.row x.front.1 x.files.1

lemma W : x.row.web.W ≤ target c := x.ok.1.W

lemma window : window x.front.1 := x.ok.2.1

/-- Cable widths by lane. -/
def bits (e : f.Arc) := k.stripe x.files.1 e

lemma bits_eq (e : f.Arc) (i) : (x.bits e i).val = x.row.width ((e.1, i), e.2) :=
  min_eq_left ((x.row.web.load_one _ _).trans (x.ok.1.load _))

lemma bits_sum (e : f.Arc) : ∑ i, (x.bits e i).val = claim x.front e := by
  rw [claim, x.ok.2.2.2, totals_eq]; rfl

lemma offset (e : f.Arc) (i) :
    dec f (x.files.2 (e.1, i)) e.2 = spool (x.bits e) i := by
  rw [x.ok.2.2.1, offsets, dec_enc]
  rfl

lemma total_eq : total x.front = x.row.web.W := by
  rw [total, Fabric.W, Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact sum_congr rfl fun v _ => by simp only [← x.bits_sum, x.bits_eq]; exact sum_comm

end OAI.NumberTheory.HeckeWeil.Flats.Press.Index.Point
