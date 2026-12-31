module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Labels
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketExpression.Syntax

/-!
# Cargo address decks

Assign a Book family per crew with dyadic addresses; each slot
is identified by its semantic tag (`cell`). Thus layout clients need
not work directly with Book indices or page types.
-/

open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ResponseSwitch

open PacketExpression LocalizedVorticity

variable {m : Dim} {p : Phase}

/-- Address layouts; use default product and Unit addresses.
These are data (e.g. Y and U may have different layouts even if
they have equal cardinalities). -/
structure Layout (m : Dim) where
  y : Book.Addr m.Y
  u : Book.Addr m.U
  j : Book.Addr m.J
  z : Book.Addr m.Z
  replica : Book.Addr m.Replica

namespace Layout

variable (a : Layout m)

abbrev addr : (w : Dim.Width) → Book.Addr (m.width w)
  | .y => a.y
  | .u => a.u
  | .j => a.j
  | .z => a.z
  | .one => inferInstanceAs (Book.Addr Unit)

abbrev page (w : Dim.Width) : Alf := ⟨_, inferInstance, a.addr w⟩
abbrev Y : Alf := a.page .y
abbrev U : Alf := a.page .u
abbrev J : Alf := a.page .j
abbrev Z : Alf := a.page .z
abbrev Replica : Alf := ⟨_, inferInstance, a.replica⟩

abbrev dst (b : m.Block p) : Alf := a.page b.dst
abbrev src (b : m.Block p) : Alf := a.page b.src
abbrev cell (b : m.Block p) : Alf := (a.dst b).prod (a.src b)
abbrev full (b : m.Block p) : Alf := (a.cell b).prod a.Replica

/-- The private books as a family with addresses. -/
abbrev books (p : Phase) : Fam := .of fun b : m.Book p => a.full b.block

/-! ### Page count lemmas -/

variable {L : ℝ} (h : ∀ {p} (b : m.Book p), (Fintype.card b.Page : ℝ) ≤ L)
include h

omit h in
private theorem le_pair (A B : Alf) : A.size ≤ (A.prod B).size := by
  rw [Alf.size_prod]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Alf.one_le_size _)

theorem full_size (b : m.Block p) : (a.full b).size ≤ L :=
  h (.fromKey b 0 (.inl ()) (0, true))

theorem cell_size (b : m.Block p) : (a.cell b).size ≤ L :=
  (le_pair ..).trans (a.full_size h b)

theorem page_size (w : Dim.Width) : (a.page w).size ≤ L := by
  have fit {p} (b : m.Block p) : (a.dst b).size ≤ L :=
    (le_pair ..).trans (a.cell_size h b)
  cases w with
  | y => exact fit (.tune 0)
  | j => exact fit (.emit 0)
  | u => exact fit .static
  | z => exact fit .bias
  | one => exact Alf.size_unit.le.trans ((Alf.one_le_size _).trans (fit .bias))

end Layout

/-- Layout and other books in the same script context.
The private books of the other chamber fit here as well. -/
structure Frame (m : Dim) extends Layout m where
  extra : Fam
  signals : Fam

namespace Frame

variable (f : Frame m) (p : Phase)

/-- Console context. -/
abbrev ctx : Ctx :=
  { b := ((Fam.singleton .unit).sum (f.toLayout.books p)).sum f.extra
    s := f.signals }

abbrev plus : (f.ctx p).b.I := .inl (.inl ())
abbrev priv (b : m.Book p) : (f.ctx p).b.I := .inl (.inr b)

end Frame

end StableCascade.ResponseSwitch

namespace StableCascade.MemoryGeometry
open PacketExpression
open LocalizedVorticity Book
open ResponseSwitch (Phase)

/-- Address choices. -/
structure Deck (d : Dim) where
  con : ResponseSwitch.Layout d.toDim
  raw (s : Station) : Addr (d.Raw s)
  session : Addr d.GR

namespace Deck

variable {d : Dim} (D : Deck d)

abbrev Raw (s : Station) : Alf := ⟨_, inferInstance, D.raw s⟩
abbrev GR : Alf := ⟨_, inferInstance, D.session⟩

abbrev paint (s : Station) : Bundle (d.Paint s) :=
  .repeatBook (Fin 3) (D.Raw s)

abbrev pigment (s : Station) : Bundle (d.Pigment s) :=
  .sum (.singleton (D.Raw s)) (.repeatBook _ (D.Raw s))

abbrev gradient : Bundle d.Gradient :=
  .repeatBook _ ((D.Raw .ord).prod D.con.Z)

abbrev pocket : (s : Station) → Bundle (d.Pocket s)
  | .ord => .sum (D.pigment .ord) D.gradient
  | .spec => D.pigment .spec

abbrev inscription : Bundle (d.Pocket .ord ⊕ d.Pocket .spec) :=
  .sum (D.pocket .ord) (D.pocket .spec)

abbrev wand : Bundle d.Wand := .sum (.singleton .unit) D.inscription

abbrev bank (p : Phase) : Bundle (d.cell (.bank p)) := .id (D.con.books p)

/-- All Books of a crew. -/
def roll : (c : Crew) → Bundle (d.cell c)
  | .bank p => D.bank p
  | .data => D.wand
  | .mic => .singleton D.con.Y
  | .queue => .series d.Lag (.sum (.singleton D.con.Y) (.singleton D.con.U))
  | .sign => .repeatBook (Fin 3) D.con.J
  | .seed => .singleton .unit
  | .analog => .singleton D.con.U

abbrev cargo (p : Phase) : Bundle (d.Cargo p) :=
  .choice fun c : Crew.Worker p => D.roll c

abbrev port (p : Phase) : Bundle (d.Port p) :=
  .sum (D.roll (Crew.busy p)) (D.cargo p)

abbrev corn : Bundle d.Corn := .sum (D.cargo .late) (D.port .early)

abbrev husk : Bundle d.Husk := .sum (D.roll .sign) D.corn

abbrev hand : Bundle d.Hand := .sum D.wand (.singleton D.con.Z)

end Deck

end StableCascade.MemoryGeometry

/-!
# Space allowance for Book families
-/

namespace StableCascade
open PacketExpression MemoryGeometry
open ResponseSwitch (Phase)

namespace MemoryGeometry

/-- Parameters easy to pin on both spatial grids. -/
structure Allowance (d : Dim) (n : ℕ) (δ Do Dt : ℝ) : Prop where
  large : 1e20 ≤ δ
  small : δ ≤ (n : ℝ) ^ (0.0001 : ℝ)
  K : d.K ≤ δ
  masks : d.masks ≤ δ
  lag : d.d ≤ δ
  le : Dt ≤ Do
  pages {p : Phase} (b : d.Book p) : Fintype.card b.Page ≤ Dt
  books (p : Phase) : Fintype.card (d.Book p) ≤ δ
  session : Fintype.card d.GR ≤ Do
  ord : Fintype.card (d.Raw .ord) ≤ Do
  gradient : Fintype.card (d.Raw .ord × d.Z) ≤ Do
  spec : Fintype.card (d.Raw .spec) ≤ Dt

end MemoryGeometry

namespace PacketExpression.Fam

structure Small (F : Fam) (books pages : ℝ) : Prop where
  count : F.count ≤ books
  fits : F.Fits pages

variable {F G : Fam} {b c p q : ℝ}

theorem Small.mono (hb : b ≤ c) (hp : p ≤ q) (h : F.Small b p) :
    F.Small c q := ⟨h.count.trans hb, h.fits.mono hp⟩

theorem Small.sum (hf : F.Small b p) (hg : G.Small c p) :
    (F.sum G).Small (b + c) p :=
  ⟨by rw [count_sum]; exact add_le_add hf.count hg.count,
   fits_sum.mpr ⟨hf.fits, hg.fits⟩⟩

theorem Small.singleton {A : Alf} (h : A.size ≤ p) :
    (singleton A).Small 1 p :=
  ⟨(count_singleton A).le, fits_singleton.mpr h⟩

theorem Small.choice {I : Type} [Fintype I] {F : I → Fam}
    (h : ∀ i, (F i).Small b p) :
    (choice F).Small (Fintype.card I * b) p := by
  refine ⟨?_, fits_choice.mpr fun i => (h i).fits⟩
  rw [count_choice]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).count)

end PacketExpression.Fam

namespace MemoryGeometry.Allowance

variable {d : Dim} {n : ℕ} {δ Do Dt : ℝ}
variable (a : Allowance d n δ Do Dt) (D : Deck d)
include a

theorem base : (10 : ℝ) ^ 5 ≤ n := by pay [a.large, a.small]

theorem lanes : 100000 ≤ n := by
  change 10 ^ 5 ≤ n
  exact_mod_cast a.base

theorem page (w) : (D.con.page w).size ≤ Do :=
  (D.con.page_size a.pages w).trans a.le

theorem bank (p : Phase) : (D.bank p).Small δ Do :=
  ⟨a.books p, fun b => (a.pages b).trans a.le⟩

private theorem pigment {s : Station} {L} (h : (D.Raw s).size ≤ L) :
    (D.pigment s).Small (δ ^ 2) L := by
  have hh := (.singleton h : (Fam.singleton (D.Raw s)).Small _ _)
  have hr : (Bundle.repeatBook (Fin 3 × d.Depth) (D.Raw s)).Small (3 * d.K) L :=
    ⟨by simp [ResponseSwitch.Dim.Depth], fun _ => h⟩
  exact (hh.sum hr).mono (by pay [a.large, a.K]) le_rfl

theorem pocket_spec : (D.pocket .spec).Small (δ ^ 2) Dt := a.pigment _ a.spec

private theorem grad : D.gradient.Small (δ ^ 2) Do := by
  refine ⟨?_, fun _ => a.gradient⟩
  simp [ResponseSwitch.Dim.Depth]
  pay [a.large, a.K]

theorem pocket_ord : (D.pocket .ord).Small (δ ^ 3) Do :=
  ((a.pigment D a.ord).sum (a.grad D)).mono (by pay [a.large]) le_rfl

theorem inscription : D.inscription.Small (δ ^ 4) Do :=
  ((a.pocket_ord D).sum ((a.pocket_spec D).mono le_rfl a.le)).mono (by pay [a.large]) le_rfl

theorem wand : D.wand.Small (δ ^ 5) Do :=
  ((Fam.Small.singleton (a.page D .one)).sum (a.inscription D)).mono (by pay [a.large]) le_rfl

theorem hand : D.hand.Small (δ ^ 6) Do :=
  ((a.wand D).sum (.singleton (a.page D .z))).mono (by pay [a.large]) le_rfl

theorem paint_ord : (D.paint .ord).Small 3 Do :=
  ⟨by simp, fun _ => a.ord⟩

theorem paint_spec : (D.paint .spec).Small 3 Dt :=
  ⟨by simp, fun _ => a.spec⟩

theorem roll (c : Crew) : (D.roll c).Small (δ ^ 5) Do := by
  have o : 1 ≤ δ ^ 5 := by pay [a.large]
  cases c with
  | bank p => exact (a.bank D p).mono (by pay [a.large]) le_rfl
  | data => exact a.wand D
  | mic => exact (Fam.Small.singleton (a.page D .y)).mono o le_rfl
  | seed => exact (Fam.Small.singleton (a.page D .one)).mono o le_rfl
  | analog => exact (Fam.Small.singleton (a.page D .u)).mono o le_rfl
  | sign =>
    have s : (D.roll .sign).Small 3 Do := by
      rw [Deck.roll]
      exact ⟨by simp, fun _ => a.page D .j⟩
    exact s.mono (by pay [a.large]) le_rfl
  | queue =>
    have s := (Fam.Small.singleton (a.page D .y)).sum (.singleton (a.page D .u))
    exact (Fam.Small.choice fun _ : d.Lag => s).mono
      (by simp [ResponseSwitch.Dim.Lag]; pay [a.large, a.lag]) le_rfl

omit a in
theorem card_crew : Fintype.card Crew = 8 := by
  have h : Finset.univ = ({.bank .late, .bank .early, .data, .mic, .queue, .sign, .seed,
      .analog} : Finset Crew) := by
    ext c
    cases c
    case bank p => cases p <;> simp
    all_goals simp
  rw [Fintype.card, h]
  decide

omit a in
theorem card_crew_le (P : Crew → Prop) [Fintype {c // P c}] :
    (Fintype.card {c // P c} : ℝ) ≤ 8 := by
  exact_mod_cast (Fintype.card_subtype_le P).trans card_crew.le

theorem cargo (p : Phase) : (D.cargo p).Small (δ ^ 6) Do := by
  have h : (Fintype.card (Crew.Worker p) : ℝ) ≤ 8 := card_crew_le _
  exact (Fam.Small.choice fun c : Crew.Worker p => a.roll D c).mono
    (by pay [a.large, h]) le_rfl

theorem port (p : Phase) : (D.port p).Small (δ ^ 7) Do :=
  ((a.roll D _).sum (a.cargo D p)).mono (by pay [a.large]) le_rfl

theorem corn : D.corn.Small (δ ^ 8) Do :=
  ((a.cargo D _).sum (a.port D _)).mono (by pay [a.large]) le_rfl

theorem husk : D.husk.Small (δ ^ 9) Do :=
  ((a.roll D _).sum (a.corn D)).mono (by pay [a.large]) le_rfl

end MemoryGeometry.Allowance
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
