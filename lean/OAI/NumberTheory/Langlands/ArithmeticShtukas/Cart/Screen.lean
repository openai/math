module
public import OAI.NumberTheory.Langlands.Vault
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Docket
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Strand
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Hearth

/-!
# The cinema

A reader across an entire retake is built on common annual
geometry (Screen). The non-annual parameters (Session) include
station marking and office duo. They are allowed to vary freely,
as long as all sessions can honor the same annual price schedule
on live packets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

open LatticeModifications PIT Supply Filter
open scoped Ac

variable {I J D ι : Type} {U : UFrame I} {M : Machine I}

structure Screen (M : Machine I) extends Viewer M where
  paper : Coat.Paper M.R
  store : paper.Storage
  hall : I → Heart
  film i : Coat.Film (lamp i).eye (paper.ink i).toMedium (hall i)
  factor : I → ℝ
  nonneg : ∀ i, 0 ≤ factor i
  level i X : factor i * ((film i).wash X).scale = (lamp i).factor

namespace Screen

variable (s : Screen M)

def retrace (σ : J → I) : Screen (M.retake σ) where
  lamp j := s.lamp (σ j)
  mask j := s.mask (σ j)
  paper :=
    { coat := fun j => s.paper.coat (σ j)
      ink := fun j => s.paper.ink (σ j) }
  store j := s.store (σ j)
  hall j := s.hall (σ j)
  film j := s.film (σ j)
  factor j := s.factor (σ j)
  nonneg j := s.nonneg (σ j)
  level j := s.level (σ j)

abbrev Prices (D : Type) := D → Bool → Plate s.lamp

def reprint (d : s.Prices D) (σ : J → I) : (s.retrace σ).Prices D :=
  fun y b j => d y b (σ j)

def air (U : UFrame I) : Coat.Air U s.hall :=
  ⟨s.factor, s.nonneg⟩

def reel (U : UFrame I) : Coat.Reel (fun i => (s.lamp i).eye)
    (ridge U (fun i => (s.lamp i).film)) s.paper (s.air U) where
  film := s.film
  level X := Eventually.of_forall fun i => s.level i (X i)

/-- Ambient room. -/
abbrev mount (p : Batch M.N) (i) := (s.store i).packet (s.lamp i).eye (p i)

abbrev room (p) (i) := (s.film i).v (s.mount p i).wire

def price (d : s.Prices D) (x : Sheet M.N D) (r : Receipts M x.box)
    (b : Bool) (i) : Sb (s.room x.box i) :=
  (s.film i).wash _ ((s.mount x.box i).q.pull ((d x.tag.yaw b).claim r i))

def Fits (p q) (f : MX M p q) (i) (a : Mor (s.room p i) (s.room q i)) : Prop :=
  ∃ c, (s.paper.ink i).ok c ∧ (s.film i).sp c = a ∧
    (s.mount p i).Fits (s.mount q i) c ((s.lamp i).eye.map (f.val i (s.mask i)).eval)

/-- Uniformly chosen room operator. -/
theorem exists_map {p q} {f : MX M p q} (h : s.paper.guard.OK U f) :
    ∃ a : ∀ i, Mor (s.room p i) (s.room q i), ∀ᶠ i in U.f, s.Fits p q f i (a i) := by
  let a (i) := Classical.epsilon (s.Fits p q f i)
  refine ⟨a, h.mono fun i hi => Classical.epsilon_spec ?_⟩
  obtain ⟨c, ok, fit⟩ := (s.store i).visible_eval (s.lamp i).eye (hi (s.mask i))
  exact ⟨_, c, ok, rfl, fit⟩

/-- Bounds the user-selected desk parameters not shared along rows
(the filter of `seat` is unused). -/
structure Session (D ι : Type) where
  seat : Station I
  duo : Duplex s.lamp D
  head : PIT.Heading D ι
  mark : I → Marker

namespace Session

variable {s} (S : s.Session D ι) (U : UFrame I)

abbrev st : Station I := { S.seat with U }

abbrev office : Office M D :=
  ⟨s.toViewer, S.duo⟩

variable [Serre.Available.{0}]

abbrev kiosk := S.office.kiosk (S.st U) s.store

def desk : Desk M D ι where
  st := S.st U
  head := S.head
  read := (S.kiosk U).turns (s.reel U)
  mark := S.mark
  allow x y f := (S.office.lease (S.st U)).pass false x y f ∧ s.paper.guard.OK U f

abbrev view (x : Sheet M.N D) : (Coat.foyer (s.air U).plan.cat).cat :=
  (S.desk U).read.obj x

def stage (x : Sheet M.N D) : Sq ((s.air U).obj (s.room x.box)) (S.view U x).1 :=
  (s.reel U).q ((S.kiosk U).strip x)

/-- Live session; advertised prices honored. -/
structure Active (d : s.Prices D) : Prop where
  valuable {x : Sheet M.N D} : Lit (S.st U) S.head x → Valuable (S.st U) S.head x
  stout {x} : Valuable (S.st U) S.head x → S.office.Stout (S.st U) x
  honest : S.office.Honest (S.st U) S.head d

namespace Active

variable {S U} {d : s.Prices D} {x y : Sheet M.N D}
variable (h : S.Active U d)

include h

theorem worthy (live : (S.desk U).On x) : Valuable (S.st U) S.head x :=
  h.valuable ⟨⟨_, live.marked⟩, live.live⟩

theorem receipts (live : (S.desk U).On x) :
    ∃ r : Receipts M x.box, r.Valid U :=
  ⟨_, (h.stout (h.worthy live)).auth⟩

theorem price_rim (live : (S.desk U).On x) {r : Receipts M x.box} (hr : r.Valid U) (b) :
    (S.stage U x).rim b =
      (s.air U).plan.sub ((s.air U).obj (s.room x.box)) (s.price d x r b) := by
  have rim := h.honest.rim s.store (s.reel U) (h.worthy live) b hr
  exact rim

theorem square (hx : (S.desk U).On x) (hy : (S.desk U).On y)
    {f} (hf : (S.desk U).allow x y f)
    (a : ∀ i, Mor (s.room x.box i) (s.room y.box i))
    (ha : ∀ᶠ i in U.f, s.Fits x.box y.box f i (a i)) :
    (S.stage U x).Square (S.stage U y) ((s.air U).plan.map _ _ a)
      ((Coat.foyer _).incl.map ((S.desk U).read.map x y f)) := by
  have lic : (S.kiosk U).License x y f :=
    ((h.stout (h.worthy hx)).pass (h.stout (h.worthy hy)).toTight
      s.store f false hf.1 hf.2).1
  exact lic.play (s.reel U) a ha

end Active
end Session
end Screen

/-! ## Retaking slips along arbitrary year maps -/

variable {p : Batch M.N}

private def slice (r : Receipts M p) (σ : J → I) :
    Receipts (M.retake σ) (p.retake σ) :=
  fun j k =>
    let s := r (σ j) k
    ⟨s.root, s.rest, s.fee⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Screen

open LatticeModifications PIT Supply Filter
open scoped Ac

variable {I : Type} {U : UFrame I} {J : I → Type} {V : ∀ i, UFrame (J i)}
variable {M : Machine (Sigma J)} {s : Screen M} {D ι : Type}

private theorem slice_valid {p} {r : Receipts M p} (h : r.Valid (U.bind V)) :
    ∀ᶠ i in U.f, (slice r (Sigma.mk i)).Valid (V i) := by
  filter_upwards [U.eventually_bind.mp h] with i hi
  apply hi.mono
  intro j hj k
  exact ⟨(hj k).principal, (hj k).rest, (hj k).mint⟩

/-! ## The Fubini strand -/

variable [Serre.Available.{0}]
variable {S : s.Session D ι} {d : s.Prices D}
    {T : ∀ i, (s.retrace (Sigma.mk i)).Session D ι}
variable (flat : S.Active (U.bind V) d)
    (row : ∀ᶠ i in U.f, (T i).Active (V i) (s.reprint d (Sigma.mk i)))

local notation "F" => U.bind V
local notation "rows" => (fun i => Session.desk (T i) (V i))

include flat row

variable {x : Sheet M.N D} {w : I → Col → ℚ}

theorem same_price
    (h : Holds U Sigma.mk (S.desk F) rows x w) (b) :
    ∃ c : ∀ k, Sb (s.room x.box k),
      (S.stage F x).rim b = (s.air F).plan.sub _ c ∧
      ∀ᶠ i in U.f,
        ((T i).stage (V i) (snip x (Sigma.mk i) (w i))).rim b =
          ((s.air F).pane i).plan.sub _ (fun j => c ⟨i, j⟩) := by
  obtain ⟨r, hr⟩ := flat.receipts h.flat
  refine ⟨_, flat.price_rim h.flat hr b, ?_⟩
  filter_upwards [row, h.rows, slice_valid hr] with i q hi ri
  have rim := q.price_rim hi ri b
  -- Even though the annual slip type changes, signed rates
  -- agree definitionally on the sliced slips.
  exact rim

def patch (h : Holds U Sigma.mk (S.desk F) rows x w) :
    (s.air F).Patch (S.view F x) (fun i => (T i).view (V i) (snip x (Sigma.mk i) (w i))) where
  X := s.room x.box
  flat := S.stage F x
  row i := (T i).stage (V i) (snip x (Sigma.mk i) (w i))
  low := same_price flat row h true
  high := same_price flat row h false

/-- Fubini identification for readings: the clasped hull
is the finite assembly part of the full vault identification,
on the activity domain. No assumptions off untaken rows. -/
def strand : Strand U Sigma.mk (S.desk F) rows where
  E := (s.air F).current.E
  scales := (s.air F).current.scales
  clasp h := (patch flat row h).clasp
  rel {p w q v} hp hq {f} hf k := by
    obtain ⟨a, ha⟩ := s.exists_map hf.2
    refine (patch flat row hp).clasp_rel (patch flat row hq) a ?_ ?_
    · exact flat.square hp.flat hq.flat hf a ha
    · filter_upwards [hp.rows, hq.rows, k, row, U.eventually_bind.mp ha] with i p' q' hf' r hr
      exact r.square p' q' hf' (fun j => a ⟨i, j⟩) hr

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Screen
