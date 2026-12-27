module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GermRig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Trail

/-!
# Unary marker rigs and seed certificates

Given unary words on a plot, we can wash them to the base shapes
on an arch marker and get a rig represented everywhere.
`Cert` captures a simultaneous modeling and endpoint control of
the wire measured against this rig, by a projector.

All here is in Seen, not in the quotient.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Germ
open P2 Log SharedCat Short ShelfSpot

variable {R : Realization} [R.World]
variable {α : Type} {b : Budget α} {B : α → AxBlock ℝ Unit} {w : α → Wrd Unit}
variable {x y : OTb b Unit} {s m l t : Cut (Ctrl b.u ℝ)}

abbrev Wire (R : Realization) [R.World] (B : α → AxBlock ℝ Unit) (w : α → Wrd Unit)
    (x : OTb b Unit) :=
  seats R B w (wire x)

abbrev Pin (R : Realization) [R.World] (B : α → AxBlock ℝ Unit) (w : α → Wrd Unit)
    (x : OTb b Unit) (t : Cut (Ctrl b.u ℝ)) :=
  seats R B w (mark () x t)

variable (R B w)

def read (x : OTb b Unit) (t : Cut (Ctrl b.u ℝ)) : Wire R B w x ⟶ Pin R B w x t :=
  (seats R B w).hop (rd () _ _)

def snip (x : OTb b Unit) (h : s ≤ t) : Pin R B w x t ⟶ Pin R B w x s :=
  (seats R B w).hop (short () _ h)

@[reassoc (attr := simp)]
lemma read_snip (x : OTb b Unit) (h : s ≤ t) :
    read R B w x t ≫ snip R B w x h = read R B w x s :=
  (seats R B w).hop_hop ..

@[simp]
lemma snip_self (x : OTb b Unit) (s : Cut (Ctrl b.u ℝ)) :
    snip R B w x (le_refl s) = 𝟙 _ :=
  (seats R B w).hop_id

@[reassoc (attr := simp)]
lemma snip_snip (x : OTb b Unit) (h : m ≤ t) (h' : s ≤ m) :
    snip R B w x h ≫ snip R B w x h' = snip R B w x (h'.trans h) :=
  (seats R B w).hop_hop ..

abbrev pinPanel (t : Cut (Ctrl b.u ℝ)) : Panel b Unit :=
  .ofList [iarch () t]

lemma safe (t : Cut (Ctrl b.u ℝ)) : (pinPanel t).Safe := Panel.safe_one _

lemma armed (t : Cut (Ctrl b.u ℝ)) : (pinPanel t).Armed Set.univ :=
  fun _ _ => ⟨t,Panel.guard_mem (by simp [pinPanel, iarch_eq])⟩

lemma pinOpen (t : Cut (Ctrl b.u ℝ)) : OpenOn R B (pinPanel t) {()} :=
  ((armed t).openOn R B).mono (Set.subset_univ _)

lemma pinLit (x : OTb b Unit) (t : Cut (Ctrl b.u ℝ)) :
    Lit R B w x (pinPanel t) :=
  (safe t).lit_all (armed t)

abbrev base : α → Wrd Unit := fun i => .base (w i).ι

def wipe : WashAll {()} w (base w) :=
  fun _ => .read _ () (fun _ _ => rfl)

def wipeIso (x : OTb b Unit) (t : Cut (Ctrl b.u ℝ)) :
    Pin R B w x t ≅ Pin R B (base w) x t :=
  (pinOpen R B t).iso (wipe w) x

def Fixed : Prop :=
  ∃ n, ∀ i, (w i).ι = n

variable {R} {M : ModelPlan} {n : ℕ∞}

structure Boot (C : Catalog R M n) (b : Budget α) (B : α → AxBlock ℝ Unit)
    (w : α → Wrd Unit) : Prop where
  ok : M.OK n b B (base w)

variable {B w} {C : Catalog R M n}

lemma Fixed.boot (C : Catalog R M n) (b : Budget α)
    (hw : Fixed w) (hB : ∀ i, M.Allows (B i)) : Boot C b B w := by
  obtain ⟨j,he⟩ := hw
  constructor
  rw [show base w = fun _ => .base j by funext i; simp [base,he]]
  exact .base b hB j

namespace Boot

variable (p : Boot C b B w)
include p

lemma hot (x : OTb b Unit) (t : Cut (Ctrl b.u ℝ)) :
    (C.station b B).HotSeat (base w) x (pinPanel t) :=
  (safe t).warm_all C p.ok (armed t)

def seatRig (x : OTb b Unit) (t : Cut (Ctrl b.u ℝ)) :
    Rig (saw R b B) (Pin R B (base w) x t) :=
  (p.hot x t).slot.seatRig (pinPanel t) x

def rig (x : OTb b Unit) (t : Cut (Ctrl b.u ℝ)) :
    Rig (saw R b B) (Pin R B w x t) :=
  (pinOpen R B t).washRig (wipe w) (p.hot x t).slot x

lemma represented (x : OTb b Unit) (t : Cut (Ctrl b.u ℝ)) :
    (p.rig x t).Represented :=
  (pinOpen R B t).represented _ (p.hot x t)

lemma lIso (x : OTb b Unit) (t : Cut (Ctrl b.u ℝ)) :
    (p.rig x t).LIso (p.seatRig x t) (wipeIso R B w x t) :=
  (pinOpen R B t).lIso_washRig ..

lemma lift (h : Step R B x (pinPanel s) y (pinPanel t)) :
    (p.rig x s).Lift (p.rig y t) (h.arrow w) :=
  h.wash_lift _ _ _ _ _

lemma split (h : Stripe x y (pinPanel s) (pinPanel m) (pinPanel t)) :
    (p.rig x s).LSM (p.rig y m) ((h.fst R B).arrow w) ∧
    (p.rig y m).LSE (p.rig y t) ((h.snd R B).arrow w) :=
  h.wash_split _ _ _ _ (p.hot x s) _ _

lemma lse_snip (x : OTb b Unit) (h : s ≤ t) :
    (p.rig x t).LSE (p.rig x s) (snip R B w x h) := by
  let d : Cut (Ctrl b.u ℝ) := ⟨_, sub_nonneg.mpr h⟩
  have hd : d + s = t := Subtype.ext (sub_add_cancel ..)
  exact (p.split (bar_tail (sub_add_cancel x (iarch () s).val) hd).stripe).2

lemma pull {β : Type} {c : Budget β} (r : β → α) (le : (b.comp r).LinLe c) :
    Boot C c (B ∘ r) (w ∘ r) :=
  ⟨p.ok.reindex r le⟩

end Boot

variable {β : Type} {c : Budget β}

def durPull (r : β → α) (le : (b.comp r).LinLe c) (s : Cut (Ctrl b.u ℝ)) :
    Cut (Ctrl c.u ℝ) :=
  ⟨Ctrl.reindex r le.lin s.val, fun i => s.prop (r i)⟩

lemma Boot.lIso_pull (p : Boot C b B w) (r : β → α) (le : (b.comp r).LinLe c)
    (x : OTb b Unit) (t : Cut (Ctrl b.u ℝ)) :
    ((p.rig x t).pull r le.le).LIso
      ((p.pull r le).rig (x.reindex r le.lin) (durPull r le t)) (.refl _) :=
  C.lIso_wash_pull r le (p.hot x t).slot
    ((p.pull r le).hot (x.reindex r le.lin) (durPull r le t)).slot
    x (pinOpen R B t) (wipe w)

abbrev MatrixFamily (w : α → Wrd Unit) :=
  ∀ i, Matrix (w i).ι (w i).ι ℤ

/-- A box-bounded equivariant endomorphism available to sensors. -/
structure Baton (w : α → Wrd Unit) where
  δ : MatrixFamily w
  box : BoxMat δ
  avail : ∀ i, (WAtom.coeff (w i) (w i) (δ i)).op.Avail
  commute : ∀ i p σ, Commute ((w i).coeff.act p σ) ((δ i).castInt _)

namespace Baton

instance : Zero (Baton w) where
  zero := {
    δ := 0
    box := .zero
    avail := fun i => (Brush.uniform (V:=∅) _
      (WW.Uniform.zero (List.Perm.refl (w i).atoms))).avail
    commute := by simp
  }

@[simp] lemma zero_δ : (0 : Baton w).δ = 0 := rfl

variable (d : Baton w)

def pull (r : β → α) : Baton (w ∘ r) where
  δ i := d.δ (r i)
  box := d.box.reindex r
  avail i := d.avail (r i)
  commute i := d.commute (r i)

def brush : BrushAll ∅ w w :=
  fun i => .coeff ∅ _ _ _ (d.avail i)

variable (R B)

def arrow (x : OTb b Unit) (P : Panel b Unit) : seat R B w x P ⟶ seat R B w x P :=
  (openOn_empty R B P).arrow d.brush x

lemma evidence (x : OTb b Unit) (P : Panel b Unit) :
    Evidence (ArchKeys ∅) (d.arrow R B x P) (fun i _ _ => (d.δ i).castInt _) :=
  (openOn_empty R B P).evidence d.brush x

@[simp] lemma zero_arrow (x : OTb b Unit) (P : Panel b Unit) :
    (0 : Baton w).arrow R B x P = 0 :=
  ((0 : Baton w).evidence R B x P).eq_zero (openOn_empty R B P).accurate (by simp)

abbrev onWire (x : OTb b Unit) : Wire R B w x ⟶ Wire R B w x :=
  d.arrow R B x .nil

abbrev onPin (x : OTb b Unit) (t : Cut (Ctrl b.u ℝ)) : Pin R B w x t ⟶ Pin R B w x t :=
  d.arrow R B x (pinPanel t)

end Baton

/--
Rigged wire plus endpoint control at s (short), m (detecting), l (long).
Compatibility with a designated endomorphism d.
-/
structure Cert (p : Boot C b B w) (d : Baton w) (x : OTb b Unit)
    (s m l : Cut (Ctrl b.u ℝ)) where
  sm : s ≤ m
  ml : m ≤ l
  rig : Rig (saw R b B) (Wire R B w x)
  represented : rig.Represented
  lift_long : rig.Lift (p.rig x l) (read R B w x l)
  r : Pin R B w x m ⟶ Wire R B w x
  lift_r : (p.rig x m).Lift rig r
  ret : read R B w x m ≫ r = 𝟙 _
  short : r ≫ read R B w x s = snip R B w x sm
  comm : r ≫ d.onWire R B x = d.onPin R B x m ≫ r

attribute [reassoc] Cert.ret Cert.short Cert.comm

def Issue (R : Realization) [R.World] {α : Type} (b : Budget α)
    (B : α → AxBlock ℝ Unit) (w : α → Wrd Unit) (δ : MatrixFamily w)
    (h : Ctrl b.u ℝ) (s m l : Cut (Ctrl b.u ℝ)) : Prop :=
  Fixed w →
  ∀ {M n} (C : Catalog R M n) (p : Boot C b B w) (d : Baton w), d.δ = δ →
    Nonempty (Cert p d (iheft () h) s m l)

end BSD.P4.Germ

end OAI.NumberTheory.BirchSwinnertonDyer
