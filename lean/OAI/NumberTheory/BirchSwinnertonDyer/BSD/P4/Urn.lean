module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GermRig
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CatalogPort
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic

/-!
# Individual models

An urn is the single-word piece of a catalog: PMat with sensor scans,
reduction compatibility and frame.

It admits all safe panels, and we consider lifting at arch-armed panels
with brush (or wash) operators. We write `u.Paints t hp f` (resp.
`u.Tints t hp e`) if sensors listen on this panel and the brush arrows
lift (resp. wash arrows lift as isomorphisms).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory Short

variable {R : Realization} [R.World]
variable {α β I : Type} [Finite I] [LinearOrder I]
    {b : Budget α} {B : α → AxBlock ℝ I}
    {w v z : α → Wrd I} {P Q : Panel b I}

/-- An integral model of one word family. -/
structure Urn (R : Realization) [R.World] (b : Budget α) (B : α → AxBlock ℝ I)
    (w : α → Wrd I) where
  X : Room R B (.ord b I)
  scan : Scan (.ord b I) X (fun s => s.sense.X (w s.i))
  framed : ∃ m : Profile b.u I, IsFrame m m FrameRule (RΓ X)
  red (s : Sonde R b B) {n : ℕ} (hn : n ≤ s.n) :
    scan.Red s hn (s.sense.red hn (w s.i))

lemma Gate.safe (k : Gate b I) :
    (Panel.ofList (k.cuts (.ord b I))).Safe := by
  cases k
  · exact Panel.safe_nil
  · exact Panel.safe_one _
  · exact Panel.safe_one _

namespace Urn

variable (u : Urn R b B w)

abbrev Frame (m : Profile b.u I) := IsFrame m m FrameRule (RΓ u.X)

/-- One word as a station. -/
def station : Station R B (.ord b I) where
  Valid v := v = w
  X _ := u.X
  scan := by rintro _ rfl; exact u.scan

/-- Cf. `Catalog.arena`. -/
def arena : Arena b I where
  T := OTb b I
  W := Ctrl b.u ℝ
  U := Obj (House R b B)
  rays := (Dial.ord b I).rays
  X := u.X
  sheaf := u.scan.pm.toIsSheaf
  k := .id _
  sliced := by obtain ⟨_,h⟩ := u.framed; exact h.sliced

private lemma cuts_id : P.cuts = P.cuts.map (cutMap u.arena.k) :=
  (List.map_id ..).symm

lemma reg (hp : P.Safe) : u.scan.Reg P.cuts := by
  refine ⟨?_, fun s => ?_⟩
  · rw [cuts_id u]; exact hp u.arena
  · have := hp.regular R B s (w s.i)
    rw [P.on_eq] at this
    exact this

lemma slot (hp : P.Safe) : u.station.Slot P.cuts w :=
  ⟨rfl, (u.reg hp).reg, (u.reg hp).sense⟩

abbrev panel (hp : P.Safe) := u.scan.panel P (u.reg hp)

abbrev rig (hp : P.Safe) (x : OTb b I) :
    Rig (saw R b B) (seat R B w x P) :=
  (u.panel hp).rig x

lemma step {x y} (hp : P.Safe) (hq : Q.Safe) (s : Step R B x P y Q) :
    (u.rig hp x).Lift (u.rig hq y) (s.arrow w) :=
  s.lift (u.slot hp) (u.slot hq)

variable (t : Urn R b B v)
variable {V V' : Set I}

/-- Integral lift of brush arrows. -/
structure Paints (hp : P.Safe) (f : BrushAll V w v) : Prop where
  active : OpenOn R B P V
  run (x) : (u.rig hp x).Lift (t.rig hp x) (active.arrow f x)

/-- Integral lift of wash isomorphisms. -/
structure Tints (hp : P.Safe) (e : WashAll V w v) : Prop where
  active : OpenOn R B P V
  run (x) : (u.rig hp x).LIso (t.rig hp x) (active.iso e x)

section
variable {u t} {s : Urn R b B z} {hp : P.Safe} {hq : Q.Safe}

namespace Paints
variable {f : BrushAll V w v}

lemma id (u : Urn R b B w) (hp : P.Safe) (a : OpenOn R B P V) :
    u.Paints u hp (fun i => .id V (w i)) :=
  ⟨a, fun _ => by rw [a.arrow_id]; exact Rig.lift_id _⟩

lemma comp (h : u.Paints t hp f) {g : BrushAll V v z}
    (k : t.Paints s hp g) :
    u.Paints s hp (fun i => (f i).comp (g i)) :=
  ⟨h.active, fun x => ((h.run x).comp (k.run x)).congr (h.active.arrow_comp ..)⟩

lemma replace (h : u.Paints t hp f) (a : OpenOn R B P V') {f' : BrushAll V' w v}
    (he : ∀ i p g, (f i).op.mat p g = (f' i).op.mat p g) :
    u.Paints t hp f' :=
  ⟨a, fun x => (h.run x).congr
    (((h.active.evidence _ _).arch_mono Set.subset_union_left).arch_eq
      ((a.evidence _ _).arch_mono Set.subset_union_right) (h.active.union a) he)⟩

lemma mono (h : u.Paints t hp f) (le : V ⊆ V') (a : OpenOn R B P V') :
    u.Paints t hp (fun i => (f i).mono le) :=
  h.replace a (fun _ _ _ => rfl)

lemma congr (h : u.Paints t hp f) {f' : BrushAll V w v}
    (he : ∀ i p g, (f i).op.mat p g = (f' i).op.mat p g) :
    u.Paints t hp f' :=
  h.replace h.active he

end Paints

namespace Tints

variable {e : WashAll V w v}

lemma hom (h : u.Tints t hp e) : u.Paints t hp (fun i => (e i).hom) :=
  ⟨h.active, fun x => (h.run x).hom⟩

lemma inv (h : u.Tints t hp e) : t.Paints u hp (fun i => (e i).inv) :=
  ⟨h.active, fun x => (h.run x).inv⟩

lemma of_both (h : u.Paints t hp (fun i => (e i).hom)) (k : t.Paints u hp (fun i => (e i).inv)) :
    u.Tints t hp e :=
  ⟨h.active, fun x => ⟨h.run x, k.run x⟩⟩

lemma refl (u : Urn R b B w) (hp : P.Safe) (a : OpenOn R B P V) :
    u.Tints u hp (fun i => .refl V (w i)) :=
  of_both (.id _ _ a) (.id _ _ a)

lemma symm (h : u.Tints t hp e) : t.Tints u hp (fun i => (e i).symm) :=
  of_both h.inv h.hom

lemma trans (h : u.Tints t hp e) {d : WashAll V v z}
    (k : t.Tints s hp d) :
    u.Tints s hp (fun i => (e i).trans (d i)) :=
  of_both (h.hom.comp k.hom) (k.inv.comp h.inv)

lemma replace (h : u.Tints t hp e) (a : OpenOn R B P V') {e' : WashAll V' w v}
    (he : ∀ i p g, (e i).hom.op.mat p g = (e' i).hom.op.mat p g) :
    u.Tints t hp e' :=
  ⟨a, fun x => by rw [← h.active.iso_eq a e e' x he]; exact h.run x⟩

lemma mono (h : u.Tints t hp e) (le : V ⊆ V') (a : OpenOn R B P V') :
    u.Tints t hp (fun i => (e i).mono le) :=
  h.replace a (fun _ _ _ => rfl)

lemma congr (h : u.Tints t hp e) {e' : WashAll V w v}
    (he : ∀ i p g, (e i).hom.op.mat p g = (e' i).hom.op.mat p g) :
    u.Tints t hp e' :=
  h.replace h.active he

end Tints
end

variable {c : Budget β} {r : β → α}

/-- Reindex compatibility. -/
abbrev Pulls (r : β → α) (le : (b.comp r).LinLe c)
    (u' : Urn R c (B ∘ r) (w ∘ r)) : Prop := u.scan.Pulls r le u'.scan

variable {u} {le : (b.comp r).LinLe c} {u' : Urn R c (B ∘ r) (w ∘ r)}

lemma Pulls.atSeat (h : u.Pulls r le u') (hp : P.Safe) (hq : (P.pull r le).Safe) (x) :
    ((u.rig hp x).pull r le.le).LIso
      (u'.rig hq (Twist.reindexMap r le.lin x)) (.refl _) :=
  (h.panel P (u.reg hp) (u'.reg hq)).lIso x

end Urn

namespace Catalog
variable {M : ModelPlan} {n : ℕ∞} (C : Catalog R M n)

abbrev urn (hw : M.OK n b B w) : Urn R b B w where
  X := C.X b B w
  scan := C.scan hw
  framed := ⟨_, C.frame hw⟩
  red s _ hn := ⟨C.red_test hw s hn⟩

lemma urn_pulls (hw : M.OK n b B w) {c : Budget β}
    (r : β → α) (le : (b.comp r).LinLe c) :
    (C.urn hw).Pulls r le (C.urn (hw.reindex r le)) :=
  C.pulls hw r le

end Catalog
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
