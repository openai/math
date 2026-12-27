module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Brush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Safe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Jury
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InArch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Arena
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.AccurateArch

/-!
# Washing seats

* `OpenOn R B P V`: sensors listen on arch pins on `V`, e.g. if `P.Armed V`.
* `h.vote f x`, `h.arrow f x` seat arrows for brushes on `V`;
  `h.iso e x` seat isomorphisms for washes on `V`.
* Naturality, equality by matrices, transfer of Lit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4
open P2 SharedCat Short Log

variable {α I : Type} {b : Budget α} [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {B : α → AxBlock ℝ I}

variable {V V' : Set I}

section Sensor

variable {p : Nat.Primes} {S : Sense R p I} {ps : List (Cut (STw p I))}
variable {a c : Wrd I}

namespace Sense.ListensArch

lemma heard (h : S.ListensArch ps V) (f : Brush V a c) : f.op.Heard S ps :=
  ⟨f.avail.ready S, fun _ hk => S.listens_inArch h (f.keys _ hk)⟩

lemma vote (h : S.ListensArch ps V) (f : Brush V a c) (x : STw p I) :
    S.Vote ps x x f.op :=
  ⟨h.heard f,by simp [f.cost]⟩

lemma speaks (h : S.ListensArch ps V) (f : Brush V a c) (x : STw p I) :
    S.Speaks (WKey.InArch V) (h.vote f x).hom (f.op.testMat p S.n) :=
  (h.vote f x).speaks f.keys

lemma hom_inv (h : S.ListensArch ps V) (e : Wash V a c) (x : STw p I) :
    (h.vote e.hom x).hom ≫ (h.vote e.inv x).hom = 𝟙 _ :=
  ((h.speaks ..).comp (h.speaks ..)).eq .id (S.accurate_arch h)
    (fun _ _ => e.hom_inv_testMat ..)

def washIso (h : S.ListensArch ps V) (e : Wash V a c) (x : STw p I) :
    (S.slot a ps).obj x ≅ (S.slot c ps).obj x where
  hom := (h.vote e.hom x).hom
  inv := (h.vote e.inv x).hom
  hom_inv_id := h.hom_inv ..
  inv_hom_id := h.hom_inv e.symm _

def washNatIso (h : S.ListensArch ps V) (e : Wash V a c) : S.slot a ps ≅ S.slot c ps :=
  NatIso.ofComponents (h.washIso e) (by
    intro x y g
    have eq := (h.vote e.hom x).step (h.vote e.hom y) (.inc g.le) (.inc g.le)
    rw [QSlot.Step.hom_eq_map, QSlot.Step.hom_eq_map] at eq
    exact eq)

end Sense.ListensArch
end Sensor

namespace Short

variable {P Q : Panel b I} {x y z : OTb b I} {w u v : α → Wrd I}
variable (R B)

def OpenOn (P : Panel b I) (V : Set I) : Prop :=
  ∀ s : Sonde R b B, s.sense.ListensArch (P.on s) V

@[simp] lemma openOn_empty (P : Panel b I) : OpenOn R B P ∅ :=
  fun _ _ hi => hi.elim

variable {R B}

omit [Finite I] [LinearOrder I] [R.World] in
lemma plate_cut_archMark (s : Sonde R b B) (i : I) (d : Cut (Ctrl b.u ℝ)) :
    (plate s).cut (archMark i d) = STw.ordPin s.p i
      (WKey.duration (.infinite ratInf) ⟨d.val s.i,d.property s.i⟩) := by
  rw [← STw.ofTT_cut_pinCut]
  apply Subtype.ext
  change STw.ofTT s.p (LegTwist.plain
    ((Twist.unary i ((heftPole b.u (.infinite ratInf)) d.val)).eval s.i)) = _
  rw [Twist.eval_unary]
  rfl

lemma Panel.Armed.openOn (h : P.Armed V) (R : Realization) [R.World] (B) : OpenOn R B P V := by
  intro s i hi
  obtain ⟨d,hg⟩ := h i hi
  have hk := hg.killed s
  rw [plate_cut_archMark] at hk
  exact Sense.listens_pin.mpr ⟨_,hk⟩

abbrev BrushAll (V : Set I) (w u : α → Wrd I) :=
  ∀ i, Brush V (w i) (u i)

abbrev WashAll (V : Set I) (w u : α → Wrd I) :=
  ∀ i, Wash V (w i) (u i)

abbrev ArchKeys (V : Set I) (_ : Sonde R b B) : WKey I → Prop :=
  WKey.InArch V

namespace OpenOn

lemma mono (h : OpenOn R B P V) (le : V' ⊆ V) : OpenOn R B P V' :=
  fun s => (h s).mono le

lemma res (h : OpenOn R B P V) (a : Step R B x P x Q) : OpenOn R B Q V :=
  fun s => (h s).res (a.restr s)

lemma union (h : OpenOn R B P V) (h' : OpenOn R B P V') : OpenOn R B P (V ∪ V') :=
  fun s i hi => hi.elim (h s i) (h' s i)

lemma pull (h : OpenOn R B P V) {β} {c : Budget β} (r : β → α) (hr : (b.comp r).LinLe c) :
    OpenOn R (B ∘ r) (P.pull r hr) V :=
  fun s => h (r s.i, s.p, s.n)

lemma accurate (h : OpenOn R B P V) :
    Accurate (R:=R) (B:=B) P (ArchKeys V) (fun _ _ => True) :=
  fun s => s.sense.accurate_arch (h s)

variable (h : OpenOn R B P V)

include h

lemma vote (f : BrushAll V w u) (x : OTb b I) :
    Vote R B P x x (fun i => (f i).op) :=
  ⟨fun s => (h s).vote _ _⟩

def arrow (f : BrushAll V w u) (x : OTb b I) : seat R B w x P ⟶ seat R B u x P :=
  (h.vote f x).arrow

lemma evidence (f : BrushAll V w u) (x : OTb b I) :
    Evidence (ArchKeys V) (h.arrow f x) (fun i => (f i).op.mat) :=
  (h.vote f x).evidence (fun _ => (f _).keys)

@[simp] lemma arrow_id (w : α → Wrd I) (x : OTb b I) :
    h.arrow (fun i => .id V (w i)) x = 𝟙 _ :=
  (Vote.arrow_id _ le_rfl).trans (Step.arrow_id ..)

@[reassoc]
lemma arrow_comp (f : BrushAll V w u) (g : BrushAll V u v) (x : OTb b I) :
    h.arrow f x ≫ h.arrow g x = h.arrow (fun i => (f i).comp (g i)) x :=
  Vote.arrow_comp ..

lemma arrow_eq (f g : BrushAll V w u) (x : OTb b I)
    (he : ∀ i p k, (f i).op.mat p k = (g i).op.mat p k) :
    h.arrow f x = h.arrow g x :=
  (h.evidence _ _).eq (h.evidence _ _) h.accurate fun _ _ _ => he ..

@[reassoc]
lemma step (h' : OpenOn R B Q V) (f : BrushAll V w u) (a : Step R B x P y Q) :
    a.arrow w ≫ h'.arrow f y = h.arrow f x ≫ a.arrow u :=
  Vote.step ..

lemma hom_inv (e : WashAll V w u) (x : OTb b I) :
    h.arrow (fun i => (e i).hom) x ≫ h.arrow (fun i => (e i).inv) x = 𝟙 _ :=
  ((h.evidence _ _).comp (h.evidence _ _)).eq_id h.accurate (fun _ _ _ => (e _).hom_inv ..)

def iso (e : WashAll V w u) (x : OTb b I) : seat R B w x P ≅ seat R B u x P where
  hom := h.arrow (fun i => (e i).hom) x
  inv := h.arrow (fun i => (e i).inv) x
  hom_inv_id := h.hom_inv e x
  inv_hom_id := h.hom_inv (fun i => (e i).symm) x

lemma iso_hom (e : WashAll V w u) (x : OTb b I) :
    (h.iso e x).hom = h.arrow (fun i => (e i).hom) x := rfl
lemma iso_inv (e : WashAll V w u) (x : OTb b I) :
    (h.iso e x).inv = h.arrow (fun i => (e i).inv) x := rfl

@[reassoc]
lemma step_hom (h' : OpenOn R B Q V) (e : WashAll V w u) (a : Step R B x P y Q) :
    a.arrow w ≫ (h'.iso e y).hom = (h.iso e x).hom ≫ a.arrow u :=
  h.step h' (fun i => (e i).hom) a

@[reassoc]
lemma step_inv (h' : OpenOn R B Q V) (e : WashAll V w u) (a : Step R B x P y Q) :
    a.arrow u ≫ (h'.iso e y).inv = (h.iso e x).inv ≫ a.arrow w :=
  h.step h' (fun i => (e i).inv) a

lemma lit (e : WashAll V w u) (hu : Lit R B u x P) : Lit R B w x P :=
  fun s => (hu s).of_iso ((h s).washNatIso (e s.i)).symm

lemma evidence_hom (e : WashAll V w u) (x : OTb b I) :
    Evidence (ArchKeys V) (h.iso e x).hom (fun i => (e i).hom.op.mat) :=
  h.evidence _ _

lemma evidence_inv (e : WashAll V w u) (x : OTb b I) :
    Evidence (ArchKeys V) (h.iso e x).inv (fun i => (e i).inv.op.mat) :=
  h.evidence _ _

@[simp] lemma iso_refl (w : α → Wrd I) (x : OTb b I) :
    h.iso (fun i => .refl V (w i)) x = .refl _ :=
  Iso.ext (h.arrow_id w x)

@[simp] lemma iso_symm (e : WashAll V w u) (x : OTb b I) :
    h.iso (fun i => (e i).symm) x = (h.iso e x).symm := rfl

lemma iso_trans (e : WashAll V w u) (d : WashAll V u v) (x : OTb b I) :
    h.iso (fun i => (e i).trans (d i)) x = h.iso e x ≪≫ h.iso d x :=
  Iso.ext (h.arrow_comp (fun i => (e i).hom) (fun i => (d i).hom) x).symm

lemma iso_mono (le : V' ⊆ V) (e : WashAll V' w u) (x : OTb b I) :
    h.iso (fun i => (e i).mono le) x = (h.mono le).iso e x := rfl

lemma arrow_mono (le : V' ⊆ V) (f : BrushAll V' w u) (x : OTb b I) :
    h.arrow (fun i => (f i).mono le) x = (h.mono le).arrow f x := rfl

end OpenOn

namespace Evidence

variable {f : seat R B w x P ⟶ seat R B u y P} {M : Ballot w u}

lemma arch_mono (hf : Evidence (ArchKeys V) f M) (le : V ⊆ V') :
    Evidence (ArchKeys V') f M :=
  hf.mono (fun _ _ hk => WKey.InArch.mono hk le)

lemma arch_eq {f' : seat R B w x P ⟶ seat R B u y P} {M' : Ballot w u}
    (hf : Evidence (ArchKeys V) f M) (hf' : Evidence (ArchKeys V) f' M')
    (h : OpenOn R B P V) (he : ∀ i p g, M i p g = M' i p g) : f = f' :=
  hf.eq hf' h.accurate fun _ _ _ => he ..

end Evidence

lemma OpenOn.iso_eq (h : OpenOn R B P V) (h' : OpenOn R B P V')
    (e : WashAll V w u) (d : WashAll V' w u) (x : OTb b I)
    (he : ∀ i p g, (e i).hom.op.mat p g = (d i).hom.op.mat p g) :
    h.iso e x = h'.iso d x :=
  Iso.ext (((h.evidence_hom e x).arch_mono Set.subset_union_left).arch_eq
    ((h'.evidence_hom d x).arch_mono Set.subset_union_right) (h.union h') he)

end Short
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
