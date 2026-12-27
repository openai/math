module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.IArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelBleach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plain.Plain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GermTint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plain.ScalarOps

/-!
# Purity

Coinductive definition for urns (individual word models). We will show
any two pure urns for the same word family automatically agree (via a
unique iso inducing the identity at sensors).

The definition is relative to a fixed inertia cost schedule k per
letter; in fact the agreement even holds for two different schedules.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory Short

variable {R : Realization} [R.World]
variable {α β I : Type} [Finite I] [LinearOrder I]
    {b : Budget α} {B : α → AxBlock ℝ I}
    {w v z : α → Wrd I} {P Q : Panel b I}

namespace Short

abbrev Panel.beacon (x : I) (s : Cut (Ctrl b.u ℝ)) : Panel b I :=
  .ofList [iarch x s]

namespace Panel

lemma safe_beacon (x : I) (s : Cut (Ctrl b.u ℝ)) :
    (beacon (b := b) x s).Safe :=
  safe_one _

lemma armed_beacon (x : I) (s : Cut (Ctrl b.u ℝ)) :
    (beacon (b := b) x s).Armed {x} :=
  Guard.armed (s := s) (by rw [← iarch_eq]; exact guard_mem (List.mem_singleton.mpr rfl))

omit [Finite I] [LinearOrder I] in
lemma pull_beacon {d : Budget β} (x : I) (s : Cut (Ctrl b.u ℝ))
    (r : β → α) (le : (b.comp r).LinLe d) :
    (beacon x s).pull r le = beacon x (s.onIndex r le.lin) := rfl

end Panel
end Short

abbrev Plain.urn (R : Realization) [R.World] (b : Budget α) (B : α → AxBlock ℝ I) :
    Urn R b B (fun _ => 1) where
  X := Plain R b B
  scan := Plain.scan ..
  framed := ⟨_, Plain.frame ..⟩
  red s _ hn := by exact Plain.red R s hn

lemma Plain.urn_pulls (R : Realization) [R.World] {d : Budget β}
    (B : α → AxBlock ℝ I) (r : β → α) (le : (b.comp r).LinLe d) :
    (Plain.urn R b B).Pulls r le (Plain.urn R d (B ∘ r)) :=
  ⟨_, (Scan.FitsPull.iff_push ..).mpr (Plain.push_reindex R B r le)⟩

namespace Urn
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

def Uniform (u : Urn R b B w) (t : Urn R b B v) : Prop :=
  ∀ (f : ∀ i, Matrix (v i).ι (w i).ι ℤ) (hu : ∀ i, WW.Uniform (w i) (v i) (f i)),
    BoxMat f → u.Paints t Panel.safe_nil (fun i => Brush.uniform ∅ _ (hu i))

abbrev Bleaches (u : Urn R b B w) (x : I) (c : α → ℝ) (s : Cut (Ctrl b.u ℝ))
    (t : Urn R b B (fun i => (w i).bleach x (c i))) : Prop :=
  u.Tints t (Panel.safe_beacon x s) (fun i => Wash.bleach (w i) x (c i))

/-- Predicate on urns, across all plots (but fixed axis type). -/
abbrev Pred (R : Realization) [R.World] (I : Type) [Finite I] [LinearOrder I] :=
  ∀ ⦃α : Type⦄ ⦃b : Budget α⦄ ⦃B : α → AxBlock ℝ I⦄ ⦃w : α → Wrd I⦄,
    Urn R b B w → Prop

/-- One step of the purity requirement, with continuation `p`. -/
structure Clarifies (u : Urn R b B w) (k : Letter → ℝ) (p : Pred R I) : Prop where
  ctrl : WrdCtrl b.u w
  frame : u.Frame (ctrl.tab k)
  scalar (hs : ∀ i, (w i).length = 0) :
    u.Uniform (Plain.urn R b B) ∧ (Plain.urn R b B).Uniform u
  pull {β : Type} (r : β → α) :
    ∃ t : Urn R (b.comp r) (B ∘ r) (w ∘ r), p t ∧ u.Pulls r .rfl t
  bleachHit (x : I) {c} (hc : Lin b.u c) (hh : ∀ i, (w i).Hit x (c i))
      {s : Cut (Ctrl b.u ℝ)} (hs : Slate c s.val) :
    ∃ t, p t ∧ u.Bleaches x c s t

def Pred.Post (p : Pred R I) (k : Letter → ℝ) : Prop :=
  ∀ ⦃α b B w⦄ ⦃u : Urn R (α := α) b B w⦄, p u → u.Clarifies k p

/-- Greatest fixed point of `Clarifies`. -/
def Pure (u : Urn R b B w) (k : Letter → ℝ) : Prop :=
  ∃ p : Pred R I, p.Post k ∧ p u

variable {u : Urn R b B w} {k : Letter → ℝ}

lemma Clarifies.mono {p q : Pred R I} (h : u.Clarifies k p)
    (le : ∀ ⦃α b B w⦄ ⦃t : Urn R (α := α) b B w⦄, p t → q t) :
    u.Clarifies k q where
  ctrl := h.ctrl
  frame := h.frame
  scalar := h.scalar
  pull r := (h.pull r).imp fun _ => And.imp_left (fun z => le z)
  bleachHit x _ hc hh _ hs := (h.bleachHit x hc hh hs).imp fun _ => And.imp_left (fun z => le z)

namespace Pure

variable (h : u.Pure k)
include h

lemma clarifies : u.Clarifies k (fun _ _ _ _ t => t.Pure k) :=
  let ⟨p,s,z⟩ := h
  (s z).mono fun _ _ _ _ _ g => ⟨p,s,g⟩

lemma ctrl : WrdCtrl b.u w := h.clarifies.ctrl
lemma frame : u.Frame (h.ctrl.tab k) := h.clarifies.frame

lemma scalar (hs : ∀ i, (w i).length = 0) :
    u.Uniform (Plain.urn R b B) ∧ (Plain.urn R b B).Uniform u :=
  h.clarifies.scalar hs

lemma pull (r : β → α) :
    ∃ t : Urn R (b.comp r) (B ∘ r) (w ∘ r), t.Pure k ∧ u.Pulls r .rfl t :=
  h.clarifies.pull r

lemma bleachHit (x : I) {c} (hc : Lin b.u c) (hh : ∀ i, (w i).Hit x (c i))
    {s : Cut (Ctrl b.u ℝ)} (hs : Slate c s.val) :
    ∃ t, Urn.Pure t k ∧ u.Bleaches x c s t :=
  h.clarifies.bleachHit x hc hh hs

end Pure

lemma Pure.coinduct (p : Pred R I) (hu : p u)
    (step : ∀ ⦃α b B w⦄ ⦃t : Urn R (α := α) b B w⦄,
      p t → t.Clarifies k (fun _ _ _ _ v => p v ∨ v.Pure k)) :
    u.Pure k := by
  refine ⟨fun _ _ _ _ v => p v ∨ v.Pure k, ?_, Or.inl hu⟩
  rintro _ _ _ _ _ (h|h)
  · exact step h
  · exact h.clarifies.mono fun _ _ _ _ _ => Or.inr

lemma Pure.of_clarifies (h : u.Clarifies k (fun _ _ _ _ t => t.Pure k)) :
    u.Pure k :=
  coinduct (fun _ _ _ _ v => v.Clarifies k (fun _ _ _ _ t => t.Pure k)) h
    (fun _ _ _ _ _ f => f.mono (fun _ _ _ _ _ => Or.inr))

end Urn

def Catalog.Pure {M : ModelPlan} {n : ℕ∞} (C : Catalog R M n) : Prop :=
  ∀ {α I : Type} [Finite I] [LinearOrder I] {b : Budget α} {B : α → AxBlock ℝ I}
    {w} (hw : M.OK n b B w), (C.urn hw).Pure M.cost

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
