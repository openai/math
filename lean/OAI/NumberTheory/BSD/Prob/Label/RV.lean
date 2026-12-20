module

public import OAI.NumberTheory.BSD.Prob.Label.Joint
public import OAI.NumberTheory.BSD.Prob.Label.Construct
public import Mathlib.Probability.HasLaw

/-!
## Working in a common context

Given some compatible labels and joint label `w` on space `Ω`, do
pointwise calculations on `Ω` using `w.Has x f` to say `f` realizes
label `x`. See `example`s below.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal Topology

namespace OAI.NumberTheory.BSD

variable {L M : Type*} [RankLat L] [RankLat M]
variable {α : Type*} [MeasurableSpace α]
variable {Ω β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ]

namespace Label
open ProbabilityTheory

/-- Realization in a label context. -/
structure Has (w : Label L Ω) (x : Label L α) (f : Ω → α) : Prop where
  aemeasurable : AEMeasurable f w.mass
  map_eq : w.map f = x

lemma has_map' (w : Label L Ω) {f : Ω → α} (hf : AEMeasurable f w.mass) :
    w.Has (w.map f) f := ⟨hf,rfl⟩

lemma has_map (w : Label L Ω) {f : Ω → α} (hf : Measurable f) :
    w.Has (w.map f) f := w.has_map' hf.aemeasurable

lemma has_self (w : Label L Ω) : w.Has w (fun a => a) :=
  ⟨measurable_id.aemeasurable, w.map_id⟩

lemma has_const (w : Label L Ω) (a : α) : w.Has (const a) (fun _ => a) :=
  ⟨aemeasurable_const, w.map_const a⟩

variable {w : Label L Ω} {x x' : Label L α} {y : Label L β}

lemma Covers.has [StandardBorelSpace α] [Nonempty α] (h : w.Covers x) :
    w.Has x (w.read x) :=
  ⟨(w.measurable_read x).aemeasurable, h.map_read⟩

namespace Has

variable {f f' : Ω → α} {g : Ω → β}
variable (h : w.Has x f)
include h

lemma covers : w.Covers x := h.map_eq ▸ w.covers_map' h.aemeasurable

lemma comm (k : w.Has y g) : x.Comm y := h.covers.comm_left k.covers.comm

lemma trans {g : α → β} (k : x.Has y g) : w.Has y (fun a => g (f a)) := by
  rw [← h.map_eq] at k
  exact ⟨w.comp_aemeasurable k.aemeasurable h.aemeasurable,
    (w.map_map' k.aemeasurable h.aemeasurable).symm.trans k.map_eq⟩

lemma map' {g : α → β} (hg : AEMeasurable g x.mass) :
    w.Has (x.map g) (fun a => g (f a)) :=
  h.trans (x.has_map' hg)

lemma map {g : α → β} (hg : Measurable g) :
    w.Has (x.map g) (fun a => g (f a)) :=
  h.map' hg.aemeasurable

lemma post (g : α → β) (hg : Measurable g := by fun_prop) :
    w.Has (x.map g) (fun a => g (f a)) :=
  h.map hg

lemma pair (k : w.Has y g) : w.Has (x.pair y) (fun a => (f a, g a)) := by
  rw [← h.map_eq, ← k.map_eq, w.pair_map' h.aemeasurable k.aemeasurable]
  exact w.has_map' (h.aemeasurable.prodMk k.aemeasurable)

lemma congr (e : f =ᵐ[w.mass] f') : w.Has x f' :=
  ⟨h.aemeasurable.congr e,
    (w.map_congr h.aemeasurable e).symm.trans h.map_eq⟩

lemma unique (k : w.Has x' f) : x = x' := h.map_eq.symm.trans k.map_eq

lemma eq_of_ae (k : w.Has x' f') (e : f =ᵐ[w.mass] f') : x = x' :=
  (h.congr e).unique k

lemma eq_iff_ae [MeasurableSpace.CountablySeparated α] (k : w.Has x' f') :
    x = x' ↔ f =ᵐ[w.mass] f' := by
  rw [← h.map_eq, ← k.map_eq]
  exact w.map_eq_iff' h.aemeasurable k.aemeasurable

lemma ae_of_eq [MeasurableSpace.CountablySeparated α] (k : w.Has x' f') (e : x = x') :
    f =ᵐ[w.mass] f' := (h.eq_iff_ae k).mp e

lemma ae_eq [MeasurableSpace.CountablySeparated α] (k : w.Has x f') :
    f =ᵐ[w.mass] f' := h.ae_of_eq k rfl

lemma cell {s : Set α} (hs : MeasurableSet s) : x.cell s = w.cell (f ⁻¹' s) :=
  h.map_eq ▸ w.cell_map' h.aemeasurable hs

lemma ev {s : Set α} (hs : MeasurableSet s) : x.ev s = w.ev (f ⁻¹' s) :=
  h.map_eq ▸ w.ev_map' h.aemeasurable hs

lemma mass : HasLaw f x.mass w.mass :=
  h.map_eq ▸ ⟨h.aemeasurable,(w.mass_map' h.aemeasurable).symm⟩

lemma law : HasLaw f x.law w.law :=
  h.map_eq ▸ ⟨w.aemeasurable_law.mpr h.aemeasurable, (w.law_map' h.aemeasurable).symm⟩

lemma massOn {u : L} (hu : w.Preserves u) : HasLaw f (x.massOn u) (w.massOn u) :=
  h.map_eq ▸ ⟨h.aemeasurable.mono_measure (w.massOn_le u), (hu.massOn_map' h.aemeasurable).symm⟩

lemma ae {P : α → Prop} (hp : ∀ᵐ a ∂x.mass, P a) : ∀ᵐ a ∂w.mass, P (f a) :=
  w.of_ae_map h.aemeasurable (by rwa [h.map_eq])

lemma ae_iff {P : α → Prop} (hp : MeasurableSet {a | P a}) :
    (∀ᵐ a ∂x.mass, P a) ↔ ∀ᵐ a ∂w.mass, P (f a) :=
  h.map_eq ▸ w.ae_map_iff h.aemeasurable hp

lemma push {g : L → M} {w' : Label M Ω} {y : Label M α}
    (hw : w.Push g w') (hx : x.Push g y) : w'.Has y f :=
  ⟨h.aemeasurable.mono_ac hw.ac,
    (hw.map' h.aemeasurable).unique (by rwa [h.map_eq])⟩

end Has

lemma IsPair.has_fst {z : Label L (α × β)} (h : z.IsPair x y) :
    z.Has x Prod.fst := ⟨measurable_fst.aemeasurable,h.fst⟩

lemma IsPair.has_snd {z : Label L (α × β)} (h : z.IsPair x y) :
    z.Has y Prod.snd := ⟨measurable_snd.aemeasurable,h.snd⟩

namespace Comm
variable [StandardBorelSpace α] [StandardBorelSpace β]

lemma has_fst (h : x.Comm y) : (x.pair y).Has x Prod.fst := h.isPair.has_fst
lemma has_snd (h : x.Comm y) : (x.pair y).Has y Prod.snd := h.isPair.has_snd

variable [StandardBorelSpace γ] {z : Label L γ}
  (h : x.Comm y) (hx : x.Comm z) (hy : y.Comm z)
include h hx hy

lemma has_triple₁ : (x.triple y z).Has x (·.1.1) :=
  ⟨by fun_prop, h.triple₁ hx hy⟩
lemma has_triple₂ : (x.triple y z).Has y (·.1.2) :=
  ⟨by fun_prop, h.triple₂ hx hy⟩
lemma has_triple₃ : (x.triple y z).Has z Prod.snd :=
  ⟨by fun_prop, h.triple₃ hx hy⟩

end Comm

variable {ι : Type*} {A : ι → Type*} [∀ i, MeasurableSpace (A i)]

lemma IsJoint.has {x : ∀ i, Label L (A i)} {z : Label L (∀ i, A i)}
    (h : z.IsJoint x) (i : ι) : z.Has (x i) (fun a => a i) :=
  ⟨(measurable_pi_apply i).aemeasurable, h.eval i⟩

lemma Compatible.has [∀ i, StandardBorelSpace (A i)] {x : ∀ i, Label L (A i)}
    (h : Compatible x) (i : ι) : (joint x).Has (x i) (fun a => a i) :=
  h.isJoint.has i

lemma has_joint_of_aemeasurable {x : ∀ i, Label L (A i)} {f : Ω → ∀ i, A i}
    (hf : AEMeasurable f w.mass) (h : ∀ i, w.Has (x i) (fun a => f a i)) :
    w.Has (joint x) f :=
  ⟨hf, eq_joint fun i =>
    (w.map_map' (measurable_pi_apply i).aemeasurable hf).trans (h i).map_eq⟩

lemma has_joint [Countable ι] {x : ∀ i, Label L (A i)} {f : ∀ i, Ω → A i}
    (h : ∀ i, w.Has (x i) (f i)) :
    w.Has (joint x) (fun a i => f i a) :=
  has_joint_of_aemeasurable (AEMeasurable.of_eval fun i => (h i).aemeasurable) h

/-! ### Examples -/

-- Adding labels; cancellation
example {x y : Label L ℝ} (h : x.Comm y) :
    let z := (x.pair y).map (fun p => p.1 + p.2)
    (z.pair y).map (fun p => p.1 - p.2) = x := by
  have hz := (x.pair y).has_self.post (fun p => p.1 + p.2)
  apply ((hz.pair h.has_snd).post _).eq_of_ae h.has_fst
  exact Eventually.of_forall fun _ => add_sub_cancel_right _ _

-- Translate an equation into a.e. equality on a joint
example {x : ι → Label L ℝ} (h : Compatible x) (i j k : ι)
    (he : ((x i).pair (x j)).map (fun p => p.1 + p.2) = x k) :
    ∀ᵐ a ∂(joint x).mass, a i + a j = a k :=
  (((h.has i).pair (h.has j)).post _).ae_of_eq (h.has k) he

-- Joint law as map
example {x : ι → Label L ℝ} (h : Compatible x) (i j : ι) :
    ((x i).pair (x j)).law = (joint x).law.map (fun a => (a i, a j)) :=
  ((h.has i).pair (h.has j)).law.map_eq.symm

end Label

end OAI.NumberTheory.BSD
