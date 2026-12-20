module

public import OAI.NumberTheory.BSD.C06.Split.LabelAction
public import OAI.NumberTheory.BSD.Prob.Label.RV
public import Mathlib.MeasureTheory.Measure.Prod
import OAI.NumberTheory.BSD.Prob.Label.StageJoint
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat

/-!
# The multiplication relation

We use `Label.MulRel x y z` to mean x·y=z including compatibility.
For standard Borel measurable groups: any two labels determine
the third by the corresponding group formula. (We don't make
labels into a group: one needs commutation!)

* `hx.mulRel_iff hy hz` with `hx : w.Has x f`: translate into an
  a.e. multiplication identity in a common context.
* `h : MulRel x y z`: `h.all`, `h.all_left`, `h.all_right` and
  similarly for `preserves`: any two imply the third for closed
  predicates on event cells.
* `h.left_eq`: x via z·y⁻¹; `h.right_eq`: y via x⁻¹·z.

Also: pair/joint transfer by additive functors; cylinder mass product.
-/

public section

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.BSD OAI.NumberTheory.HeckeWeil.AR MeasureTheory Filter
variable {K : Type*} [MeasurableSpace K] [Group K] [MeasurableMul₂ K]
variable {α β Ω : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω]

namespace OAI.NumberTheory.BSD.Label

variable {L : Type*} [RankLat L]
variable {x y z : Label L K} {w : Label L Ω} {f g k : Ω → K}

/-! ## In a common context -/

theorem Has.mul (hx : w.Has x f) (hy : w.Has y g) (h : MulRel x y z) :
    w.Has z (fun a => f a * g a) := by
  rw [h.eq]
  exact (hx.pair hy).map measurable_mul

theorem Has.mulRel (hx : w.Has x f) (hy : w.Has y g) (hz : w.Has z k)
    (he : ∀ᵐ a ∂w.mass, f a * g a = k a) : MulRel x y z :=
  ⟨hx.comm hy, (((hx.pair hy).map measurable_mul).eq_of_ae hz he).symm⟩

theorem Has.mulRel_iff [MeasurableSpace.CountablySeparated K]
    (hx : w.Has x f) (hy : w.Has y g) (hz : w.Has z k) :
    MulRel x y z ↔ ∀ᵐ a ∂w.mass, f a * g a = k a :=
  ⟨fun h => (hx.mul hy h).ae_eq hz, hx.mulRel hy hz⟩

/-! ## Rules -/

namespace MulRel

theorem has_mul (h : MulRel x y z) :
    (x.pair y).Has z (fun p => p.1 * p.2) :=
  h.eq.symm ▸ has_map _ measurable_mul

variable [StandardBorelSpace K]
variable {P : Cell L → Prop} {U : L}
variable (h : MulRel x y z)
include h

theorem comm_left : x.Comm z := h.comm.has_fst.comm h.has_mul
theorem comm_right : y.Comm z := h.comm.has_snd.comm h.has_mul

theorem all (hc : Cell.Closed P) (hx : x.All P) (hy : y.All P) : z.All P :=
  h.eq.symm ▸ (h.comm.all_pair hc hx hy).map measurable_mul

theorem preserves (hx : x.Preserves U) (hy : y.Preserves U) : z.Preserves U :=
  h.all (Cell.closed_preserves U) hx hy

variable [MeasurableInv K]

theorem left_eq :
    x = (z.pair y).map (fun p => p.1 * p.2⁻¹) :=
  h.comm.has_fst.eq_of_ae
    ((h.has_mul.pair h.comm.has_snd).map (measurable_fst.mul measurable_snd.inv))
    (.of_forall fun _ => (mul_inv_cancel_right ..).symm)

theorem right_eq :
    y = (x.pair z).map (fun p => p.1⁻¹ * p.2) :=
  h.comm.has_snd.eq_of_ae
    ((h.comm.has_fst.pair h.has_mul).map (measurable_fst.inv.mul measurable_snd))
    (.of_forall fun _ => (inv_mul_cancel_left ..).symm)

theorem all_left (hc : Cell.Closed P) (hy : y.All P) (hz : z.All P) : x.All P :=
  h.left_eq.symm ▸ (h.comm_right.symm.all_pair hc hz hy).map
    (measurable_fst.mul measurable_snd.inv)

theorem all_right (hc : Cell.Closed P) (hx : x.All P) (hz : z.All P) : y.All P :=
  h.right_eq.symm ▸ (h.comm_left.all_pair hc hx hz).map
    (measurable_fst.inv.mul measurable_snd)

theorem preserves_left (hy : y.Preserves U) (hz : z.Preserves U) : x.Preserves U :=
  h.all_left (Cell.closed_preserves U) hy hz

theorem preserves_right (hx : x.Preserves U) (hz : z.Preserves U) : y.Preserves U :=
  h.all_right (Cell.closed_preserves U) hx hz

end MulRel

variable [StandardBorelSpace K] [MeasurableInv K]

theorem Comm.solveLeft_iff (h : z.Comm y) :
    (z.pair y).map (fun p => p.1 * p.2⁻¹) = x ↔ MulRel x y z := by
  refine ⟨?_, fun he => he.left_eq.symm⟩
  rintro rfl
  exact (has_map _ (measurable_fst.mul measurable_snd.inv)).mulRel h.has_snd h.has_fst
    (.of_forall fun _ => inv_mul_cancel_right ..)

theorem Comm.solveRight_iff (h : x.Comm z) :
    (x.pair z).map (fun p => p.1⁻¹ * p.2) = y ↔ MulRel x y z := by
  refine ⟨?_, fun he => he.right_eq.symm⟩
  rintro rfl
  exact h.has_fst.mulRel (has_map _ (measurable_fst.inv.mul measurable_snd)) h.has_snd
    (.of_forall fun _ => mul_inv_cancel_left ..)

end OAI.NumberTheory.BSD.Label

/-! ## Functoriality -/

variable {C D : Stage} [C.Full] [D.Full] {X Y : C.Obj} {X' : D.Obj}
variable [StandardBorelSpace K]

namespace OAI.NumberTheory.BSD.Label.MulRel

variable {x y z : Label X.Cut K} {x' y' z' : Label Y.Cut K} {f : X ⟶ₒ Y}

theorem of_injective (h : MulRel x' y' z') (hf : Function.Injective f)
    (hx : x.Intertwines f x') (hy : y.Intertwines f y') (hz : z.Intertwines f z') :
    MulRel x y z := by
  have hc := hx.comm_of_injective hy hf h.comm
  rw [h.eq] at hz
  exact ⟨hc, hz.unique_mono ((hc.intertwines_pair h.comm hx hy).map measurable_mul) hf⟩

theorem of_surjective (h : MulRel x y z) (hf : Function.Surjective f)
    (hx : x.Intertwines f x') (hy : y.Intertwines f y') (hz : z.Intertwines f z') :
    MulRel x' y' z' := by
  have hc := hx.comm_of_surjective hy hf h.comm
  rw [h.eq] at hz
  exact ⟨hc, hz.unique_epi ((h.comm.intertwines_pair hc hx hy).map measurable_mul) hf⟩

end OAI.NumberTheory.BSD.Label.MulRel

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link.relLabel

variable {F : AddFun C D} [F.RExact] [F.Scaling] {l : F.Link X X'}
variable {x : Label X.Cut α} {y : Label X.Cut β}
variable {x' : Label X'.Cut α} {y' : Label X'.Cut β}

theorem has {w : Label X.Cut Ω} {w' : Label X'.Cut Ω} {f : Ω → α}
    (hw : l.relLabel w w') (hx : l.relLabel x x') (h : w.Has x f) :
    w'.Has x' f :=
  h.push hw.push hx.push

@[xfer] theorem pair [StandardBorelSpace α] [StandardBorelSpace β]
    (hx : l.relLabel x x') (hy : l.relLabel y y') (hc : x.Comm y) :
    l.relLabel (x.pair y) (x'.pair y') :=
  (hc.isPair.of_push (l.push_label _) hx.push hy.push).eq_pair

@[xfer] theorem joint {ι : Type*} {A : ι → Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, StandardBorelSpace (A i)]
    {x : ∀ i, Label X.Cut (A i)} {x' : ∀ i, Label X'.Cut (A i)}
    (hx : ∀ i, l.relLabel (x i) (x' i)) (hc : Label.Compatible x) :
    l.relLabel (Label.joint x) (Label.joint x') :=
  (hc.isJoint.of_push (l.push_label _) fun i => (hx i).push).eq_joint

variable {x y z : Label X.Cut K} {x' y' z' : Label X'.Cut K}

theorem mulRel (hx : l.relLabel x x') (hy : l.relLabel y y') (hz : l.relLabel z z')
    (h : Label.MulRel x y z) : Label.MulRel x' y' z' :=
  ⟨hx.comm hy h.comm,
    hz.congr_eq ((hx.pair hy h.comm).map measurable_mul) h.eq⟩

theorem mulRel_iff [F.Faithful]
    (hx : l.relLabel x x') (hy : l.relLabel y y') (hz : l.relLabel z z') :
    Label.MulRel x' y' z' ↔ Label.MulRel x y z := by
  refine ⟨fun h => ?_, hx.mulRel hy hz⟩
  have hc := (hx.comm_iff hy).mp h.comm
  exact ⟨hc, (hz.eq_iff ((hx.pair hy hc).map measurable_mul)).mp h.eq⟩

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun.Link.relLabel

/-! ## Independent coordinates -/

namespace OAI.NumberTheory.BSD.Label

variable [C.Tensor] [C.TensorVol] [StandardBorelSpace α] [StandardBorelSpace β]
variable (x : Label X.Cut α) (y : Label Y.Cut β)

theorem ev_pair_left_right {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ((x.left Y).pair (y.right X)).ev (s ×ˢ t) = x.ev s ⊗ₛ y.ev t :=
  ((x.comm_left_right y).ev_prod hs ht).trans (ev_left_inf_ev_right ..)

variable {x y} in
theorem Preserves.massOn_pair_left_right {U : X.Cut} {V : Y.Cut}
    (hx : x.Preserves U) (hy : y.Preserves V) :
    ((x.left Y).pair (y.right X)).massOn (U ⊗ₛ V) = (x.massOn U).prod (y.massOn V) := by
  have := C.tensorFlat_of_vol
  have h := (x.comm_left_right y).preserves_pair (hx.left V) (hy.right U)
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [h.massOn_apply, ev_pair_left_right x y hs ht, ← Obj.Cut.tens_inf_inf,
    Obj.Cut.len_tens, ENNReal.ofReal_mul (len_nonneg _), hx.massOn_apply, hy.massOn_apply]

theorem mass_pair_left_right :
    ((x.left Y).pair (y.right X)).mass = x.mass.prod y.mass := by
  simpa using x.preserves_top.massOn_pair_left_right y.preserves_top

theorem law_pair_left_right :
    ((x.left Y).pair (y.right X)).law = x.law.prod y.law := by
  unfold law
  rw [mass_pair_left_right, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← Set.univ_prod_univ, Measure.prod_prod,
    ENNReal.mul_inv (.inr (measure_ne_top _ _)) (.inl (measure_ne_top _ _))]

end OAI.NumberTheory.BSD.Label
