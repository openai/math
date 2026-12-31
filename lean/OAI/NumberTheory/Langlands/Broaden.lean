module

public import OAI.NumberTheory.Langlands.Cloud.CloudScalar
public import OAI.NumberTheory.Langlands.LatticeModifications.Bulk
public import OAI.NumberTheory.Langlands.ULPlan.Fun

/-!
# Air to air

Sending through two era years; the special case of varying apertures,
with the reduction arrow.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bulk

open Filter
open scoped Ac

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {C : I → Ac.{0}} {D : J → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [∀ j, Abel (D j)] [∀ j, Measured (D j)]
  (m : Bulk U C) (n : Bulk V D) (r : V.Reindex U)

structure Travels (F : ∀ j, AF (C (r j)) (D j)) : Prop where
  exact : ∀ᶠ j in V.f, (F j).Exact
  fare : ∀ᶠ j in V.f, ∀ X, n.factor j * len _ (F j X) = m.factor (r j) * len _ X

lemma travels_id (n : Bulk V (fun j => C (r j)))
    (h : ∀ᶠ j in V.f, n.factor j = m.factor (r j)) : m.Travels n r (fun _ => .id _) where
  exact := .of_forall fun _ => .id _
  fare := h.mono fun _ e X => congrArg (· * len _ X) e

namespace Travels

variable {m n r}
variable {F : ∀ j, AF (C (r j)) (D j)} (h : m.Travels n r F)

private theorem weight (i : I) (X : C i) :
    m.plan.weight i X = ENNReal.ofReal (m.factor i * len _ X) :=
  (ENNReal.ofReal_mul (m.nonneg _)).symm


include h in
lemma pass : m.plan.Pass n.plan (fun j => (m.plan.eval (r j)).seq (F j)) where
  ok _ := trivial
  exact := h.exact.mono fun j e => (m.plan.eval_exact (r j)).seq e
  mass X := by
    refine tendsto_nhds_unique (n.plan.tendsto_mass _)
      (((m.plan.tendsto_seqLength X).comp r.tendsto).congr' ?_)
    filter_upwards [h.fare] with j hj
    rw [Function.comp_apply, weight, weight, ← hj]; rfl

variable [Serre.Available.{0}]

abbrev ride := m.plan.send n.plan _ h.pass

lemma exact_ride : h.ride.Exact := m.plan.send_exact ..
lemma cost (X) : elen _ (h.ride X) = elen _ X := m.plan.elen_send ..
lemma faithful : h.ride.Faithful := m.plan.send_faithful ..

lemma map (X Y) (f) :
    h.ride.map (m.plan.map X Y f) =
      n.plan.map (h.ride X) (h.ride Y) (fun j => (F j).map (f (r j))) :=
  m.plan.send_map ..

lemma sub (X) (p) :
    h.ride.sub (m.plan.sub X p) = n.plan.sub (h.ride X) (fun j => (F j).sub (p (r j))) := by
  refine (m.plan.send_sub _ _ _ _ _).trans (n.plan.sub_congr _ fun j => ?_)
  erw [(m.plan.eval_exact _).seq_sub, ULPlan.eval_rawSub]

end Travels

end OAI.NumberTheory.Langlands.LatticeModifications.Bulk


namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista

open LatticeModifications Depths Filter
open scoped Ac

variable [Wires.ExtensionKit.{0,0}]

abbrev Width := {x : ℝ // 0 < x}

variable {I : Type} {U : UFrame I} (A : I → Cloud) [∀ i, QLinear (A i).C]

abbrev Sky (U : UFrame I) (w : I → Width) :=
  Bulk U (fun i => ((A i).armor.socket (w i)).H.C)
abbrev Lamps (w : I → Width) (i) := (A i).armor.eye (w i)
abbrev Stems := ∀ i, (A i).bench.N

variable {A}
variable {W w : I → Width}
variable (m : Sky A U W) (n : Sky A U w)

structure High : Prop where
  wide : w ≤ W
  factor : ∀ᶠ i in U.f, m.factor i / (W i) = n.factor i / (w i)

namespace High

variable {m n}
variable (h : High m n)

lemma travels :
    n.Travels m (.id _) (fun i => (A i).broaden (h.wide i)) where
  exact := .of_forall fun _ => Cloud.broaden_exact ..
  fare := h.factor.mono fun i f X => by
    change m.factor i * _ = n.factor i * _
    erw [← (A i).broaden_len (h.wide i) X]
    rw [← mul_assoc]
    have e := (div_eq_div_iff (W i).property.ne' (w i).property.ne').mp f
    rw [← mul_div_assoc, ← e, mul_div_cancel_right₀ _ (w i).property.ne']

variable [Serre.Available.{0}]

abbrev air (X : Stems A) (m : Sky A U W) := m.obj fun i => (Lamps A W i).eval (X i)


abbrev room (X : Stems A) := h.travels.ride (air X n)
abbrev reduction (X : Stems A) : Mor (air X m) (h.room X) :=
  m.plan.map _ _ fun i => (A i).reduce (h.wide i) (X i)

def reach (X : Stems A) (s : Sb (air X n)) : Sb (air X m) :=
  (h.reduction X).pull (h.travels.ride.sub s)

variable (X Y : Stems A)

lemma reach_sub (s) :
    h.reach X (n.plan.sub _ s) =
      m.plan.sub _ (fun i =>
        ((A i).reduce (h.wide i) (X i)).pull (((A i).broaden (h.wide i)).sub (s i))) := by
  rw [reach, h.travels.sub, reduction, ← ULPlan.sub_pull]
  rfl

lemma epic : (h.reduction X).Epic :=
  m.plan.map_epic _ _ (.of_forall fun _ => Cloud.reduce_epic _ _ _)

abbrev edge (m : Sky A U W) (f : ∀ i, (A i).bench.Arr (X i) (Y i)) :=
  m.plan.map (air X m) (air Y m) fun i => (Lamps A W i).map (f i)

lemma natural (f) :
    edge X Y m f ≫ₐ h.reduction Y =
      h.reduction X ≫ₐ h.travels.ride.map (edge X Y n f) := by
  rw [edge, edge, reduction, reduction, h.travels.map, ← ULPlan.map_seq, ← ULPlan.map_seq]
  exact m.plan.map_congr _ _ fun _ => Cloud.reduce_natural ..


lemma reach_le (s t) : h.reach X s ≤ h.reach X t ↔ s ≤ t :=
  (h.epic X).pull_le_pull.trans h.travels.faithful.sub_le_sub

lemma reach_top : h.reach X ⊤ = ⊤ := by rw [reach, AF.sub_top, Mor.pull_top]

lemma reach_bot : h.reach X ⊥ = (h.reduction X).ker := by
  rw [reach, AF.sub_bot, Mor.pull_bot]

lemma reach_sup (s t) : h.reach X (s ⊔ t) = h.reach X s ⊔ h.reach X t := by
  rw [reach, h.travels.exact_ride.sub_sup, (h.epic X).pull_sup]
  rfl

lemma reach_inf (s t) : h.reach X (s ⊓ t) = h.reach X s ⊓ h.reach X t := by
  rw [reach, h.travels.exact_ride.sub_inf, Mor.pull_inf]
  rfl

lemma reach_pull (f s) :
    h.reach X ((edge X Y n f).pull s) = (edge X Y m f).pull (h.reach Y s) := by
  rw [reach, reach, h.travels.exact_ride.sub_pull, ← Mor.seq_pull, ← h.natural, Mor.seq_pull]

end High
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista

