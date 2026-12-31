module

public import OAI.NumberTheory.Langlands.EntropyGeoMetric
public import OAI.NumberTheory.Langlands.EN.LowAll
public import OAI.NumberTheory.Langlands.EN.TensPi
public import OAI.NumberTheory.Langlands.LabelFinite
import OAI.NumberTheory.Langlands.EN.CapAlg
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.BigOperators.Field

/-!
# Total lower caps and finite tensors
-/

public section

namespace OAI.NumberTheory.Langlands

open EN Lab

/-- Kits where every label carries some additive structure. -/
class LabelKit.Addable (K : LabelKit) : Prop where
  exists_add (A : Lab K) : ∃ B : ALab K, B.lab = A

instance : finiteKit.Addable where
  exists_add A := by
    let := Fintype.ofFinite A
    let B : ALab finiteKit :=
      { carrier := A
        str := A.str
        addCommGroup := (Fintype.equivFin A).addCommGroup
        plus := True.intro
        minus := True.intro }
    exact ⟨B, rfl⟩

namespace EN

open Langlands

variable {K : LabelKit} {G : Geo K}

section

variable {A C : Lab K} {B : ALab K}
variable {x : State G A} {z : State G C} {t : ℝ}

lemma LowAll.mono (h : LowAll x t) {s : ℝ} (hst : s ≤ t) : LowAll x s :=
  fun B f => (h B f).mono hst

lemma LowAll.warm (h : LowAll x t) (s : ℝ) : LowAll (warm x s) (t+s) :=
  fun B f => (h B f).warm s


lemma lowAll_anchor (G : Geo K) (A : Lab K) (t : ℝ) : LowAll (anchor G A t) t :=
  fun _ _ => low_anchor _ _ _ le_rfl

lemma lowAll_zero (G : Geo K) (A : Lab K) : LowAll (0 : State G A) 0 := by
  simpa only [anchor_zero] using lowAll_anchor G A 0

lemma LowAll.push (h : LowAll x t) (e : Gate A C) : LowAll (push e x) t :=
  fun _ _ => (low_push_iff ..).mpr (h ..)

lemma lowAll_push_iff (e : Gate A C) : LowAll (push e x) t ↔ LowAll x t :=
  ⟨fun h => push_symm_push e x ▸ h.push e.symm, fun h => h.push e⟩

lemma LowAll.left (h : LowAll (x ⊗ₑ z) t) : LowAll x t :=
  fun _ _ => (low_fst_iff _ _ _ z _).mp (h ..)

lemma LowAll.right (h : LowAll (x ⊗ₑ z) t) : LowAll z t :=
  fun _ _ => (low_snd_iff _ _ _ x _).mp (h ..)

variable [Control G]

lemma Low.lowAll {y : State G B.lab} (h : Low B (.id _) y t) :
    LowAll y t := h.all

lemma Caps.lowAll {u : ℝ} {y : State G B.lab} (h : Caps B y t u) :
    LowAll y t := h.low.lowAll

lemma lowAll_tens_of_add (D E : ALab K)
    {x : State G D.lab} {z : State G E.lab}
    (hx : LowAll x t) (hz : LowAll z t) : LowAll (x ⊗ₑ z) t :=
  Low.lowAll ((hx D (.id _)).prod (hz E (.id _)))


variable [K.Addable]

lemma LowAll.tens (hx : LowAll x t) (hz : LowAll z t) : LowAll (x ⊗ₑ z) t := by
  obtain ⟨D, rfl⟩ := LabelKit.Addable.exists_add A
  obtain ⟨E, rfl⟩ := LabelKit.Addable.exists_add C
  exact lowAll_tens_of_add D E hx hz

lemma lowAll_tens_iff : LowAll (x ⊗ₑ z) t ↔ LowAll x t ∧ LowAll z t :=
  ⟨fun h => ⟨h.left, h.right⟩, fun h => h.1.tens h.2⟩

lemma LowAll.control_self (hx : LowAll x t) (e : Gate (A.prod C) (A.prod C))
    (he : ∀ v, (e v).1 = v.1) :
    EN.push e (x ⊗ₑ anchor G C t) = x ⊗ₑ anchor G C t := by
  obtain ⟨D, rfl⟩ := LabelKit.Addable.exists_add A
  rw [← FiberGate.ofGate_gate e he]
  exact (hx D (.id _)).control (FiberGate.ofGate e he)

lemma LowAll.control (hx : LowAll x t) {D : Lab K} (e : Gate (A.prod C) (A.prod D))
    (he : ∀ v, (e v).1 = v.1) :
    EN.push e (x ⊗ₑ anchor G C t) = x ⊗ₑ anchor G D t := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  let g := (FiberGate.ofGate e he).atVal a
  apply push_injective ((Gate.refl A).prod g.symm)
  rw [push_prod, push_refl, push_anchor, ←push_trans]
  exact hx.control_self _ he

end


variable {ι : Type*} [Fintype ι] {A : ι → Lab K} {L : Lab K}

lemma rate_parts (G : Geo K) (p : Parts L A) :
    rate G L = ∑ i, rate G (A i) := by
  simp_rw [rate_eq]
  rw [← tensPi_anchor p, ← tensPi_zero p, dist_tensPi]

lemma lon_tensPi (p : Parts L A) (x : ∀ i, State G (A i)) :
    lon (tensPi p x) = ∑ i, lon (x i) := by
  classical
  refine tensPi_induct p
    (fun s _ g => lon (g G x) = ∑ i ∈ s, lon (x i)) (by simp) ?_ ?_
  · intros; simp_all [lon_tens]
  · intros; simp_all

lemma interp_tensPi (p : Parts L A) (x y : ∀ i, State G (A i)) (t : ℝ) :
    interp (tensPi p x) (tensPi p y) t =
      tensPi p (fun i => interp (x i) (y i) t) := by
  classical
  refine tensPi_induct p
    (fun _ _ g => interp (g G x) (g G y) t =
      g G (fun i => interp (x i) (y i) t)) (Subsingleton.elim ..) ?_ ?_
  · intros; simp_all [interp_tens]
  · intros; simp_all [← push_interp]


lemma lowAll_tensPi_iff [K.Addable] [Control G]
    (p : Parts L A) (x : ∀ i, State G (A i)) (t : ℝ) :
    LowAll (tensPi p x) t ↔ ∀ i, LowAll (x i) t := by
  classical
  suffices LowAll (tensPi p x) t ↔ ∀ i ∈ Finset.univ, LowAll (x i) t by simpa
  refine tensPi_induct p (fun s _ g => LowAll (g G x) t ↔ ∀ i ∈ s, LowAll (x i) t) ?_ ?_ ?_
  · have : (0 : State G K.unit) = anchor G K.unit t := Subsingleton.elim ..
    simp [this, lowAll_anchor]
  · intro i s _ L g ih
    simp only [lowAll_tens_iff, ih, Finset.forall_mem_insert]
  · intro L e g ih
    exact (lowAll_push_iff e).trans ih

open _root_.Filter Topology

lemma tendsto_tensPi {β : Type*} {l : Filter β}
    (p : Parts L A) {x : β → ∀ i, State G (A i)} {y : ∀ i, State G (A i)}
    (h : ∀ i, Tendsto (fun t => x t i) l (𝓝 (y i))) :
    Tendsto (fun t => tensPi p (x t)) l (𝓝 (tensPi p y)) := by
  classical
  exact tensPi_induct p (fun _ _ g => Tendsto (fun t => g G (x t)) l (𝓝 (g G y)))
    tendsto_const_nhds (fun i _ _ _ _ ih => (h i).tens ih)
    (fun _ e _ ih => ih.pushState e)

lemma pairing_tensPi (p : Parts L A) (x y : ∀ i, State G (A i)) :
    pairing (tensPi p x) (tensPi p y) = ∑ i, pairing (x i) (y i) := by
  unfold pairing
  rw [← tensPi_zero p, dist_tensPi, dist_tensPi, dist_tensPi,
    ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]

end EN
end OAI.NumberTheory.Langlands
