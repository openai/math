module
public import OAI.NumberTheory.BSD.C07.Pair.Braid
public import OAI.NumberTheory.HeckeWeil.AR.GapSum
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Rank-lattice tools for the multi-pair proof

* Shrinking preserves directness modulo a given cut.
* For a family of cuts (with filter), cuts asymptotically covered
  form a principal ideal.
* Saturation criterion for distributivity on a triple.
* Sweep argument on two flags in a modular lattice.
-/

public section

open OAI.NumberTheory.HeckeWeil.AR Filter Set
open scoped Topology
namespace OAI.NumberTheory.BSD.C07.Multi

variable {L : Type*} [RankLat L]

/-- Shrink direct summands modulo `u`. -/
lemma shrink_direct {ι : Type*} (s : Finset ι) (x y : ι → L) (u : L)
    (hle : ∀ i ∈ s, x i ≤ y i)
    (hy : gap (s.sup y) u = ∑ i ∈ s, len (y i)) :
    gap (s.sup x) u = ∑ i ∈ s, len (x i) := by
  have hxy : s.sup x ≤ s.sup y := Finset.sup_mono_fun hle
  have hred := redundancy_mono hle
  unfold redundancy at hred
  rw [gap_eq] at hy ⊢
  have hz : len (s.sup x ⊓ u) ≤ len (s.sup y ⊓ u) := len_mono (inf_le_inf hxy le_rfl)
  cash [len_nonneg (s.sup x ⊓ u), len_sum s x]

section Covered

variable {ι : Type*}

/-- Asymptotically covered by family y. -/
@[expose]
def Covered (l : Filter ι) (y : ι → L) (x : L) : Prop :=
  Tendsto (fun i => gap x (y i)) l (𝓝 0)

namespace Covered

variable {l : Filter ι} {y : ι → L} {x : L}

lemma bot : Covered l y ⊥ := by
  simp [Covered, gap_of_le, tendsto_const_nhds]

lemma of_compare {y' : ι → L} {x' : L} (h : Covered l y x)
    (hle : ∀ᶠ i in l, gap x' (y' i) ≤ gap x (y i)) :
    Covered l y' x' :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h (Eventually.of_forall fun _ => gap_nonneg ..) hle

lemma of_le {x' : L} (hx : Covered l y x) (hle : x' ≤ x) :
    Covered l y x' :=
  hx.of_compare (.of_forall fun _ => gap_mono_left hle _)

lemma sup {x' : L} (hx : Covered l y x) (hx' : Covered l y x') :
    Covered l y (x ⊔ x') := by
  unfold Covered at *
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ?_ (fun _ => gap_nonneg ..)
      (fun i => gap_add_source x x' (y i))
  simpa only [add_zero] using hx.add hx'

lemma principal (l : Filter ι) (y : ι → L) :
    ∃ z : L, ∀ x, Covered l y x ↔ x ≤ z := by
  let S := {x // Covered l y x}
  let : Nonempty S := ⟨⟨⊥, bot⟩⟩
  let : IsDirectedOrder S :=
    ⟨fun x x' => ⟨⟨_, x.2.sup x'.2⟩, le_sup_left, le_sup_right⟩⟩
  let z := ⨆ x : S, x.val
  have ht : Tendsto (fun x : S => x.val) atTop (𝓝 z) :=
    tendsto_atTop_iSup (fun _ _ h => h)
  have hz : Covered l y z := by
    refine tendsto_order.2 ⟨fun _ h => .of_forall fun _ => h.trans_le (gap_nonneg ..), ?_⟩
    intro ε hε
    have hg : Tendsto (fun x : S => gap z x.val) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := z)).gap ht
    obtain ⟨x, hx⟩ := ((tendsto_order.1 hg).2 _ hε).exists
    filter_upwards [(tendsto_order.1 x.property).2 _ (sub_pos.2 hx)] with i hi
    exact lt_of_le_of_lt (gap_triangle z x.val (y i)) (by cash)
  refine ⟨z, fun x => ⟨fun hx => ?_, hz.of_le⟩⟩
  exact le_iSup (fun x : S => x.val) ⟨x, hx⟩

lemma modulo_iff (u : L) (hle : ∀ᶠ i in l, y i ≤ x ⊔ u) :
    Covered l (fun i => y i ⊔ u) x ↔
      Tendsto (fun i => gap (y i) u) l (𝓝 (gap x u)) := by
  have eid : ∀ᶠ i in l, gap x (y i ⊔ u) + gap (y i) u = gap x u := by
    filter_upwards [hle] with i hi
    have h : x ⊔ (y i ⊔ u) = x ⊔ u := le_antisymm
      (sup_le le_sup_left (sup_le hi le_sup_right))
      (sup_le_sup le_rfl le_sup_right)
    rw [gap_eq_sup, gap_eq_sup, gap_eq_sup, h]
    abel
  unfold Covered
  constructor
  · intro hc
    have ht := (tendsto_const_nhds (x := gap x u)).sub hc
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [eid] with i hi
    cash
  · intro hc
    have ht := (tendsto_const_nhds (x := gap x u)).sub hc
    rw [sub_self] at ht
    apply ht.congr'
    filter_upwards [eid] with i hi
    cash

end Covered

end Covered

/-- The defect of additivity of gap modulo z is a triple distributivity defect. -/
lemma gap_defect (x y z : L) :
    gap x z + gap y z - (gap (x ⊓ y) z + gap (x ⊔ y) z) =
      len ((x ⊔ z) ⊓ (x ⊔ y)) - len (x ⊔ (z ⊓ y)) := by
  simp only [gap_eq_sup]
  have h1 := len_val (x ⊔ z) (x ⊔ y)
  rw [show (x ⊔ z) ⊔ (x ⊔ y) = (x ⊔ y) ⊔ z by
    rw [sup_comm, ← sup_assoc, sup_of_le_left le_sup_left]] at h1
  have h2 := len_val x (z ⊓ y)
  rw [show x ⊓ (z ⊓ y) = x ⊓ y ⊓ z by ac_rfl] at h2
  have h3 := len_val y z
  rw [inf_comm y z] at h3
  cash [len_val (x ⊓ y) z, len_val x y]

lemma gap_saturation (x y z : L) {a b : ℝ}
    (hadd : gap x z + gap y z = a + b)
    (hmeet : a ≤ gap (x ⊓ y) z)
    (hjoin : b ≤ gap (x ⊔ y) z) :
    gap (x ⊓ y) z = a ∧ gap (x ⊔ y) z = b ∧
      (x ⊔ z) ⊓ (x ⊔ y) = x ⊔ (z ⊓ y) := by
  have hle : x ⊔ (z ⊓ y) ≤ (x ⊔ z) ⊓ (x ⊔ y) :=
    le_inf (sup_le_sup le_rfl inf_le_left) (sup_le_sup le_rfl inf_le_right)
  have hmono := len_mono hle
  have hdef := gap_defect x y z
  refine ⟨by cash, by cash, (eq_of_len hle ?_).symm⟩
  cash

lemma flag_sweep (X Q : L) (Y V : ℝ → L) {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 < δ)
    (hy : Monotone Y) (hv : Antitone V)
    (halong : ∀ t ∈ Icc 0 b, X ≤ Y t ⊔ V t)
    (hstart : Y 0 ≤ Q)
    (hend : X ≤ Y b)
    (hcross : ∀ t s, 0 ≤ t → t ≤ s → s ≤ b → s - t ≤ δ → Y s ⊓ V t ≤ Q) :
    X ≤ Q := by
  have last : X ≤ (Q ⊓ Y b) ⊔ V b := by
    apply short_steps (P := fun t => X ≤ (Q ⊓ Y t) ⊔ V t) hb hδ
    · rw [inf_of_le_right hstart]
      exact halong 0 ⟨le_rfl, hb⟩
    intro t s ht hts hs hsmall ih
    have hle : Q ⊓ Y t ≤ Y s ⊔ V s :=
      inf_le_right.trans ((hy hts.le).trans le_sup_left)
    calc
      X ≤ ((Q ⊓ Y t) ⊔ V t) ⊓ (Y s ⊔ V s) :=
        le_inf ih (halong s ⟨ht.trans hts.le, hs⟩)
      _ ≤ (Q ⊓ Y t) ⊔ (V t ⊓ (Y s ⊔ V s)) := sup_inf_le_assoc_of_le _ hle
      _ ≤ (Q ⊓ Y s) ⊔ V s := by
        apply sup_le
        · exact (inf_le_inf le_rfl (hy hts.le)).trans le_sup_left
        · apply (inf_sup_le_assoc_of_le _ (hv hts.le)).trans
          rw [inf_comm (V t) (Y s)]
          exact sup_le_sup (le_inf (hcross t s ht hts.le hs hsmall) inf_le_left) le_rfl
  calc
    X ≤ ((Q ⊓ Y b) ⊔ V b) ⊓ Y b := le_inf last hend
    _ ≤ (Q ⊓ Y b) ⊔ (V b ⊓ Y b) := sup_inf_le_assoc_of_le _ inf_le_right
    _ ≤ Q := by
      rw [inf_comm (V b)]
      exact sup_le inf_le_left (hcross b b hb le_rfl le_rfl (by cash))

end OAI.NumberTheory.BSD.C07.Multi
