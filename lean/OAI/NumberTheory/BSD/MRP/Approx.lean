module
public import OAI.NumberTheory.BSD.MRP.ApproxDefs
public import OAI.NumberTheory.BSD.C08.Slot.Defs
public import OAI.NumberTheory.BSD.Cat.Link
import OAI.NumberTheory.BSD.C08.Slot.Action
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.C09.Rect
import OAI.NumberTheory.BSD.Cat.Zero

/-!
# Cross approximation: operations

Approximation is stable under taking finite intersections, under transfer
along links (monoidal, volume-preserving exact additive functors), and
under transport along separate local slots. Links and slots preserve
both quantitative parameters.
-/

public section
namespace OAI.NumberTheory.BSD.MRP
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {C D : Stage} [C.Tensor] [C.Full] [D.Tensor] [D.Full]
variable {I J : Type*}
variable {A : I → C.Obj} {B : J → C.Obj}
variable {X : ∀ i j, (A i ⊗ₒ B j).Cut}
variable {m : ℕ} {ε : ℝ}

private theorem approximable_iInf_finset {K : Type*}
    {X : K → ∀ i j, (A i ⊗ₒ B j).Cut} (h : ∀ k, Approximable A B (X k)) (s : Finset K) :
    Approximable A B (fun i j => ⨅ k ∈ s, X k i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Approximable.top (A := A) (B := B))
  | @insert k s _ ih => simpa only [Finset.iInf_insert] using (h k).inf ih

theorem Approximable.iInf {K : Sort*} [Finite K]
    {X : K → ∀ i j, (A i ⊗ₒ B j).Cut}
    (h : ∀ k, Approximable A B (X k)) :
    Approximable A B (fun i j => ⨅ k, X k i j) := by
  let := Fintype.ofFinite (PLift K)
  simp_rw [← iInf_plift_down (fun k => X k _ _)]
  simpa using approximable_iInf_finset (fun k : PLift K => h k.down) .univ

theorem Approximates.close {Y : ∀ i j, (A i ⊗ₒ B j).Cut}
    (h : Approximates A B Y m ε) {δ : ℝ}
    (g : ∀ i j, dist (X i j) (Y i j) ≤ δ * (A i ⊗ₒ B j).vol) :
    Approximates A B X m (δ + ε) := by
  obtain ⟨U, V, h⟩ := h
  refine ⟨U, V, fun i j => ?_⟩
  rw [add_mul]
  exact (dist_triangle ..).trans (add_le_add (g i j) (h i j))

section
open Filter Topology
variable [Finite I] [Finite J]

theorem Approximable.of_tendsto {α : Type*} {F : Filter α} [F.NeBot]
    {Y : α → ∀ i j, (A i ⊗ₒ B j).Cut}
    (h : ∀ i j, Tendsto (fun a => Y a i j) F (𝓝 (X i j)))
    (g : ∀ᶠ a in F, Approximable A B (Y a)) :
    Approximable A B X := by
  intro δ hδ
  have close : ∀ᶠ a in F, ∀ i j, dist (X i j) (Y a i j) ≤ δ/2 * (A i ⊗ₒ B j).vol := by
    refine eventually_all.mpr (fun i => eventually_all.mpr fun j => ?_)
    rcases (A i ⊗ₒ B j).vol_nonneg.eq_or_lt with hz|hp
    · have := Obj.vol_eq_zero.mp hz.symm
      exact Eventually.of_forall fun a => by
        rw [Subsingleton.elim (X i j) (Y a i j), dist_self, ← hz, mul_zero]
    filter_upwards [Metric.tendsto_nhds.mp (h i j) _ (mul_pos (half_pos hδ) hp)]
      with _ ha
    exact (dist_comm ..).le.trans ha.le
  obtain ⟨a, near, ha⟩ := (close.and g).exists
  obtain ⟨m, hy⟩ := ha _ (half_pos hδ)
  exact ⟨m, (hy.close near).mono_error (add_halves δ).le⟩

/-- Arbitrary intersections on a *finite* family of pairs. -/
theorem Approximable.iInf_any {K : Sort*}
    {X : K → ∀ i j, (A i ⊗ₒ B j).Cut}
    (h : ∀ k, Approximable A B (X k)) :
    Approximable A B (fun i j => ⨅ k, X k i j) := by
  let Y (s : Finset (PLift K)) i j := ⨅ k ∈ s, X k.down i j
  refine of_tendsto (Y := Y) (F := atTop) (fun i j => ?_)
    (Eventually.of_forall (approximable_iInf_finset (fun _ => h _)))
  rw [iInf_eq_iInf_finset']
  unfold Y
  exact tendsto_atTop_iInf fun _ _ h => iInf_mono fun k => iInf_mono' fun hk => ⟨h hk, le_rfl⟩

end

section
variable {A' : I → D.Obj} {B' : J → D.Obj}
variable {F : AddFun C D} [F.Monoidal] [F.Exact] [F.Vol]

theorem Approximates.link (h : Approximates A B X m ε)
    (s : ∀ i, F.Link (A i) (A' i)) (t : ∀ j, F.Link (B j) (B' j)) :
    Approximates A' B' (fun i j => ((s i).tens (t j)).cut (X i j)) m ε := by
  obtain ⟨U, V, h⟩ := h
  refine ⟨fun k i => (s i).cut (U k i),
    fun k j => (t j).cut (V k j), fun i j => ?_⟩
  let l := (s i).tens (t j)
  have hlen (u) : HeckeWeil.AR.len (l.cut u) = 1 * HeckeWeil.AR.len u := by rw [l.len_cut, one_mul]
  have cont := continuous_of_len_scale l.cut_inf hlen
  simp only [← AddFun.Link.cut_cross]
  rw [← map_iInf_of_continuous cont l.cut_top l.cut_inf,
      dist_of_len_scale l.cut_inf hlen, one_mul, l.vol]
  exact h i j

theorem Approximable.link (h : Approximable A B X)
    (s : ∀ i, F.Link (A i) (A' i)) (t : ∀ j, F.Link (B j) (B' j)) :
    Approximable A' B' (fun i j => ((s i).tens (t j)).cut (X i j)) := by
  intro δ hδ
  obtain ⟨n, h⟩ := h δ hδ
  exact ⟨n, h.link s t⟩

end

variable [C.TensorFlat]

theorem Approximates.tens (U : ∀ i, (A i).Cut) (V : ∀ j, (B j).Cut) :
    Approximates A B (fun i j => U i ⊗ₛ V j) 2 0 := by
  have h := (Approximates.cross (A := A) (B := B) U (fun _ => ⊥)).inf
    (Approximates.cross (fun _ => ⊥) V)
  simpa only [Cut.cross, Cut.tens_bot, Cut.bot_tens, bot_sup_eq, sup_bot_eq,
    ← Cut.tens_eq_inf, add_zero] using h

theorem Approximable.tens (U : ∀ i, (A i).Cut) (V : ∀ j, (B j).Cut) :
    Approximable A B (fun i j => U i ⊗ₛ V j) :=
  (Approximates.tens U V).approximable

variable [C.TensorVol] {A' : I → C.Obj} {B' : J → C.Obj}

theorem Approximates.slot (h : Approximates A B X m ε)
    (s : ∀ i, Slot (A i) (A' i)) (t : ∀ j, Slot (B j) (B' j)) :
    Approximates A' B' (fun i j => ((s i).tens (t j)).cut (X i j)) m ε := by
  obtain ⟨U, V, h⟩ := h
  refine ⟨fun k i => (s i).cut (U k i),
    fun k j => (t j).cut (V k j), fun i j => ?_⟩
  simp only [← Slot.tens_cut_cross, ← Slot.cut_iInf]
  rw [((s i).tens (t j)).vol, Slot.dist_cut, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h i j) (Obj.vol_nonneg _)

theorem Approximable.slot (h : Approximable A B X)
    (s : ∀ i, Slot (A i) (A' i)) (t : ∀ j, Slot (B j) (B' j)) :
    Approximable A' B' (fun i j => ((s i).tens (t j)).cut (X i j)) := by
  intro δ hδ
  obtain ⟨n, h⟩ := h δ hδ
  exact ⟨n, h.slot s t⟩

end OAI.NumberTheory.BSD.MRP
