module

public import OAI.NumberTheory.BSD.C11.C.GrLim.Mass
public import OAI.NumberTheory.BSD.C11.C.GrLim.OfMural
import OAI.NumberTheory.BSD.Cat.Ultra.Limit

/-!
# Detection on a cluster by a subset of columns

If the stagewise mass loss tends to zero, then those columns detect the corresponding
cluster's part of the limiting graded cut.
-/

public section
namespace OAI.NumberTheory.BSD.C11

open ShaFiniteness Stage Obj HeckeWeil.AR

section Stage

variable {C : Stage} {X Y : C.Obj} {ι : Type} [LinearOrder ι] [Fintype ι]
variable (m : Mural ι X Y)

private theorem len_le_sum_pin [C.Full] (a : Y.Cut) :
    len a ≤ ∑ i, len ((m.pin i).map a) := by
  let b := ⨆ i, (m.pin i).map a
  have le : a ≤ b := Ortho.le_of_map_le m.sum_pin (fun i => le_iSup (fun j => (m.pin j).map a) i)
  have h i : (m.pin i).map b = (m.pin i).map a :=
    m.ortho.map_iSup_map (fun _ => a) i
  have st : ∀ i, (m.pin i).Stable b := by
    intro i
    rw [Hom.Stable, h]
    exact le_iSup (fun j => (m.pin j).map a) i
  exact (len_mono le).trans_eq (by rw [m.ortho.len_eq_sum m.sum_pin st]; simp_rw [h])

variable {J : Type} [Finite J] (a : (C.copies J X).Cut)

theorem gapLoss_eq_sum (s : ι → Set J) :
    gapLoss m.net a s =
      ∑ i, len ((m.cp J).apply i (a ⊓ testCut (m.net.lo i) (s i))) := by
  have ht := gapLoss_univ m.net a
  unfold gapLoss at *
  rw [sub_eq_zero] at ht
  rw [ht, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [projMass, projMass, testCut_univ, gap_eq, gap_eq, sub_sub_sub_cancel_left, Mural.len_apply]
  let t := testCut (m.net.lo i) (s i)
  let L := (m.cp J).net.lo i
  let H := (m.cp J).net.hi i
  have h : L ≤ t := fun _ hx =>
    mem_testCut.mpr fun j _ => (Cut.mem_pi.mp hx) j
  change len (a ⊓ H ⊓ t) - len (a ⊓ H ⊓ L) = gap (H ⊓ (a ⊓ t)) L
  rw [gap_eq, ← inf_assoc H, inf_comm H a, inf_assoc (a ⊓ H) t, inf_eq_right.mpr h]

private theorem apply_test_le (i : ι) (s : Set J) :
    (m.cp J).apply i a ⊓ testCut ⊥ s ≤ (m.cp J).apply i (a ⊓ testCut (m.net.lo i) s) := by
  intro y hy
  obtain ⟨x,hx,t⟩ := (m.cp J).mem_apply.mp hy.1
  refine (m.cp J).mem_apply.mpr ⟨x, ⟨hx, mem_testCut.mpr fun j hj => m.ker_ink.mp ?_⟩, t⟩
  have h : y j = 0 := mem_testCut.mp hy.2 j hj
  rw [← h]
  exact (m.ink_cp ..).mp t j

theorem len_map_test_le [C.Full] (p : Set ι) [DecidablePred (· ∈ p)]
    (e : Y.End) (he : ∀ i, m.pin i * e = if i ∈ p then m.pin i else 0) (s : Set J) :
    len ((Hom.piMap fun _ : J => e).map ((m.cp J).linear a) ⊓ testCut ⊥ s) ≤
      gapLoss m.net a (fun i => {j | i ∈ p → j ∈ s}) := by
  rw [gapLoss_eq_sum]
  refine (len_le_sum_pin (m.cp J) _).trans (Finset.sum_le_sum fun i _ =>
    len_mono (Hom.map_le.mpr ?_))
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Hom.mem_map.mp hy.1
  have hv (j) :
      (m.cp J).pin i ((Hom.piMap fun _ : J => e) x) j =
        (if i ∈ p then m.pin i else 0) (x j) := by rw [← he, m.pin_cp]; rfl
  by_cases h : i ∈ p
  · apply apply_test_le
    constructor
    · have heq : (m.cp J).pin i ((Hom.piMap fun _ : J => e) x) = (m.cp J).pin i x := by
        funext j
        rw [hv, ite_eq_left h, m.pin_cp]
        rfl
      rw [heq, ← Mural.map_pin_linear_eq]
      exact Hom.map_mem _ hx
    · refine mem_testCut.mpr fun j hj => ?_
      rw [m.pin_cp, Hom.piMap_apply]
      have hz : (Hom.piMap fun _ : J => e) x j = 0 := mem_testCut.mp hy.2 j (hj h)
      rw [hz,map_zero]
      exact Cut.zero_mem _

  · have heq : (m.cp J).pin i ((Hom.piMap fun _ : J => e) x) = 0 := by
      funext j
      rw [hv, ite_eq_right h]
      rfl
    rw [heq]
    exact Cut.zero_mem _

end Stage

open Transport Filter
open scoped Topology

variable {C : ℕ → Stage} {D : Stage} {tr : Transport C D} [tr.Exact]
variable {X Y : ∀ n, (C n).Obj} {W : D.Obj} {J : Type} [Finite J]

private theorem rel_testCut (l : tr.Link Y W) (s : Set J) :
    (Link.pi fun _ : J => l).relCut (fun _ => testCut ⊥ s) (testCut ⊥ s) := by
  classical
  unfold testCut
  have h (j) : l.relCut (fun _ => if j ∈ s then ⊥ else ⊤) (if j ∈ s then ⊥ else ⊤) := by
    by_cases hj : j ∈ s
    · simpa only [ite_eq_left hj] using l.rel_bot
    · simpa only [ite_eq_right hj] using l.rel_top
  exact Link.rel_pi_cut h

variable [∀ n, (C n).Full] [D.Strict]
variable {ι : ℕ → Type} [∀ n, LinearOrder (ι n)] [∀ n, Fintype (ι n)]

theorem detect_of_gapLoss {u : Ultrafilter ℕ}
    (hu : tr.Limit u) (m : ∀ n, Mural (ι n) (X n) (Y n)) (l : tr.Link Y W)
    (a : ∀ n, ((C n).copies J (X n)).Cut)
    (p : ∀ n, Set (ι n)) [∀ n, DecidablePred (· ∈ p n)]
    {e₀ : ∀ n, (Y n).End} {e : W.End} (he : l.relHom l e₀ e)
    (hp : ∀ n i, (m n).pin i * e₀ n = if i ∈ p n then (m n).pin i else 0)
    (s : Set J)
    (hl : Tendsto (fun n => gapLoss (m n).net (a n) (fun i => {j | i ∈ p n → j ∈ s}))
      u (𝓝 0))
    {y} (hy : y ∈ (Hom.piMap fun _ : J => e).map ((GrLim.ofMural m l).cut a))
    (hs : ∀ j ∈ s, y j = 0) :
    y = 0 := by
  let V := (Hom.piMap fun _ : J => e).map ((GrLim.ofMural m l).cut a) ⊓ testCut ⊥ s
  have hy' : y ∈ V := ⟨hy, mem_testCut.mpr hs⟩
  suffices hv : ⊥ = V by
    rw [← hv] at hy'
    exact hy'
  have ht := hu.tendsto_len
    (((Link.rel_piMap fun _ : J => he).map (GrLim.rel_ofMural m l a)).inf (rel_testCut l s))
  simp only [Pi.one_apply, one_mul] at ht
  have hn : len V ≤ 0 := le_of_tendsto_of_tendsto' ht hl fun n =>
    len_map_test_le _ _ _ _ (hp n) s
  exact eq_of_len_eq bot_le (by rw [Cut.len_bot]; exact le_antisymm V.len_nonneg hn)

end OAI.NumberTheory.BSD.C11
