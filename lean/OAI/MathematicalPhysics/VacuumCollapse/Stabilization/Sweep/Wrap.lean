module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.CrossBounds
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Launch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep

open Stabilization

/-!
# Periodization in a periodic chamber

The support need not project injectively. We work with a common ambient
set for the supports, so that sums can be written with a common index set
locally.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open Stabilization.Branching

open Set Filter SmoothBranching.Micro
open scoped Topology

local notation "P4" => V 4

section
open SmoothBranching.Extensions
abbrev WrapIndex := ℤ × Λ 3

def vec (P : ℝ) (k : WrapIndex) : P4 := tx (k.1 * P) (grid k.2)

lemma vec_add (P : ℝ) (i j : WrapIndex) : vec P (i + j) = vec P i + vec P j := by
  simp [vec, add_mul, grid_add, tx_add]

lemma vec_zero (P : ℝ) : vec P 0 = 0 := by simp [vec, grid_zero, tx_zero_zero]

lemma vec_sub (P : ℝ) (i j : WrapIndex) : vec P (i - j) = vec P i - vec P j := by
  rw [eq_sub_iff_add_eq, ← vec_add, sub_add_cancel]

variable {E : Type*} [NormedAddCommGroup E]

def wrap (P : ℝ) (f : P4 → E) (x : P4) : E :=
  ∑' i : WrapIndex, f (vec P i + x)

lemma wrap_add_vec (P : ℝ) (f : P4 → E) (x : P4) (k : WrapIndex) :
    wrap P f (x + vec P k) = wrap P f x := by
  simpa only [wrap, add_comm x _, ← add_assoc, Equiv.coe_addRight, vec_add] using
    (Equiv.addRight k).tsum_eq (fun i => f (vec P i + x))

lemma wrap_time (P : ℝ) (f : P4 → E) :
    Function.Periodic (Ground.curry (wrap P f)) P := by
  intro t
  funext z
  simpa [vec, Ground.curry, grid_zero, ← tx_add] using wrap_add_vec P f (tx t z) (1, 0)

lemma wrap_space (P : ℝ) (f : P4 → E) :
    (Ground.curry (wrap P f)).Per univ := by
  intro t _ z k
  simpa [vec, Ground.curry, grid_zero, ← tx_add] using wrap_add_vec P f (tx t z) (0, k)

lemma periodic_vec {F : Type*} {P : ℝ} {u : Ground F}
    (ht : Function.Periodic u P) (hs : u.Per univ) (i : WrapIndex) (x : P4) :
    u.uncurry (vec P i + x) = u.uncurry x := by
  rw [add_comm, ← tx_sp x, vec, ← tx_add, Ground.uncurry_tx,
    Ground.uncurry_tx, ht.int_mul, hs _ trivial]

def Over (U : Set P4) (f : P4 → E) : Prop := ∀ x ∉ U, f =ᶠ[𝓝 x] 0

def Mesh (P : ℝ) (U : Set P4) (x : P4) (s : Finset WrapIndex) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ i, vec P i + y ∈ U → i ∈ s

def CanWrap (P : ℝ) (U : Set P4) : Prop := ∀ x, ∃ s, Mesh P U x s

variable {F : Type*} [NormedAddCommGroup F] {P : ℝ} {U : Set P4}
    {f g : P4 → E} {x : P4} {s : Finset WrapIndex}

lemma Over.push (h : Over U f) (L : P4 → E → F) (hz : ∀ x, L x 0 = 0) :
    Over U (fun x => L x (f x)) := fun x hx =>
  (h x hx).mono fun y hy => (congrArg (L y) hy).trans (hz y)

lemma Over.mono (h : Over U f) {V : Set P4} (hU : U ⊆ V) : Over V f :=
  fun x hx => h x (mt (@hU x) hx)

lemma Over.zero : Over U (0 : P4 → E) := fun _ _ => .rfl

lemma Over.add (h : Over U f) (g' : Over U g) : Over U (f + g) := by
  intro x hx
  simpa using (h x hx).add (g' x hx)

lemma Over.sub (h : Over U f) (g' : Over U g) : Over U (f - g) := by
  intro x hx
  simpa using (h x hx).sub (g' x hx)

lemma Over.sum {ι : Type*} {t : Finset ι} {v : ι → P4 → E} (h : ∀ i ∈ t, Over U (v i)) :
    Over U (∑ i ∈ t, v i) :=
  Finset.sum_induction _ _ (fun _ _ => Over.add) .zero h

lemma Over.pd [NormedSpace ℝ E] (h : Over U f) (i : Fin 4) : Over U (SmoothBranching.pd i f) := by
  intro x hx
  exact ((h x hx).pd i).trans (.of_forall fun _ => pd_zero)

lemma Mesh.germ (h : Mesh P U x s) (hf : Over U f) :
    wrap P f =ᶠ[𝓝 x] ∑ i ∈ s, fun y => f (vec P i + y) := by
  filter_upwards [h] with y hy
  rw [wrap, Finset.sum_apply, tsum_eq_sum (s := s)]
  exact fun i hi => (hf _ (mt (hy i) hi)).eq_of_nhds

lemma Mesh.eq (h : Mesh P U x s) (hf : Over U f) :
    wrap P f x = ∑ i ∈ s, f (vec P i + x) := by
  simpa only [Finset.sum_apply] using (h.germ hf).eq_of_nhds

lemma wrap_single (h : ∀ i ≠ 0, f (vec P i + x) = 0) :
    wrap P f x = f x := by
  rw [wrap, tsum_eq_single 0 h, vec_zero, zero_add]

namespace CanWrap

lemma quiet (h : CanWrap P U) (hf : Over U f) (hx : ∀ i, vec P i + x ∉ U) :
    wrap P f =ᶠ[𝓝 x] 0 := by
  obtain ⟨s, hs⟩ := h x
  have he : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, f (vec P i + y) = 0 :=
    (eventually_all_finset s).mpr fun i _ =>
      (continuousAt_const.add continuousAt_id).eventually (hf _ (hx i))
  filter_upwards [hs.germ hf, he] with y e z
  rw [e, Finset.sum_apply, Finset.sum_eq_zero z]; rfl

lemma add (h : CanWrap P U) (hf : Over U f) (hg : Over U g) :
    wrap P (f + g) = wrap P f + wrap P g := by
  funext x
  obtain ⟨s, hs⟩ := h x
  rw [hs.eq (hf.add hg), Pi.add_apply, hs.eq hf, hs.eq hg, ← Finset.sum_add_distrib]; rfl

lemma sub (h : CanWrap P U) (hf : Over U f) (hg : Over U g) :
    wrap P (f - g) = wrap P f - wrap P g := by
  funext x
  obtain ⟨s, hs⟩ := h x
  rw [hs.eq (hf.sub hg), Pi.sub_apply, hs.eq hf, hs.eq hg, ← Finset.sum_sub_distrib]; rfl

lemma sum (h : CanWrap P U) {ι : Type*} {t : Finset ι} {v : ι → P4 → E}
    (hv : ∀ i ∈ t, Over U (v i)) :
    wrap P (∑ i ∈ t, v i) = ∑ i ∈ t, wrap P (v i) := by
  funext x
  obtain ⟨s, hs⟩ := h x
  rw [hs.eq (Over.sum hv)]
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi => (hs.eq (hv i hi)).symm

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma push (h : CanWrap P U) (hf : Over U f)
    (L : P4 → E →L[ℝ] F) (hp : ∀ i x, L (vec P i + x) = L x) :
    wrap P (fun x => L x (f x)) = fun x => L x (wrap P f x) := by
  funext x
  obtain ⟨s, hs⟩ := h x
  rw [hs.eq (hf.push _ (fun x => map_zero (L x))), hs.eq hf, map_sum]
  simp only [hp]

lemma map (h : CanWrap P U) (hf : Over U f) (L : E →L[ℝ] F) :
    wrap P (fun x => L (f x)) = fun x => L (wrap P f x) :=
  h.push hf _ (fun _ _ => rfl)

lemma smul (h : CanWrap P U) (hf : Over U f) (a : ℝ) :
    wrap P (a • f) = a • wrap P f :=
  h.map hf (a • .id ..)

lemma pd (h : CanWrap P U) (hf : Over U f) (hd : Differentiable ℝ f) (i : Fin 4) :
    wrap P (SmoothBranching.pd i f) = SmoothBranching.pd i (wrap P f) := by
  funext x
  obtain ⟨s, hs⟩ := h x
  rw [hs.eq (hf.pd i), ((hs.germ hf).pd i).eq_of_nhds, pd_sum]
  · simp only [SmoothBranching.pd, fderiv_comp_add_left]
  · exact fun j _ => (hd.comp (differentiable_const _ |>.add differentiable_id)) x

end CanWrap

end

/-!
## Periodization estimates in a long box

The box is narrow in the spatial directions but can be far longer
than a period in time, just not longer by a power.
-/

open SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom

lemma guard_slot {x y : P4} {P : ℝ} {i : WrapIndex} {k : Λ 3}
    (h : ‖sp (vec P i + x) - sp y‖ ≤ 1 / 4)
    (hk : ‖sp x - sp y + grid k‖ < 3 / 4) : i.2 = k := by
  by_contra ne
  have ne' := one_le_norm_grid (sub_ne_zero.mpr ne)
  have : grid (i.2 - k) = (sp (vec P i + x) - sp y) - (sp x - sp y + grid k) := by
    rw [grid_sub, vec, sp_add, sp_tx]; abel
  rw [this] at ne'
  exact lt_irrefl (1 : ℝ) (calc
    _ ≤ _ := ne'
    _ ≤ _ := norm_sub_le ..
    _ < (1 / 4 : ℝ) + 3 / 4 := add_lt_add_of_le_of_lt h hk
    _ = 1 := by norm_num)

variable [Zoom]

structure Boxed (P : Hy ℝ) (U : Hy (Set P4)) : Prop where
  size : P ≐[subp] 1
  box : ∃ y : Hy P4, ∀ ⦃x : Hy P4⦄, Ev (x ∈ U) →
    Ev (‖sp x - sp y‖ ≤ 1 / 4) ∧ x 0 - y 0 ≲[subp] 1

namespace Boxed
open scoped SmoothBranching.FilterAll SmoothBranching.Ultra.Grow

variable {P : Hy ℝ} {U : Hy (Set P4)}

theorem mesh (h : Boxed P U) (x : Hy P4) :
    ∃ s : Hy (Finset WrapIndex), ↑(s.card) ≲[subp] 1 ∧ Ev (Mesh P U x s) := by
  obtain ⟨y, hy⟩ := h.box
  obtain ⟨k, hk⟩ := ev_exists.mp (.of_forall (exists_norm_add_grid_le (sp x - sp y)))
  let Q : Hy (ℤ → Prop) := fun n => ∃ z : P4, |z 0 - x 0| < 1 ∧ vec P (n, k) + z ∈ U
  have test (n : Hy ℤ) (hn : Ev (Q n)) :
      (n : ℝ) - (y 0 - x 0) / P ≲[subp] 1 := by
    obtain ⟨z, hz⟩ := ev_exists.mp hn
    have he : Ev ((n : ℝ) - (y 0 - x 0) / P =
        ((vec P (n, k) + z) 0 - y 0 - (z 0 - x 0)) / P) := by
      have hp : Ev (P ≠ 0) := by ugrow [h.size]
      filter_upwards [hp] with i hp
      change _ = (n * P + z 0 - y 0 - (z 0 - x 0)) / P
      field_simp; ring
    ugrow [he, h.size, hz.left, (hy hz.right).2]
  obtain ⟨s, hs, hs'⟩ := Rig.Probe.Gaussian.small_index_set test
  refine ⟨s ×ˢ {k}, by simpa using hs, ?_⟩
  have hy' : Ev (∀ w ∈ U, ‖sp w - sp y‖ ≤ 1 / 4) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hw => (hy hw).1
  filter_upwards [hs', hy', hk] with i hs' hy' hk
  have eh : ∀ᶠ z in 𝓝 x, ‖sp z - sp y + grid k‖ < 3 / 4 :=
    ((continuous_sp.sub continuous_const).add continuous_const).norm.continuousAt.eventually
      (gt_mem_nhds (hk.trans_lt (by norm_num)))
  have ez : ∀ᶠ z in 𝓝 x, |z 0 - x 0| < 1 :=
    ((continuous_apply _).sub continuous_const).abs.continuousAt.eventually
      (gt_mem_nhds (by simp))
  filter_upwards [eh, ez] with z eh ez j hj
  have e := guard_slot (hy' _ hj) eh
  refine Finset.mem_product.mpr ⟨hs' _ ⟨z, ez, ?_⟩, Finset.mem_singleton.mpr e⟩
  rwa [← e]

theorem can (h : Boxed P U) : Ev (CanWrap P U) :=
  ev_forall.mpr fun x => ev_exists.mpr <| (h.mesh x).imp fun _ hs => hs.2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (P4 → E)} {x : Hy P4} {n : Hy ℕ} {A : Hy ℝ} {B : Budget}

theorem jet (h : Boxed P U) (hf : Ev (Over U f)) (hb : subp ≤ B)
    (hj : ∀ i : Hy WrapIndex, JetAt B n A f (vec P i + x)) :
    JetAt B n A (wrap P f) x := by
  obtain ⟨s, hs, hs'⟩ := h.mesh x
  have g := Rig.Probe.Gaussian.jet_fsum (s := s) (A := fun _ => A)
    (f := fun i y => f (vec P i + y)) (fun i _ => (hj i).comp_add_left (x := x) _)
  simp only [Finset.sum_const, nsmul_eq_mul] at g
  exact (g.mono (B := A) (by ugrow [hs, hb])).congr
    (filter_all _i => (¡hs').germ (¡hf))

theorem cycle (h : Boxed P U) (hf : Ev (Over U f)) (hb : subp ≤ B)
    (hj : ∀ z : Hy P4, AllJetAt B A f z) :
    Cycle B A P (Ground.curry (wrap P f)) where
  time := .of_forall (wrap_time _ _)
  space := .of_forall (wrap_space _ _)
  jet z n := by
    simp only [Ground.uncurry_curry]
    exact h.jet hf hb fun _ => hj _ n

end Boxed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Sweep
