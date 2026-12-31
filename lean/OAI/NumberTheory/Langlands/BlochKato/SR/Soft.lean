module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Fee
public import OAI.NumberTheory.Langlands.BlochKato.SR.Crown.Seeds
import OAI.NumberTheory.Langlands.UFrame.Saturation
import OAI.NumberTheory.Langlands.Surplus
import OAI.NumberTheory.Langlands.Concave.Moreau

/-!
# Recovery with vanishing weight

We will fill *all* vacancies of one axis. The weight α for this axis
tends to zero. By density, we can realize every core point with vanishing
scaled value (for the baseline degree).

Horizontal convention; also define a background platform.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open Cal
variable {κ : Type} {E : κ → Type} {I : Type}
variable {U : UFrame I} {G : I → Grove E}
variable {Z : Crown U G} {a b c : Rack E}
variable {C : ℝ} {α : I → ℝ}

lemma Grove.Capped.roof {g : Grove E} (h : g.Capped C) (hC : 0 ≤ C) (a) (s) :
    Roof (side (g.d a) s) (g.o a) C := by
  refine ⟨hC,?_,h.zero _ _,fun _ => h.upper _ _⟩
  cases s
  · exact (h.mem _).1
  · exact (h.mem _).2

structure Platform (Z : Crown U G) (C : ℝ) : Prop extends Z.Seed where
  nn : 0 ≤ C
  cap : ∀ᶠ i in U.f, (G i).Capped C

structure Tiny (U : UFrame I) (α : I → ℝ) : Prop where
  pos : ∀ᶠ i in U.f, 0 < α i
  tends : Tendsto α U.f (𝓝 0)

/-- A soft realization: weighted horizontal degree vanishes. -/
structure Soft (Z : Crown U G) (α : I → ℝ) (u : ∀ i, (G i).X a) (x : Z.g.X a) : Prop where
  sees : Z.Sees u x
  mem : ∀ᶠ i in U.f, u i ∈ ((G i).d a).h.dom
  tends : Tendsto (fun i => α i * ((G i).d a).h (u i)) U.f (𝓝 0)

namespace Platform

variable {u : ∀ i, (G i).X a} {x : Z.g.X a}

lemma cost (h : Platform Z C) (t : Tiny U α) (s : Z.Sees u x) :
    Tendsto (fun i => α i * C * dist (u i) ((G i).o _)) U.f (𝓝 0) := by
  simpa only [zero_mul] using (t.tends.mul_const C).mul (s.dist_tends (h.origin a))

lemma soft [U.CI] (h : Platform Z C) (t : Tiny U α) (x : Z.g.X a) :
    ∃ u, Soft Z α u x := by
  obtain ⟨e,-,he,e0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have d (n) : ∃ u : ∀ i, (G i).X a, ∀ᶠ i in U.f,
      u i ∈ ((G i).d a).h.dom ∧ dist (Z.rep a x i) (u i) ≤ e n ∧
      dist (α i * ((G i).d a).h (u i)) 0 ≤ e n := by
    obtain ⟨y,hy,dy⟩ := Metric.mem_closure_iff.1 (h.dense a x) (e n) (he n)
    obtain ⟨v,s,m,k⟩ := h.lift false hy.1
    refine ⟨v,m.and (((Z.sees_rep x).dist_tends s |>.eventually_le_const dy).and ?_)⟩
    have w := (t.tends.mul k).dist (tendsto_const_nhds (x := (0:ℝ)))
    rw [zero_mul,dist_self] at w
    exact w.eventually_le_const (he n)
  choose v hv using d
  obtain ⟨n,hn,dn⟩ := U.diagonal hv
  refine ⟨fun i => v (n i) i, (Z.sees_rep x).of_close ?_,
    dn.mono (fun _ hi => (hi _ le_rfl).1), ?_⟩
  · exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (dn.mono fun _ hi => (dist_comm ..).trans_le (hi _ le_rfl).2.1) (e0.comp hn)
  · exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (dn.mono fun _ hi => (hi _ le_rfl).2.2) (e0.comp hn))

lemma soft_v (h : Platform Z C) (t : Tiny U α) (s : Soft Z α u x)
    {r : ℝ} (hr : 0 < r) :
    Soft Z α (fun i => ((G i).d a).v.prox r (u i)) ((Z.g.d a).v.prox r x) := by
  have y := h.prox s.sees true hr
  have m : ∀ᶠ i in U.f,
      ((G i).d a).v.prox r (u i) ∈ ((G i).d a).h.dom ∧
      ((G i).d a).h (u i) ≤ ((G i).d a).h (((G i).d a).v.prox r (u i)) := by
    filter_upwards [s.mem,h.cap] with i hi c
    simpa using (c.reserve a).h_gain hr hi
  refine ⟨y,m.mono fun _ hi => hi.1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' s.tends (h.cost t y) ?_ ?_⟩
  · filter_upwards [t.pos,m] with i hi k
    exact mul_le_mul_of_nonneg_left k.2 hi.le
  · filter_upwards [t.pos,m,h.cap] with i hi k c
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (c.upper _ false k.1) hi.le

lemma val_v (h : Platform Z C) (s : Z.Sees u x) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => r * ((G i).d a).v (((G i).d a).v.prox r (u i))) U.f
      (𝓝 (r*(Z.g.d a).v.M r x + dist x ((Z.g.d a).v.prox r x) ^ 2 / 2)) := by
  apply (((h.tendsto_M s true hr).const_mul r).add
    (((s.dist_tends (h.prox s true hr)).pow 2).div_const 2)).congr
  intro i; rw [DegreePair.weighted_M _ hr, sub_add_cancel]; rfl

end Platform
end OAI.NumberTheory.Langlands.BlochKato.SR
