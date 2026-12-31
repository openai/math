module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax.Slice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewExtension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog

/-!
# Time cutoffs, finite-slab restriction and causality utilities for the solvers
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VDom

open scoped Accelerate FastAdditive

open Wave Set Filter Topology
open Fourth.Twin (single_sub)

variable {ι : Type}
local notation "Zone" => (Set (X 4))
variable [Fintype ι]
  {j n : ℕ}

/-! ### Some support properties -/

lemma clock_dist (x y : X 4) : |x 0 - y 0| ≤ dist x y :=
  dist_le_pi_dist x y 0

section
variable {D W : Zone} {A : LinearEq ι} {s t : ℝ}
  {u v f g : Field ι} {x : X 4}

section
omit [Fintype ι]

lemma Quiet.restrict (hq : Quiet D u s) (sub : W ⊆ D) : Quiet W u s :=
  fun _ h => hq _ (sub h)

lemma Quiet.earlier (hq : Quiet D u s) (le : t ≤ s) : Quiet D u t :=
  fun _ h ht => hq _ h (ht.trans le)

lemma Quiet.sub (hu : Quiet D u s) (hv : Quiet D v s) : Quiet D (u-v) s := by
  intro x h hx
  rw [Pi.sub_apply, hu x h hx, hv x h hx, sub_self]

lemma Quiet.before (hu : Quiet univ u s) (h : x 0 < s) : u =ᶠ[𝓝 x] 0 :=
  ((continuous_apply 0).continuousAt.eventually (gt_mem_nhds h)).mono fun y hy =>
    hu y trivial hy.le

lemma Ends.after (hu : Ends univ u s) (h : s < x 0) : u =ᶠ[𝓝 x] 0 :=
  ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds h)).mono fun y hy =>
    hu y trivial hy.le

lemma Quiet.support (h : Quiet univ u s) : tsupport u ⊆ {x | s ≤ x 0} :=
  fun _ hx => le_of_not_gt fun lt => notMem_tsupport_iff_eventuallyEq.mpr (h.before lt) hx

lemma Ends.support (h : Ends univ u s) : tsupport u ⊆ {x | x 0 ≤ s} :=
  fun _ hx => le_of_not_gt fun lt => notMem_tsupport_iff_eventuallyEq.mpr (h.after lt) hx

lemma Ends.later (hz : Ends D u s) (le : s ≤ t) : Ends D u t :=
  fun _ h ht => hz _ h (le.trans ht)

end

lemma quiet_of_support (sm : COn ⊤ u D) (hs : tsupport u ⊆ {x | s ≤ x 0}) :
    Quiet D u s := by
  intro x hx le
  by_contra ne
  have : x 0 ∈ interior (Ici s) :=
    mem_interior_iff_mem_nhds.mpr ((isOpenMap_eval 0).nhds_le x
      (((sm x hx).continuousAt.eventually_ne ne).mono fun _ hy => hs (subset_tsupport u hy)))
  rw [interior_Ici] at this
  exact le.not_gt this

lemma c_sub (hu : COn ⊤ u D) (hv : COn ⊤ v D) : COn ⊤ (u-v) D :=
  fun x hx => (hu x hx).sub (hv x hx)

lemma c_restrict (hu : COn ⊤ u D) (sub : W ⊆ D) : COn ⊤ u W :=
  fun _ hx => hu _ (sub hx)

lemma Quiet.pds_zero (hq : Quiet D u t) (hd : Domain D) (hu : COn ⊤ u D)
    (hx : x ∈ past D t) (w : List (Fin 4)) : pds w u x = 0 :=
  (eq_pds (hd.dense_past hx) (g := fun _ => 0)
    (fun _ hy => hq _ hy.1 hy.2) (hu _ hx.1) contDiffAt_const w le_top).trans (StableAttractors.pds_zero w)

lemma y_germ (hd : Domain D) (hu : COn ⊤ u D)
    (he : ∀ x ∈ D, x 0 = t → u =ᶠ[𝓝 x] v) :
    y D j u t = y D j v t :=
  congrArg₂ (· + ·)
    (h_congr hd (c_past hu) le_rfl fun _ hx tx => (he _ hx tx).self_of_nhds)
    (h_congr hd (c_past (hu.pd 0 le_top)) le_rfl fun _ hx tx => pd_congr _ (he _ hx tx))

lemma Solves.restrict (hu : Solves D A u f) (sub : W ⊆ D) : Solves W A u f :=
  ⟨c_restrict hu.smooth sub, c_restrict hu.source sub, hu.eqn.mono sub⟩

lemma Solves.past (hu : Solves D A u f) : Solves (past D t) A u f :=
  hu.restrict fun _ hx => hx.1

lemma Solves.sub (hu : Solves D A u f) (hv : Solves D A v g) : Solves D A (u-v) (f-g) := by
  refine ⟨c_sub hu.smooth hv.smooth, c_sub hu.source hv.source, fun x hx => ?_⟩
  rw [single_sub A ((hu.smooth x hx).lower le_top) ((hv.smooth x hx).lower le_top),
    hu.eqn hx, hv.eqn hx]
  rfl

/-- A smooth field starting at an indicated time. -/
structure Source (D : Zone) (f : Field ι) (s : ℝ) : Prop where
  smooth : COn ⊤ f D
  quiet : Quiet D f s

lemma Source.restrict (hf : Source D f s) (sub : W ⊆ D) : Source W f s :=
  ⟨c_restrict hf.smooth sub, hf.quiet.restrict sub⟩

lemma Source.sub (hf : Source D f s) (hg : Source D g s) : Source D (f-g) s :=
  ⟨c_sub hf.smooth hg.smooth, hf.quiet.sub hg.quiet⟩

lemma Source.sub_global (hf : Source D f s) (hg : Source univ g t) (le : s ≤ t) :
    Source D (f-g) s :=
  hf.sub ((show Source univ g s from ⟨hg.smooth, hg.quiet.earlier le⟩).restrict (subset_univ _))

lemma Source.solves (hf : Source D f s) (ha : Regular D A) : Solves D A (ret D A f) f :=
  (ha.retarded hf.smooth hf.quiet).2.1

lemma Source.output (hf : Source D f s) (ha : Regular D A) : Source univ (ret D A f) s :=
  ⟨(ha.retarded hf.smooth hf.quiet).1, (ha.retarded hf.smooth hf.quiet).2.2⟩

lemma Source.quiet_ret (hf : Source D f s) (ha : Regular D A) : Quiet D (ret D A f) s :=
  (hf.output ha).quiet.restrict (subset_univ _)

lemma ret_eq (ha : Regular D A) (hf : Source D f s) (hg : Source D g s)
    (he : EqOn f g (past D t)) : EqOn (ret D A f) (ret D A g) (past D t) := by
  have h := ha.quiet ((hf.solves ha).sub (hg.solves ha))
    ⟨s, (hf.quiet_ret ha).sub (hg.quiet_ret ha)⟩
    (show Quiet D (f-g) t from fun _ hx ht => sub_eq_zero.mpr (he ⟨hx, ht⟩))
  exact fun _ hx => sub_eq_zero.mp (h _ hx.1 hx.2)

end

/-! ### Time cutoff (one through `s`, zero after `s + 2H`) -/

def veil (s H : ℝ) := fog {x : X 4 | x 0 ≤ s} H

section
open scoped Price
variable {s H : ℝ} {x : X 4}

lemma veil_c (s : ℝ) (hp : 0 < H) (x : X 4) : CAt ⊤ (veil s H) x :=
  fog_cAt hp _ _

lemma veil_one (hp : 0 < H) (le : x 0 ≤ s) : veil s H =ᶠ[𝓝 x] fun _ => 1 :=
  fog_eventually_one hp (y := x) le (by simpa using hp.le)

lemma veil_zero (hp : 0 < H) (le : s+2*H ≤ x 0) : veil s H =ᶠ[𝓝 x] fun _ => 0 :=
  fog_eventually_zero hp fun y (hy : y 0 ≤ s) => by price only [hy, le, clock_dist x y]

end

variable {K : Scale}

lemma veil_band {d : View K (X 4)} {x c : ℝ} {H : ℋ ℝ}
    (s : ℋ ℝ) (hc : 0 < c) (hp : Ev (c ≤ H)) : d.bare.Band n x 0 (veil s H) :=
  ((fog_band (a := 0) (hp.mono fun h => hc.trans_le h)
    (by vdom [hp, hc]) _).restrict View.bare_sub_all).of_slow

def cut (s H : ℝ) (v : Field ι) : Field ι := fun x => veil s H x • v x

section
variable {H : ℝ} (hp : 0 < H)
include hp

variable {D : Zone} {s : ℝ} {x : X 4} {v : Field ι}

lemma cut_c (hv : COn ⊤ v D) : COn ⊤ (cut s H v) D :=
  fun x hx => (veil_c _ hp x).smul (hv x hx)

omit [Fintype ι] in
lemma cut_before (le : x 0 ≤ s) (v : Field ι) : cut s H v =ᶠ[𝓝 x] v :=
  (veil_one hp le).mono fun y hy => by dsimp [cut]; rw [hy, one_smul]

omit [Fintype ι] in
lemma cut_after (le : s+2*H ≤ x 0) (v : Field ι) : cut s H v =ᶠ[𝓝 x] 0 :=
  (veil_zero hp le).mono fun y hy => by dsimp [cut]; rw [hy, zero_smul]

variable {d : View K (X 4)} {x b : ℝ} {v : ℋ (Field ι)}

lemma cut_band (hb : d.Band n x b v) (s : ℋ ℝ) : d.Band n x b (cut s H v) := by
  simpa only [zero_add] using! hb.smul_left (veil_band s hp (Ev.all le_rfl))

lemma cut_low (hb : d.Low n b v) (s : ℋ ℝ) : d.Low n b (cut s H v) := by
  simpa only [zero_add] using! hb.smul_left (veil_band (x := 0) s hp (Ev.all le_rfl)).low

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HFMax
