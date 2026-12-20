module
public import OAI.NumberTheory.BSD.RADCOM.C08.Persist.Task
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Action
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ChargeDist
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Neutral
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Reduction
import OAI.NumberTheory.BSD.RADCOM.C07.E.Rotation

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Filter Topology MeasureTheory

variable {W V : Coh} {G : QGroup}


lemma Strong.PreserveCore.mk' [W.Strict] [V.Strict] {F : W.Strong V}
    {Φ : CoreAction W G} {Ψ : CoreAction V G} [Ψ.Basic]
    (h : ∀ ⦃A x⦄, Φ.Orbit A x → Ψ.Orbit (F.c.ob A) (fun z => F.g.cut (x z))) :
    F.PreserveCore Φ Ψ :=
  have core {A X} (hx : Φ.Core A X) : Ψ.Core (F.c.ob A) (F.g.cut X) :=
    ⟨_, h hx.orbit, congrArg _ hx.tr_one⟩
  ⟨@h, core, fun hx => ⟨core hx.core, F.reg hx.reg⟩,
    fun hx => (h hx.orbit).tr_eq (congrArg _ hx.tr_one)⟩

variable [EvalTheory] [W.Here] [V.Here]
namespace Strong
variable (F : W.Strong V) [F.Here] {P : GoodSet} {R : Rotation (W.evalBase P) G}

def restrictGerm (g : (R.push F).Germ) : R.Germ where
  u := g.u.map fun i : ℝ × (V.evalBase P).Site => (i.1, F.site i.2)
  z := g.z
  time := tendsto_map'_iff.mpr g.time
  tendsto := tendsto_map'_iff.mpr g.tendsto
  avoid A h := by
    rw [Ultrafilter.map_map] at h
    apply g.avoid (fun n => F.site ⁻¹' A n)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) (fun n => F.measurePreserving_site.measure_preimage_le _)

variable {A : W.C.Ob} {x y : ℝ → W.G.Cut} {b : ℝ}

lemma leak_eq (g : (R.push F).Germ) (hb : 0 < b)
    (hx : ∀ n, W.Host A (x n)) (hy : ∀ n, W.Host A (y n)) :
    (R.push F).rotor.leak g b (F.c.ob A) (fun n => F.g.cut (x n)) (fun n => F.g.cut (y n)) =
      R.rotor.leak (F.restrictGerm g) b A x y := by
  rw [Rotor.leak_def, Rotor.leak_def]
  unfold limUnder
  simp only [restrictGerm, Ultrafilter.coe_map, Filter.map_map]
  refine congrArg (fun f => (Filter.map f g.u.toFilter).lim) (funext ?_)
  rintro ⟨n, p, ω⟩
  refine congrArg (· / pWeight p.val) ?_
  let r : RP := some p.val
  let h := b * pWeight p.val
  have hh : 0 ≤ h := (mul_pos hb (pWeight_pos _)).le
  change (ω : (V.place r).Ev).len.gap
      ((V.place r).spec h (F.c.ob A) (F.g.cut (x n)))
      ((V.place r).spec h (F.c.ob A) (F.g.cut (y n))) =
    (F.eval r ω).len.gap ((W.place r).spec h A (x n)) ((W.place r).spec h A (y n))
  have u := (W.extended r).spec_le hh (hx n)
  have v := (W.extended r).spec_le hh (hy n)
  have l := (W.place r).local_red hh A
  rw [← (F.place r).spec hh (hx n), ← (F.place r).spec hh (hy n),
      LocLen.gap, LocLen.gap, ← F.c.cut_infT u v,
      F.len_eval _ _ l u, F.len_eval _ _ l (inf_le_left.trans u)]

lemma miss_eq (g : (R.push F).Germ) (hb : 0 < b)
    (hx : ∀ n, W.Host A (x n)) (hy : ∀ n, W.Host A (y n)) :
    (R.push F).rotor.miss g b (F.c.ob A) (fun n => F.g.cut (x n)) (fun n => F.g.cut (y n)) =
      R.rotor.miss (F.restrictGerm g) b A x y :=
  congrArg₂ (· + ·) (F.leak_eq g hb hx hy) (F.leak_eq g hb hy hx)

lemma family {x} (h : R.rotor.Family A x) :
    (R.push F).rotor.Family (F.c.ob A) (fun z => F.g.cut (x z)) where
  neutral := F.neutral h.neutral
  visible z := F.visible (h.visible z)
  continuous := by
    rw [Metric.continuous_iff]
    intro z ε hε
    obtain ⟨δ, hδ, b⟩ := Metric.continuous_iff.mp h.continuous z ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩
    rw [F.dist_cut (h.visible y).le (h.visible z).le]
    exact b y hy
  cheap u := by
    have hn := F.neutral h.neutral
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.cheap u).tendsto
      (fun n => hn.chargeDist_nonneg _) (fun n => ?_)
    refine h.neutral.le_chargeDist (fun Y hy => ?_)
    rw [← F.dist_cut (h.visible _).le hy.le, ← F.deg hy]
    exact hn.chargeDist_le _ (F.reg hy)
  matching ε hε := by
    obtain ⟨δ, hδ, m⟩ := h.matching ε hε
    refine ⟨δ, hδ, fun g z b hb h' => ?_⟩
    rw [F.miss_eq g hb (fun _ => (h.visible z).toHost)
      (fun n => (h.visible (z * g.z⁻¹ * Z.tau (-n))).toHost)]
    exact m _ _ _ hb h'

end Strong
end OAI.NumberTheory.BSD.RADCOM.Coh

namespace OAI.NumberTheory.BSD.RADCOM.C08

public theorem persistence [CoreTheory] : Persistence where
  preserve F _ _ _ R S _ hs compat := by
    have := Rotation.rotor_law hs
    apply Coh.Strong.PreserveCore.mk'
    have eq : S = R.push F := by
      cases S
      exact Rotation.mk.injEq .. |>.mpr (funext fun p => funext (compat p))
    subst S
    exact fun _ _ => F.family

end OAI.NumberTheory.BSD.RADCOM.C08
