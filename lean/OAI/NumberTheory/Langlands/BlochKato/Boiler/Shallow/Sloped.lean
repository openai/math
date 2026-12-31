module

public import OAI.NumberTheory.Langlands.BlochKato.Boiler.Tape.Sample
public import OAI.NumberTheory.Langlands.BlochKato.HSSlate
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.OrdinaryAPI
public import OAI.NumberTheory.Langlands.RankedSamples

import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PotScene
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Joint slopes at the free model

Uniform approximation and elementary symmetries of trial readings.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Boiler

open Section Fam _root_.Filter _root_.Topology

variable {D : DivSys}

/-- Common bound on both individual ascending slopes, free axes. -/
@[expose] def Shallow (F : Fam D) (x : Score2 F.Generic) (s : ℝ) : Prop :=
  ∀ i, (F.free.pot i).SlopeLe x s

namespace Shallow

open Langlands

variable {F : Fam D} {x : Score2 F.Generic} {s : ℝ}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {d : F.Generic → H} {w : Score2 F.Generic → H}

theorem mem (h : Shallow F x s) : x ∈ F.free.pair.dom := ⟨(h false).mem, (h true).mem⟩

theorem enters (h : Shallow F x s) {u : ℕ → Score2 F.Generic}
    (hu : Tendsto u atTop (𝓝 x)) (hs : ∀ n, Shallow F (u n) s) : F.Enters u atTop x :=
  ⟨h.mem, .of_forall fun n => (hs n).mem, hu,
    fun i => Concave.tendsto_of_slope_band (h i) hu (fun n => hs n i)⟩

variable [F.Sound] [RRAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

theorem regular (h : Shallow F x s) {a} (ha : a ∈ x.levelSet) : F.Regular a :=
  fun i => (F.free.slopeFacts i).regular_level ⟨_, h i⟩ ha


theorem regular_ge (h : Shallow F x s) (t : ℝ) : F.Regular (x.ge t) :=
  h.regular (x.ge_mem_levelSet t)

theorem addConst (h : Shallow F x s) (t : ℝ) : Shallow F (x.addConst t) s :=
  fun i => (F.free.slopeFacts i).map (h i) (f := (· + t)) (fun _ _ _ => by dsimp; gcongr) rfl

theorem dilate (h : Shallow F x s) (r : ℝ) : Shallow F (Langlands.dilate r x) s := by
  rw [Score2.dilate_eq]
  exact fun i => (F.free.slopeFacts i).map (h i)
    (f := (max r 0 * ·)) (fun _ _ _ => by dsimp; gcongr) rfl

variable {safe : ℝ → Prop}

theorem sample (h : Shallow F x s) (T : Tape safe) : Shallow F (T.sample x) s :=
  fun i => (F.free.slopeFacts i).sublevel ((T.samples x).point_subset _) (h i)

theorem steps (h : Shallow F x s) (T : Tape safe) (i) : F.Regular ((T.steps x).cut i) :=
  h.regular ((T.samples x).level i)

theorem samples (h : Shallow F x s) {t : ℕ → Tape safe}
    (ht : Tendsto (fun n => (t n).sample x) atTop (𝓝 x)) (r : F.Response d w) :
    Tendsto (fun n => w ((t n).sample x)) atTop (𝓝 (w x)) :=
  r.tendsto (h.enters ht (fun _ => h.sample _))

omit [F.Sound] [RRAPI] [Degree.EnergyAPI] [Degree.GridAPI] in
private theorem plus_cont (t : ℝ) :
    Continuous (fun y : Score2 F.Generic => y.addConst t) := by
  refine (Isometry.of_dist_eq (fun y z => ?_)).continuous
  have a := y.realizes_fst z
  have b := y.realizes_snd z
  rw [Score2.dist_eq, Score2.dist_eq, a.d2 b, Score2.toScore_addConst,
    Score2.toScore_addConst, (a.addConst t).d2 (b.addConst t)]
  simp

theorem translate (h : Shallow F x s) (r : F.Response d w) (c : ℝ) :
    w (x.addConst c) = w x + c • (d ⊤ - d ⊥) := by
  obtain ⟨t, ht⟩ := Tape.exists_tendsto (L := F.Generic) (safe := fun _ => True)
    (.of_forall (fun _ => trivial))
  have u := r.tendsto ((h.addConst c).enters (((plus_cont c).tendsto x).comp (ht x))
    (fun n => (h.sample _).addConst c))
  refine tendsto_nhds_unique u (((h.samples (ht x) r).add_const _).congr (fun n => ?_))
  simp only [Function.comp_apply, Tape.sample]
  generalize t n = T
  have e : ((T.steps x).point T.pitch).addConst c =
      (T.steps x).point (fun i => T.pitch i + c) := by
    apply Score2.toScore_injective
    exact (T.steps x).map_point T.pitch (· + c) (monotone_id.add_const c)
  rw [e, r.point _ (h.steps T) (T.anti.add_const c), r.point _ (h.steps T) T.anti]
  simp only [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, FlagChain.sum_sub]


theorem homogeneous (h : Shallow F x s) (r : F.Response d w) {c : ℝ} (hc : 0 ≤ c) :
    w (Langlands.dilate c x) = c • w x := by
  obtain ⟨t, ht⟩ := Tape.exists_tendsto (L := F.Generic) (safe := fun _ => True)
    (.of_forall (fun _ => trivial))
  have u := r.tendsto ((h.dilate c).enters (tendsto_const_nhds.dilate (ht x))
    (fun n => (h.sample _).dilate c))
  refine tendsto_nhds_unique u (((h.samples (ht x) r).const_smul c).congr (fun n => ?_))
  simp only [Tape.sample]
  generalize t n = T
  have e : Langlands.dilate c ((T.steps x).point T.pitch) =
      (T.steps x).point (fun i => c * T.pitch i) := by
    rw [Score2.dilate_eq]
    apply Score2.toScore_injective
    rw [Score2.toScore_scale, Score.scale]
    erw [FlagChain.map_point, max_eq_left hc]
    rfl
  have ha : Antitone fun i => c * T.pitch i :=
    fun _ _ he => mul_le_mul_of_nonneg_left (T.anti he) hc
  rw [e, r.point _ (h.steps T) ha, r.point _ (h.steps T) T.anti]
  simp only [mul_smul, Finset.smul_sum]

end Shallow
end OAI.NumberTheory.Langlands.BlochKato.Boiler
