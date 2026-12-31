module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Glint
public import OAI.NumberTheory.Langlands.BlochKato.SR.Audition
public import OAI.NumberTheory.Langlands.BlochKato.SR.Sky
import OAI.NumberTheory.Langlands.BlochKato.SR.Sizes
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
import OAI.NumberTheory.Langlands.BlochKato.SR.Carry
import OAI.NumberTheory.Langlands.BlochKato.SR.Render.PressureTransfer
import OAI.NumberTheory.Langlands.BlochKato.SR.Reliable
import OAI.NumberTheory.Langlands.BlochKato.PlanRead
import OAI.NumberTheory.Langlands.BlochKato.SR.Positive
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Beam readings at a vacant cell
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Render

open Analysis.Langlands

variable (r : Render a) (i : T.I)

def spare (b : Bool) : (r.plan i).both := (.inr b, .inr false)

lemma spare_w (b) (eq : r.q.fill = if b then 1 else 0) :
    1/4 ≤ (r.plan i).both.w (r.spare i b) := by
  change _ ≤ r.A.s.w r.N r.q.fill (.inr b) * r.A.s.w r.N 0 (.inr false)
  have s := r.A.s.vac_ge
  rw [eq]; cases b <;> simp [Stakes.w] <;> nlinarith

abbrev lone (b : Bool) := ((r.plan i).cell (r.spare i b)).s

variable {r} (h : r.A.Good) (v : r.q.Valid)
include h v

lemma spare_v (b z) : (r.lone i b).axis true r.A.p z = 0 := by
  rw [lone,(valid h v i).cell_axis]
  exact r.pad_axis h.good i true (.inr false) z

lemma spare_h (z) : (r.lone i true).axis false r.A.p z =
    r.spread i (r.q.axis i) (T.mark i z) := by
  rw [lone,(valid h v i).cell_axis]
  exact r.pad_axis h.good i false (.inr true) z

lemma spare_zero (z) : (r.lone i false).axis false r.A.p z = 0 := by
  rw [lone,(valid h v i).cell_axis]
  exact r.pad_axis h.good i false (.inr false) z

variable (q : IsEmpty r.q.Id) (t : DuetTorch (T.surface i) r.A.p)
include q

lemma spare_rel (b z) :
    (r.lone i b).rel z = r.q.age (T.blur i z) • r.spread i (r.q.rel i) (T.record i z) := by
  rw [lone,(valid h v i).cell_rel]
  exact r.pad_solo i q z

lemma lights_axis (hf : r.q.age = 0) (e : r.q.fill = 1) {L} (g : r.q.axis.Limited L) :
    t.Lights (r.plan i) (r.engage i)
      (fun y z =>
        let d := r.q.axis i (T.mark i z.1)
        ((r.E i).ray r.A.p t.r).J y d z - ((r.E i).axis false r.A.p).J y d z.1) L := by
  have : IsCone (r.E i).X := (h.sound _ _).cone
  refine DuetTorch.lights (h.sound r.o i).toCoreLaw (valid h v i) (engage_iso _ _) _ .hor _
    (spare_w _ i true e) ?_ ?_ ?_
  · rintro z _ (_|_|n) ne
    · exact False.elim (ne rfl)
    · exact spare_v i h v ..
    · dsimp only [Script.beam]
      rw [spare_rel i h v q,hf]
      exact zero_smul ℝ _
  · intro z
    change dist (((r.lone i true).axis false r.A.p z.1).state _) 0 ≤ _
    rw [spare_h i h v]
    exact (r.limited_spread g).speed i _
  · intro y
    funext z
    have hg := g.good i (T.mark i z.1)
    have se : r.engage i y = (Tack.prod _ _).merge y (T.chart i r.kit (r.cov 0)) :=
      (Tack.merge_prod ..).symm
    rw [se]
    dsimp only [Lead.glint,Lead.plain,Lead.target,Lead.share,Lead.tone,Lead.beam,
      Surface.contact,Script.beam,Engine.Jaxis]
    rw [one_smul,one_mul,spare_h i h v]
    exact congrArg₂ _ ((Tack.prod _ _).carry_eye (h.ray _ _ _ _ h.good t.hr) hg _ _ _)
      ((Tack.prod _ _).carry_eye (h.axis _ _ _ _ h.good) hg _ _ _)

lemma lights_rel {L σ} (g : r.q.rel.Limited σ) (e : r.q.fill = 0)
    (bd : ∀ z, r.q.age z * σ ≤ L)
    (l) (m : Measurable l)
    (w : ∀ z ∈ t.event, ∀ n ≠ l z, r.q.age (T.blur i (T.leg i n z)) = 0) :
    t.Lights (r.plan i) (r.engage i)
      (fun y z =>
        let u := T.leg i (l z) z
        let c := min 1 (t.r * Age.u u)
        let d := r.q.age (T.blur i u) • r.q.rel i (T.record i u)
        ((r.E i).ray r.A.p t.r).J y (c • d) z - c * (r.E i).rel.J y d u) L := by
  have : IsCone (r.E i).X := (h.sound _ _).cone
  have hn z : 0 ≤ r.q.age (T.blur i z) := v.nonneg none _
  refine DuetTorch.lights (h.sound r.o i).toCoreLaw (valid h v i) (engage_iso _ _) _ (.rel l m) _
    (spare_w _ i false e) ?_ ?_ ?_
  · rintro z hz (_|_|n) ne
    · exact spare_zero i h v ..
    · exact spare_v i h v ..
    · change (r.lone i false).rel (T.leg i n z) = 0
      rw [spare_rel i h v q, w z hz n (by rintro rfl; exact ne rfl), zero_smul]
  · intro z
    have pg := r.limited_spread g
    change dist (((r.lone i false).rel (T.leg i (l z) z)).state _) 0 ≤ _
    rw [spare_rel i h v q,Tone.state_smul _ (pg.good i _) (hn _),dist_dilate_zero _ (hn _)]
    exact (mul_le_mul_of_nonneg_left (pg.speed i _) (hn _)).trans (bd _)
  · intro y
    funext z
    let j := Tack.prod (T.reg i a).lab (r.array i).lab
    let u := T.leg i (l z) z
    let c := min 1 (t.r * Age.u u)
    let d := r.q.age (T.blur i u) • r.q.rel i (T.record i u)
    have pc : 0 ≤ c := le_min zero_le_one (mul_nonneg t.hr.le (Age.u_pos _).le)
    have pd : d.Good := (g.good i _).smul (hn _)
    have eq : (r.lone i false).rel u = j.carry d := by
      rw [spare_rel i h v q]
      exact (j.carry_smul _ (hn u)).symm
    have se : r.engage i y = j.merge y (T.chart i r.kit (r.cov 0)) :=
      (Tack.merge_prod ..).symm
    change ((r.E i).ray r.A.p t.r).J _ (c • (r.lone i false).rel u) z -
      c * (r.E i).rel.J _ ((r.lone i false).rel u) u = _
    rw [eq,se,← j.carry_smul _ pc,j.carry_eye (h.ray _ _ _ _ h.good t.hr) (pd.smul pc),
      j.carry_eye (h.rel _ _) pd]

end Render
end OAI.NumberTheory.Langlands.BlochKato.SR
