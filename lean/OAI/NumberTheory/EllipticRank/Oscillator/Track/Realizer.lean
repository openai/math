module
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Tick
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.Ports

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Track

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

/-- Rate moderation scale before replication. -/
@[trop_unfold] abbrev tiny := QS 700

scoped infixr:67 " ⋈ " => jointKeys

/-- Log cardinal of output. -/
@[internal] def rate (k : Keys E) (j : ℕˢ) := info (HChannel.out (k j))

@[scoped trop_trigger rate] theorem rate_nn (k : Keys E) (j) : 0 ≤ rate k j := info_nonneg _

theorem joint_rate (k l : Keys E) (j) : rate (k ⋈ l) j = rate k j + rate l j := by
  rw [rate,rate,rate]
  have := output (k j); have := output (l j)
  rw [← info_prod]
  standardize; rfl

/-- Affordable as `Playable` and small enough for the replication trick. -/
structure Cheap (k : Keys E) : Prop where
  name : Briefly k
  small (j) : tiny.Mod (rate k j)

variable {k l : Keys E}

theorem Cheap.joint (a : Cheap k) (b : Cheap l) : Cheap (k ⋈ l) :=
  ⟨by brief [a.name,b.name],fun j => by rw [joint_rate]; trop [a.small j,b.small j]⟩

open Drift Stove

theorem fits (b : Briefly k) (s : ∀ j, songS.Mod (rate k j)) : Playable k := by
  exact playable (fun j hj => ⟨by brief [terse_tick hj],s j⟩)

theorem Cheap.fit (a : Cheap k) : Playable k :=
  fits a.name fun j => by trop [a.small j]

open Arena.Pt

variable (c : Console E V)

/-- Interaction measured in squared distance. -/
def sqd (k l : Keys E) := (c.rise k).d (c.rise l) ^ 2

theorem sqd_comm (k l : Keys E) : sqd c k l = sqd c l k := by rw [sqd,sqd,d_comm]

theorem sqd_self (k : Keys E) : sqd c k k = 0 := by rw [sqd,d_self]; ring

variable [Oven V]

@[legal] theorem legal_sqd : Legal (sqd c) := by unfold sqd; legal

theorem play_mod (a : Playable k) (b : Playable l) :
    snipS.Mod ((c.rise k).d (c.rise l)).val := by trop [c.words_mod a b]

/-- Squared radius bounded via rate, needed at large replication count. -/
theorem play_radius (a : Playable k) :
    ∃ j, ((c.rise k).d c.center).val ^ 2 ≤ₐ[sampleS.v] W * rate k j := by
  obtain ⟨j,hj,e⟩ := worse_d tick_ok
    (f:=fun j => c.leaf (k j)) (g:=fun _ => c.center)
    (by legal) (by legal)
  rw [bake_const tick_ok] at e
  have r := c.leaf_le (a.ok _ hj)
  change (c.rise k).d c.center ≤ _ at e
  change _ ≤ₐ[sampleS.v] W * rate k j at r
  have s : songS.Mod (rate k j) := (a.ok j hj).gentle
  exact ⟨j, by rtrop [pow_le_pow_left₀ (d_nonneg _ _) e 2]⟩

theorem Cheap.mod (a : Cheap k) (b : Cheap l) :
    tiny.Mod ((c.rise k).d (c.rise l)).val := by
  obtain ⟨i,e⟩ := play_radius c a.fit
  obtain ⟨j,f⟩ := play_radius c b.fit
  rtrop [d_triangle (c.rise k) c.center (c.rise l), d_comm (c.rise l) c.center,
    d_nonneg (c.rise k) (c.rise l), a.small i, b.small j]

omit [Oven V] in
theorem sqd_echo {k' l' : Keys E}
    (e : Echo snipS (c.rise k) (c.rise l) (c.rise k') (c.rise l')) :
    (sqd c k l).val =ₐ[snipS.v] (sqd c k' l').val := by
  unfold sqd; rtrop [e.dsq]
