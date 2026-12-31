module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PlaneAv
public import OAI.Analysis.AsymptoticField.StandardScale.FlowBounds
public import OAI.Analysis.AsymptoticField.StandardScale.Definition
import OAI.Analysis.AsymptoticField.Param

/-!
# Complete flow of the effective field

Shared by disk and neck programs. Given a successful averaging, its
effective vector field has limited jets in our region of interest. We
equip the effective stream with a cutoff outside `cmag ≤ 16`. This
gives a field with limited derivatives throughout space; by `cflow_global_av`,
a complete dynamics on the time intervals of interest.

Below `K` denotes an abstract (divided) stream; at the end we install a
specific one just as sketched. Also includes lemmas on the program
clock, periodic steps, and uses hereof in the long program.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.StandardScale
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Meridian
open Analysis.AsymptoticField Set Filter
open scoped FastNormed FastCol FastAv Topology

variable [Scale]

/-! ## Log clock

Also some tools for flows periodic in time and discrete steps.
-/

namespace Long.Transit

lemma clock_short {t} (h : Limited t) : t ∈ clock := by
  change t ≼ₐ clogN; ptrop [h]

lemma clock₀ : (0 : 𝓡) ∈ clock := clock_short limited_zero

lemma clock_ord : clock.OrdConnected := by
  constructor
  rintro x (hx : x ≼ₐ _) y (hy : y ≼ₐ _) t ⟨a, b⟩
  change t ≼ₐ clogN
  ptrop [hx, hy, abs_le_max_abs_abs a b]

lemma clock_add {s t} (hs : s ∈ clock) (ht : t ∈ clock) : s + t ∈ clock :=
  VScale.le.add (v := .arch) hs ht

lemma clock_mem {s} (hs : s ∈ clock) : clock ∈ 𝓝 s :=
  (nhds_le_aNhd s) ((limited_sub_eventually s).mono fun t ht =>
    sub_add_cancel t s ▸ clock_add (clock_short ht) hs)

lemma clock_neg {s} (hs : s ∈ clock) : -s ∈ clock := by
  change s ≼ₐ _ at hs
  change -s ≼ₐ _
  ptrop [hs]

lemma clock_sub {s t} (hs : s ∈ clock) (ht : t ∈ clock) : s - t ∈ clock :=
  sub_eq_add_neg s t ▸ clock_add hs (clock_neg ht)

lemma stage₀ : (0 : 𝓡) ∈ stages := ⟨⟨clock₀, le_rfl⟩, zero_mem _⟩

lemma tick {j} (hj : j ∈ stages) : j + 1 ∈ stages :=
  ⟨⟨clock_add hj.1.1 (clock_short limited_one), add_nonneg hj.1.2 zero_le_one⟩,
    add_mem hj.2 (one_mem _)⟩

lemma prev {j} (hj : j ∈ stages) : irange 0 j ⊆ stages :=
  fun _ h => ⟨⟨clock_ord.out clock₀ hj.1.1 h.2, h.2.1⟩, h.1⟩

lemma stage_floor {t} (ht : t ∈ run) : cfloor t ∈ stages :=
  have h := (le_cfloor (zero_mem _)).mpr ht.2
  ⟨⟨clock_ord.out clock₀ ht.1 ⟨h, cfloor_le t⟩, h⟩, cfloor_mem _⟩

lemma begin {t} (ht : t ∈ run) :
    ∃ j ∈ stages, ∃ s ∈ Icc (0 : 𝓡) 1, t = j + s :=
  ⟨_, stage_floor ht, _, Ico_subset_Icc_self (sub_cfloor_mem t), (add_sub_cancel ..).symm⟩

/-- Periodic cocycle of a clock flow. -/
lemma cocycle {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [Model X (fun _ => X₀)] {v : 𝓡 → X → X}
    (w : CFlowOn v clock univ)
    {i j} (hi : i ∈ clock) (period : ∀ t, v (i + t) = v t)
    (hj : j ∈ clock) (x) :
    cflow v 0 (i + j) x = cflow v 0 j (cflow v 0 i x) := by
  let y t := cflow v 0 (i + t) x
  refine (w.good clock₀ hj trivial).eq (y := y) ?_ (by simp [y]) right_mem_uIcc
  have tr := w.traj clock₀ (mem_univ x)
  have m t (ht : t ∈ uIcc 0 j) := clock_add hi (clock_ord.uIcc_subset clock₀ hj ht)
  refine ⟨tr.ni.comp ((NearlyInternalOn.const i).add .id) (fun t => m t), fun t ht => ?_⟩
  rw [← period]
  exact (((tr.deriv _ (m t ht)).hasDerivAt
    (clock_mem (m t ht))).comp_const_add i t).hasDerivWithinAt

/-- Discrete induction: a function constant at each step is constant. -/
lemma still {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
    [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] {g : 𝓡 → X}
    (hn : NearlyInternalOn g stages) (h : ∀ j ∈ stages, g (j + 1) = g j)
    {j} (hj : j ∈ stages) : g j = g 0 := by
  apply sub_eq_zero.mp
  have mem : irange 0 (j - 1) ⊆ stages := fun k hk =>
    prev hj ⟨hk.1, hk.2.1, hk.2.2.trans (sub_le_self _ zero_le_one)⟩
  exact (isum_half_open_of_primitive stage₀.2 hj.2 hj.1.2 (f := fun _ => 0)
    (hn.mono (prev hj))
    (fun _ hk => sub_eq_zero.mpr (h _ (mem hk)))).symm.trans
      (isum_zero ..)

end Long.Transit

/-! ## Dynamics -/

namespace Dynamics

open Long (clock)
open Long.Transit (clock_ord clock_short clock_sub)

section

/-- Joint variables (time, a, z). -/
abbrev State := 𝓡 × Plane

def da (K : State → 𝓡) := dirDerivWithin univ (0, 1, 0) K
def dz (K : State → 𝓡) := dirDerivWithin univ (0, 0, 1) K
def dt (K : State → 𝓡) := dirDerivWithin univ (1, 0) K

section
variable (K : State → 𝓡)

def g (p : State) := K p + p.2.1 * da K p
/-- Energy covector in the weighted frame (see Variation). -/
def U (p : State) : Plane := (g K p, dz K p)
/-- Stream / energy. -/
def H (p : State) := p.2.1 * K p

/-- Hamiltonian vector field, written out in terms of `K`. -/
def wind (p : State) : Plane := (-p.2.1 * dz K p, g K p)
def windAt (t : 𝓡) (x : Plane) := wind K (t, x)

/-- Flow taking start time, end time, start position. -/
def move := cflow (windAt K)

lemma dirDerivWithin_state (p v : State) : dirDerivWithin univ v K p =
    v.1 * dt K p + v.2.1 * da K p + v.2.2 * dz K p := by
  simp only [dt, da, dz, ← smul_eq_mul, ← dirDerivWithin_smul_dir, ← dirDerivWithin_add_dir]
  simp
end

/-- Hypotheses on K = stream / a. -/
structure Fuel (K : State → 𝓡) : Prop where
  reg : Regular K
  av {p : State} : Limited p.2 → AvRegAt K p
  origin (t) : K (t, 0) = 0
  far {p : State} : ¬ Limited p.2 → K p = 0

/-- These hypotheses also give a nice flow (`Fuel.engine`). -/
structure Engine (K : State → 𝓡) : Prop extends Fuel K where
  flow : CFlowOn (windAt K) clock univ
  av_short : AvReg (jointFlow (windAt K))

variable {K : State → 𝓡} {p : State} {x : Plane}

private lemma av_a (hp : Limited p.2) : AvRegAt (fun p => p.2.1) p :=
  AvMapAt.id.snd.fst.av hp.fst

private lemma far_eventually (hp : ¬ Limited p.2) :
    ∀ᶠ q in aNhd p, ¬ Limited q.2 := by
  filter_upwards [limited_sub_eventually p] with q h
  intro hq
  actrop [hp, hq, show Limited (q.2 - p.2) from h.snd]

namespace Fuel

variable (D : Fuel K)
include D

lemma regular_da : Regular (da K) := D.reg.cd uniqueDiffOn_univ _
lemma regular_dz : Regular (dz K) := D.reg.cd uniqueDiffOn_univ _

lemma regular_g : Regular (g K) := D.reg.add (RegularOn.id.snd.fst.mul D.regular_da)
lemma regular_U : Regular (U K) := D.regular_g.prod D.regular_dz
lemma regular_H : Regular (H K) := RegularOn.id.snd.fst.mul D.reg
lemma regular_wind : Regular (wind K) :=
  (RegularOn.id.snd.fst.neg.mul D.regular_dz).prod D.regular_g

lemma av_da (hp : Limited p.2) : AvRegAt (da K) p := (D.av hp).cd (by actrop)
lemma av_dz (hp : Limited p.2) : AvRegAt (dz K) p := (D.av hp).cd (by actrop)

lemma av_g (hp : Limited p.2) : AvRegAt (g K) p :=
  (D.av hp).add ((av_a hp).mul (D.av_da hp))

lemma av_U (hp : Limited p.2) : AvRegAt (U K) p :=
  (D.av_g hp).prod (D.av_dz hp)

lemma wind_far (hp : ¬ Limited p.2) : wind K p = 0 := by
  have he : K =ᶠ[𝓝 p] fun _ => 0 :=
    nhds_le_aNhd p ((far_eventually hp).mono fun _ h => D.far h)
  simp [wind, g, dz, da, D.far hp, dirDerivWithin_univ, he.fderiv_eq]

lemma av_wind : AvRegAt (wind K) p := by
  by_cases hp : Limited p.2
  · exact ((av_a hp).neg.mul (D.av_dz hp)).prod (D.av_g hp)
  · exact (AvRegAt.const limited_zero).congr ((far_eventually hp).mono fun _ h => D.wind_far h)

lemma av_windAt (t) : AvRegAt (windAt K t) x :=
  D.av_wind.comp_map (.prod (.const _) .id)

lemma engine : Engine K := by
  obtain ⟨f, a⟩ := cflow_global_av (v := windAt K) clock_ord (fun _ => clock_short)
    (fun _ hs _ ht => clock_sub ht hs)
    (D.regular_wind.mono (subset_univ _)) (fun _ _ _ => D.av_wind)
  exact ⟨D, f, a⟩

lemma dirDerivWithin_H (p v) : dirDerivWithin univ v (H K) p =
    p.2.1 * v.1 * dt K p + dot (U K p) (v.2.1, p.2.1 * v.2.2) := by
  unfold H
  chain_cd [D.reg.regAt (x := p) univ_mem]
  rw [dirDerivWithin_state]
  unfold dot U g
  ring

lemma ham_eq (t) : ham (fun x => H K (t, x)) = windAt K t := by
  funext x
  rw [ham, ← dirDerivWithin_univ, ← dirDerivWithin_univ,
    (D.regular_H.regAt (x := (t, x)) univ_mem).dirDerivWithin_right,
      (D.regular_H.regAt univ_mem).dirDerivWithin_right,
    D.dirDerivWithin_H, D.dirDerivWithin_H]
  simp [dot, U, windAt, wind, mul_comm]

end Fuel

@[simp] lemma move_same (K : State → 𝓡) (t x) : move K t t x = x := cflow_self

namespace Engine
variable (D : Engine K) {s t : 𝓡}
include D

lemma reg_move_joint (hs : s ∈ clock) :
    RegularOn (fun p => move K s p.1 p.2) (clock ×ˢ univ) :=
  D.flow.reg.comp (f := fun p => (s, p)) (by fun_prop) fun _ hp => ⟨hs, hp⟩

lemma regular_move (hs : s ∈ clock) (ht : t ∈ clock) : Regular (move K s t) :=
  (D.reg_move_joint hs).comp (f := fun x => (t, x)) (by fun_prop) fun _ _ => ⟨ht, trivial⟩

lemma back_move (hs : s ∈ clock) (ht : t ∈ clock) (x) :
    move K t s (move K s t x) = x :=
  (D.flow.comp hs ht hs (mem_univ x)).trans cflow_self

lemma far_move (hs : s ∈ clock) (ht : t ∈ clock) (hx : ¬ Limited x) :
    move K s t x = x := by
  have h : CTraj (windAt K) (fun _ => x) (uIcc s t) :=
    ⟨.const _, fun u _ => by
      rw [windAt, D.wind_far (p := (u, x)) hx]
      exact hasDerivWithinAt_const ..⟩
  exact ((D.flow.good hs ht (mem_univ x)).eq h rfl right_mem_uIcc).symm

lemma lim_move (hs : s ∈ clock) (ht : t ∈ clock) (hx : Limited x) :
    Limited (move K s t x) := by
  by_contra h
  have e := D.far_move ht hs h
  rw [D.back_move hs ht] at e
  exact h (e ▸ hx)

end Engine

end

/-! ## From averaging -/

variable {b : ℕ}

/-- Fold positions back into the limited tube. -/
def foldX (x : Plane) := cstep (2048 - rsq x) • x
/-- Cut-off effective stream (divided). -/
def stream (p : Avg.Program b) (q : State) := p.eff q.1 (foldX q.2)

variable {p : Avg.Program b} {x : Plane}

lemma regular_fold : Regular foldX := by unfold foldX; fun_prop
lemma av_fold : AvReg foldX := by unfold foldX; fun_prop (disch := ptrop)

lemma far_fold (hx : ¬ Limited x) : foldX x = 0 := by
  have : 2048 ≤ rsq x := by ptrop [hx]
  rw [foldX, cstep_zero_of_nonpos (sub_nonpos.mpr this), zero_smul]

lemma lim_fold (x) : Limited (foldX x) := by
  by_cases h : Limited x
  · exact (av_fold h).limited
  · rw [far_fold h]; exact limited_zero

lemma near_fold (hx : cmag x ≤ 16) : foldX =ᶠ[𝓝 x] id := by
  have hr : rad x ≤ 2 * 16 := (rad_le_cmag x).trans (by gcongr)
  have h : 1 < 2048 - rsq x := by
    rw [lt_sub_comm, ← sq_rad]
    exact (pow_le_pow_left₀ (rad_nonneg _) hr 2).trans_lt (by norm_num)
  have hc : Continuous fun x => 2048 - rsq x := by unfold rsq; fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with y (hy : 1 < _)
  rw [foldX, cstep_one_of_one_le hy.le, one_smul, id_eq]

variable {N σ : 𝓡} {m : 𝓡 → PolyB b 𝓡} (h : Avg.Works p N σ m)
include h

/-- Sufficient conditions for completeness hold. -/
lemma fuel : Fuel (stream p) where
  reg := h.reg_eff.comp (RegularOn.id.fst.prod
    (regular_fold.after RegularOn.id.snd)) fun _ _ => lim_fold _
  av {q} hq :=
    (AvMapAt.id.fst.prod ((av_fold hq).comp_map AvMapAt.id.snd).map).thenAv
      (h.avr_eff _ (lim_fold q.2))
  origin t := by simp [stream, foldX, h.origin_eff]
  far hf := by rw [stream, far_fold hf, h.origin_eff]

/-- The cut-off dynamics uses precisely the effective field in the region of interest. -/
lemma drift (hx : cmag x ≤ 16) (t) : p.drift t x = windAt (stream p) t x := by
  rw [← (fuel h).ham_eq]
  have e : (fun y => y.1 * p.eff t y) =ᶠ[𝓝 x] fun y => H (stream p) (t, y) := by
    filter_upwards [near_fold hx] with y hy
    rw [H, stream, hy]
    rfl
  rw [Avg.Program.drift, ham, ham, e.fderiv_eq]

end Dynamics

/-!
## Periodic steps (long program)

During the long program we track effective positions within a fixed
square. At these positions the effective drift is unaffected by
a spatial cutoff on the effective field, which we use to extend the
motion to logarithmic intervals with no spatial restrictions.
-/

namespace Long.Transit
open Function (uncurry)
variable {b : ℕ}

def promise : Set Plane := Icc (1 / 2) (3 / 2) ×ˢ Icc (1 / 2) (3 / 2)

def field (P : Avg.Program b) := Dynamics.windAt (Dynamics.stream P)

def step (P : Avg.Program b) := cflow (field P) 0

def unstep (P : Avg.Program b) (t) := cflow (field P) t 0

/-- Effective motion, given a starting loop. -/
def track (P : Avg.Program b) (f : 𝓡 → Plane) (t s) := step P t (f s)

variable {P : Avg.Program b} {N} {M} (p : Avg.Works P N 0 M)
include p

lemma field_eq (t) {x} (h : x ∈ promise) : field P t x = P.drift t x := by
  have h0 {x : 𝓡} (h : x ∈ Icc (1 / 2) (3 / 2)) : |x| ≤ 16 :=
    abs_le.mpr ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩
  symm; apply Dynamics.drift p
  rw [cmag_prod, cmag_real, cmag_real]
  exact max_le (h0 h.1) (h0 h.2)

lemma field_period {j} (hj : j ∈ cInt) (t x) :
    field P (j + t) x = field P t x := by
  have D := Dynamics.fuel p
  have hr : NearlyInternal (fun s => field P s x) :=
    (D.regular_wind.after (RegularOn.id.prod (.const x))).ni
  have h₁ : Function.Periodic (fun s => field P s x) 1 := by
    intro s
    simp [field, ← D.ham_eq, Dynamics.H, Dynamics.stream, p.period_eff s]
  have h := periodic_cInt hr h₁ hj t
  rwa [mul_one, add_comm] at h

private lemma engine : Dynamics.Engine (Dynamics.stream P) := (Dynamics.fuel p).engine

lemma flow : CFlowOn (field P) clock univ := (engine p).flow

lemma step_av : AvReg (uncurry (step P)) :=
  (engine p).av_short.comp (f := fun x => (0, x)) ((AvReg.const limited_zero).prod .id)

lemma unstep_av : AvReg (uncurry (unstep P)) :=
  (engine p).av_short.comp (f := fun x : 𝓡 × Plane => (x.1, 0, x.2))
    (AvReg.id.fst.prod ((AvReg.const limited_zero).prod AvReg.id.snd))

lemma left {t} (ht : t ∈ clock) (x) : unstep P t (step P t x) = x :=
  (engine p).back_move clock₀ ht x

lemma right {t} (ht : t ∈ clock) (x) : step P t (unstep P t x) = x :=
  (engine p).back_move ht clock₀ x

lemma step_reg : RegularOn (uncurry (step P)) (clock ×ˢ univ) :=
  (engine p).reg_move_joint clock₀

lemma unstep_reg : RegularOn (uncurry (unstep P)) (clock ×ˢ univ) :=
  (flow p).reg.comp (f := fun z : 𝓡 × Plane => (z.1, 0, z.2)) (by fun_prop)
    fun _ h => ⟨h.1, clock₀, trivial⟩

lemma track_regular {f} (hf : Regular f) : RegularOn (uncurry (track P f)) (clock ×ˢ univ) :=
  (step_reg p).comp (f := fun z : 𝓡 × 𝓡 => (z.1, f z.2))
    (RegularOn.id.fst.prod (hf.after RegularOn.id.snd)) fun _ h => ⟨h.1, trivial⟩

lemma step_deriv {t} (ht : t ∈ clock) (x) :
    HasDerivAt (fun s => step P s x) (field P t (step P t x)) t :=
  (((flow p).traj clock₀ (mem_univ x)).deriv t ht).hasDerivAt (clock_mem ht)

lemma motion {t f s} (ht : t ∈ clock) (h : track P f t s ∈ promise) :
    deriv (fun x => track P f x s) t = P.drift t (track P f t s) :=
  (step_deriv p ht _).deriv.trans (field_eq p _ h)

lemma transition {j t} (hj : j ∈ stages) (ht : t ∈ clock) (x) :
    step P (j + t) x = step P t (step P j x) := by
  exact cocycle (flow p) hj.1.1 (fun u => funext (field_period p hj.2 u)) ht x

/-- Upgrade one-step consistency to matching at all stroboscopic times. -/
lemma follow {z : 𝓡 → Plane} (hn : NearlyInternalOn z stages)
    (h : ∀ j ∈ stages, step P 1 (z j) = z (j + 1)) {j} (hj : j ∈ stages) :
    step P j (z 0) = z j := by
  let g t := unstep P t (z t)
  have hg : NearlyInternalOn g stages :=
    (unstep_reg p).ni.comp (f := fun t => (t, z t)) (.prod .id hn) fun _ h => ⟨h.1.1, trivial⟩
  have hz {k} (hk : k ∈ stages) : step P k (g k) = z k := right p hk.1.1 _
  have hs k (hk : k ∈ stages) : g (k + 1) = g k := by
    calc
      _ = unstep P (k + 1) (step P (k + 1) (g k)) := by
        rw [transition p hk (clock_short limited_one), hz hk, h k hk]
      _ = _ := left p (tick hk).1.1 _
  rw [← hz stage₀, ← still hg hs hj]
  simpa [step, cflow_self] using hz hj

end Long.Transit
end HarmonicTransfer.Meridian

end

end OAI.MathematicalPhysics.NavierStokes
