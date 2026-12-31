module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Path
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Param
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser

open scoped Names

open_stabilization_methods

/-!
# Parameter jets near the cleared set

Helpers for reading optics data with a parameter-dependent substitute
metric. Local regularity (rather than a norm on a whole parameter image)
is convenient: we'll subtract fast fields only in a working neighborhood.

In particular (Ho2), `Taper.screened` splits off an oscillatory
field: cut and extend the fast profile, taking advantage of exact
clearance and attenuation near the red. What remains is slow. Final
processing (`polish`) extends that to a global field.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff

namespace LocalJet
open SmoothBranching.Stab.Laser.LocalJet

variable {P X E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : P → X → E} {df dg : P → P → X → E}
  {n : ℕ∞ω} {p : P} {x : X}

theorem joint_cd [CompleteSpace E] (hn : n ≠ ω)
    (hf : ContDiffAt ℝ (n + 1) (Function.uncurry f) (p, x)) :
    LocalJet n f (fun p v x => fderiv ℝ (Function.uncurry f) (p, x) (v, 0)) p x := by
  constructor
  · exact ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).andThen
      (hf.of_le le_self_add).tendsCAt
  intro v
  let l := 𝓝 (p, v, (0 : ℝ))
  have hu : TendsCAt n l (fun s y => (s.1, y)) (fun y => (p, y)) x :=
    (tendsCAt_const (continuous_fst.tendsto _)).prodMk tendsCAt_id
  have hw : TendsCAt n l (fun s y => (tip s, y)) (fun y => (p, y)) x :=
    (tendsCAt_const (tip_tendsto p v)).prodMk tendsCAt_id
  have hv : TendsCAt n l (fun s _ => (s.2.1, (0 : X))) (fun _ => (v, 0)) x :=
    (tendsCAt_const (continuous_snd.fst.tendsto _)).prodMk tendsCAt_fixed
  let F := Function.uncurry f
  have hs : TendsCOn (n+1) l (fun _ => F) F (segment ℝ (p, x) (p, x)) := by
    rw [segment_same]
    rintro _ rfl
    exact hf.tendsCAt
  refine ((hu.segDeriv hw hs le_rfl hn).clm_apply hv).congr ?_
    (.of_forall fun _ => by dsimp only; rw [segDeriv_self])
  have h : TendsCAt 1 l (fun _ => F) F (p, x) := (hf.of_le le_add_self).tendsCAt
  filter_upwards [(tendsto_fst.prodMk (hu.prodMk hw).tendsto).eventually
    h.eventually_segDeriv] with ⟨s, y⟩ he
  by_cases hz : s.2.2 = 0
  · rw [rise, ite_eq_left hz, show tip s = s.1 by simp [tip, hz], segDeriv_self]
  · have e : (s.2.1, (0 : X)) = s.2.2⁻¹ • ((tip s, y) - (s.1, y)) := by
      apply Prod.ext <;> simp [tip, hz]
    rw [e, map_smul, he, rise, ite_eq_right hz]
    rfl

lemma minus (hf : LocalJet n f df p x) (hg : LocalJet n g dg p x) :
    LocalJet n (f - g) (df - dg) p x where
  cont := hf.cont.sub hg.cont
  slope v := by
    have e : rise (f-g) (df-dg) = rise f df - rise g dg := by
      ext s y
      by_cases h : s.2.2 = 0
      · simp [rise, h]
      · simp [rise, h, smul_sub]
        abel
    rw [e]
    exact (hf.slope v).sub (hg.slope v)

lemma fixed_path {f : X → E} (hf : ContDiffAt ℝ n f x) :
    LocalJet n (fun _ => f) 0 p x where
  cont := hf.tendsCAt
  slope v := by
    have e : rise (fun _ : P => f) 0 = 0 := by
      ext s y; simp [rise]
    rw [e]
    exact tendsCAt_fixed

lemma plus (hf : LocalJet n f df p x) (hg : LocalJet n g dg p x) :
    LocalJet n (f + g) (df + dg) p x := by
  have hz : LocalJet n (0 : P → X → E) 0 p x := fixed_path contDiffAt_const
  simpa using hf.minus (hz.minus hg)

lemma mask {m : X → ℝ} (hf : LocalJet n f df p x) (hm : ContDiffAt ℝ n m x) :
    LocalJet n (fun p x => m x • f p x) (fun p v x => m x • df p v x) p x where
  cont := hm.tendsCAt.smul hf.cont
  slope v := by
    have e : rise (fun p x => m x • f p x) (fun p v x => m x • df p v x) =
        fun s x => m x • rise f df s x := by
      ext s y
      by_cases h : s.2.2 = 0
      · simp [rise, h]
      · simp only [rise, ite_eq_right h, Pi.smul_apply, Pi.sub_apply, ← smul_sub]
        rw [smul_comm]
    rw [e]
    exact hm.tendsCAt.smul (hf.slope v)

lemma change_germ (hf : LocalJet n f df p x)
    (he : ∀ᶠ z : P × X in 𝓝 (p, x), f z.1 z.2 = g z.1 z.2 ∧
      ∀ v, df z.1 v z.2 = dg z.1 v z.2) :
    LocalJet n g dg p x := by
  rw [nhds_prod_eq] at he
  have h := (tendsto_const_nhds.prodMk tendsto_id).eventually he
  refine ⟨hf.cont.congr (he.mono fun _ h => h.1) (h.mono fun _ h => h.1), fun v =>
    (hf.slope v).congr ?_ (h.mono fun _ h => h.2 _)⟩
  let l := 𝓝 (p, v, (0 : ℝ))
  have h1 : Tendsto Prod.fst l (𝓝 p) := continuous_fst.tendsto _
  filter_upwards [((h1.comp tendsto_fst).prodMk tendsto_snd).eventually he,
    (((tip_tendsto p v).comp tendsto_fst).prodMk tendsto_snd).eventually he] with ⟨s, y⟩ h1 h2
  dsimp only [Function.comp_apply] at h1 h2
  by_cases hz : s.2.2 = 0 <;> simp [rise, hz, h1.2, h1.1, h2.1]

lemma has_velocity (hf : LocalJet n f df p x) (v : P) :
    HasDerivAt (fun t : ℝ => f (p + t • v) x) (df p v x) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have ht : Tendsto (fun t : ℝ => ((p, v, t), x)) (𝓝[≠] 0)
      (𝓝 (p, v, (0 : ℝ)) ×ˢ 𝓝 x) :=
    (tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds))).prodMk tendsto_const_nhds
  refine ((hf.slope v).tendsto.comp ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  simp [slope_def_module, rise, ht, tip]

lemma velocity_eq (hf : LocalJet n f df p x) {m}
    (hg : LocalJet m g dg p x) (he : ∀ᶠ q in 𝓝 p, f q x = g q x) (v : P) :
    df p v x = dg p v x := by
  have t : Tendsto (fun s : ℝ => p + s • v) (𝓝 0) (𝓝 p) := by
    have hc : Continuous (fun s : ℝ => p + s • v) := by fun_prop
    simpa using hc.tendsto 0
  exact (hf.has_velocity v).unique ((hg.has_velocity v).congr_of_eventuallyEq (t.eventually he))

end LocalJet

namespace Optics
open scoped SmoothBranching.Ultra.Grow

open SmoothBranching.Ultra

/-- A pointwise jet that doesn't contribute at first order on the slow
scale. -/
structure Lull {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : Hy (X → E)) (x : Hy X) : Prop where
  cd : Ev (ContDiffAt ℝ n f x)
  bound : jnorm n f x ≺ pulse.σ

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Lull

variable {n : ℕ} {f g : Hy (X → E)} {x : Hy X}

lemma jet (h : Lull n f x) : JetAt .base n (jnorm n f x) f x := ⟨h.cd, .rfl⟩

lemma from_jet {a : Hy ℝ} (h : JetAt .base n a f x) (ha : a ≺ pulse.σ) :
    Lull n f x := ⟨h.cd, by ugrow [h.bound, ha]⟩

lemma congr (h : Lull n f x) (he : Ev (g =ᶠ[𝓝 x] f)) : Lull n g x :=
  from_jet (h.jet.congr he) h.bound

lemma of_le {m} (h : Lull n f x) (hm : m ≤ n) : Lull m f x :=
  from_jet (h.jet.of_le (.of_forall hm)) h.bound

lemma zero : Lull n (fun _ => (0 : E)) x :=
  from_jet .zero (show 0 ≺ pulse.σ by ugrow [pulse.σ_pos])

lemma sub (h : Lull n f x) (hg : Lull n g x) : Lull n (f - g) x := by
  rcases Budget.base.total (jnorm n f x) (jnorm n g x) with l | l
  · exact from_jet ((h.jet.mono l).sub hg.jet) hg.bound
  · exact from_jet (h.jet.sub (hg.jet.mono l)) h.bound

lemma mask {m : Hy (X → ℝ)} (h : Lull n f x) (hm : JetAt .base n 1 m x) :
    Lull n (fun y => m y • f y) x :=
  from_jet (hm.smul h.jet (.const _)) (by ugrow [h.bound])

lemma direction {v : Hy X} (h : Lull (n+1) f x) (hv : ‖v‖ ≲ 1) :
    Lull n (fun y => fderiv ℝ f y v) x :=
  from_jet (h.jet.fderiv.clm_apply_const (Budget.bound_base.mpr hv)) (by ugrow [h.bound])

lemma center_jet {b : Budget} {x : Hy X} :
    JetAt b n 1 (fun y => y - x) x := by
  simpa only [sub_eq_neg_add] using
    JetAt.comp_add_left (-x) (.id (by simp; exact .zero))

lemma slice_jet {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {b : Budget} {a : Hy ℝ} {p : Hy P} {f : Hy (P × X → E)}
    (h : JetAt b n a f (p, x)) : JetAt b n a (fun y => f (p, y)) x :=
  JetAt.comp_centered h (.prodMk (by simpa using JetAt.zero) center_jet) (.const _)

lemma slice {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : Hy P} {f : Hy (P × X → E)} (h : Lull n f (p, x)) :
    Lull n (fun y => f (p, y)) x :=
  from_jet (slice_jet h.jet) h.bound

end Lull

/-- Value and velocity channels of a parameterized field. -/
abbrev Reel (P E : Type*) :=
  (P → V 4 → E) × (P → P → V 4 → E)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def Sound (n : ℕ) (f : Reel P E) (p : P) (x : V 4) : Prop :=
  LocalJet n f.1 f.2 p x

/-- A first-order error bound. Applied to an absolute difference of
two films, it asserts lower-order smallness of the error in both the
value and velocity channels, through the stated number of spacetime
derivatives. It also asserts consistency of the channels at this point. -/
structure Hushed (n : ℕ) (f : Hy (Reel P E)) (p : Hy P) (x : Hy (V 4)) : Prop where
  sound : Ev (Sound n f p x)
  val : Lull n (f.1 p) x
  vel {v : Hy P} : ‖v‖ ≲ 1 → Lull n (f.2 p v) x

def static (c : V 4 → E) : Reel P E := (fun _ => c, 0)

def live (f : P → V 4 → E) : Reel P E :=
  (f, fun p v x => fderiv ℝ (Function.uncurry f) (p, x) (v, 0))

def mask (m : V 4 → ℝ) (f : Reel P E) : Reel P E :=
  (fun p x => m x • f.1 p x, fun p v x => m x • f.2 p v x)

variable {n : ℕ} {f g : Hy (Reel P E)} {p : Hy P} {x : Hy (V 4)}

lemma hushed_static {c : Hy (V 4 → E)} (h : Lull n c x) :
    Hushed n (static c) p x :=
  ⟨h.cd.mono fun hc => LocalJet.fixed_path hc, h, fun _ => Lull.zero⟩

lemma Hushed.zero : Hushed (E := E) n 0 p x :=
  hushed_static Lull.zero

lemma Hushed.sub (h : Hushed n f p x) (hg : Hushed n g p x) : Hushed n (f-g) p x :=
  ⟨(h.sound.and hg.sound).mono (fun h => LocalJet.minus h.1 h.2),
    h.val.sub hg.val, fun hv => (h.vel hv).sub (hg.vel hv)⟩

lemma Hushed.neg (h : Hushed n f p x) : Hushed n (-f) p x := by
  simpa only [zero_sub] using Hushed.zero.sub h

lemma Hushed.add (h : Hushed n f p x) (hg : Hushed n g p x) : Hushed n (f+g) p x := by
  simpa only [sub_neg_eq_add] using h.sub hg.neg

lemma Hushed.mask_by {m : Hy (V 4 → ℝ)} (h : Hushed n f p x)
    (hm : JetAt .base n 1 m x) : Hushed n (mask m f) p x :=
  ⟨(h.sound.and hm.cd).mono (fun h => LocalJet.mask h.1 h.2),
    h.val.mask hm, fun hv => (h.vel hv).mask hm⟩

lemma Hushed.of_le {k} (h : Hushed n f p x) (hk : k ≤ n) : Hushed k f p x :=
  ⟨h.sound.mono (fun h => LocalJet.of_le h (by exact_mod_cast hk)),
    h.val.of_le hk, fun hv => (h.vel hv).of_le hk⟩

lemma hushed_live [CompleteSpace E] {f : Hy (P → V 4 → E)}
    (h : Lull (n+1) (Function.uncurry f) (p, x)) :
    Hushed n (live f) p x := by
  refine ⟨h.cd.mono (fun hc => LocalJet.joint_cd (by simp) (by simpa [live] using hc)),
    (h.of_le (Nat.le_succ n)).slice, fun {v} hv =>
      (h.direction (v := (v, 0)) ?_).slice⟩
  simpa [Prod.norm_def]

lemma Hushed.transfer (h : Hushed n f p x) (hg : Ev (Sound n g p x))
    (he : Ev (f.1 p =ᶠ[𝓝 x] g.1 p))
    (hv : Ev (∀ v, f.2 p v =ᶠ[𝓝 x] g.2 p v)) : Hushed n g p x :=
  ⟨hg, h.val.congr (he.mono fun e => e.symm),
    fun hl => (h.vel hl).congr (hv.mono fun e => (e _).symm)⟩

/-- The velocity conclusion is automatic if parameters coincide as
germs and both pairs are consistent throughout a neighborhood. -/
lemma Hushed.transfer_value (h : Hushed n f p x)
    (he : Ev (∀ᶠ y in 𝓝 x, Sound n f p y ∧ Sound n g p y ∧
      ∀ᶠ q in 𝓝 p, f.1 q y = g.1 q y)) : Hushed n g p x :=
  h.transfer (he.mono fun h => h.self_of_nhds.2.1)
    (he.mono fun h => h.mono fun _ h => h.2.2.self_of_nhds)
    (he.mono fun h _ => h.mono fun _ h => LocalJet.velocity_eq h.1 h.2.1 h.2.2 _)

section
variable [Keys] {e : Cal.Env}

def preview (t : Tilt e) (f : Hy (Reel (Cue e) E)) : Hy (Reel (Cue e) E) :=
  (fun p => f.1 (t.fn p), fun p v => f.2 (t.fn p) (t.vel p v))

lemma Hushed.pre {t : Tilt e} {r r'} {f : Hy (Reel (Cue e) E)} {p : Hy (Cue e)}
    (h : Hushed n f (t.fn p) x) (ht : t.Good r r') (hp : Ev (‖p‖ < r)) :
    Hushed n (preview t f) p x := by
  refine ⟨?_, h.val, fun hv => h.vel (ht.safe _ _ hp hv)⟩
  filter_upwards [h.sound, ht.jets, hp] with i hs hj hp
  have h := LocalJet.comp (u := t.fn) hs hj (by simpa using hp)
  exact h

end

lemma σ_small : pulse.σ ≺ 1 := by
  have h : pulse.σ ≺[pulse.sub] 1 := by ugrow [pulse.σ_sub, pulse.a_sub]
  ugrow [h]

lemma low_const : Near (𝓝 0) pulse.σ := near_zero_iff.mpr σ_small

lemma t_lull {f : Hy (X → E)} {x₀ : X}
    (h : ∀ x : Hy X, Near (𝓝 x₀) x → Lull n f x) :
    TendsCAt n uf (fun _ => pulse.σ⁻¹ • f) 0 x₀ := by
  refine .of_near_jet contDiffAt_const fun x hx => ?_
  specialize h x hx
  have a := h.jet.const_smul (c := pulse.σ⁻¹) (.rfl)
  refine ⟨a.cd, fun k hk => ?_⟩
  rw [iteratedFDeriv_zero, Pi.zero_apply, near_nhds_iff]
  simp only [dist_zero_right]
  have kn : k ≤ n := by exact_mod_cast hk
  ugrow [a.iter (.of_forall kn), h.bound, pulse.σ_pos]

/-- Vary through a fixed finite family. -/
lemma track_cont [FiniteDimensional ℝ P] {n : ℕ∞ω} {x₀ : X} {L : P →ₗ[ℝ] (X → E)}
    (h : ∀ p, ContDiffAt ℝ n (L p) x₀)
    {ι : Type*} {l : Filter ι} {p : ι → P} {q : P} (hp : Tendsto p l (𝓝 q)) :
    TendsCAt n l (fun i => L (p i)) (L q) x₀ := by
  let b := Module.finBasis ℝ P
  have r (v : P) (y : X) :
      ∑ j, b.coord j v • L (b j) y = L v y := by
    simpa only [map_sum, map_smul, Finset.sum_apply] using! congrFun (congrArg L (b.sum_repr v)) y
  refine (TendsCAt.sum (s := Finset.univ) fun j _ =>
    (tendsCAt_const (((b.coord j).continuous_of_finiteDimensional.tendsto _).comp hp)).smul
      (h (b j)).tendsCAt).congr (.of_forall fun _ => r _ _) (.of_forall fun _ => r _ _)

lemma track_sound [FiniteDimensional ℝ P] {n : ℕ∞ω} {x₀ : X} {L : P →ₗ[ℝ] (X → E)}
    (h : ∀ p, ContDiffAt ℝ n (L p) x₀) (p : P) :
    LocalJet n L (fun _ => L) p x₀ where
  cont := track_cont h tendsto_id
  slope v := by
    have e : rise L (fun _ => L) = fun s => L s.2.1 := by
      funext s; by_cases h : s.2.2 = 0 <;> simp [rise, h, tip, inv_smul_smul₀]
    rw [e]; exact track_cont h (continuous_snd.fst.tendsto _)

def backing (a : V 4 → E) (L : P →ₗ[ℝ] (V 4 → E)) : Hy (Reel P E) :=
  (fun p => a + pulse.σ • L p, fun _ v => pulse.σ • L v)

section

variable {x₀ : V 4} {a : V 4 → E} {L : P →ₗ[ℝ] (V 4 → E)}
  [FiniteDimensional ℝ P]

lemma backing_sound {x : Hy (V 4)}
    (ha : Ev (ContDiffAt ℝ n a x)) (hL : Ev (∀ v, ContDiffAt ℝ n (L v) x)) :
    Ev (Sound n (backing a L) p x) := by
  filter_upwards [ha, hL] with i ha hL
  let L' := pulse.σ • L
  have hl := track_sound (L := L') (fun v => contDiffAt_const.smul (hL v)) p
  have hs := (LocalJet.fixed_path ha).plus hl
  rw [zero_add] at hs
  exact hs

/-- Velocity readings after the background contribution. -/
lemma read_vel
    (hL : ∀ v, ContDiffAt ℝ n (L v) x₀)
    {f : Hy (V 4 → E)} {v : Hy P} {v₀ : P}
    (h : ∀ x : Hy (V 4), Near (𝓝 x₀) x → Lull n (f - pulse.σ • L v) x)
    (hv : Near (𝓝 v₀) v) :
    TendsCAt n uf (fun _ => pulse.σ⁻¹ • f) (L v₀) x₀ := by
  refine ((t_lull h).add (track_cont hL hv.tendsto)).congr ?_ (by simp)
  filter_upwards [tendsto_fst.eventually pulse.σ_pos]
  rintro ⟨i, y⟩ hp
  simp [smul_sub, inv_smul_smul₀ hp.ne']

/-- Value readings throughout a station. -/
lemma read_val
    (ha : ContDiffAt ℝ n a x₀)
    (hL : ∀ v, ContDiffAt ℝ n (L v) x₀)
    {f : Hy (V 4 → E)}
    (h : ∀ x : Hy (V 4), Near (𝓝 x₀) x → Lull n (f - (a + pulse.σ • L p)) x)
    (hp : ‖p‖ ≲ 1) :
    TendsCAt n uf @f a x₀ := by
  obtain ⟨p₀, hp⟩ : ∃ p₀, Near (𝓝 p₀) p := by
    obtain ⟨C, hC, h⟩ := hp
    exact exists_near_of_norm_le (C := C) (h.mono fun h => by simpa using h)
  have r : TendsCAt n uf (fun _ => pulse.σ⁻¹ • (f - a)) (L p₀) x₀ :=
    read_vel hL (by simpa only [sub_add_eq_sub_sub] using h) hp
  refine (ha.tendsCAt.add ((tendsCAt_const low_const.tendsto).smul r)).congr ?_ (by simp)
  filter_upwards [tendsto_fst.eventually pulse.σ_pos]
  rintro ⟨i, y⟩ hp
  simp [smul_inv_smul₀ hp.ne']

end

/-- Retain the raw metric in a pulse-scale neighborhood of the red.
Thus the locked tip can also be read in the processed (slow) field. -/
def hood : Hy (V 3 → ℝ) :=
  let b : ContDiffBump (0 : V 3) := ⟨1, 2, by norm_num, by norm_num⟩
  fun y => b (pulse.a⁻¹ • y)

lemma hood_core : Ev (∀ y, ‖y‖ ≤ pulse.a → hood y = 1) := by
  filter_upwards [pulse.a_pos] with i h y hy
  apply ContDiffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h]
  change _ ≤ 1
  simpa using (inv_mul_le_iff₀ h).mpr (by simpa using hy)

lemma hood_outer : Ev (∀ y, 2*pulse.a ≤ ‖y‖ → hood y = 0) := by
  filter_upwards [pulse.a_pos] with i h y hy
  apply ContDiffBump.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h]
  rw [mul_comm] at hy
  exact (le_inv_mul_iff₀ h).mpr hy

private lemma grow_comp {f : Hy (X → E)} {x : Hy X} {g : Hy (E → ℝ)} {a : Hy ℝ}
    (ha : 1 ≲[Budget.base] a) (hf : JetAt .base n a f x)
    (hg : JetAt .base n 1 g (f x)) :
    JetAt .base n (a ^ n) (fun y => g (f y)) x := by
  have k : ↑n.factorial ≲[Budget.base] 1 := by ugrow []
  apply JetAt.of_bound ((k.mul_left hg.bound).mul_left ((ha.max hf.bound).pow n))
  filter_upwards [hf.cd, hg.cd] with i hi hb
  exact ⟨hb.comp _ hi, jnorm_comp hb hi⟩

lemma hood_jet {d : Hy (X → V 3)} {x : Hy X} (h : JetAt .base n 1 d x)
    (hd : Ev (‖d x‖ ≤ 2*pulse.a)) :
    JetAt .base n (pulse.a⁻¹ ^ n) (fun y => hood (d y)) x := by
  let b : ContDiffBump (0 : V 3) := ⟨1, 2, by norm_num, by norm_num⟩
  let D : Hy (X → V 3) := fun y => pulse.a⁻¹ • d y
  have hD : JetAt .base n (pulse.a⁻¹) D x := by
    simpa [D] using h.const_smul (c := pulse.a⁻¹) (.rfl)
  have Hb : JetAt .base n 1 b (D x) := by
    refine .of_compact (isCompact_closedBall 0 2)
      (fun _ _ => by exact_mod_cast (b.contDiff (n := n)).contDiffAt) ?_
    filter_upwards [pulse.a_pos, hd] with i h hy
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [D]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h]
    rw [mul_comm] at hy
    exact (inv_mul_le_iff₀ h).mpr hy
  have ha : 1 ≲[Budget.base] pulse.a⁻¹ := by ugrow [pulse.a_sub, pulse.a_pos]
  change JetAt .base n (pulse.a⁻¹ ^ n) (fun y => b (D y)) x
  exact grow_comp ha hD Hb

/-- Expense of retaining a raw component (assumed strongly attenuated near
the red) within the hood. Also applies in joint variables. -/
lemma hood_cost {d : Hy (X → V 3)} {f : Hy (X → E)} {x : Hy X}
    (h : JetAt .base n 1 d x)
    (hf : Ev (‖d x‖ ≤ 2*pulse.a) → JetAt .base n (pulse.a ^ (n+6)) f x) :
    JetAt .base n (pulse.a ^ 6) (fun y => hood (d y) • f y) x := by
  by_cases hd : Ev (‖d x‖ ≤ 2*pulse.a)
  · refine ((hood_jet h hd).smul (hf hd) (.const _)).mono ?_
    simp only [pow_add]
    have hi : Ev (pulse.a⁻¹ ^ n = (pulse.a ^ n)⁻¹) := .of_forall (inv_pow _ _)
    have hp : Ev (0 < pulse.a ^ n) := pulse.a_pos.mono fun h => pow_pos h _
    ugrow [hi, hp]
  · refine JetAt.zero.congr ?_
    filter_upwards [h.cd, ev_not.mpr hd, hood_outer] with i hi hd ho
    filter_upwards [hi.continuousAt.norm.eventually (lt_mem_nhds (not_le.mp hd))]
      with y hy
    simp [ho _ hy.le]

/-! ## Suppressing the fast component

In the chamber away from interaction diamonds, we subtract the fast
field from the field of the station. But we leave the field untouched
on a tube around the red. We also have to transfer across the wedge
barrier: there is exact clearance in the reference variables.
-/

/-- The boost estimate required later in low-amplitude kernel analysis. -/
def Wisp (F : Hy (X → E)) (y : Hy X) : Prop :=
  ∃ m : Hy ℝ, m ≺[pulse.sub] pulse.K⁻¹ ∧
    JetAt pulse.sub 60 m (fun z => F (y + pulse.K⁻¹ • z)) 0

lemma k_small : pulse.K⁻¹ ≺[pulse.sub] 1 := by ugrow [pulse.K_sub]

namespace Wisp

variable {y : Hy X} {F G : Hy (X → E)}

lemma zero : Wisp (fun _ => (0 : E)) y :=
  ⟨0, by ugrow [pulse.K_pos], .zero⟩

lemma congr (h : Wisp F y) (he : Ev (G =ᶠ[𝓝 y] F)) : Wisp G y := by
  obtain ⟨m, hm, hj⟩ := h
  refine ⟨_, hm, hj.congr ?_⟩
  filter_upwards [he] with i he
  apply Tendsto.eventually _ he
  simpa using (tendsto_const_nhds (x := y)).add
    (tendsto_const_nhds (x := pulse.K⁻¹) |>.smul (continuous_id.tendsto (0 : X)))

lemma sub (h : Wisp F y) (hg : Wisp G y) : Wisp (F-G) y := by
  obtain ⟨m, hm, hj⟩ := h
  obtain ⟨n, hn, hk⟩ := hg
  rcases pulse.sub.total m n with l | l
  · exact ⟨_, hn, (hj.mono l).sub hk⟩
  · exact ⟨_, hm, hj.sub (hk.mono l)⟩

lemma of_jet (hj : JetAt .base 60 (pulse.a ^ 6) F y) : Wisp F y := by
  refine ⟨pulse.a ^ 6, by ugrow [pulse.a_pos, pulse.a_sub, pulse.a_pow],
    JetAt.mono_budget ?_ (Budget.base_le _)⟩
  refine JetAt.comp_centered (hj.congr_point (.of_forall (by intro; simp))) ?_ (.const _)
  simp only [smul_zero, add_zero, add_sub_cancel_left]
  have h : pulse.K⁻¹ ≲[Budget.base] 1 := by ugrow [k_small]
  exact ((JetAt.id (by simp; exact .zero)).const_smul h).mono (by ugrow [])

end Wisp

def Sleeping (f : Reel P E) (p : P) (x : V 4) : Prop :=
  ∀ᶠ y in 𝓝 x, f.1 p y = 0 ∧ ∀ v, f.2 p v y = 0

/-- A necessary condition for seeing any fast component, including
parameter velocities, after tapering. -/
def Flare (d : V 4 → V 3) (lanes : Set (V 4)) (x : Hy (V 4)) : Prop :=
  Ev (pulse.a ≤ ‖d x‖) ∧ ∃ z : Hy (V 4), Ev (z ∈ closure lanes ∧ z 0 = x 0) ∧ ‖z-x‖ ≲ pulse.σ

def Disk (r : ℝ) (p : Hy P) := Ev (‖p‖ < r)

/-- Splitting a field difference `g` by removing an oscillatory
field `f`. The region `U` can include part of the filled wedge. -/
structure Screened (n : ℕ) (U : Set (V 4)) (t : V 4) (r : ℝ)
    (d : V 4 → V 3) (lanes : Set (V 4)) (g f : Hy (Reel P E)) : Prop where
  clean {p : Hy P} {x : Hy (V 4)} (hp : Disk r p) (hx : Ev (x ∈ U)) :
    Hushed n (g-f) p x
  wisp {p : Hy P} {x : Hy (V 4)} (hp : Disk r p) (hx : Ev (x ∈ U)) :
    Wisp (f.1 p) x
  snooze {p : Hy P} {x : Hy (V 4)} (hp : Disk r p) (hx : Ev (x ∈ U)) :
    Ev (Sleeping f p x) ∨ Flare d lanes x
  origin : Ev (∀ x ∈ U, f.1 0 x = 0)
  shift {p : Hy P} (hp : Disk r p) : Ev (∀ x ∈ U, f.1 p (x+t) = f.1 p x)

variable {r : ℝ} {U : Set (V 4)} {t : V 4} {d : V 4 → V 3} {lanes : Set (V 4)}

lemma Screened.replace (h : Screened n U t r d lanes g f)
    {n' U' r'} {g' : Hy (Reel P E)} (hn : n' ≤ n) (hs : U' ⊆ U) (hr : r' ≤ r)
    (he : ∀ (p : Hy P), Disk r' p → ∀ x : Hy (V 4), Ev (x ∈ U') → Hushed n' (g'-g) p x) :
    Screened n' U' t r' d lanes g' f where
  clean hp hx := by
    have c := h.clean (hp.mono fun hl => lt_of_lt_of_le hl hr) (hx.mono fun hx => hs hx)
    simpa using (he _ hp _ hx).add (c.of_le hn)
  wisp hp hx := h.wisp (hp.mono fun hl => lt_of_lt_of_le hl hr) (hx.mono fun hx => hs hx)
  snooze hp hx := h.snooze (hp.mono fun hl => lt_of_lt_of_le hl hr) (hx.mono fun hx => hs hx)
  origin := h.origin.mono fun h _ hx => h _ (hs hx)
  shift hp := (h.shift (hp.mono fun hl => lt_of_lt_of_le hl hr)).mono
    fun h _ hx => h _ (hs hx)

lemma Screened.pre [Keys] {e : Cal.Env} {q : Tilt e} {r'}
    {g f : Hy (Reel (Cue e) E)} (h : Screened n U t r' d lanes g f) (hq : q.Good r r') :
    Screened n U t r d lanes (preview q g) (preview q f) where
  clean hp hx := (h.clean (hq.lt _ hp) hx).pre hq hp
  wisp hp hx := h.wisp (hq.lt _ hp) hx
  snooze hp hx := (h.snooze (hq.lt _ hp) hx).imp_left fun he =>
    he.mono fun h => h.mono fun _ h => ⟨h.1, fun _ => h.2 _⟩
  origin := by
    filter_upwards [h.origin, hq.origin] with i h ho
    simpa only [preview, ho]
  shift hp := h.shift (hq.lt _ hp)

section

abbrev joint (f : P → V 4 → E) := Function.uncurry f

lemma sleeping_live {f : P → V 4 → E} {p x}
    (he : joint f =ᶠ[𝓝 (p, x)] 0) : Sleeping (live f) p x := by
  have h := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he.eventuallyEq_nhds
  filter_upwards [h] with y hy
  dsimp only [joint, id] at hy
  exact ⟨hy.self_of_nhds, fun _ => by simp [live, hy.fderiv_eq]⟩

variable [CompleteSpace E]

lemma hushed_joint (h : Lull (n+1) (joint f.1) (p, x))
    (hs : Ev (∀ᶠ y in 𝓝 x, Sound n f p y)) : Hushed n f p x := by
  apply (hushed_live h).transfer_value
  filter_upwards [h.cd, hs] with i hc hs
  have hh := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (hc.eventually (by simp))
  filter_upwards [hh, hs] with y hc hs
  exact ⟨LocalJet.joint_cd (by simp) (by simpa [joint]), hs, .of_forall fun _ => rfl⟩

end

set_option genSizeOf false
set_option genInjectivity false

/-- Pointwise estimates to taper a fast profile, in the effective gate
(of the exterior wedge). In particular the slow error is small in
*joint* derivatives. -/
structure ReadyToTaper (n : ℕ) (d : V 4 → V 3) (g : Hy (Reel P E))
    (fast : Hy (P → V 4 → E)) (p : Hy P) (x : Hy (V 4)) : Prop where
  cd : Ev (ContDiffAt ℝ ↑(n+1) (joint fast) (p, x))
  dim : Ev (‖d x‖ ≤ 2*pulse.a) →
    JetAt .base (n+1) (pulse.a ^ (n+1+6)) (joint fast) (p, x)
  wisp : Wisp (fast p) x
  error : Lull (n+1) (joint (g.1 - fast)) (p, x)

/-- Pointwise targets for applying the taper, across the wedge. -/
structure TaperHere (n : ℕ) (d : V 4 → V 3) (lanes D : Set (V 4)) (t : V 4)
    (Z : Hy (P → V 4 → V 4))
    (g : Hy (Reel P E)) (fast : Hy (P → V 4 → E)) (p : Hy P) (x : Hy (V 4)) : Prop where
  dist_jet : JetAt .base (n+1) 1 d x
  cont : Ev (ContinuousAt (joint Z) (p, x))
  time : Ev (Z p x 0 = x 0)
  shift : ‖Z p x - x‖ ≲ pulse.σ
  echo : Ev (Z p (x+t) ∈ D ↔ Z p x ∈ D)
  clear : Ev (pulse.a ≤ ‖d x‖ → Z p x ∈ closure lanes → Z p x ∈ D)
  sound : Ev (Sound n g p x)
  fast_echo : Ev (Z p x ∈ D → fast p (x+t) = fast p x)
  support : Ev (Z p x ∈ D → Z p x ∉ lanes → fast p x = 0)
  in_wedge : Ev (Z p x ∈ D) → ReadyToTaper n d g fast p x
  out_wedge : Ev (Z p x ∉ D) → Hushed n g p x

/-- Recipe sufficient for screening. -/
structure Taper (n : ℕ) (d : V 4 → V 3) (lanes D : Set (V 4)) (t : V 4)
    (U : Set (V 4)) (r : ℝ) (Z : Hy (P → V 4 → V 4))
    (g : Hy (Reel P E)) (fast : Hy (P → V 4 → E)) : Prop where
  openU : IsOpen U
  openD : IsOpen D
  periodic : Function.Periodic d t
  high : 60 ≤ n
  origin : Ev (∀ x ∈ U, Z 0 x ∈ D → fast 0 x = 0)
  here {p : Hy P} {x : Hy (V 4)} (hp : Disk r p) (hx : Ev (x ∈ U)) :
    TaperHere n d lanes D t Z g fast p x

open Classical in
def tapered (d : V 4 → V 3) (D : Set (V 4)) (Z : Hy (P → V 4 → V 4))
    (fast : Hy (P → V 4 → E)) : Hy (P → V 4 → E) :=
  fun p x => if Z p x ∈ D then fast p x - hood (d x) • fast p x else 0

namespace Taper

variable {D : Set (V 4)} {Z : Hy (P → V 4 → V 4)}
  {fast : Hy (P → V 4 → E)}

variable (h : Taper n d lanes D t U r Z g fast)
variable (hp : Disk r p) (hx : Ev (x ∈ U))
include h hp hx

local notation "tape" => tapered d D Z fast

lemma off (ho : ¬ Ev (pulse.a ≤ ‖d x‖ ∧ Z p x ∈ closure lanes)) :
    Ev (joint tape =ᶠ[𝓝 (p, x)] 0) := by
  classical
  have i := h.here hp hx
  have hs : Ev (∀ p, ‖p‖ < r → ∀ x ∈ U, Z p x ∈ D → Z p x ∉ lanes → fast p x = 0) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hp => ev_forall.mpr fun _ =>
      ev_imp.mpr fun hx => (h.here hp hx).support
  unfold Disk at hp
  filter_upwards [ev_not.mpr ho, hood_core, hp, hx, i.cont, i.dist_jet.cd, hs]
    with j ho hc hp hx hZ hd hs
  by_cases hl : pulse.a ≤ ‖d x‖
  · have hn : Z p x ∉ closure lanes := fun hy => ho ⟨hl, hy⟩
    filter_upwards [continuous_fst.norm.continuousAt (gt_mem_nhds hp),
      continuous_snd.continuousAt (h.openU.mem_nhds hx),
      hZ (isClosed_closure.isOpen_compl.mem_nhds hn)]
      with ⟨q, y⟩ (hq : ‖q‖ < r) (hy : y ∈ U) (hn : Z q y ∉ closure lanes)
    by_cases hz : Z q y ∈ D
    · simp [joint, tapered, hz, hs _ hq _ hy hz (fun h => hn (subset_closure h))]
    · simp [joint, tapered, hz]
  · filter_upwards [continuous_snd.continuousAt
      (hd.continuousAt.norm (gt_mem_nhds (not_le.mp hl)))]
      with ⟨q, y⟩ (hy : ‖d y‖ < pulse.a)
    simp [joint, tapered, hc _ hy.le]

lemma out (hout : ¬ Ev (Z p x ∈ D)) : Ev (joint tape =ᶠ[𝓝 (p, x)] 0) :=
  h.off hp hx fun hz => hout <|
    ((h.here hp hx).clear.and hz).mono fun h => h.1 h.2.1 h.2.2

lemma cost (hz : Ev (Z p x ∈ D)) :
    JetAt .base (n+1) (pulse.a ^ 6) (joint (fast-tape)) (p, x) := by
  have i := h.here hp hx
  have hd : JetAt .base (n+1) 1 (fun y => d y.2) (p, x) :=
    JetAt.comp_centered (f := Prod.snd) i.dist_jet Lull.center_jet.snd (.const _)
  apply (hood_cost hd (i.in_wedge hz).dim).congr
  filter_upwards [hz, i.cont] with j hz hc
  filter_upwards [hc (h.openD.mem_nhds hz)] with ⟨q, y⟩ (hy : Z q y ∈ D)
  simp [joint, tapered, hy]

lemma cd : Ev (ContDiffAt ℝ ↑(n+1) (joint tape) (p, x)) := by
  by_cases hz : Ev (Z p x ∈ D)
  · filter_upwards [(h.cost hp hx hz).cd, ((h.here hp hx).in_wedge hz).cd] with j he hf
    simpa using hf.sub (show ContDiffAt ℝ _ (joint fast - joint tape) _ from he)
  · exact (h.out hp hx hz).mono fun he => contDiffAt_const.congr_of_eventuallyEq he

lemma wisp : Wisp (tape p) x := by
  by_cases hz : Ev (Z p x ∈ D)
  · have i := (h.here hp hx).in_wedge hz
    have b : Wisp (fast p - tape p) x := Wisp.of_jet (Lull.slice_jet
      ((h.cost hp hx hz).of_le (.of_forall (Nat.le_succ_of_le h.high))))
    simpa using i.wisp.sub b
  · apply Wisp.zero.congr
    filter_upwards [h.out hp hx hz] with j he
    exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he

lemma clean [CompleteSpace E] : Hushed n (g-live tape) p x := by
  have i := h.here hp hx
  by_cases hz : Ev (Z p x ∈ D)
  · have b := (i.in_wedge hz).error
    have hs : pulse.a ^ 6 ≺ pulse.σ := by
      have hs : pulse.a ^ 6 ≺[pulse.sub] pulse.σ := by
        ugrow [pulse.a_pos, pulse.a_sub, pulse.σ_sub]
      ugrow [hs]
    have c := Lull.from_jet (h.cost hp hx hz) hs
    apply hushed_joint
    · refine (b.sub (Lull.zero.sub c)).congr ?_
      exact .of_forall (.of_forall fun y => by simp [joint, live, Function.uncurry])
    · have he : Ev (∀ y ∈ U, Sound n (g-live tape) p y) := ev_forall.mpr fun _ =>
        ev_imp.mpr fun hy => ((h.here hp hy).sound.and (h.cd hp hy)).mono fun h =>
          LocalJet.minus h.1 (LocalJet.joint_cd (by simp) (by simpa [joint, live] using h.2))
      exact (he.and hx).mono fun hi => Eventually.mono (h.openU.mem_nhds hi.2) hi.1
  · refine (i.out_wedge (ev_not.mpr hz)).sub (hushed_live ?_)
    exact Lull.zero.congr (h.out hp hx hz)

omit hp hx in
lemma screened [CompleteSpace E] :
    Screened n U t r d lanes g (live tape) where
  clean hp hx := h.clean hp hx
  wisp := h.wisp
  snooze {p x} hp hx := by
    by_cases hy : Ev (pulse.a ≤ ‖d x‖ ∧ Z p x ∈ closure lanes)
    · have i := h.here hp hx
      right
      exact ⟨hy.mono fun h => h.1, Z p x, (hy.and i.time).mono fun h => ⟨h.1.2, h.2⟩, i.shift⟩
    · left; exact (h.off hp hx hy).mono fun he => sleeping_live he
  origin := by
    filter_upwards [h.origin] with j he x hx
    by_cases hz : Z 0 x ∈ D
    · simp [live, tapered, hz, he _ hx hz]
    · simp [live, tapered, hz]
  shift {p} hp := ev_forall.mpr fun x => ev_imp.mpr fun hx => by
    have i := h.here hp hx
    filter_upwards [i.echo, i.fast_echo] with j he hf
    by_cases hz : Z p x ∈ D
    · simp [live, tapered, he, hz, hf hz, h.periodic x]
    · simp [live, tapered, he, hz]

end Taper

/-! ## Finishing the processing -/

/-- Agreement of films as germs in spacetime, including every velocity. -/
def SameHere (f g : Reel P E) (p : P) (x : V 4) : Prop :=
  ∀ᶠ y in 𝓝 x, f.1 p y = g.1 p y ∧ ∀ v, f.2 p v y = g.2 p v y

lemma hushed_zero_germ
    (he : Ev (∀ᶠ z : P × V 4 in 𝓝 (p, x), f.1 z.1 z.2 = 0 ∧ ∀ v, f.2 z.1 v z.2 = 0)) :
    Hushed n f p x := by
  have h : Hushed (E := E) n 0 p x := .zero
  have hx : Ev (Sleeping f p x) := he.mono fun he =>
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he
  exact h.transfer
    ((h.sound.and he).mono fun h =>
      LocalJet.change_germ h.1 (h.2.mono fun _ h => ⟨h.1.symm, fun _ => (h.2 _).symm⟩))
    (hx.mono fun h => h.mono fun _ h => h.1.symm)
    (hx.mono fun h _ => h.mono fun _ h => (h.2 _).symm)

/-- Global slow film. -/
def polish (χ : V 4 → ℝ) (u b f : Reel P E) : Reel P E :=
  b + mask χ (u-b-f)

structure FinishMask (U : Set (V 4)) (t : V 4) (χ : V 4 → ℝ) : Prop where
  off {x : V 4} (hx : x ∉ U) : χ =ᶠ[𝓝 x] 0
  periodic : Function.Periodic χ t
  jet {x : Hy (V 4)} (hx : Ev (x ∈ U)) : AllJetAt .base 1 χ x

namespace Screened

variable {χ : V 4 → ℝ} {u b : Hy (Reel P E)}
  (h : Screened n U t r d lanes (u - b) f) (hm : FinishMask U t χ)

include h hm

lemma polish_hushed (hp : Disk r p) (x : Hy (V 4)) :
    Hushed n (polish χ u b f - b) p x := by
  simp only [polish, add_sub_cancel_left]
  by_cases hx : Ev (x ∈ U)
  · exact (h.clean hp hx).mask_by (hm.jet hx n)
  · refine hushed_zero_germ ((ev_not.mpr hx).mono ?_)
    intro i hx
    filter_upwards [continuous_snd.continuousAt.eventually (hm.off hx)] with z hz
    simp [mask, hz]

lemma polish_shift (hp : Disk r p)
    (hu : Ev (Function.Periodic (u.1 p) t)) (hb : Ev (Function.Periodic (b.1 p) t)) :
    Ev (Function.Periodic ((polish χ u b f).1 p) t) := by
  filter_upwards [hu, hb, h.shift hp] with i hu hb hf x
  by_cases hx : x ∈ U
  · simp [polish, mask, hu x, hb x, hf x hx, hm.periodic x]
  · simp [polish, mask, hb x, hm.periodic x, (hm.off hx).self_of_nhds]

lemma polish_origin (hu : Ev (EqOn (u.1 0) (b.1 0) U)) :
    Ev ((polish χ u b f).1 0 = b.1 0) := by
  filter_upwards [hu, h.origin] with i hu hf
  ext x
  by_cases hx : x ∈ U
  · simp [polish, mask, hu hx, hf x hx]
  · simp [polish, mask, (hm.off hx).self_of_nhds]

omit hm in
lemma polish_same (hp : Disk r p) (hx : Ev (x ∈ U))
    (hc : Ev (χ =ᶠ[𝓝 x] (1 : V 4 → ℝ))) :
    Ev (SameHere u (polish χ u b f) p x) ∨ Flare d lanes x := by
  apply (h.snooze hp hx).imp_left
  intro hs
  filter_upwards [hs, hc] with i hs hc
  unfold SameHere
  filter_upwards [hs, hc] with y hy hc
  simp [polish, mask, hy.1, hy.2, hc]

end Screened

lemma velocity_periodic {f : Reel P E} {p : P} {t : V 4}
    (hf : ∀ x, Sound n f p x) (hp : ∀ᶠ q in 𝓝 p, Function.Periodic (f.1 q) t)
    (v : P) : Function.Periodic (f.2 p v) t := by
  have h : Tendsto (fun s : ℝ => p + s • v) (𝓝 0) (𝓝 p) := by
    simpa using tendsto_const_nhds.add
      ((continuous_id.tendsto (0 : ℝ)).smul (tendsto_const_nhds (x := v))) (a := p)
  exact fun x => (LocalJet.has_velocity (hf (x+t)) v).unique
    ((LocalJet.has_velocity (hf x) v).congr_of_eventuallyEq (h.eventually (hp.mono fun _ h => h x)))

end Optics

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser
