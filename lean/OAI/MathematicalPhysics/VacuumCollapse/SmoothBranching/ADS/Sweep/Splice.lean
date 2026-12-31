module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.PatchAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Half.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepDispatchPair

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBump

/-!
# Patch construction for PEC

This completes the proof of `Patch` using the coupled Picard theorem.

Instead of extending in one global coordinate system, we evolve local
contributions in a finite network of boxes. The correction to a guide w
has the form
```
  S p (v p),      v p i = η_i(p) u_i(ξ_i(p)),
  S p h = ∑ μ_i(p) turn(R_i(p)) (h i).
```
Here p denotes base coordinates, ξ box coordinates, u_i a box unknown.
The μ are a partition of unity in the region of interest, η base
cutoffs slightly wider, and R the spin rotation trivializing the wall
condition in the patch.

The residual at the corrected state is the frozen error (vary p,
keep h=v p fixed) plus a principal part on v. In each box separately,
ask the corresponding rotated principal system on u_i to cancel the
frozen error. Only undifferentiated values from other boxes enter this
request; the principal part on v then cancels the error by summing with
the partition. And with χ a box cutoff we can blend to static systems
outside the patches.

A subtlety at the wall: the transport component of this error must
respect the tangential constraint, even where the partition doesn't
sum to one. We use exact guide boundary condition and the wall law,
and that S preserves this homogeneous constraint with the input held
fixed along time.

Roadmap:

* Algebra: blenders, `Book` estimates, and the `correction` formula.
* Geometry of patches, building a `Layout` (see `layout_exists`).
  On the box side we reserve the first wall for the physical boundary,
  avoiding edges and the second wall. Angular slowdown is handled
  in the base; we use normal coordinates unaffected by slowdown.
* Definition of `Layout.net` and proof of its `bounds`.
* `assemble`: the cancellation.
* Decode the Picard solution and conclude `patch_impl`.

See also the Picard contract in Half for through conventions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Splice

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open CEFE Set Filter Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Extensions
open Half
open scoped Half.FastCLM

open Symbol

section
open scoped PolyFamily VRing

/-! ## Spin rotation and static symbol -/

variable {x n : V 3} {y : V 4} {t : ℝ}

def staff (n : V 3) := -(CEFE.join 0 n)

/-- Static coefficient system, used outside patches. -/
def rest (n : V 3) : Coeff :=
  row4 1 (cliff (staff n)) 0 0

lemma frozen_rest (n : V 3) : Frozen (rest n) := ⟨rfl, rfl, rfl⟩

lemma sym_rest (n : V 3) (i : Fin 4) : Sym (rest n i) := by
  fin_cases i
  · exact .one
  · exact cliff_symm _
  all_goals exact .zero

lemma anti_rest (hn : dot n n = 1) : Anti (mirrorL n) (rest n) := by
  have h : reflec n (staff n) = -staff n := by unfold staff; vring_mod [hn]
  unfold Anti
  ext1 u
  change mirrorL n (cliff (staff n) u) = -cliff (staff n) (mirrorL n u)
  rw [covariance hn, h, map_neg]
  rfl

lemma cliff_inj (hy : 0 < mdot y y) : Function.Injective (cliff y) := by
  refine (injective_iff_map_eq_zero _).mpr fun u hu => ?_
  have h := cliff_cliff y u
  rw [hu, map_zero, smul_zero, zero_add] at h
  exact (smul_eq_zero.mp h.symm).resolve_left hy.ne'

lemma good_rest (hn : dot n n = 1) : Good (rest n) :=
  ⟨.one, cliff_inj ((show mdot (staff n) (staff n) = 1 by unfold staff; vring_mod [hn]).symm ▸
    one_pos)⟩

def aim (y : V 4) := Symbol.unit (tail y)

lemma tail_ne (hy : 0 < mdot y y) : tail y ≠ 0 := by
  have e : mdot y y = dot (tail y) (tail y) - y 0 ^ 2 := by vring
  intro h
  rw [e, h, show dot 0 0 = 0 by vring] at hy
  exact hy.not_ge (sub_nonpos.mpr (sq_nonneg _))

lemma aim_one (hy : 0 < mdot y y) : dot (aim y) (aim y) = 1 := unit_one (tail_ne hy)

lemma aim_pos (hy : 0 < mdot y y) : 0 < dot (tail y) (aim y) := by
  have hd := Symbol.dot_pos (tail_ne hy)
  have e (c : ℝ) : dot (tail y) (c • tail y) = c * dot (tail y) (tail y) := by vring
  rw [aim, Symbol.unit, e]
  positivity

lemma staff_mix (hy : 0 < mdot y y) (ht : t ∈ Icc (0 : ℝ) 1) :
    let z := t • y + (1-t) • CEFE.join 0 (aim y)
    0 < mdot z z := by
  have e (s : ℝ) (x : V 3) :
      mdot (t • y + s • CEFE.join 0 x) (t • y + s • CEFE.join 0 x) =
        (t^2*mdot y y + s^2*dot x x) + 2*t*s*dot (tail y) x := by vring
  dsimp
  rw [e, aim_one hy]
  rcases ht.1.eq_or_lt with h | h
  · simp [← h]
  have hp := aim_pos hy
  have hs := sub_nonneg.mpr ht.2
  positivity

lemma staff_align (hn : dot n n = 1) (hx : dot x x = 1) (h : n+x ≠ 0) (u : Spin) :
    align n x (rest n 1 u) = cliff (CEFE.join 0 x) (align n x u) := by
  let v := Symbol.unit (n+x)
  change mirrorL v (cliff (staff n) u) = _
  have e (c : ℝ) :
      reflec (c • (n+x)) (staff n) =
        dot (c • (n+x)) (c • (n+x)) • CEFE.join 0 (n+x) + staff n := by
    unfold staff
    vring_mod [hn, hx]
  have hv : dot v v = 1 := unit_one h
  have he : reflec v (staff n) = CEFE.join 0 x := by
    have ee : reflec v (staff n) = _ := e _
    change _ = dot v v • _ + _ at ee
    rw [ee, hv]
    exact (show (1 : ℝ) • CEFE.join 0 (n+x) + (-CEFE.join 0 n) = CEFE.join 0 x by vring)
  rw [covariance hv, he]
  rfl

lemma mirror_aim (hy : 0 < mdot y y) (hn : dot n n = 1) (c : ℝ)
    (he : y = c • CEFE.join 0 n) :
    mirrorL (aim y) = mirrorL n := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, aim y = a • n := by
    rw [aim, Symbol.unit, he, show tail (c • CEFE.join 0 n) = c • n by vring, smul_smul]
    exact ⟨_, rfl⟩
  have hu := aim_one hy
  rw [ha] at hu ⊢
  have ha2 : a^2 = 1 := by vring_mod [hn, hu]
  ext1 u
  rw [mirrorL_apply, mirrorL_apply]
  rcases sq_eq_one_iff.mp ha2 with h|h
  · rw [h, one_smul]
  rw [h]
  vring

/-! ## Rotated coefficients -/

def rot (n : V 3) (y : V 4) := align n (aim y)

structure Turns (n : V 3) (y : V 4) : Prop where
  axis : dot n n = 1
  space : 0 < mdot y y
  angle : n + aim y ≠ 0

lemma Turns.mirror (h : Turns n y) : Mirror (rot n y) := .of_align h.angle

lemma Turns.wall (h : Turns n y) (hx : dot x x = 1) (he : ∃ c : ℝ, y = c • CEFE.join 0 x) :
    rot n y * mirrorL n = mirrorL x * rot n y := by
  obtain ⟨c, he⟩ := he
  rw [← mirror_aim h.space hx c he]
  exact align_mirror h.axis (aim_one h.space) h.angle

lemma turns_aim (hy : 0 < mdot y y) : Turns (aim y) y := by
  refine ⟨aim_one hy, hy, fun h => ?_⟩
  have hz := (smul_eq_zero.mp (show (2 : ℝ) • aim y = 0 by rwa [two_smul])).resolve_left
    (by norm_num)
  exact (aim_pos hy).ne' (by rw [hz]; vring)

lemma cd_aim (hy : 0 < mdot y y) : ContDiffAt ℝ ∞ aim y := by
  have hd := Symbol.dot_pos (tail_ne hy)
  have hg : ContDiff ℝ ∞ (fun y : V 4 => dot (tail y) (tail y)) := by poly_fam
  exact ((hg.contDiffAt.sqrt hd.ne').inv (Real.sqrt_pos_of_pos hd).ne').smul (by poly_fam)

lemma isOpen_turns (n : V 3) : IsOpen {y | Turns n y} := by
  have hg : Continuous (fun y => mdot y y) := by poly_fam
  refine isOpen_iff_mem_nhds.mpr fun y (hy : Turns n y) => ?_
  filter_upwards [hg.continuousAt (Ioi_mem_nhds hy.space),
    (continuousAt_const.add (cd_aim hy.space).continuousAt).eventually_ne hy.angle]
    with z hz ha
  exact ⟨hy.axis, hz, ha⟩

lemma cd_rot (h : Turns n y) : ContDiffAt ℝ ∞ (rot n) y :=
  ContDiffAt.comp y (f := fun y => (n, aim y)) (cd_align h.angle)
    (contDiffAt_const.prodMk (cd_aim h.space))

abbrev Slot := Fin 4 → V 4

def live (R : EndS) (m : Mat 4 4) (Z : Slot) : Coeff :=
  fun i => R * spin m (Z i) * R

def blend (n : V 3) (t : ℝ) (R : EndS) (m : Mat 4 4) (Z : Slot) : Coeff :=
  fun i => t • live R m Z i + (1-t) • rest n i

lemma blend_one (n : V 3) (R : EndS) (m : Mat 4 4) (Z : Slot) :
    blend n 1 R m Z = live R m Z := by funext i; simp [blend]

lemma blend_zero (n : V 3) (R : EndS) (m : Mat 4 4) (Z : Slot) :
    blend n 0 R m Z = rest n := by funext i; simp [blend]

lemma sym_blend {R : EndS} (h : Sym R) (n : V 3) (t : ℝ) (m : Mat 4 4)
    (Z : Slot) (i : Fin 4) : Sym (blend n t R m Z i) := by
  rw [blend, live]
  exact .add (.smul (.conj (spin_symm m (Z i)) h) t) ((sym_rest n i).smul (1-t))

variable {R : EndS} {m : Mat 4 4} {Z : Slot}

lemma anti_blend (hn : dot n n = 1) (hr : Mirror R)
    (ha : Aligned m (Z 1) x)
    (he : R * mirrorL n = mirrorL x * R) (t : ℝ) :
    Anti (mirrorL n) (blend n t R m Z) := by
  have he' : mirrorL n * R = R * mirrorL x := by
    calc
      _ = R * (R * mirrorL n) * R := by rw [← mul_assoc, hr.sq, one_mul]
      _ = _ := by rw [he, mul_assoc, mul_assoc, hr.sq, mul_one]
  have hl : mirrorL n * live R m Z 1 = -(live R m Z 1 * mirrorL n) := by
    rw [live, ← mul_assoc, ← mul_assoc, he', mul_assoc R, mirror_spin ha,
      mul_neg, neg_mul, ← mul_assoc, mul_assoc, ← he, ← mul_assoc]
  rw [Anti, blend]
  have hz := anti_rest hn
  unfold Anti at hz
  rw [mul_add, mul_smul_comm, mul_smul_comm, hl, hz, add_mul, smul_mul_assoc, smul_mul_assoc,
    smul_neg, smul_neg, ← neg_add]

/-- Interpolation stays non-characteristic in the normal direction.
We use this with m the limiting coframe at a box point. -/
lemma good_blend (hm : Thread m 0) (hz : Z 0 = dt) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : Turns n (frame m (Z 1))) :
    Good (blend n t (rot n (frame m (Z 1))) m Z) := by
  let y := frame m (Z 1)
  let R := rot n y
  let z := t • y + (1-t) • CEFE.join 0 (aim y)
  have he (u) : R (rest n 1 u) = cliff (CEFE.join 0 (aim y)) (R u) :=
    staff_align h.axis (aim_one h.space) h.angle u
  have hk (u) : R (live R m Z 1 u) = cliff y (R u) :=
    h.mirror.twice _
  have hb (u) : R (blend n t R m Z 1 u) = cliff z (R u) := by
    simp only [blend, add_apply, smul_apply, map_add, map_smul,
      z, he, hk]
  constructor
  · apply Pos.mix _ (good_rest h.axis).pos ht
    refine Pos.conj ?_ h.mirror
    rw [hz]
    exact fun _ => spin_dt_pos hm.toTimeFrame
  · intro u v huv
    refine h.mirror.inj (cliff_inj (staff_mix h.space ht) ?_)
    exact (hb u).symm.trans ((congrArg R huv).trans (hb v))

lemma smooth_rot (h : Turns n y) : SmoothNear (rot n) y := by
  filter_upwards [(isOpen_turns n).mem_nhds h] with z hz using cd_rot hz

abbrev BlendArg := ℝ × EndS × Mat 4 4 × Slot

def mix (n : V 3) (a : BlendArg) := blend n a.1 a.2.1 a.2.2.1 a.2.2.2

attribute [local irreducible] spin rest State.cof

lemma cd_mix (n : V 3) {a : BlendArg} (hd : a.2.2.1.det ≠ 0) :
    ContDiffAt ℝ ∞ (mix n) a := by
  unfold mix blend live
  refine contDiffAt_pi.mpr fun i => (contDiffAt_fst.smul ?_).add
    ((contDiffAt_const.sub contDiffAt_fst).smul contDiffAt_const)
  refine (contDiffAt_snd.fst.clm_comp ?_).clm_comp contDiffAt_snd.fst
  exact ((cd_spin hd).comp a (f := fun a => a.2.2.1) contDiffAt_snd.snd.fst).clm_apply
    (contDiffAt_pi.mp contDiffAt_snd.snd.snd i)

lemma smooth_mix (n : V 3) {a : BlendArg} (hd : a.2.2.1.det ≠ 0) :
    SmoothNear (mix n) a := by
  filter_upwards [continuous_snd.snd.fst.matrix_det.continuousAt.eventually_ne hd]
    with _ hd using cd_mix n hd

/-- Rotate spin only. -/
def turn (R : EndS) : State →L[ℝ] State := ContinuousLinearMap.id ℝ Tr |>.prodMap R

lemma cd_turn : ContDiff ℝ ∞ turn := by
  have e : turn = fun R => blocks (1, R) := by
    ext1 R
    unfold turn blocks
    ext1 u
    exact Prod.ext (one_smul ℝ u.1).symm rfl
  rw [e]
  exact blocks.contDiff.comp (contDiff_const.prodMk contDiff_id)

/-! ## Estimates -/

open Dispatch (Fee)

section
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Smoothness with size control through order k. -/
structure Book (k : ℕ) (a : Hy ℝ) (f : Hy (X → Y)) (x : Hy X) : Prop where
  sm : Ev (SmoothNear f x)
  jet : JetAt .base k a f x

namespace Book

variable {k : ℕ} {a : Hy ℝ} {x : Hy X} {f : Hy (X → Y)}

lemma fee (hf : Book k a f x) : Fee a (f x) := hf.jet.fee

lemma cd (hf : Book k a f x) : Ev (ContDiffAt ℝ ∞ f x) := hf.sm.mono fun h => h.cd

lemma down {l : ℕ} (hf : Book k a f x) (hl : l ≤ k) : Book l a f x :=
  ⟨hf.sm, hf.jet.of_le (ev_const.mpr hl)⟩

lemma zero : Book k a (fun _ => (0 : Y)) x :=
  ⟨.of_forall (.const _), .zero⟩

lemma cst {y : Hy Y} (hy : Fee a y) : Book k a (fun _ => y) x :=
  ⟨.of_forall (.const _), hy.constant⟩

lemma const (y : Y) : Book k 1 (fun _ => y) x := cst (.const y)

lemma add {g : Hy (X → Y)} (hf : Book k a f x) (hg : Book k a g x) :
    Book k a (fun x => f x + g x) x :=
  ⟨(hf.sm.and hg.sm).mono fun h => h.1.add h.2, hf.jet.add hg.jet⟩

lemma pair {g : Hy (X → Z)} (hf : Book k a f x) (hg : Book k a g x) :
    Book k a (fun x => (f x, g x)) x :=
  ⟨(hf.sm.and hg.sm).mono fun h => h.1.prodMk h.2, hf.jet.prodMk hg.jet⟩

lemma pi {I : Type} [Fintype I] {u : Hy (X → I → Y)}
    (h : ∀ i, Book k a (fun x => u x i) x) : Book k a u x :=
  ⟨(ev_finite.mpr (fun i => (h i).sm)).mono SmoothNear.pi_iff.mpr,
   .pi (fun i => (h i).jet)⟩

lemma congr {g : Hy (X → Y)} (hf : Book k a f x) (he : Ev (f =ᶠ[𝓝 x] g)) :
    Book k a g x :=
  ⟨(hf.sm.and he).mono fun h => h.1.congr h.2, hf.jet.congr (he.mono fun h => h.symm)⟩

lemma equal {g : Hy (X → Y)} (hf : Book k a f x) (he : ∀ [UIdx], ∀ x, f x = g x) :
    Book k a g x := hf.congr (.of_forall (.of_forall he))

lemma chain {g : Hy (Y → Z)} (hf : Book k 1 f x) (hg : Book k a g (f x)) :
    Book k a (fun x => g (f x)) x :=
  ⟨(hg.sm.and hf.sm).mono fun h => h.1.comp h.2, hf.jet.comp_left hg.jet (.const _)⟩

lemma near {q : X} {f : X → Y} (hx : Near (𝓝 q) x) (hf : SmoothNear f q) :
    Book k 1 f x :=
  ⟨hx.mem hf.eventually, .of_near (hf.cd.of_le (cast_le_infty _)) hx⟩

lemma bd [FiniteDimensional ℝ X] (hx : Fee 1 x) {f : X → Y} (hf : ContDiff ℝ ∞ f) :
    Book k 1 f x :=
  let ⟨_, hn⟩ := hx.near
  near hn (.of_contDiff hf)

lemma post [FiniteDimensional ℝ Y] (hf : Book k 1 f x)
    {g : Y → Z} (hg : ContDiff ℝ ∞ g) : Book k 1 (fun x => g (f x)) x :=
  hf.chain (bd hf.fee hg)

lemma map (hf : Book k a f x) (L : Y →L[ℝ] Z) :
    Book k a (fun x => L (f x)) x :=
  ⟨hf.sm.mono fun h => h.post L.contDiff, hf.jet.map L⟩

lemma smul {r : Hy (X → ℝ)} (hr : Book k 1 r x) (hf : Book k a f x) :
    Book k a (fun x => r x • f x) x := by
  refine ⟨(hr.sm.and hf.sm).mono fun h => (h.1.prodMk h.2).post
    (contDiff_fst.smul contDiff_snd), ?_⟩
  simpa only [one_mul] using hr.jet.smul hf.jet (.const _)

lemma cl {L : Hy (X → Y →L[ℝ] Z)} (hl : Book k 1 L x) (hf : Book k a f x) :
    Book k a (fun x => L x (f x)) x := by
  refine ⟨(hl.sm.and hf.sm).mono fun h => (h.1.prodMk h.2).post
    (contDiff_fst.clm_apply contDiff_snd), ?_⟩
  simpa only [one_mul] using hl.jet.clm_apply hf.jet (.const _)

lemma sum {I : Type} {u : Hy (I → X → Y)} (s : Finset I)
    (h : ∀ i ∈ s, Book k a (u i) x) :
    Book k a (fun x => ∑ i ∈ s, u i x) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (zero (k := k) (a := a) (x := x) (Y := Y))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma partials {p : Hy (V 4)} {f : Hy (V 4 → Y)} (hf : Book (k+1) a f p) :
    Book k a (parts f) p :=
  pi fun i => ⟨hf.sm.mono fun h => h.pd i, hf.jet.pd i⟩

end Book

end

/-! ## Common conditions through the patches -/

structure Clear (d : Drum) (P : Problem) (w : V 4 → State) (p : V 4) : Prop where
  nice : P.Nice d p
  germ : ∀ᶠ q in 𝓝[d.wall] p, P.Valid d q ∧ P.gap d w q = 0
  flat : p 0 = 0 → FlatAt (P.resid w) p

/-- Estimates at a base point. Force jets are requested only around
the guide value. -/
structure Site (d : Drum) (k : ℕ) (σ : Hy ℝ) (P : Hy Problem)
    (w : Hy (V 4 → State)) (p : Hy (V 4)) : Prop where
  here : Fee 1 p
  clear : Ev (Clear d P w p)
  gauge : Book (k+100) 1 P.a p
  state : Book (k+100) 1 w p
  α : Fee 1 P.α
  c : Fee 1 P.c
  robust : Robust (P.cof w p)
  resid : JetAt .base (k+99) σ (P.resid w) p
  force (e : Hy State) (he : Near (𝓝 0) e) :
    JetAt .base (k+100) 1 P.force (p, (w p + e).I.Ω)

section

variable {d : Drum} {K : Set (V 4)} {k : ℕ} {σ : Hy ℝ}
  {P : Hy Problem} {w : Hy (V 4 → State)}
  {p : Hy (V 4)} {q : V 4}
  (h : Prepared d K (k+100) σ P w)
include h

lemma clear_halo (hp : d.Halo K p) : Ev (Clear d P w p) := by
  have hg := hp.germ (fun q => P.Nice d q ∧ (q ∈ d.wall → P.gap d w q = 0))
    (fun q hp => (h.nice q hp).and (h.bc q hp))
  have hr := Dispatch.root_halo (fun x => FlatAt (P.resid w) (tx 0 x)) h.flat hp
  filter_upwards [h.nice p hp, hg, hr] with i hn hg hr
  refine ⟨hn, ?_, fun ht => ?_⟩
  · filter_upwards [hg.filter_mono (nhdsWithin_mono _ d.wall_subset_tube), self_mem_nhdsWithin]
      with _ h hw using ⟨h.1.toValid, h.2 hw⟩
  · simpa only [← ht, tx_sp] using hr ht

lemma site_force (hq : q ∈ K) :
    ∀ᶠ (p : Hy (V 4)) in stencil (𝓝[d.tube] q), ∀ e : Hy State, Near (𝓝 0) e →
      JetAt .base (k+100) 1 P.force (p, (w p + e).I.Ω) := by
  let l := (𝓝[d.tube] q) ×ˢ (𝓝 (0 : State))
  have hf : ∀ z : Hy (V 4 × State), Near l z →
      JetAt .base (k+100) 1 P.force (z.1, (w z.1 + z.2).I.Ω) := by
    intro z hz
    have hp : d.Halo K z.1 := .of_within hq (hz.map tendsto_fst)
    exact h.force_bound _ hp _
      (((h.bound _ hp).fee.add (.of_near (hz.map tendsto_snd))).fst.fst.fst.real)
  obtain ⟨s, hs, hh⟩ := stencil_iff.mp
    (stencil_jet (fun z : V 4 × State => (z.1, (w z.1 + z.2).I.Ω)) hf)
  obtain ⟨u, hu, v, hv, hv'⟩ := mem_prod_iff.mp hs
  exact stencil_iff.mpr ⟨u, hu, fun p hp e he =>
    hh (p, e) ((hp.and (he.mem hv)).mono fun h => hv' h)⟩

lemma site_stencil (hq : q ∈ K) :
    ∀ᶠ (p : Hy (V 4)) in stencil (𝓝[d.tube] q), Site d k σ P w p := by
  have hh (p : Hy (V 4)) (hp : Near (𝓝[d.tube] q) p) : d.Halo K p := .of_within hq hp
  filter_upwards [stencil_bound norm (fun _ => 1)
      (fun _ hp => (Fee.of_near (hp.of_within (a := q))).bound),
    stencil_ev _ (fun p hp => clear_halo h (hh p hp)),
    stencil_ev _ (fun p hp => h.smooth_a p (hh p hp)),
    stencil_ev _ (fun p hp => h.smooth_w p (hh p hp)),
    stencil_jet id (fun p hp => h.a_bound p (hh p hp)),
    stencil_jet id (fun p hp => h.bound p (hh p hp)),
    stencil_jet id (fun p hp => h.resid p (hh p hp)),
    stencil_robust isOpen_thread _ (fun p hp => h.robust p (hh p hp)),
    site_force h hq] with p hp hc ha hw ja jw jr hr hf
  exact ⟨hp, hc, ⟨ha, ja⟩, ⟨hw, jw⟩, .of_real h.α_bound, .of_real h.c_bound, hr, jr, hf⟩

lemma site_halo (hp : d.Halo K p) : Site d k σ P w p := by
  obtain ⟨q, hq, hp⟩ := hp.within
  exact stencil_here (site_stencil h hq) hp

end

/-! ## The correction equation

For any finite-dimensional correction input parameter h, consider a
field change by `S p h` for a map S linear in h. We shall use as h the
collection of local contributions from all boxes (tapered off on the
base side); the partition and rotation enter S.
-/

abbrev ErrArg := ℝ × (TAlg × Frm TAlg) × (State × Frm State) × State

def cofArg (x : ErrArg) := x.2.2.1.1.cof x.2.1.1

lemma cofArg_cont : Continuous cofArg := by
  change Continuous ((fun x : State × TAlg => x.1.cof x.2) ∘
    (fun x : ErrArg => (x.2.2.1.1, x.2.1.1)))
  exact (cd_coframe (k := 0)).continuous.comp
    (continuous_snd.snd.fst.fst.prodMk continuous_snd.fst.fst)

lemma smooth_residOp {x : ErrArg} (hd : (cofArg x).det ≠ 0) :
    SmoothNear residOp x := by
  filter_upwards [cofArg_cont.matrix_det.continuousAt.eventually_ne hd]
    with _ hd using cd_residOp hd

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
section

variable (P : Problem) (w : V 4 → State) (S : V 4 → X →L[ℝ] State)

def shift (x : V 4 × X) := w x.1 + S x.1 x.2

def matrix (x : V 4 × X) := (shift w S x).cof (P.a x.1)

def partialShift (x : V 4 × X) : Frm State :=
  slowParts P.α w x.1 + (fun i => slowParts P.α S x.1 i x.2)

def argument (x : V 4 × X) : ErrArg :=
  (P.c, (P.a x.1, slowParts P.α P.a x.1),
   (shift w S x, partialShift P w S x),
   P.force (x.1, (shift w S x).I.Ω))

/-- Residual with h frozen. -/
def error (x : V 4 × X) := residOp (argument P w S x)

lemma error_zero (p : V 4) : error P w S (p, 0) = P.resid w p := by
  rw [error, argument, Problem.resid_eq]
  have h : partialShift P w S (p, 0) = slowParts P.α w p := by
    funext i; simp [partialShift]
  rw [h, show shift w S (p, 0) = w p by simp [shift]]
  rfl

def applyShift (v : V 4 → X) (p : V 4) := shift w S (p, v p)

lemma principal_add (m : Mat 4 4) (a b : Frm State) :
    principal m (a+b) = principal m a + principal m b := by
  simp only [principal_eq, Pi.add_apply, map_add, Finset.sum_add_distrib]

/-- The residual after a shift: error plus a principal part on v. -/
lemma correction {p : V 4} (hw : DifferentiableAt ℝ w p)
    (hS : DifferentiableAt ℝ S p) {v : V 4 → X} (hv : DifferentiableAt ℝ v p) :
    P.resid (applyShift w S v) p =
      error P w S (p, v p) +
        principal (matrix P w S (p, v p)) (fun i => S p (slowParts P.α v p i)) := by
  have he : slowParts P.α (applyShift w S v) p =
      partialShift P w S (p, v p) + fun i => S p (slowParts P.α v p i) := by
    funext i
    unfold applyShift shift
    simp only [partialShift, slowParts, parts, pd_fun_add hw (hS.clm_apply hv),
      pd_clm_apply hS hv, smul_add, Pi.add_apply, smul_apply, map_smul, add_assoc]
  rw [Problem.resid, he, principal_add, add_right_comm _ (principal ..), add_sub_right_comm]
  rfl

end

section Wall

variable {d : Drum} {p : V 4} {P : Problem} {w : V 4 → State}
  {S : V 4 → X →L[ℝ] State} {h : X}

def traceTr (d : Drum) (p : V 4) := (tangTrL d (sp p)).comp projTr

lemma traceTr_apply (u : State) :
    traceTr d p u = tangTrL d (sp p) u.tr := rfl

attribute [local irreducible] lowerTr

lemma error_tr :
    (error P w S (p, h)).tr = (partialShift P w S (p, h) 0).tr +
      lowerTr P.c (P.a p) (slowParts P.α P.a p) (shift w S (p, h)) -
      (P.force (p, (shift w S (p, h)).I.Ω)).tr := rfl

lemma Clear.valid (g : Clear d P w p) :
    ∀ᶠ q in 𝓝[d.wall] p, P.Valid d q :=
  g.germ.mono fun _ h => h.1

lemma Clear.gap (g : Clear d P w p) (hp : p ∈ d.wall) :
    P.gap d w p = 0 :=
  (g.germ.self_of_nhdsWithin hp).2

lemma Clear.aligned (g : Clear d P w p) (hp : p ∈ d.wall)
    (hs : Thread (P.cof w p) 0) :
    Aligned (P.cof w p) (d.conormal p) (P.shadow p).normal :=
  Problem.aligned hp g.valid (congrArg State.tr (g.gap hp)) hs.det

private lemma tr_cancel (D : Tr →L[ℝ] Tr) {b x l f : Tr}
    (hf : D f = 0) (hl : D (b + l) = 0) :
    D (x+l-f) = D (x-b) := by
  rw [map_sub, hf, sub_zero,
    show x+l = x-b+(b+l) by rw [← add_assoc, sub_add_cancel], map_add, hl, add_zero]

lemma trace_error (g : Clear d P w p) (hp : p ∈ d.wall)
    (hg : traceGap d (sp p) (P.shadow p) (shift w S (p, h)) = 0) :
    traceTr d p (error P w S (p, h)) = tangTrL d (sp p)
      ((partialShift P w S (p, h) 0).tr - (pd 0 P.shadow p).tr) := by
  let x := shift w S (p, h)
  let dx := partialShift P w S (p, h)
  let f := (P.force (p, x.I.Ω)).tr
  let l := lowerTr P.c (P.a p) (slowParts P.α P.a p) x
  let D := tangTrL d (sp p)
  let b := (pd 0 P.shadow p).tr
  have hf : D f = 0 := Problem.tangTr_force hp g.nice.toValid hg
  have hl : D (b + l) = 0 := Problem.tangTr_lower hp g.valid hg
  rw [traceTr_apply, error_tr]
  exact tr_cancel D (x := (dx 0).tr) hf hl

lemma trace_error_zero (g : Clear d P w p) (hp : p ∈ d.wall)
    (hw : DifferentiableAt ℝ w p) (hs : DifferentiableAt ℝ S p)
    (hg : traceGap d (sp p) (P.shadow p) (shift w S (p, h)) = 0)
    (he : ∀ q, traceTr d p (S q h) = 0) :
    traceTr d p (error P w S (p, h)) = 0 := by
  have hg' : traceGap d (sp p) (P.shadow p) (shift w S (p, 0)) = 0 := by
    rw [shift, map_zero, add_zero]
    exact g.gap hp
  have hz := trace_error g hp hg'
  rw [error_zero, show traceTr d p (P.resid w p) = 0 from
    Problem.tangTr_resid hp g.valid hw (g.germ.mono fun _ h => h.2)] at hz
  have hd := congrArg (fun f => pd 0 f p) (funext he)
  rw [pd_clm_comp _ (hs.clm_apply (differentiableAt_const h)),
    pd_clm_apply hs (differentiableAt_const h), pd_const, pd_const, map_zero, add_zero] at hd
  rw [trace_error g hp hg]
  refine Eq.trans ?_ hz.symm
  rw [map_sub, map_sub]
  apply congrArg (· - _)
  change traceTr d p (partialShift P w S (p, h) 0) = traceTr d p (partialShift P w S (p, 0) 0)
  simp only [partialShift, Pi.add_apply, Problem.slowParts_zero, map_add, hd, map_zero]

end Wall

lemma Book.slowly {p : Hy (V 4)} {f : Hy (V 4 → X)} {k : ℕ}
    {α : Hy ℝ} (hf : Book (k+1) 1 f p) (ha : Fee 1 α) :
    Book k 1 (slowParts α f) p := by
  refine Book.pi fun i =>
    ((Book.cst ha).post (g := fun a => slow a i) ?_).smul ?_
  · poly_fam
  · exact hf.partials.map (ContinuousLinearMap.proj i)

namespace Site

variable [FiniteDimensional ℝ X]
  {d : Drum} {k : ℕ} {σ : Hy ℝ} {P : Hy Problem} {w : Hy (V 4 → State)}
  {p : Hy (V 4)} (h : Site d k σ P w p)
include h

lemma cof : Book (k+100) 1 (P.cof w) p :=
  (h.state.pair h.gauge).post cd_coframe

variable {S : Hy (V 4 → X →L[ℝ] State)} {v : Hy X}
  (hs : Book (k+100) 1 S p) (hv : Near (𝓝 0) v)

lemma left (hv : Near (𝓝 0) v) {l : ℕ} :
    Book l 1 Prod.fst (p, v) :=
  .bd (h.here.pair (.of_near hv)) contDiff_fst

lemma right (hv : Near (𝓝 0) v) {l : ℕ} :
    Book l 1 Prod.snd (p, v) :=
  .bd (h.here.pair (.of_near hv)) contDiff_snd

include hs hv

lemma shifted :
    Book (k+100) 1 (shift w S) (p, v) :=
  ((h.left hv).chain h.state).add (((h.left hv).chain hs).cl (h.right hv))

lemma new_mat : Book (k+100) 1 (matrix P w S) (p, v) :=
  ((h.shifted hs hv).pair ((h.left hv).chain h.gauge)).post cd_coframe

omit h in
lemma delta : Near (𝓝 0) (S p v) := by
  obtain ⟨_, hn⟩ := hs.fee.near
  simpa only [map_zero] using hn.clm_apply hv

lemma new_near {m : Mat 4 4} (hm : Near (𝓝 m) (P.cof w p)) :
    Near (𝓝 m) (matrix P w S (p, v)) := by
  obtain ⟨s, hw⟩ := h.state.fee.near
  obtain ⟨a, ha⟩ := h.gauge.fee.near
  have hc := cd_coframe (k := ∞) |>.continuous.continuousAt (x := (s, a))
  rw [hm.unique ((hw.prodMk ha).map_nhds hc)]
  refine (Near.prodMk ?_ ha).map_nhds hc
  simpa only [add_zero] using hw.add (delta hs hv)

lemma new_robust : Robust (matrix P w S (p, v)) :=
  let ⟨_, hm, hn⟩ := h.robust
  ⟨_, hm, h.new_near hs hv hn⟩

lemma partial_shift :
    Book (k+99) 1 (partialShift P w S) (p, v) :=
  ((h.left hv).chain (h.state.slowly h.α)).add (Book.pi fun i =>
    (((h.left hv).chain (hs.slowly h.α)).map (ContinuousLinearMap.proj i)).cl (h.right hv))

lemma argument_ok : Book (k+99) 1 (argument P w S) (p, v) := by
  have hle : k+99 ≤ k+100 := by omega
  have hf : Book (k+100) 1 P.force (p, (shift w S (p, v)).I.Ω) :=
    ⟨h.clear.mono fun h => h.nice.smooth_force _, h.force _ (delta hs hv)⟩
  have hg := ((h.left hv).pair ((h.shifted hs hv).post cd_omega)).chain hf
  exact (Book.cst h.c).pair
    (((((h.left hv).chain h.gauge).down hle).pair
      ((h.left hv).chain (h.gauge.slowly h.α))).pair
        ((((h.shifted hs hv).down hle).pair (h.partial_shift hs hv)).pair (hg.down hle)))

lemma error_ok : Book (k+99) 1 (error P w S) (p, v) := by
  have ha := h.argument_ok hs hv
  obtain ⟨a, hn⟩ := ha.fee.near
  obtain ⟨m, hm, hm'⟩ := h.new_robust hs hv
  have he : cofArg a = m := (hn.map_nhds cofArg_cont.continuousAt).unique hm'
  exact ha.chain (Book.near hn (smooth_residOp (he.symm ▸ hm.det)))

end Site

end

section

/-! ## Spatial charts -/

structure Rect where
  out : V 3 → V 3
  fro : V 3 → V 3
  smooth : ContDiff ℝ ∞ fro

namespace Rect

def ξ (r : Rect) (p : V 4) := tx (p 0) (r.out (sp p))

def q (r : Rect) (x : V 4) := tx (x 0) (r.fro (sp x))

def Z (r : Rect) (α : ℝ) (p : V 4) : Slot :=
  fun i j => slowParts α r.ξ p j i

def normal (r : Rect) (p : V 4) := r.Z 1 p 1

lemma cd_q (r : Rect) : ContDiff ℝ ∞ r.q :=
  (contDiff_apply ℝ ℝ 0).tx (r.smooth.comp contDiff_sp)

variable {d : Drum} {r : Rect} {p : V 4} {T : ℝ}

lemma Z_eq (h : DifferentiableAt ℝ r.ξ p) (α : ℝ) (i j : Fin 4) :
    r.Z α p i j = slow α j * pd j (fun q => r.ξ q i) p := by
  rw [pd_apply h]
  rfl

lemma Z_time (h : DifferentiableAt ℝ r.ξ p) (α : ℝ) :
    r.Z α p 0 = dt := by
  funext j
  rw [Z_eq h]
  change _ * pd j (fun q => q 0) p = _
  rw [pd_proj, dt, Pi.single_apply]
  by_cases hj : j = 0
  · subst j; rw [ite_eq_left rfl, mul_one]; rfl
  · simp [hj, Ne.symm hj]

lemma Z_zero (h : DifferentiableAt ℝ r.ξ p) (α : ℝ) (i : Fin 4) :
    r.Z α p i 0 = dt i := by
  have hd : DifferentiableAt ℝ r.ξ (tx (p 0) (sp p)) := by rwa [tx_sp]
  have H := hasDerivAt_tx_left hd
  simp only [tx_sp, ξ, tx_zero, sp_tx] at H
  change 1 * pd 0 r.ξ p i = _
  rw [one_mul]
  exact congrFun (H.unique (hasDerivAt_tx_left' ..)) i

structure Fits (d : Drum) (T : ℝ) (r : Rect) (p : V 4) : Prop where
  sm : SmoothNear r.ξ p
  left : r.q ∘ r.ξ =ᶠ[𝓝 p] id
  right : r.ξ ∘ r.q =ᶠ[𝓝 (r.ξ p)] id
  box : p ∈ d.tube ↔ r.ξ p ∈ Half.box T
  wall : p ∈ d.wall ↔ Wall (r.ξ p)
  edge : ¬ Edge T (r.ξ p)
  slot {α} : d.Allows α → r.Z α p 1 = r.normal p
  ne : r.normal p ≠ 0
  rim : p ∈ d.wall → r.normal p = d.conormal p

lemma Fits.diff (h : Fits d T r p) : DifferentiableAt ℝ r.ξ p :=
  h.sm.cd.differentiableAt (by simp)

lemma normal_zero (h : Fits d T r p) : r.normal p 0 = 0 :=
  (Z_zero h.diff 1 1).trans (by simp [dt])

private def pad (T : ℝ) (x : V 4) :=
  |x 0| < T ∧ x 1 < 1/2 ∧ |x 2| < 1/2 ∧ |x 3| < 1/2

private lemma pad_open (T : ℝ) : IsOpen {x | pad T x} :=
  (isOpen_lt (continuous_apply _).abs continuous_const).inter
   ((isOpen_lt (continuous_apply _) continuous_const).inter
   ((isOpen_lt (continuous_apply _).abs continuous_const).inter
    (isOpen_lt (continuous_apply _).abs continuous_const)))

private lemma pad_box {x : V 4} (h : pad T x) : x ∈ box T ↔ 0 ≤ x 1 :=
  mem_box.trans ⟨fun h => h.2.1.1, fun hx => ⟨h.1.le, ⟨hx, h.2.1.le⟩, h.2.2.1.le, h.2.2.2.le⟩⟩

private lemma pad_wall {x : V 4} (h : pad T x) : Wall x ↔ x 1 = 0 :=
  or_iff_left h.2.1.ne

private lemma pad_edge {x : V 4} (h : pad T x) : ¬ Edge T x :=
  not_or.mpr ⟨h.1.ne, not_or.mpr ⟨h.2.2.1.ne, h.2.2.2.ne⟩⟩

private def shiftRect (a : V 3) : Rect :=
  ⟨fun x => x + a, fun y => y - a, contDiff_id.sub contDiff_const⟩

private lemma shift_cd (a : V 3) : ContDiff ℝ ∞ (shiftRect a).ξ :=
  (contDiff_apply ℝ ℝ 0).tx (contDiff_sp.add contDiff_const)

private lemma shift_slot (a : V 3) (α : ℝ) :
    (shiftRect a).Z α p 1 = Pi.single (1 : Fin 4) 1 := by
  funext j
  rw [Z_eq ((shift_cd a).contDiffAt.differentiableAt (by simp))]
  change _ * pd j (fun q => q 1 + a 0) p = _
  rw [pd_add_const, pd_proj, Pi.single_apply]
  by_cases hj : j = 1
  · subst j; rw [ite_eq_left rfl, mul_one]; rfl
  · simp [hj, Ne.symm hj]

private lemma shift_fits {a : V 3} (hp : p ∈ d.tube) (hn : p ∉ d.wall)
    (h : pad T ((shiftRect a).ξ p)) (hz : 0 < (shiftRect a).ξ p 1) :
    Fits d T (shiftRect a) p where
  sm := .of_contDiff (shift_cd a)
  left := .of_forall fun x => by simp [ξ, q, shiftRect]
  right := .of_forall fun x => by simp [ξ, q, shiftRect]
  box := iff_of_true hp ((pad_box h).mpr hz.le)
  wall := iff_of_false hn ((pad_wall h).not.mpr hz.ne')
  edge := pad_edge h
  slot _ := by rw [normal, shift_slot, shift_slot]
  ne := by rw [normal, shift_slot]; simp
  rim g := (hn g).elim

private lemma shift_cover (hp : p ∈ d.tube) (hn : p ∉ d.wall)
    (ht : |p 0| < T) :
    ∃ r, ∀ᶠ q in 𝓝 p, Fits d T r q := by
  let a := tx (1/4) 0 - sp p
  refine ⟨shiftRect a, ?_⟩
  have he : (shiftRect a).ξ p = tx (p 0) (tx (1/4) 0) := by simp [ξ, shiftRect, a]
  have h : pad T ((shiftRect a).ξ p) := by
    rw [he]
    change |p 0| < T ∧ (1:ℝ)/4 < _ ∧ |(0:ℝ)| < _ ∧ |(0:ℝ)| < _
    norm_num [ht]
  have hz : 0 < (shiftRect a).ξ p 1 := by rw [he]; change (0:ℝ)<1/4; norm_num
  have c := (shift_cd a).continuous.continuousAt (x := p)
  have h₁ := c.eventually ((pad_open T).eventually_mem h)
  have h₂ := (continuous_apply (1 : Fin 4)).continuousAt.tendsto.comp c
    (Ioi_mem_nhds hz)
  filter_upwards [Drum.tube_mem_nhds hp hn, d.isClosed_wall.isOpen_compl.mem_nhds hn,
    h₁, h₂] using fun _ h₀ => shift_fits h₀

variable {b : Bool} {a : V 3}

private def collar (d : Drum) (b : Bool) (a : V 3) : Rect :=
  ⟨fun x => d.chart b x - a, fun y => (d.chart b).symm (y+a),
    (d.contDiff_chart_symm b).comp (contDiff_id.add contDiff_const)⟩

private lemma collar_sm (hs : sp p ∈ (d.chart b).source) (a : V 3) :
    SmoothNear (collar d b a).ξ p :=
  (continuous_sp.continuousAt.eventually ((d.chart b).open_source.eventually_mem hs)).mono
    fun x hx => (contDiff_apply ℝ ℝ 0).contDiffAt.tx
      (((Drum.contDiffAt_chart hx).comp x contDiff_sp.contDiffAt).sub contDiffAt_const)

private lemma collar_left (hs : sp p ∈ (d.chart b).source) (a : V 3) :
    (collar d b a).q ∘ (collar d b a).ξ =ᶠ[𝓝 p] id := by
  filter_upwards [continuous_sp.continuousAt.eventually
    ((d.chart b).open_source.eventually_mem hs)] with x hx
  simp [ξ, q, collar, (d.chart b).left_inv hx]

private lemma collar_right (hs : sp p ∈ (d.chart b).source) (a : V 3) :
    (collar d b a).ξ ∘ (collar d b a).q =ᶠ[𝓝 ((collar d b a).ξ p)] id := by
  have ht : sp ((collar d b a).ξ p) + a ∈ (d.chart b).target := by
    simpa [ξ, collar] using (d.chart b).map_source hs
  filter_upwards [(continuous_sp.add continuous_const).continuousAt.eventually
    ((d.chart b).open_target.eventually_mem ht)] with x hx
  change sp x + a ∈ (d.chart b).target at hx
  simp [ξ, q, collar, (d.chart b).right_inv hx]

private lemma collar_first (ha : a 0 = 0) :
    (collar d b a).ξ p 1 = d.depth (sp p) := by
  change d.depth (sp p) - a 0 = _
  rw [ha, sub_zero]

private lemma collar_slot (hs : sp p ∈ (d.chart b).source) (ha : a 0 = 0)
    {α : ℝ} (hα : d.Allows α) :
    (collar d b a).Z α p 1 = d.conormal (d.retract p) := by
  funext j
  rw [Z_eq ((collar_sm hs a).cd.differentiableAt (by simp))]
  simp_rw [collar_first ha]
  change slow α j * fderiv ℝ (d.depth ∘ sp) p (Pi.single j 1) = _
  rw [Drum.fderiv_depth_sp' hs.1, dotProduct_single, mul_one, Drum.slow_conormal hα]

private lemma collar_fits (hs : sp p ∈ (d.chart b).source) (ha : a 0 = 0)
    (h : pad T ((collar d b a).ξ p)) :
    Fits d T (collar d b a) p where
  sm := collar_sm hs _
  left := collar_left hs _
  right := collar_right hs _
  box := by rw [pad_box h, collar_first ha, Drum.mem_tube, Drum.mem_base]
  wall := by rw [pad_wall h, collar_first ha, Drum.mem_wall, Drum.mem_rim]
  edge := pad_edge h
  slot g := by rw [normal, collar_slot hs ha d.allows_one, collar_slot hs ha g]
  ne := by
    rw [normal, collar_slot hs ha d.allows_one]
    exact Drum.conormal_ne_zero (Drum.retract_mem hs.1)
  rim g := by rw [normal, collar_slot hs ha d.allows_one, Drum.retract_eq g]

lemma cover (hp : p ∈ d.tube) (ht : |p 0| < T) :
    ∃ r, ∀ᶠ q in 𝓝 p, Fits d T r q := by
  by_cases hn : p ∈ d.wall
  · obtain ⟨b, hb⟩ := Drum.chart_cover hn
    let a := d.chart b (sp p)
    have ha : a 0 = 0 := Drum.mem_rim.mp hn
    refine ⟨collar d b a, ?_⟩
    have h : pad T ((collar d b a).ξ p) := by
      simp only [ξ, collar, a, sub_self]
      change |p 0| < T ∧ (0:ℝ) < _ ∧ |(0:ℝ)| < _ ∧ |(0:ℝ)| < _
      norm_num [ht]
    filter_upwards [continuous_sp.continuousAt.eventually
      ((d.chart b).open_source.eventually_mem hb),
      (collar_sm hb a).cd.continuousAt.eventually ((pad_open T).eventually_mem h)]
      using fun _ hx => collar_fits hx ha
  exact shift_cover hp hn ht

end Rect

variable {d : Drum} {K : Set (V 4)} {k : ℕ} {σ : Hy ℝ}
  {P : Hy Problem} {w : Hy (V 4 → State)} {T : ℝ} {a : V 4} {r : Rect}

lemma Rect.normal_cont (h : Rect.Fits d T r a) : ContinuousAt r.normal a :=
  continuousAt_pi.mpr fun j =>
    continuousAt_pi.mp (continuousAt_pi.mp
      (cd_slowParts (k := 0) 1 (h.sm.cd.of_le (by simp))).continuousAt j) 1

lemma cof_close (h : Prepared d K (k+100) σ P w) (ha : a ∈ K) {m : Mat 4 4}
    (hm : Near (𝓝 m) (P.cof w a)) {p : Hy (V 4)} (hp : Near (𝓝[d.tube] a) p) :
    Near (𝓝 m) (P.cof w p) := by
  obtain ⟨C, _, hb⟩ := Dispatch.jet_lip d.convex_tube
    (fun z hz => ((site_halo h (.of_within ha hz)).cof.down (by omega)).jet)
    ((Near.const a).within (ev_const.mpr (h.sub ha))) hp
  refine hm.trans_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) hb ?_)
  simpa using (Near.const C).mul ((Near.const a).dist hp.of_within) |>.tendsto

def Rect.axis (r : Rect) (P : Problem) (w : V 4 → State) (p : V 4) :=
  frame (P.cof w p) (r.normal p)

lemma compact_near {α : Type} [TopologicalSpace α] {s : Set α} (hs : IsCompact s)
    {x : Hy α} (hx : Ev (x ∈ s)) : ∃ a ∈ s, Near (𝓝 a) x :=
  hs.ultrafilter_le_nhds' (ultra.map (fun i => @x i)) hx

def Aimed (n : V 3) (y : Hy (V 4)) :=
  ∃ z, Turns n z ∧ Near (𝓝 z) y

lemma aimed_stencil (h : Prepared d K (k+100) σ P w) (ha : a ∈ K)
    (hf : Rect.Fits d T r a) :
    ∃ n, dot n n = 1 ∧ ∀ᶠ (p : Hy (V 4)) in stencil (𝓝[d.tube] a),
      Aimed n (r.axis P w p) := by
  obtain ⟨m, hm, hc⟩ := h.robust a (.of_mem h.compact h.sub (ev_const.mpr ha))
  let z := frame m (r.normal a)
  have hz : Turns (aim z) z :=
    turns_aim ((g_eq ..) ▸ spatial_pos hm (Rect.normal_zero hf) hf.ne)
  refine ⟨_, hz.axis, ?_⟩
  obtain ⟨s, hs, hu, he⟩ := stencil_open (isOpen_turns (aim z)) (r.axis P w)
    (fun p hp => ⟨z, hz, ((cof_close h ha hc hp).map (cd_frame hm.det).continuousAt).clm_apply
      (hp.of_within.map (Rect.normal_cont hf))⟩)
  filter_upwards [he] with _ hx
  obtain ⟨_, hx, hn⟩ := compact_near hs hx
  exact ⟨_, hu hx, hn⟩

/-! ## Tiles and weights -/

structure Tile (d : Drum) (T : ℝ) extends Rect where
  n : V 3
  unit : dot n n = 1
  U : Set (V 4)
  compact : IsCompact U
  fit {p} : p ∈ U → Rect.Fits d T toRect p
  χ : V 4 → ℝ
  η : V 4 → ℝ
  cdχ : ContDiff ℝ ∞ χ
  cdη : ContDiff ℝ ∞ η
  rangeχ (x) : χ x ∈ Icc 0 1
  suppχ {x} : x ∈ tsupport χ → toRect.q x ∈ U ∧ toRect.ξ (toRect.q x) = x
  suppη : tsupport η ⊆ U

namespace Tile

structure Ready (k : ℕ) (σ : Hy ℝ) (P : Hy Problem)
    (w : Hy (V 4 → State)) (t : Tile d T) : Prop where
  site {p : Hy (V 4)} : Ev (p ∈ t.U ∩ d.tube) → Site d k σ P w p
  aimed {p : Hy (V 4)} : Ev (p ∈ t.U ∩ d.tube) → Aimed t.n (t.axis P w p)

def core (t : Tile d T) : Set (V 4) :=
  {p | p ∈ t.U ∧ t.η =ᶠ[𝓝 p] 1 ∧ t.χ (t.ξ p) = 1}

end Tile

private lemma best {f : V 4 → ℝ} (h : BestCd (flat 4) f) : ContDiff ℝ ∞ f :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffWithinAt_univ.mp
    (h le_rfl (cdWithinAt_flat_iff.mpr contDiffWithinAt_id))

lemma tile_exists (h : Prepared d K (k+100) σ P w) (ha : a ∈ K) (ht : |a 0| < T) :
    ∃ t : Tile d T, t.Ready k σ P w ∧ t.core ∈ 𝓝 a := by
  obtain ⟨r, hf⟩ := Rect.cover (h.sub ha) ht
  have fa := hf.self_of_nhds
  obtain ⟨n, hn, he⟩ := aimed_stencil h ha fa
  obtain ⟨s, hs, he⟩ := stencil_iff.mp (stencil_on d.tube ((site_stencil h ha).and he))
  obtain ⟨U, hc, hU, hsub⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (inter_mem hs hf))
  replace hsub := hsub.trans interior_subset
  replace hU := mem_interior_iff_mem_nhds.mp hU
  obtain ⟨η, cη, -, eη, sη, -⟩ := (flat 4).exists_bump hU
  have hq : Tendsto r.q (𝓝 (r.ξ a)) (𝓝 a) := by
    have hl : r.q (r.ξ a) = a := fa.left.self_of_nhds
    simpa only [hl] using (r.cd_q.continuous.continuousAt (x := r.ξ a)).tendsto
  have hx : ∀ᶠ x in 𝓝 (r.ξ a), r.q x ∈ U ∧ r.ξ (r.q x) = x :=
    (hq.eventually hU).and fa.right
  obtain ⟨χ, cχ, hχ, eχ, sχ, -⟩ := (flat 4).exists_bump hx
  let t : Tile d T := ⟨r, n, hn, U, hc, fun hp => (hsub hp).2, χ, η, best cχ, best cη,
    hχ, fun hx => sχ hx, sη⟩
  have hu (p : Hy (V 4)) (hp : Ev (p ∈ U ∩ d.tube)) :=
    he p (hp.mono fun h => (hsub h.1).1) (hp.mono fun h => h.2)
  refine ⟨t, ⟨fun hp => (hu _ hp).1, fun hp => (hu _ hp).2⟩, ?_⟩
  exact inter_mem hU ((eventually_eventually_nhds.mpr eη).and
    (fa.sm.cd.continuousAt.eventually eχ))

structure Layout (d : Drum) (T : ℝ) (I : Type) where
  t : I → Tile d T
  μ : I → V 4 → ℝ
  cd (i) : ContDiff ℝ ∞ (μ i)
  supp (i) : tsupport (μ i) ⊆ (t i).core

structure Layout.Ready {I : Type} [Fintype I] (K : Set (V 4)) (k : ℕ) (σ : Hy ℝ)
    (P : Hy Problem) (w : Hy (V 4 → State)) (L : Layout d T I) : Prop where
  ready (i) : (L.t i).Ready k σ P w
  unity (a : V 4) : a ∈ K → ∀ᶠ p in 𝓝 a, ∑ i, L.μ i p = 1

lemma layout_exists (h : Prepared d K (k+100) σ P w) :
    ∃ T, 0 < T ∧ ∃ (I : Type) (_ : Fintype I) (L : Layout d T I), L.Ready K k σ P w := by
  obtain ⟨B, hB⟩ := h.compact.bddAbove_image (continuous_apply (0 : Fin 4)).abs.continuousOn
  obtain ⟨T, hT⟩ := exists_gt (max 0 B)
  obtain ⟨hT, hBT⟩ := max_lt_iff.mp hT
  refine ⟨T, hT, ?_⟩
  let J := {t : Tile d T // t.Ready k σ P w}
  let U := fun j : J => interior j.val.core
  have hc : K ⊆ ⋃ j, U j := by
    intro a ha
    obtain ⟨t, ht, hx⟩ := tile_exists h ha (lt_of_le_of_lt (hB ⟨a, ha, rfl⟩) hBT)
    exact mem_iUnion.mpr ⟨⟨t, ht⟩, mem_interior_iff_mem_nhds.mpr hx⟩
  obtain ⟨s, hs⟩ := h.compact.elim_finite_subcover U (fun _ => isOpen_interior) hc
  have hs' : K ⊆ ⋃ i : s, U i := by
    intro a ha
    obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp (hs ha)
    exact mem_iUnion.mpr ⟨⟨j, hj⟩, hx⟩
  obtain ⟨v, hv, hsub, hc⟩ := normal_exists_closure_subset h.compact.isClosed
    (isOpen_iUnion fun _ => isOpen_interior) hs'
  obtain ⟨μ, hμ, cμ⟩ := (flat 4).exists_partition isClosed_closure
    (fun i : s => U i) (fun _ => isOpen_interior) hc
  let L : Layout d T s :=
    ⟨fun i => i.val.val, fun i => μ i, fun i => best (cμ i),
      fun i => (hμ i).trans interior_subset⟩
  refine ⟨s, inferInstance, L, (fun i => i.val.property), fun a ha => ?_⟩
  filter_upwards [hv.mem_nhds (hsub ha)] with p hp
  exact (finsum_eq_sum_of_fintype _).symm.trans (μ.sum_eq_one (subset_closure hp))

/-! ## Transmission -/

lemma Rect.diff_q (r : Rect) {x : V 4} : DifferentiableAt ℝ r.q x :=
  r.cd_q.contDiffAt.differentiableAt (by simp)

private lemma det_comp (F G : V 4 →L[ℝ] V 4) :
    (F.comp G).det = F.det * G.det :=
  LinearMap.det_comp F.toLinearMap G.toLinearMap

lemma Rect.Fits.det (h : Rect.Fits d T r a) :
    (fderiv ℝ r.q (r.ξ a)).det ≠ 0 ∧ (fderiv ℝ r.ξ a).det ≠ 0 := by
  rw [← mul_ne_zero_iff, ← det_comp, ← fderiv_comp a r.diff_q h.diff,
    h.left.fderiv_eq, fderiv_id]
  change LinearMap.det LinearMap.id ≠ (0 : ℝ)
  simp

namespace Tile
variable {t s : Tile d T} {x : V 4}

lemma home (hb : x ∈ box T) (hx : x ∈ tsupport t.χ) :
    t.q x ∈ t.U ∩ d.tube := by
  obtain ⟨hu, he⟩ := t.suppχ hx
  exact ⟨hu, (t.fit hu).box.mpr (he.symm ▸ hb)⟩

lemma home_wall (hw : Wall x) (hx : x ∈ tsupport t.χ) :
    t.q x ∈ d.wall := by
  obtain ⟨hu, he⟩ := t.suppχ hx
  exact (t.fit hu).wall.mpr (he.symm ▸ hw)

lemma outside_edge (t : Tile d T) (hx : Edge T x) : x ∉ tsupport t.χ := by
  intro h
  obtain ⟨hu, he⟩ := t.suppχ h
  exact (t.fit hu).edge (he.symm ▸ hx)

def link (t s : Tile d T) : Link :=
  ⟨fun x => t.χ x * s.η (t.q x), s.ξ ∘ t.q⟩

private lemma linked (hx : x ∈ (t.link s).live T) :
    t.q x ∈ t.U ∩ d.tube ∧ t.ξ (t.q x) = x ∧ t.q x ∈ s.U := by
  have ht := tsupport_mul_subset_left hx.2
  refine ⟨home hx.1 ht, (t.suppχ ht).2, s.suppη ?_⟩
  have m : MapsTo t.q (Function.support (s.η ∘ t.q)) (Function.support s.η) :=
    fun _ => id
  exact m.closure t.cd_q.continuous (tsupport_mul_subset_right hx.2)

private lemma inv_link (hx : x ∈ (t.link s).live T) :
    (s.link t).map ((t.link s).map x) = x := by
  obtain ⟨-, he, hu⟩ := linked hx
  exact (congrArg t.ξ (s.fit hu).left.self_of_nhds).trans he

lemma valid_link (t s : Tile d T) : (t.link s).Valid T where
  nice _ _ := (t.cdχ.mul (s.cdη.comp t.cd_q)).contDiffAt
  cd x hx := (s.fit (linked hx).2.2).sm.cd.comp x t.cd_q.contDiffAt
  det x hx := by
    obtain ⟨⟨ht, -⟩, he, hs⟩ := linked hx
    change (fderiv ℝ (s.ξ ∘ t.q) x).det ≠ 0
    rw [fderiv_comp x (s.fit hs).diff t.diff_q, det_comp]
    exact mul_ne_zero (s.fit hs).det.2 (he ▸ (t.fit ht).det.1)
  maps _ hx := (s.fit (linked hx).2.2).box.mp (linked hx).1.2
  time _ _ := rfl
  inj _ hx _ hy h := (inv_link hx).symm.trans
    ((congrArg _ h).trans (inv_link hy))

end Tile

/-! ## Rotation estimates and wall alignment -/

namespace Tile

open Dispatch (Fee)

def R (t : Tile d T) (P : Problem) (w : V 4 → State) (p : V 4) :=
  rot t.n (t.axis P w p)

structure Placed (t : Tile d T) (P : Problem) (w : V 4 → State) (p : V 4) : Prop where
  slot : t.Z P.α p 1 = t.normal p
  mirror : Mirror (t.R P w p)
  flip : p ∈ d.wall →
    t.R P w p * mirrorL t.n = mirrorL (P.shadow p).normal * t.R P w p

variable {t : Tile d T} {p : Hy (V 4)}

lemma book_ξ (hp : Ev (p ∈ t.U ∩ d.tube)) : Book k 1 t.ξ p :=
  let ⟨_, ha, hn⟩ := compact_near t.compact (hp.mono fun h => h.1)
  .near hn (t.fit ha).sm

lemma book_Z (hp : Ev (p ∈ t.U ∩ d.tube)) {α : Hy ℝ} (hα : Fee 1 α) :
    Book k 1 (t.Z α) p :=
  .pi fun i => .pi fun j =>
    (((book_ξ hp).slowly hα).map (ContinuousLinearMap.proj j)).map
      (ContinuousLinearMap.proj i)

private lemma sm_frame {m : Mat 4 4} (hd : m.det ≠ 0) : SmoothNear frame m := by
  filter_upwards [continuous_id.matrix_det.continuousAt.eventually_ne hd] with _ hx
    using cd_frame hx

namespace Ready

variable (h : t.Ready k σ P w) (hp : Ev (p ∈ t.U ∩ d.tube))
include h hp

lemma Z : Book (k+100) 1 (t.Z P.α) p :=
  book_Z hp (h.site hp).α

lemma rot : Book (k+100) 1 (t.R P w) p := by
  obtain ⟨_, hm, hn⟩ := (h.site hp).robust
  have hz : Book (k+100) 1 t.normal p :=
    (book_Z hp (.const 1)).map (ContinuousLinearMap.proj 1)
  have ha : Book (k+100) 1 (t.axis P w) p :=
    ((h.site hp).cof.chain (.near hn (sm_frame hm.det))).cl hz
  obtain ⟨_, hy, ha'⟩ := h.aimed hp
  exact ha.chain (.near ha' (smooth_rot hy))

lemma placed : Ev (t.Placed P w p) := by
  obtain ⟨_, hy, ha⟩ := h.aimed hp
  have e : Ev (Turns t.n (t.axis P w p)) :=
    ha ((isOpen_turns t.n).mem_nhds hy)
  filter_upwards [hp, e, (h.site hp).clear, (h.site hp).robust.thread] with i hp he g hs
  refine ⟨(t.fit hp.1).slot g.nice.allows, he.mirror, fun hw => ?_⟩
  have hm := g.aligned hw hs
  rw [← (t.fit hp.1).rim hw] at hm
  exact he.wall hm.unit hm.exists

lemma secure {b : Hy ℝ} (hb : Ev (b ∈ Icc 0 1)) {M : Hy (Mat 4 4)}
    (hM : ∀ m, Near (𝓝 m) (P.cof w p) → Near (𝓝 m) M) :
    ∃ a : BlendArg, a.2.2.1.det ≠ 0 ∧ Good (mix t.n a) ∧
      Near (𝓝 a) (b, t.R P w p, M, t.Z P.α p) := by
  obtain ⟨m, hm, hc⟩ := (h.site hp).robust
  obtain ⟨Z, hz⟩ := (h.Z hp).fee.near
  have hz₀ : Z 0 = dt := (hz.apply 0).unique ((Near.const dt).congr (hp.mono
    fun hp => (Rect.Z_time (t.fit hp.1).diff _).symm))
  have hn : Near (𝓝 (Z 1)) (t.normal p) :=
    (hz.apply 1).congr ((h.placed hp).mono fun h => h.slot)
  have ha : Near (𝓝 (frame m (Z 1))) (t.axis P w p) :=
    (hc.map (cd_frame hm.det).continuousAt).clm_apply hn
  obtain ⟨_, hy, hya⟩ := h.aimed hp
  cases ha.unique hya
  obtain ⟨c, ht, hb⟩ := compact_near isCompact_Icc hb
  exact ⟨(_, _, _, _), hm.det, good_blend hm hz₀ ht hy,
    hb.prodMk ((ha.map (cd_rot hy).continuousAt).prodMk ((hM m hc).prodMk hz))⟩

end Ready
end Tile

end

open Dispatch (Fee)

attribute [local irreducible] error blend

namespace Layout

/-! ## The correction network -/

variable {I : Type} {d : Drum} {T : ℝ}

section

variable (L : Layout d T I)

def wires (i j : I) := (L.t i).link (L.t j)

lemma valid (i j : I) : (L.wires i j).Valid T := Tile.valid_link ..

def v (u : I → V 4 → State) (p : V 4) (i : I) :=
  (L.t i).η p • u i ((L.t i).ξ p)

lemma read (u : I → V 4 → State) (i : I) (x : V 4) :
    view L.wires i u x = (L.t i).χ x • L.v u ((L.t i).q x) :=
  funext fun _ => mul_smul ..

variable [Fintype I] (P : Problem) (w : V 4 → State)

def S (p : V 4) : (I → State) →L[ℝ] State :=
  ∑ i, L.μ i p •
    ((turn ((L.t i).R P w p)).comp (ContinuousLinearMap.proj i))

lemma S_apply (p : V 4) (h : I → State) :
    L.S P w p h = ∑ i, L.μ i p • turn ((L.t i).R P w p) (h i) :=
  sum_apply ..

def net : Network I where
  mirror i := mirrorL (L.t i).n
  constraint i y := tangTrL d ((L.t i).fro y)
  a i z :=
    let t := L.t i
    let p := t.q z.1
    blend t.n (t.χ z.1) (t.R P w p)
      (matrix P w (L.S P w) (p, z.2)) (t.Z P.α p)
  f i z :=
    let t := L.t i
    let p := t.q z.1;
    -(t.χ z.1) • turn (t.R P w p) (error P w (L.S P w) (p, z.2))

lemma constraint_eq (i : I) (x : V 4) :
    (L.net P w).constraint i (sp x) = tangTrL d (sp ((L.t i).q x)) := by
  rw [Rect.q, sp_tx]
  rfl

lemma a_eq (i : I) (x : V 4) (h : I → State) :
    (L.net P w).a i (x, h) =
      blend (L.t i).n ((L.t i).χ x) ((L.t i).R P w ((L.t i).q x))
        (matrix P w (L.S P w) ((L.t i).q x, h))
        ((L.t i).Z P.α ((L.t i).q x)) := rfl

lemma f_eq (i : I) (x : V 4) (h : I → State) :
    (L.net P w).f i (x, h) =
      -((L.t i).χ x) • turn ((L.t i).R P w ((L.t i).q x))
        (error P w (L.S P w) ((L.t i).q x, h)) := rfl

lemma source_eq (i : I) (x : V 4) :
    (L.net P w).source i x =
      -((L.t i).χ x) • turn ((L.t i).R P w ((L.t i).q x))
        (P.resid w ((L.t i).q x)) := by
  rw [Network.source, f_eq, error_zero]

def factor (i : I) (x : V 4) :=
  (-((L.t i).χ x)) • turn ((L.t i).R P w ((L.t i).q x))

lemma factor_source (i : I) (x : V 4) :
    L.factor P w i x (P.resid w ((L.t i).q x)) = (L.net P w).source i x :=
  (L.source_eq P w i x).symm

lemma mirror_eq (i : I) : (L.net P w).mirror i = mirrorL (L.t i).n := rfl

lemma outside {i : I} {x : V 4} (hx : x ∉ tsupport (L.t i).χ) :
    ∀ᶠ y in 𝓝 x, ∀ h, (L.net P w).a i (y, h) = rest (L.t i).n ∧
      (L.net P w).f i (y, h) = 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy h
  rw [a_eq, f_eq, hy, Pi.zero_apply, blend_zero, neg_zero, zero_smul]
  exact ⟨rfl, rfl⟩

end

/-! ## Smooth bounds -/

variable [Fintype I] {L : Layout d T I}

namespace Ready

variable {K : Set (V 4)} {k : ℕ} {σ : Hy ℝ} {P : Hy Problem} {w : Hy (V 4 → State)}
  (g : L.Ready K k σ P w) {p x : Hy (V 4)}

include g

lemma term (hp : Ev (p ∈ d.tube)) (i : I) :
    Book (k+100) 1 (fun p => L.μ i p •
      (turn ((L.t i).R P w p)).comp (ContinuousLinearMap.proj (φ := fun _ => State) i)) p := by
  by_cases hm : Ev (p ∈ tsupport (L.μ i))
  · have ht : Ev (p ∈ (L.t i).U ∩ d.tube) :=
      (hm.and hp).mono fun h => ⟨(L.supp i h.1).1, h.2⟩
    exact (Book.bd ((g.ready i).site ht).here (L.cd i)).smul
      (((g.ready i).rot ht).post (cd_turn.clm_comp contDiff_const))
  apply Book.zero.congr
  refine (ev_not.mpr hm).mono fun h => ?_
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
  rw [hy, Pi.zero_apply, zero_smul]

lemma book (hp : Ev (p ∈ d.tube)) :
    Book (k+100) 1 (L.S P w) p :=
  Book.sum _ (fun i _ => g.term hp i)

variable {i : I}

lemma factor_book (hx : Fee 1 x) (ht : Ev ((L.t i).q x ∈ (L.t i).U ∩ d.tube)) :
    Book (k+100) 1 (L.factor P w i) x :=
  (Book.bd hx (L.t i).cdχ.neg).smul
    (((Book.bd hx (L.t i).cd_q).chain ((g.ready i).rot ht)).post cd_turn)

structure Regular (n : Hy (Network I)) (i : I) (k : ℕ)
    (z : Hy (V 4 × (I → State))) : Prop where
  a : Book (k+20) 1 (n.a i) z
  f : Book (k+20) 1 (n.f i) z
  sym : Ev (∀ j, Sym (n.a i z j))
  safe : Safe (n.a i z)

variable {h : Hy (I → State)}

lemma regular_on (hx : Fee 1 x) (ht : Ev ((L.t i).q x ∈ (L.t i).U ∩ d.tube))
    (hh : Near (𝓝 0) h) :
    Regular (L.net P w) i k (x, h) := by
  have hs := g.book (ht.mono fun h => h.2)
  have hp := (g.ready i).site ht
  have hf := hx.pair (Fee.of_near hh)
  have hl : Book (k+100) 1 Prod.fst (x, h) := .bd hf contDiff_fst
  have hq := hl.post (L.t i).cd_q
  have hpq := hq.pair (.bd hf contDiff_snd)
  obtain ⟨a, hd, hg, ha⟩ := (g.ready i).secure ht (.of_forall ((L.t i).rangeχ x))
    (fun _ => hp.new_near hs hh)
  refine ⟨?_, ?_, ?_, ⟨_, hg, ha.map (cd_mix _ hd).continuousAt⟩⟩
  · have u := (hl.post (L.t i).cdχ).pair ((hq.chain ((g.ready i).rot ht)).pair
      ((hpq.chain (hp.new_mat hs hh)).pair (hq.chain ((g.ready i).Z ht))))
    exact (u.chain (.near ha (smooth_mix _ hd))).down (by omega)
  · have b := hl.chain (g.factor_book hx ht)
    exact (b.down (by omega)).cl (((hpq.down (by omega)).chain (hp.error_ok hs hh)).down
      (by omega))
  · exact ((g.ready i).placed ht).mono fun h => sym_blend h.mirror.sym _ _ _ _

omit g in
private lemma fee_box (hb : Ev (x ∈ box T)) : Fee 1 x :=
  let ⟨_, _, hn⟩ := compact_near isCompact_box hb
  .of_near hn

lemma regular (i : I) (hb : Ev (x ∈ box T)) (hh : Near (𝓝 0) h) :
    Regular (L.net P w) i k (x, h) := by
  by_cases hx : Ev (x ∈ tsupport (L.t i).χ)
  · exact g.regular_on (fee_box hb)
      ((hb.and hx).mono fun h => Tile.home h.1 h.2) hh
  have e : Ev (∀ᶠ z in 𝓝 (x, h), (L.net P w).a i z = rest (L.t i).n ∧
      (L.net P w).f i z = 0) :=
    (ev_not.mpr hx).mono fun hx =>
      (continuous_fst.continuousAt.eventually (L.outside P w hx)).mono fun z h => h z.2
  refine ⟨(Book.const _).congr (e.mono fun he => he.mono fun _ h => h.1.symm),
    Book.zero.congr (e.mono fun he => he.mono fun _ h => h.2.symm), ?_,
    ⟨_, good_rest (L.t i).unit,
      (Near.const _).congr (e.mono fun he => he.self_of_nhds.1.symm)⟩⟩
  refine e.mono fun he => ?_
  rw [he.self_of_nhds.1]
  exact sym_rest _

lemma resid_book (hp : Ev (p ∈ d.tube)) (hsite : Site d k σ P w p) :
    Book (k+99) σ (P.resid w) p := by
  have he := hsite.error_ok (g.book hp) (Near.const 0)
  have h₀ : Book (k+99) 1 (fun p => (p, (0 : I → State))) p :=
    Book.bd hsite.here (contDiff_id.prodMk contDiff_const)
  exact ⟨((h₀.chain he).equal (error_zero P w _)).sm, hsite.resid⟩

lemma source (i : I) (hb : Ev (x ∈ box T)) :
    Book (k+99) σ ((L.net P w).source i) x ∧
    Ev (x 0 = 0 → FlatAt ((L.net P w).source i) x) := by
  by_cases hx : Ev (x ∈ tsupport (L.t i).χ)
  · have ht := (hb.and hx).mono fun h => Tile.home h.1 h.2
    have hp := (g.ready i).site ht
    have hf := g.factor_book (fee_box hb) ht
    constructor
    · have he := (Book.bd (fee_box hb) (L.t i).cd_q).chain
        (g.resid_book (ht.mono fun h => h.2) hp)
      exact ((hf.down (by omega)).cl he).equal (L.factor_source P w i)
    · exact (hp.clear.and hf.cd).mono fun h h₀ =>
        (((h.1.flat h₀).comp (L.t i).cd_q.contDiffAt).clm_apply h.2).congr
          (.of_forall (L.factor_source P w i))
  have e : Ev (0 =ᶠ[𝓝 x] (L.net P w).source i) :=
    (ev_not.mpr hx).mono fun hx => (L.outside P w hx).mono fun _ h => (h 0).2.symm
  exact ⟨Book.zero.congr e, e.mono fun he _ => FlatAt.zero.congr he⟩

lemma vanishes (i : I) : Ev (Vanishes T ((L.net P w).source i)) := by
  have hc : Ev (Nice T ((L.net P w).source i)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hb => (g.source i hb).1.cd
  have hf : Ev (∀ x ∈ box T, x 0 = 0 → FlatAt ((L.net P w).source i) x) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hb => (g.source i hb).2
  exact (hc.and hf).mono fun h => ⟨h.1, h.2⟩

lemma basic : Ev ((L.net P w).Basics T) :=
  (ev_finite.mpr g.vanishes).mono fun hv =>
    ⟨fun i => Mirror.of_unit (L.t i).unit,
     fun i => ⟨_, frozen_rest _, fun _ _ hx => L.outside P w ((L.t i).outside_edge hx)⟩,
     hv⟩

end Ready

/-! ## Wall -/

attribute [local irreducible] net S

section

variable {P : Problem} {w : V 4 → State} {p : V 4}
    {u : I → V 4 → State} {h : I → State}

structure Wired (L : Layout d T I) (P : Problem) (w : V 4 → State) (p : V 4) : Prop where
  tube : p ∈ d.tube
  clear : Clear d P w p
  dw : DifferentiableAt ℝ w p
  dS : DifferentiableAt ℝ (L.S P w) p
  placed (i : I) : p ∈ (L.t i).U → (L.t i).Placed P w p

def Allowed (L : Layout d T I) (p : V 4) (h : I → State) :=
  ∀ i, traceL d (sp p) (L.t i).n (h i) = 0

lemma Allowed.smul (hh : L.Allowed p h) (c : ℝ) : L.Allowed p (c • h) := by
  intro i
  rw [Pi.smul_apply, map_smul, hh, smul_zero]

lemma receipt (hu : (L.net P w).Field T u) (hp : p ∈ d.wall) :
    L.Allowed p (L.v u p) := by
  intro i
  rw [v, map_smul]
  by_cases he : (L.t i).η p = 0
  · rw [he, zero_smul]
  have hf := (L.t i).fit ((L.t i).suppη (subset_tsupport _ he))
  have hb := hf.box.mp (d.wall_subset_tube hp)
  have hw := hf.wall.mp hp
  have ht := hu.constraint i _ hb hw
  have hl : (L.t i).q ((L.t i).ξ p) = p := hf.left.self_of_nhds
  rw [constraint_eq, hl] at ht
  have hs := hu.reflects i _ hb hw
  rw [mirror_eq] at hs
  exact (smul_eq_zero.mpr (.inr (Prod.ext ht (odd_zero.mpr hs))))

lemma trace_turn {n m : V 3} {R : EndS} {b : State}
    (hb : traceL d (sp p) n b = 0)
    (hr : R * mirrorL n = mirrorL m * R) :
    traceL d (sp p) m (turn R b) = 0 := by
  have hs : mirrorL n b.spin = b.spin :=
    odd_zero.mp (congrArg State.spin hb)
  have he : mirrorL m (R b.spin) = R (mirrorL n b.spin) :=
    DFunLike.congr_fun hr.symm b.spin
  rw [hs] at he
  have ht := congrArg State.tr hb
  exact Prod.ext ht (odd_zero.mpr he)

lemma Allowed.trace (hh : L.Allowed p h) (P : Problem) (w : V 4 → State) (q : V 4) :
    traceTr d p (L.S P w q h) = 0 := by
  rw [S_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul]
  exact smul_eq_zero.mpr (.inr (congrArg State.tr (hh i)))

namespace Wired

variable (hv : L.Wired P w p) (hp : p ∈ d.wall) (hh : L.Allowed p h)
include hv hp hh

lemma gap : traceGap d (sp p) (P.shadow p) (shift w (L.S P w) (p, h)) = 0 := by
  change traceGap _ _ _ (w p + L.S P w p h) = 0
  have hg : traceGap d (sp p) (P.shadow p) (w p) = 0 := hv.clear.gap hp
  rw [traceGap_add, hg, zero_add, S_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul]
  by_cases hμ : L.μ i p = 0
  · rw [hμ, zero_smul]
  have ht := hv.placed i (L.supp i (subset_tsupport _ hμ)).1
  rw [trace_turn (hh i) (ht.flip hp), smul_zero]

lemma tangent : traceTr d p (error P w (L.S P w) (p, h)) = 0 :=
  trace_error_zero hv.clear hp hv.dw hv.dS (hv.gap hp hh) (hh.trace P w)

lemma wall {i : I} (hi : p ∈ (L.t i).U)
    (hs : Thread (matrix P w (L.S P w) (p, h)) 0)
    {x : V 4} (he : (L.t i).q x = p) :
    Anti ((L.net P w).mirror i) ((L.net P w).a i (x, h)) ∧
      (L.net P w).constraint i (sp x) ((L.net P w).f i (x, h)).tr = 0 := by
  rw [mirror_eq, a_eq, constraint_eq, f_eq, he]
  constructor
  · have ht := hv.placed i hi
    refine anti_blend (L.t i).unit ht.mirror ?_ (ht.flip hp) _
    rw [ht.slot, ((L.t i).fit hi).rim hp]
    exact Problem.aligned hp hv.clear.valid (congrArg State.tr (hv.gap hp hh)) hs.det
  · change traceTr d p (-((L.t i).χ x) • error P w (L.S P w) (p, h)) = 0
    rw [map_smul, hv.tangent hp hh, smul_zero]

end Wired
end

namespace Ready

variable {K : Set (V 4)} {k : ℕ} {σ : Hy ℝ} {P : Hy Problem} {w : Hy (V 4 → State)}
  (g : L.Ready K k σ P w) {p : Hy (V 4)}
include g

lemma wired (hp : Ev (p ∈ d.tube)) (hs : Site d k σ P w p) :
    Ev (L.Wired P w p) := by
  have e : Ev (∀ i, p ∈ (L.t i).U → (L.t i).Placed P w p) :=
    ev_finite.mpr fun i => ev_imp.mpr fun h => (g.ready i).placed (h.and hp)
  filter_upwards [hp, hs.clear, hs.state.cd, (g.book hp).cd, e] with i hp hc hw hd he
  exact ⟨hp, hc, hw.differentiableAt (by simp), hd.differentiableAt (by simp), he⟩

lemma adapted {u : Hy (I → V 4 → State)} (hu : Ev ((L.net P w).Field T u))
    (ht : ∀ i, Tiny T (u i)) :
    Ev ((L.net P w).Adapted T L.wires u) := by
  unfold Network.Adapted Network.A Network.F
  refine ev_finite.mpr fun i => ev_forall.mpr fun x => ev_imp.mpr fun hb => ev_imp.mpr fun hw => ?_
  by_cases hx : Ev (x ∈ tsupport (L.t i).χ)
  · have hh : Near (𝓝 0) (view L.wires i u x) :=
      near_zero.mpr (tiny_view L.valid ht i x hb)
    have hm := (hb.and hx).mono fun h => Tile.home h.1 h.2
    have hp := hm.mono fun h => h.2
    have hs := (g.ready i).site hm
    have hn := (hs.new_robust (g.book hp) hh).thread
    filter_upwards [g.wired hp hs, hu, hw, hx, hm, hn] with j hv hu hw hx hm hs
    have h := Tile.home_wall hw hx
    refine hv.wall h ?_ hm.1 hs rfl
    rw [read]
    exact (receipt hu h).smul _
  refine (ev_not.mpr hx).mono fun hx => ?_
  obtain ⟨ha, hf⟩ := (L.outside P w hx).self_of_nhds (view L.wires i u x)
  rw [ha, hf, mirror_eq]
  exact ⟨anti_rest (L.t i).unit, map_zero _⟩

lemma bounds : Network.Bounds T L.wires (L.net P w) (k+19) σ where
  link := L.valid
  basic := g.basic
  regular i _ _ hb hh :=
    let h := g.regular i hb (near_zero.mpr hh)
    ⟨h.a.cd.and (h.f.cd.and h.sym), h.a.jet, h.f.jet, h.safe⟩
  source i _ hb := ((g.source i hb).1.down (by omega)).jet
  wall _ := g.adapted

end Ready

/-! ## Principal term in a patch -/

attribute [local irreducible] spin

private lemma principal_sum {J : Type} [Fintype J] (m : Mat 4 4)
    (a : J → Frm State) :
    principal m (fun l => ∑ j, a j l) = ∑ j, principal m (a j) := by
  simp_rw [principal_eq, map_sum]
  rw [Finset.sum_comm]

private lemma principal_smul (m : Mat 4 4) (c : ℝ) (a : Frm State) :
    principal m (fun l => c • a l) = c • principal m a := by
  simp_rw [principal_eq, map_smul, Finset.smul_sum]

section

variable {Z : Slot} {b : V 4 → State} {x : V 4} (R : EndS) (m : Mat 4 4)

lemma rotate_sum (a : Frm State) (Z : Slot) :
    principal m (fun l => turn R (∑ j, Z j l • a j)) =
      ∑ j, symbol m (Z j) (turn R (a j)) := by
  simp_rw [map_sum, map_smul]
  rw [principal_sum m (fun j l => Z j l • turn R (a j))]
  simp_rw [principal_rank]

lemma rotate_principal (hz : ∀ j, Z j 0 = dt j)
    (hb : DifferentiableAt ℝ b x) {A : V 4 → Coeff} (ha : A x = live R m Z) :
    turn R (principal m (fun l => turn R (∑ j, Z j l • pd j b x))) =
      (pd 0 (fun x => (b x).tr) x, action A (fun x => (b x).spin) x) := by
  rw [rotate_sum R m (fun j => pd j b x)]
  refine Prod.ext ?_ ?_
  · change projTr (∑ j, symbol m (Z j) (turn R (pd j b x))) =
      pd 0 (fun x => projTr (b x)) x
    rw [map_sum, pd_clm_comp _ hb]
    change (∑ j, Z j 0 • projTr (pd j b x)) = _
    simp [hz, dt, Pi.single_apply]
  · change R (projSpin (∑ j, symbol m (Z j) (turn R (pd j b x)))) =
      ∑ j, A x j (pd j (fun x => projSpin (b x)) x)
    rw [map_sum, map_sum, ha]
    exact Finset.sum_congr rfl (fun j _ =>
      (congrArg (live R m Z j) (pd_clm_comp _ hb)).symm)

lemma turn_twice (hr : Mirror R) (s : State) : turn R (turn R s) = s :=
  Prod.ext rfl (hr.twice s.spin)

end

private lemma slow_chain {r : Rect} {p : V 4} {b : V 4 → State}
    (hb : DifferentiableAt ℝ b (r.ξ p)) (hf : DifferentiableAt ℝ r.ξ p) (α : ℝ)
    (l : Fin 4) :
    slowParts α (b ∘ r.ξ) p l = ∑ j, r.Z α p j l • pd j b (r.ξ p) := by
  change slow α l • pd l (b ∘ r.ξ) p = _
  rw [pd_comp hb hf, fderiv_apply_eq_sum_pd, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun _ _ => (mul_smul ..).symm)

section
variable {P : Problem} {w : V 4 → State} {p : V 4} {i : I}
    {u : I → V 4 → State}

lemma chain (hi : p ∈ (L.t i).core) (hu : DifferentiableAt ℝ (L.v u) p)
    (hb : DifferentiableAt ℝ (u i) ((L.t i).ξ p)) (α : ℝ) (l : Fin 4) :
    slowParts α (L.v u) p l i = ∑ j, (L.t i).Z α p j l • pd j (u i) ((L.t i).ξ p) := by
  rw [← slow_chain hb ((L.t i).fit hi.1).diff]
  have he : (fun p => L.v u p i) =ᶠ[𝓝 p] (u i ∘ (L.t i).ξ) := by
    filter_upwards [hi.2.1] with q h
    rw [v, h, Pi.one_apply, one_smul]
    rfl
  change slow α l • pd l (L.v u) p i = slow α l • pd l (u i ∘ (L.t i).ξ) p
  rw [← he.pd_eq, pd_apply hu]

lemma contribution (hv : L.Wired P w p) (hi : p ∈ (L.t i).core)
    (hu : DifferentiableAt ℝ (L.v u) p)
    (hs : (L.net P w).Step T L.wires u u) :
    principal (matrix P w (L.S P w) (p, L.v u p))
      (fun l => turn ((L.t i).R P w p) (slowParts P.α (L.v u) p l i)) =
      - error P w (L.S P w) (p, L.v u p) := by
  have hf := (L.t i).fit hi.1
  have hb := hf.box.mp hv.tube
  have hl : (L.t i).q ((L.t i).ξ p) = p := hf.left.self_of_nhds
  have ha : (L.net P w).A L.wires u i ((L.t i).ξ p) =
      live ((L.t i).R P w p) (matrix P w (L.S P w) (p, L.v u p)) ((L.t i).Z P.α p) := by
    rw [Network.A, a_eq, read, hl, hi.2.2, one_smul, blend_one]
  have hd := (hs.vanishes i).nice.diff hb
  let R := (L.t i).R P w p
  have ht : Mirror R := (hv.placed i hi.1).mirror
  apply (Function.LeftInverse.injective (turn_twice R ht))
  simp_rw [chain hi hu hd]
  rw [rotate_principal _ _ (Rect.Z_zero hf.diff _) hd ha, hs.tr i _ hb, hs.spin i _ hb]
  change (L.net P w).F L.wires u i ((L.t i).ξ p) = _
  rw [Network.F, f_eq, read, hl, hi.2.2, one_smul, neg_smul, one_smul, map_neg]

lemma assemble (hv : L.Wired P w p) (hu : DifferentiableAt ℝ (L.v u) p)
    (hs : (L.net P w).Step T L.wires u u) (hμ : ∑ i, L.μ i p = 1) :
    P.resid (applyShift w (L.S P w) (L.v u)) p = 0 := by
  rw [correction _ _ _ hv.dw hv.dS hu]
  simp_rw [S_apply]
  rw [principal_sum _ (fun i l => L.μ i p • turn ((L.t i).R P w p)
    (slowParts P.α (L.v u) p l i))]
  apply (neg_eq_iff_add_eq_zero.mp)
  symm
  trans ∑ i, L.μ i p • - error P w (L.S P w) (p, L.v u p)
  swap
  · rw [← Finset.sum_smul, hμ, one_smul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [principal_smul _ _ (fun l => turn ((L.t i).R P w p) (slowParts P.α (L.v u) p l i))]
  by_cases h : L.μ i p = 0
  · rw [h, zero_smul, zero_smul]
  rw [contribution hv (L.supp i (subset_tsupport _ h)) hu hs]

end

/-! ## Decode -/

lemma bottom {P : Problem} {w : V 4 → State} {u : I → V 4 → State}
    (hu : (L.net P w).Field T u) {p : V 4} (hp : p ∈ d.tube) (hz : p 0 = 0) :
    applyShift w (L.S P w) (L.v u) p = w p := by
  have h : L.v u p = 0 := by
    funext i
    rw [v, Pi.zero_apply]
    by_cases he : (L.t i).η p = 0
    · rw [he, zero_smul]
    have hf := (L.t i).fit ((L.t i).suppη (subset_tsupport _ he))
    rw [(hu.vanishes i).val (hf.box.mp hp) hz, smul_zero]
  change w p + L.S P w p (L.v u p) = _
  rw [h, map_zero, add_zero]

namespace Ready

variable {K : Set (V 4)} {k : ℕ} {σ : Hy ℝ} {P : Hy Problem} {w : Hy (V 4 → State)}
  (g : L.Ready K k σ P w) {p : Hy (V 4)}
include g

variable {u : Hy (I → V 4 → State)}

omit g in
lemma book_v (hp : Ev (p ∈ d.tube))
    (hu : ∀ i (x : Hy (V 4)), Ev (x ∈ box T) → Book k σ (u i) x) :
    Book k σ (L.v u) p := by
  refine Book.pi fun i => ?_
  by_cases hx : Ev (p ∈ tsupport (L.t i).η)
  · have ht := hx.mono fun h => (L.t i).suppη h
    obtain ⟨_, _, hn⟩ := compact_near (L.t i).compact ht
    have hb := (ht.and hp).mono fun h => ((L.t i).fit h.1).box.mp h.2
    exact (Book.near hn (.of_contDiff (L.t i).cdη)).smul
      ((Tile.book_ξ (ht.and hp)).chain (hu i _ hb))
  apply Book.zero.congr
  refine (ev_not.mpr hx).mono fun h => ?_
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
  rw [v, hy, Pi.zero_apply, zero_smul]

lemma decoded (h : Prepared d K (k+100) σ P w) (hp : d.Halo K p)
    (hs : Ev ((L.net P w).Step T L.wires u u))
    (hu : ∀ i (x : Hy (V 4)), Ev (x ∈ box T) → Book k σ (u i) x) :
    let z : Hy (V 4 → State) := applyShift w (L.S P w) (L.v u)
    Ev (P.Sol d z p) ∧ Ev (SmoothNear z p) ∧ JetAt .base k σ (fun q => z q - w q) p := by
  have he := site_halo h hp
  have hv : Book k σ (L.v u) p := book_v hp.mem hu
  have hb := g.book hp.mem
  have ha := (hb.down (by omega)).cl hv
  have hn : Near (𝓝 0) (L.v u p) := near_zero.mpr (Bound.trans_strict hv.fee h.small)
  have ht := (he.new_robust hb hn).thread
  have hμ : Ev (∑ i, L.μ i p = 1) :=
    hp.ev fun x hx => (g.unity x hx).filter_mono nhdsWithin_le_nhds
  have hm : Ev (SmoothNear (applyShift w (L.S P w) (L.v u)) p) :=
    (he.state.sm.and ha.sm).mono fun h => h.1.add h.2
  refine ⟨?_, hm, (ha.equal (fun _ => (add_sub_cancel_left _ _).symm)).jet⟩
  filter_upwards [hs, hv.cd, hm, ht, hμ, g.wired hp.mem he] with i hs hv hm ht hμ hg
  exact ⟨hg.clear.nice.toValid, hm.cd.of_le (cast_le_infty 2), ht,
    assemble hg (hv.differentiableAt (by simp)) hs hμ,
    fun hw => hg.gap hw (receipt hs.toField hw)⟩

lemma solve [Picard] (h : Prepared d K (k+100) σ P w) (hT : 0 < T) :
    ∃ z : Hy (V 4 → State), Patched d K k σ P w z := by
  obtain ⟨u, hs, hu, hj⟩ := Picard.solve hT h.pos h.small g.bounds
  have hb (i) (x : Hy (V 4)) (hx : Ev (x ∈ box T)) : Book k σ (u i) x :=
    ⟨(hu.and hx).mono fun h => h.1 i _ h.2, hj i x hx⟩
  exact ⟨_, fun _ hp => (g.decoded h hp hs hb).1,
    fun _ hp => (hs.and hp.mem).mono fun h => bottom h.1.toField h.2 rfl,
    fun _ hp => (g.decoded h hp hs hb).2.2,
    fun _ hp => (g.decoded h hp hs hb).2.1⟩

end Ready
end Layout

theorem patch_impl [Picard] : Patch := by
  refine ⟨fun h => ?_⟩
  obtain ⟨_, hT, _, _, _, g⟩ := layout_exists h
  exact g.solve h hT

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.Splice.patch_impl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Splice
