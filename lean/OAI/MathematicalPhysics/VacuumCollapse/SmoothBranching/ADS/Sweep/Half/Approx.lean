module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.VarSymAPI
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Half.Energy

/-!
# Regularizing the linear boundary problem

Concludes the proof of the Picard theorem by solving its linear
step on the half-box.

* Use the energy method of the previous file; now we want bounds
  at all tangential orders and up to first normal order while
  allowing a lack of control on higher normal derivatives.
* Change coefficients in thin layers at the walls so we can
  smoothly double and use whole-space PDE.
* Pass to a limit. The key simplification here is to move the
  solutions by a small homothety to clear the layers, so we have
  all-order bounds on the entire box.

The dependency order is a priori bounds (`Control`),
passing to a limit (`Shifted`), designing layers (`Trim`),
`approximate` windowing down to inputs static near the walls;
and finally solving these problems by doubling (`Whole`, `Double`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Half

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open Ultra.Extensions

section
open Filter Set Ultra CEFE
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Normed FastCLM

variable {T : ℝ} {R : EndS} {A : Hy (V 4 → Coeff)} {w f : Hy (V 4 → Spin)}
  {p : Hy (V 4)} {β σ : Hy ℝ} {m : ℕ}

variable {E : Type} [NormedAddCommGroup E]

lemma nlist {I : Type} {u : Hy (I → E)} (l : List I) (h : ∀ i ∈ l, ‖u i‖ ≲ σ) :
    ‖(l.map u).sum‖ ≲ σ := by
  induction l with
  | nil => exact nzero (.of_forall rfl)
  | cons i l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    exact nadd h.1 (ih h.2)

/-- Bounded in all tangential orders (derivatives other than normal). -/
def Tang [NormedSpace ℝ E] (T : ℝ) (u : Hy (V 4 → E)) :=
  ∀ l : Word, 1 ∉ l → Bdd T (pds l u)

structure Control (T : ℝ) (R : EndS) (A : Hy (V 4 → Coeff)) (w f : Hy (V 4 → Spin)) : Prop
    extends Hyper T R A where
  vanish : Ev (Vanishes T w)
  wall : Ev (Reflects T R w)
  nice_f : Ev (Nice T f)
  eqn : Ev (EqOn (action A w) f (box T))
  tang : Tang T A
  tang_f : Tang T f

namespace Control

def cost (T b : ℝ) (m : ℕ) (u : V 4 → Spin) :=
  ∑ l ∈ (words m).filter (fun l => l.count 1 ≤ 1), N T b (pds l u)

lemma positive : Ev (0 ≤ cost T β m w) :=
  .of_forall (Finset.sum_nonneg fun _ _ => N_nonneg ..)

variable (h : Control T R A w f)
include h

lemma nice_w : Ev (Nice T w) := h.vanish.mono Vanishes.nice

lemma cost_iff : cost T β m w ≲ σ ↔ Layer T β m 1 w σ := by
  constructor
  · intro k l hl hc
    have c := h.nice_w.mono fun g => (g.pds l).continuousOn
    refine (Mass.iff c).mpr ((Bound.of_le (.of_forall (N_nonneg ..)) ?_).trans k)
    exact .of_forall (Finset.single_le_sum (fun l _ => N_nonneg T β (pds l w))
      (Finset.mem_filter.mpr ⟨(mem_words l).mpr hl, hc⟩))
  · intro g
    apply Bound.sum
    simpa [mem_words] using fun l hl hc => (g l hl hc).cost

lemma word (l : Word) (hp : Ev (p ∈ box T)) :
    Ev (pds l (action A w) p = pds l f p) := by
  filter_upwards [h.eqn, h.nice_f, h.nice, h.nice_w, hp] with i he hf ha hw hp
  exact (ha.action hw).pds_congr hf h.time he l hp

lemma gain (hb : Near atTop β) (m : ℕ) : Ev (cost T β m w ≤ 1/2) := by
  have lay := h.cost_iff.mp (into_max' (σ := 1) (positive (β := β) (m := m)))
  apply absorb hb (.of_forall zero_le_one)
  refine h.cost_iff.mpr (h.high_gain (at_top_pos hb) h.vanish h.wall lay
    (commute h.time h.nice h.nice_w ?_ ?_))
  · intro l hl hc
    have nt := List.count_eq_zero.mp (by omega : l.count 1 = 0)
    exact ((Mass.point ((at_top_pos hb).mono le_of_lt) (h.tang_f l nt)).eq (fun _ => h.word l))
      |>.mono (into_max (.of_forall zero_le_one))
  · intro r s he hc hr i
    have nt := List.count_eq_zero.mp (by omega : r.count 1 = 0)
    refine (lay (i::s) (by simp; omega) (by simp [List.count_cons]; split <;> omega)).dom
      (fun p hp => napply (neval (h.tang r nt p hp) i) (.refl _))

lemma mass (m) : Layer T 0 m 1 w 1 := by
  obtain ⟨b, _, hs⟩ := fixed_rate (fun b => cost T b m w ≤ 1/2) fun _ hb => h.gain hb m
  have k := h.cost_iff.mp (Bound.of_le positive
    (hs.mono (fun ht => ht.trans (by norm_num : (1:ℝ)/2 ≤ 1))))
  exact fun l hl hc => (k l hl hc).shift_std (.of_forall le_rfl)

lemma tang_w : Tang T w := by
  intro l hl p hp
  refine sobolev h.time hp (h.nice_w.mono fun g => g.pds l) fun t ht => ?_
  simp only [← pds_append]
  refine h.mass _ _ le_rfl ?_
  rw [List.count_append, List.count_eq_zero.mpr hl, add_zero]
  exact List.nodup_iff_count_le_one.mp ht _

lemma recovery (hp : Ev (p ∈ box T)) (m : ℕ)
    (ha : ∀ l : Word, l.length < m → ‖pds l A p‖ ≲ 1)
    (hf : ∀ l : Word, l.length < m → ‖pds l f p‖ ≲ 1) :
    jnorm m w p ≲ 1 := by
  apply (jet_iff (at_box h.nice_w hp)).mpr
  intro l hl
  induction k : l.length + l.count 1 using Nat.strong_induction_on generalizing l with
  | h n ih =>
    by_cases hm : 1 ∈ l
    swap; · exact h.tang_w l hm p hp
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hm
    let d := s ++ t
    have dl : d.length < m := by simpa [d, ← add_assoc] using hl
    have e : d.length + d.count 1 + 2 = n := by
      simp [d] at k ⊢
      omega
    obtain ⟨D, keys, eqn⟩ := commutator d
    have low := nlist D (u := fun rs => action (pds rs.1 A) (pds rs.2 w) p) (σ := 1) (by
      intro rs hd
      obtain ⟨hn, perm⟩ := keys rs hd
      have le := perm.length_eq
      have cnt := perm.count_eq 1
      rw [List.length_append] at le
      rw [List.count_append] at cnt
      have pos := List.length_pos_iff.mpr hn
      refine nsum fun i _ => napply (neval (ha rs.1 (by omega)) i)
        (ih _ ?_ (i::rs.2) (by simp; omega) rfl)
      simp [List.count_cons]; split <;> omega)
    have act : ‖action A (pds d w) p‖ ≲ 1 := by
      refine ncongr (nsub (hf d dl) low) ?_
      filter_upwards [hp, h.nice, h.nice_w, h.word d hp] with i hp ha hw he
      rw [← he, eqn h.time ha hw hp, add_sub_cancel_right]
    have normal : ‖pd 1 (pds d w) p‖ ≲ 1 := by
      refine ((h.safe p hp).normal _).trans ?_
      refine ncongr ?_ (.of_forall (action_recover ..))
      refine nsub act (nsum fun i hi => napply ((h.safe p hp).bd i)
        (ih _ ?_ (i::d) dl rfl))
      simp [(Finset.mem_erase.mp hi).1]; omega
    refine ncongr normal ?_
    filter_upwards [h.nice_w, hp] with i hw hp
    unfold d
    rw [pds_append, pds_append]
    exact (hw.pds t).comm hp s 1

lemma first : Uniform T 1 w 1 := by
  intro p hp
  refine h.recovery hp _ (fun l hl => h.tang l ?_ p hp) (fun l hl => h.tang_f l ?_ p hp)
  all_goals obtain rfl : l=[] := by simpa using hl
  all_goals simp

end Control

/-!
## Homothety

We shift the approximate solution slightly inward, clearing the
thin layers. Shifted solutions will now have good bounds to high
order even in the normal direction. This allows direct use of
smooth compactness on the box with no boundary regularity theorem.
We can still pass the boundary conditions to the limit thanks to
first-order control even before the shift.
-/

def center : V 4 := row4 0 (1/4) 0 0
def move (r : ℝ) (x : V 4) := r • center + (1-r) • x

lemma move_cd (r) : ContDiff ℝ ∞ (move r) :=
  contDiff_const.add ((contDiff_const (c := 1-r)).smul contDiff_id)

lemma move_maps {r : ℝ} (hT : 0 < T) (hr : r ∈ Icc 0 1) :
    MapsTo (move r) (box T) (box T) := by
  have hc : center ∈ box T := by
    rw [mem_box]
    change |(0:ℝ)| ≤ T ∧ (1/4:ℝ) ∈ Icc 0 (1/2) ∧ |(0:ℝ)| ≤ 1/2 ∧ |(0:ℝ)| ≤ 1/2
    norm_num
    exact hT.le
  exact fun _ hx => convex_box hc hx hr.1 (sub_nonneg.mpr hr.2) (by ring)

lemma move_depth {r : ℝ} (hr : r ∈ Icc 0 1) {x} (hx : x ∈ box T) :
    move r x 1 ∈ Icc (r/4) (1/2-r/4) := by
  obtain ⟨a, b⟩ := (mem_box.mp hx).2.1
  have hp := sub_nonneg.mpr hr.2
  change r/4 ≤ r*(1/4) + (1-r)*x 1 ∧ r*(1/4) + (1-r)*x 1 ≤ 1/2-r/4
  constructor
  · linarith [mul_nonneg hp a]
  · linarith [mul_le_mul_of_nonneg_left b hp]

lemma move_action {r : ℝ} {x : V 4} {u : V 4 → Spin}
    (hu : DifferentiableAt ℝ u (move r x)) (B : V 4 → Coeff) :
    action (B ∘ move r) (u ∘ move r) x = (1-r) • action B u (move r x) := by
  have hd : HasFDerivAt (move r) ((1-r) • (ContinuousLinearMap.id ℝ _)) x :=
    ((hasFDerivAt_id x).const_smul (1-r)).const_add _
  unfold action pd
  rw [(hu.hasFDerivAt.comp x hd).fderiv, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _ => by simp)

variable {A₀ : V 4 → Coeff} {f₀ : V 4 → Spin} {r : Hy ℝ}

structure Shifted (T : ℝ) (R : EndS) (A₀ : V 4 → Coeff) (f₀ : V 4 → Spin)
    (A : Hy (V 4 → Coeff)) (w f : Hy (V 4 → Spin)) (r : Hy ℝ) : Prop
    extends Control T R A w f where
  orig : Input T R A₀ f₀
  near : Near (𝓝 0) r
  small : Ev (r ∈ Icc 0 1)
  exact_here : Ev (∀ x ∈ box T, A =ᶠ[𝓝 (move r x)] A₀ ∧ f =ᶠ[𝓝 (move r x)] f₀)

namespace Shifted

variable (h : Shifted T R A₀ f₀ A w f r)
include h

lemma maps (hp : Ev (p ∈ box T)) : Ev (move r p ∈ box T) :=
  (h.small.and hp).mono fun g => move_maps h.time g.1 g.2

lemma one : Near (𝓝 1) (1-r) := by
  simpa using (Near.const 1).sub h.near

lemma close (x) : Near (𝓝 x) (move r x) := by
  simpa [move] using (h.near.smul (.const center)).add (h.one.smul (.const x))

lemma bounds (m) : Uniform T m (w ∘ move r) 1 := by
  intro p hp
  have j : AllJetAt .base 1 (move r) p := by
    refine (AllJetAt.const (Budget.bound_base.mpr (nnear (h.near.smul (.const center))))).add ?_
    simpa using (AllJetAt.id (Budget.bound_base.mpr (p_bound hp))).const_smul
      (Budget.bound_base.mpr (of_real (nnear h.one)))
  have k := h.maps hp
  have e := (h.exact_here.and hp).mono fun g => g.1 p g.2
  have ja := AllJetAt.of_compact (b := .base) isCompact_box h.orig.nice k |>.congr (e.mono And.left)
  have jf := AllJetAt.of_compact (b := .base) isCompact_box h.orig.vanishes.nice k
    |>.congr (e.mono And.right)
  refine jbound (j.comp_left (g := w) ?_ _)
  intro n
  constructor
  · exact at_box h.nice_w k
  · exact Budget.bound_base.mpr (h.recovery k n (fun l _ => Budget.bound_base.mp (ja.pds l).val)
      (fun l _ => Budget.bound_base.mp (jf.pds l).val))

lemma near_unmoved {u} (g : Limit T (w ∘ move r) u) {x} (hx : x ∈ box T) :
    Near (𝓝 (u x)) (w x) := by
  have d : Near (𝓝 0) (move r x - x) := by simpa using (h.close x).sub (.const x)
  have e : Near (𝓝 0) (w (move r x) - w x) := by
    refine near_zero.mpr ((Tame.lip ?_).trans_strict (near_zero.mp d))
    intro z hz
    refine h.first.jet h.nice_w ?_
    filter_upwards [hz, h.maps (.of_forall hx)] with i hz hm
    exact convex_box.segment_subset hx hm hz
  simpa using (g.val x hx).sub e

lemma result [Seeley.Theory] :
    ∃ u, Vanishes T u ∧ Reflects T R u ∧ EqOn (action A₀ u) f₀ (box T) := by
  have hc : Ev (Nice T (w ∘ move r)) := by
    filter_upwards [h.nice_w, h.small] with i hc hr x hx
    exact (hc _ (move_maps h.time hr hx)).comp x (move_cd r).contDiffAt
  obtain ⟨u, g⟩ := ascoli h.time hc h.bounds
  have e : EqOn (action A₀ u) f₀ (box T) := by
    intro x hx
    have ha := near_action (A := A₀ ∘ move r) (v := w ∘ move r)
      ((h.close x).map_nhds (h.orig.nice x hx).continuousAt)
      (fun i => g.word x hx [i])
    have hf := h.one.smul ((h.close x).map_nhds (h.orig.vanishes.nice x hx).continuousAt)
    rw [one_smul] at hf
    apply ha.eq_of_eq hf
    filter_upwards [h.maps (.of_forall hx), h.nice_w, h.exact_here, h.eqn] with i hm hw he heq
    rw [move_action (hw.diff hm), ← (he x hx).2.eq_of_nhds, ← heq hm]
    unfold action
    rw [(he x hx).1.eq_of_nhds]
  refine ⟨u, vanishes_spin h.time h.orig.nice h.orig.good g.nice ?_ h.orig.vanishes e, ?_, e⟩
  · intro x hx ht
    exact (h.near_unmoved g hx).eq_of_const (h.vanish.mono fun v => v.val hx ht)
  · intro x hx hw
    have k := h.near_unmoved g hx
    exact (k.map_nhds R.continuous.continuousAt).eq_of_eq k (h.wall.mono fun v => v x hx hw)

end Shifted

/-!
## Changing the coefficients

About each wall we use a shrinking layer with an even smaller static
collar. In the layer
* attenuate time (toward identity), the last two spatial symbols
  and the source,
* also evaluate at a clipped normal coordinate. Clipping has bounded
  first derivative and this matters for the normal symbol.

We use a fixed bump of radius 1/8 and then shrink by factor r.
-/

open Function

/-- Static near both walls. -/
def Static (T : ℝ) (B : V 4 → Coeff) (g : V 4 → Spin) :=
  ∀ x ∈ box T, Wall x → Frozen (B x) ∧
    ∀ᶠ y in 𝓝 x, B y = B (update y 1 (x 1)) ∧ g y = 0

namespace Trim

def bump : ContDiffBump (0 : ℝ) :=
  ⟨1/16, 1/8, by norm_num, by norm_num⟩

def ink (z : ℝ) := z * bump z

lemma ink_cd : ContDiff ℝ ∞ ink :=
  contDiff_id.mul bump.contDiff

lemma ink_bdd (z : Hy ℝ) : ‖deriv ink z‖ ≲ 1 := by
  have hs : HasCompactSupport ink := bump.hasCompactSupport.mul_left (f := id)
  obtain ⟨C, hC⟩ := hs.deriv.exists_bound_of_continuous (ink_cd.continuous_deriv (by simp))
  exact (nle (.of_forall (hC z))).trans (.const C)

def clip (r z : ℝ) :=
  z - z * bump (z/r) + (1/2-z) * bump ((1/2-z)/r)
def tint (r z : ℝ) :=
  (1-bump (z/r)) * (1-bump ((1/2-z)/r))

lemma clip_cd (r) : ContDiff ℝ ∞ (clip r) := by
  exact (contDiff_id.sub (contDiff_id.mul
    (bump.contDiff.comp (contDiff_id.div_const _)))).add
    ((contDiff_const.sub contDiff_id).mul
      (bump.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)))

lemma tint_cd (r) : ContDiff ℝ ∞ (tint r) :=
  (contDiff_const.sub (bump.contDiff.comp (contDiff_id.div_const _))).mul
    (contDiff_const.sub (bump.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)))

lemma ink_der {s : ℝ} (hs : 0 < s) (z : ℝ) :
    HasDerivAt (fun x => x * bump (x/s)) (deriv ink (z/s)) z := by
  have hd := ((ink_cd.differentiable (by simp) (z/s)).hasDerivAt.comp z
    ((hasDerivAt_id' z).div_const s)).const_mul s
  convert hd using 1 <;> try rfl
  · funext x
    simp only [Function.comp_def, ink]
    field_simp
  · field_simp

lemma clip_der {s : ℝ} (hs : 0 < s) (z : ℝ) :
    deriv (clip s) z = 1 - deriv ink (z/s) - deriv ink ((1/2-z)/s) := by
  have d := ((hasDerivAt_id' z).sub (ink_der hs z)).add
    ((ink_der hs (1/2-z)).comp z ((hasDerivAt_id' z).const_sub (1/2)))
  refine d.deriv.trans ?_
  simp [sub_eq_add_neg]

lemma clip_bdd (hr : Ev (0 < r)) (z : Hy ℝ) : ‖deriv (clip r) z‖ ≲ 1 :=
  ncongr (nsub (nsub (.const _) (ink_bdd _)) (ink_bdd _))
    (hr.mono fun j => clip_der j z)

variable {s z : ℝ} {x : V 4}

lemma clip_range (hz : z ∈ Icc 0 (1/2)) : clip s z ∈ Icc 0 (1/2) := by
  have h := sub_nonneg.mpr hz.2
  refine ⟨add_nonneg (sub_nonneg.mpr (mul_le_of_le_one_right hz.1 bump.le_one))
    (mul_nonneg h bump.nonneg), ?_⟩
  exact (add_le_add (sub_le_self _ (mul_nonneg hz.1 bump.nonneg))
    (mul_le_of_le_one_right h bump.le_one)).trans (by simp)

lemma tint_range : tint s z ∈ Icc 0 1 :=
  ⟨mul_nonneg (sub_nonneg.mpr bump.le_one) (sub_nonneg.mpr bump.le_one),
    (mul_le_of_le_one_left (sub_nonneg.mpr bump.le_one) (sub_le_self _ bump.nonneg)).trans
      (sub_le_self _ bump.nonneg)⟩

lemma bump_off (hs : 0 < s) (hz : s/8 ≤ z) : bump (z/s) = 0 := by
  apply bump.zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  exact (le_div_iff₀ hs).mpr ((by ring : (1/8)*s = s/8).le.trans hz)

lemma left (hs : s ∈ Ioc 0 1) :
    ∀ᶠ y in 𝓝 (0:ℝ), bump (y/s) = 1 ∧ bump ((1/2-y)/s) = 0 := by
  have g : Tendsto (fun y => y/s) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (0:ℝ)) _).div_const s
  filter_upwards [g.eventually bump.eventuallyEq_one,
    gt_mem_nhds (by norm_num : (0:ℝ)<1/4)] with y hy hy'
  exact ⟨hy, bump_off hs.1 (by linarith [hs.2])⟩

lemma collar (hs : s ∈ Ioc 0 1) (hz : z=0 ∨ z=1/2) :
    ∀ᶠ y in 𝓝 z, clip s y = z ∧ tint s y = 0 := by
  rcases hz with rfl|rfl
  · filter_upwards [left hs] with y h
    simp only [clip, tint, h.1, h.2]; simp
  · have g : Tendsto (fun y => (1/2:ℝ)-y) (𝓝 (1/2)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1/2:ℝ))).sub
        (tendsto_id : Tendsto id (𝓝 (1/2:ℝ)) _)
    filter_upwards [g.eventually (left hs)] with y h
    rw [sub_sub_cancel] at h
    simp only [clip, tint, h.1, h.2]; simp

lemma mid (hs : 0 < s) (hz : z ∈ Ioo (s/8) (1/2-s/8)) :
    clip s z = z ∧ tint s z = 1 := by
  simp only [clip, tint, bump_off hs hz.1.le,
    bump_off hs (show s/8 ≤ 1/2-z by linarith [hz.2])]
  simp

/-- Attenuate all but normal. -/
def pale (t : ℝ) (a : Coeff) (i : Fin 4) : EndS :=
  if i = 0 then t • a i + (1-t) • 1
  else if i = 1 then a i else t • a i

variable {a : Coeff}

lemma pale_one : pale 1 a = a := by funext i; simp [pale]

lemma pale_normal (t) : pale t a 1 = a 1 := rfl

lemma pale_frozen : Frozen (pale 0 a) := by constructor <;> simp [pale]

lemma pale_of_frozen (h : Frozen a) (t) : pale t a = a := by
  funext i
  fin_cases i
  · change t • a 0 + (1-t) • 1 = a 0
    rw [h.first, ← add_smul]; simp
  · rfl
  · change t • a 2 = a 2; rw [h.two, smul_zero]
  · change t • a 3 = a 3; rw [h.three, smul_zero]

lemma pale_sym (ha : ∀ i, Sym (a i)) (t) (i) : Sym (pale t a i) := by
  unfold pale
  split
  · exact ((ha i).smul _).add (Sym.one.smul _)
  split
  · exact ha i
  · exact (ha i).smul _

lemma pale_good (ha : Good a) (ht : z ∈ Icc 0 1) : Good (pale z a) :=
  ⟨ha.pos.mix .one ht, ha.inj⟩

lemma pale_cd : ContDiff ℝ ∞ (fun y : ℝ × Coeff => pale y.1 y.2) := by
  refine contDiff_pi.mpr fun i => ?_
  have h : ContDiff ℝ ∞ (fun y : ℝ × Coeff => y.2 i) :=
    contDiff_pi.mp contDiff_snd i
  unfold pale
  split
  · exact (contDiff_fst.smul h).add ((contDiff_const.sub contDiff_fst).smul contDiff_const)
  split
  · exact h
  · exact contDiff_fst.smul h

def warp (r) (x : V 4) := update x 1 (clip r (x 1))
def weight (r) (x : V 4) := tint r (x 1)

lemma warp_cd (r) : ContDiff ℝ ∞ (warp r) :=
  (cd_update 1).comp (contDiff_id.prodMk ((clip_cd r).comp (contDiff_apply ..)))

lemma weight_cd (r) : ContDiff ℝ ∞ (weight r) :=
  (tint_cd r).comp (contDiff_apply ..)

lemma warp_box (hx : x ∈ box T) : warp s x ∈ box T :=
  update_box hx (clip_range (mem_box.mp hx).2.1)

lemma warp_edge (he : Edge T x) : Edge T (warp s x) := by
  simpa [Edge, warp] using he

lemma warp_wall (hs : s ∈ Ioc 0 1) (hw : Wall x) :
    warp s x = x ∧ weight s x = 0 :=
  let k := (collar hs hw).self_of_nhds
  ⟨by simp [warp, k.1], k.2⟩

def paint (A₀ : V 4 → Coeff) (r) (x : V 4) :=
  pale (weight r x) (A₀ (warp r x))
def shade (f₀ : V 4 → Spin) (r) (x : V 4) :=
  weight r x • f₀ (warp r x)

lemma static (hs : s ∈ Ioc 0 1) : Static T (paint A₀ s) (shade f₀ s) := by
  intro x hx hw
  refine ⟨?_, ?_⟩
  · rw [paint, (warp_wall hs hw).2]
    exact pale_frozen
  · have k := collar hs hw
    have g := k.self_of_nhds
    filter_upwards [((continuous_apply 1).tendsto x).eventually k] with y hy
    simp [paint, shade, weight, warp, hy.1, hy.2, g.1, g.2]

lemma exact_here (hs : s ∈ Ioc 0 1) (hx : x ∈ box T) :
    paint A₀ s =ᶠ[𝓝 (move s x)] A₀ ∧ shade f₀ s =ᶠ[𝓝 (move s x)] f₀ := by
  obtain ⟨d, e⟩ := move_depth (Ioc_subset_Icc_self hs) hx
  have k : move s x 1 ∈ Ioo (s/8) (1/2-s/8) := by constructor <;> linarith [hs.1]
  apply eventually_and.mp
  filter_upwards [((continuous_apply 1).tendsto (move s x)) (isOpen_Ioo.mem_nhds k)]
    with y hy
  obtain ⟨u, v⟩ := mid hs.1 hy
  simp [paint, shade, warp, weight, u, v, pale_one]

variable (h : Input T R A₀ f₀)
include h

lemma paint_nice : Nice T (paint A₀ s) := fun x hx =>
  pale_cd.contDiffAt.comp x ((weight_cd s).contDiffAt.prodMk
    ((h.nice _ (warp_box hx)).comp x (warp_cd s).contDiffAt))

lemma shade_vanishes : Vanishes T (shade f₀ s) := by
  refine ⟨fun x hx => (weight_cd s).contDiffAt.smul
    ((h.vanishes.nice _ (warp_box hx)).comp x (warp_cd s).contDiffAt), ?_⟩
  intro x hx ht
  have k := h.vanishes.bottom (warp s x) (warp_box hx) (by simp [warp, ht])
  have g := ((Agree.refl (weight_cd s).contDiffAt).prodMk
    (k.comp (warp_cd s).contDiffAt).agree).post
      (i := fun x => x.1 • x.2) (contDiffAt_fst.smul contDiffAt_snd)
  simp only [smul_zero] at g
  exact g.zero

lemma input (hs : s ∈ Ioc 0 1) : Input T R (paint A₀ s) (shade f₀ s) where
  mirror := h.mirror
  nice := paint_nice h
  sym _ hx := pale_sym (h.sym _ (warp_box hx)) _
  wall x hx hw := by
    rw [paint, (warp_wall hs hw).1]
    exact h.wall x hx hw
  edge x hx he := by
    have k := h.edge (warp s x) (warp_box hx) (warp_edge he)
    rwa [paint, pale_of_frozen k]
  good _ hx := pale_good (h.good _ (warp_box hx)) tint_range
  vanishes := shade_vanishes h
  const := by
    obtain ⟨a, ha⟩ := h.const
    refine ⟨a, fun x hx he => ?_⟩
    have k := h.edge (warp s x) (warp_box hx) (warp_edge he)
    have g := ha (warp s x) (warp_box hx) (warp_edge he)
    rw [g.self_of_nhds.1] at k
    filter_upwards [((warp_cd s).continuous.tendsto x).eventually g] with y hy
    rw [paint, shade, hy.1, hy.2, pale_of_frozen k, smul_zero]
    exact ⟨rfl, rfl⟩

lemma safe (hp : Ev (p ∈ box T)) : Safe (paint A₀ r p) := by
  obtain ⟨x, hx, n⟩ := IsCompact.exists_near isCompact_box (hp.mono fun k => warp_box (s := r) k)
  obtain ⟨t, ht, m⟩ := IsCompact.exists_near isCompact_Icc (x := weight r p) (.of_forall tint_range)
  exact ⟨_, pale_good (h.good x hx) ht,
    (m.prodMk (n.map_nhds (h.nice x hx).continuousAt)).map_nhds pale_cd.continuous.continuousAt⟩

lemma normal (hx : x ∈ box T) :
    pd 1 (paint A₀ s) x 1 = deriv (clip s) (x 1) • pd 1 A₀ (warp s x) 1 := by
  let L : Coeff →L[ℝ] EndS := ContinuousLinearMap.proj 1
  have a := L.hasFDerivAt.comp_hasDerivAt _ ((paint_nice h (s := s)).deriv
    (update_box hx (mem_box_iff.mp hx 1)))
  rw [update_eq_self] at a
  have b := L.hasFDerivAt.comp_hasDerivAt _ (h.nice.deriv (warp_box (s := s) hx))
  have c := b.scomp _ ((clip_cd s).differentiable (by simp) (x 1)).hasDerivAt
  refine a.unique (c.congr_of_eventuallyEq (.of_forall ?_))
  intro z
  change A₀ (warp s (update x 1 z)) 1 = _
  simp [warp, L]

lemma normal_bdd (hr : Ev (0 < r)) :
    Bdd T (fun x => pd 1 (paint A₀ r) x 1) := by
  intro p hp
  have k := (Uniform.std h.nice).one (.of_forall h.nice)
    (hp.mono fun g => warp_box (s := r) g) 1 le_rfl
  refine nvia (mulL (clip_bdd hr (p 1)) (neval k 1)) ?_
  filter_upwards [hp] with i hp
  rw [normal h hp, norm_smul]

omit h
variable [NormedSpace ℝ E]

lemma slice_congr {u v : V 4 → E} (hT : 0 < T)
    (hu : Nice T u) (hv : Nice T v)
    (he : ∀ y ∈ box T, y 1 = z → u y = v y)
    (l : Word) (hl : 1 ∉ l) (hx : x ∈ box T) (hz : x 1 = z) :
    pds l u x = pds l v x := by
  induction l generalizing x with
  | nil => exact he x hx hz
  | cons i l ih =>
    have hi : 1 ≠ i ∧ 1 ∉ l := by simpa using hl
    refine (hu.pds l).pd_congr (hv.pds l) hT hx fun y hy => ih hi.2 (update_box hx hy) ?_
    simp [hi.1, hz]

def settings : Set (ℝ × ℝ) := Icc 0 (1/2) ×ˢ Icc 0 1

lemma tangent (hT : 0 < T) (u : ℝ → V 4 → E) (g : (ℝ × ℝ) × V 4 → E)
    (hu : ∀ s, Nice T (u s))
    (hg : ∀ z ∈ settings ×ˢ box T, ContDiffAt ℝ ∞ g z)
    (he : ∀ s y, u s y = g ((clip s (y 1), tint s (y 1)), y)) :
    Tang T (u r) := by
  intro l hl p hp
  let c : Hy (ℝ × ℝ) := (clip r (p 1), tint r (p 1))
  have cs : IsCompact settings := isCompact_Icc.prod isCompact_Icc
  have cm : Ev (c ∈ settings) := hp.mono fun k => ⟨clip_range (mem_box.mp k).2.1, tint_range⟩
  obtain ⟨_, _, cn⟩ := cs.exists_near cm
  have j : AllJetAt .base 1 (fun y => (c, y)) p :=
    (AllJetAt.const (Budget.bound_base.mpr (nnear cn))).prodMk
      (.id (Budget.bound_base.mpr (p_bound hp)))
  have k := j.comp_left (AllJetAt.of_compact (cs.prod isCompact_box) hg (cm.and hp))
  refine ncongr (Budget.bound_base.mp (k.pds l).val) ?_
  filter_upwards [cm, hp] with i cm hp
  refine slice_congr hT (hu _) ?_ ?_ l hl hp rfl
  · intro y hy
    exact (hg (c, y) ⟨cm, hy⟩).comp y (contDiffAt_const.prodMk contDiffAt_id)
  · intro y _ e
    rw [he, e]

lemma setting_cd {u : V 4 → E} (hu : Nice T u)
    {q : (ℝ × ℝ) × V 4} (hq : q ∈ settings ×ˢ box T) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × V 4 => u (update z.2 1 z.1.1)) q :=
  (hu _ (update_box hq.2 hq.1.1)).comp q
    ((cd_update 1).comp (contDiff_snd.prodMk contDiff_fst.fst)).contDiffAt

include h

lemma paint_tang (hT : 0 < T) : Tang T (paint A₀ r) :=
  tangent hT _ (fun z => pale z.1.2 (A₀ (update z.2 1 z.1.1))) (fun _ => paint_nice h)
    (fun z hz => pale_cd.contDiffAt.comp z
      (contDiffAt_fst.snd.prodMk (setting_cd h.nice hz))) (fun _ _ => rfl)

lemma shade_tang (hT : 0 < T) : Tang T (shade f₀ r) :=
  tangent hT _ (fun z => z.1.2 • f₀ (update z.2 1 z.1.1)) (fun _ => (shade_vanishes h).nice)
    (fun _ hz => contDiffAt_fst.snd.smul (setting_cd h.vanishes.nice hz)) (fun _ _ => rfl)

lemma hyper (hT : 0 < T) (hr : Ev (r ∈ Ioc 0 1)) : Hyper T R (paint A₀ r) where
  time := hT
  ok := hr.mono fun g => (input h g).toPrincipal
  safe _ := safe h
  dt := paint_tang h hT [0] (by decide)
  diag i := by
    rcases eq_or_ne 1 i with e|e
    · rw [← e]
      exact normal_bdd h (hr.mono fun g => g.1)
    · exact fun p hp => neval (paint_tang h hT [i] (by simpa) p hp) i

end Trim

/-- Linear solvability with the extra static condition. -/
def StaticSolvable : Prop :=
  ∀ {T : ℝ} {R : EndS} {A₀ : V 4 → Coeff} {f₀ : V 4 → Spin},
    0 < T → Input T R A₀ f₀ → Static T A₀ f₀ →
    ∃ u, Vanishes T u ∧ Reflects T R u ∧ EqOn (action A₀ u) f₀ (box T)

open Trim

lemma approximate [Seeley.Theory] (solve : StaticSolvable) : Solvable := by
  intro T R A₀ f₀ hT h
  obtain ⟨r, n⟩ := exists_near (𝓝[>] (0:ℝ))
  have hr : Ev (r ∈ Ioc 0 1) := n (Ioc_mem_nhdsGT zero_lt_one)
  have ex := hr.mono fun g => solve hT (input h g) (static g)
  obtain ⟨w, hw⟩ := ev_exists.mp ex
  have k : Shifted T R A₀ f₀ (paint A₀ r) w (shade f₀ r) r := {
    toHyper := hyper h hT hr
    vanish := hw.mono And.left
    wall := hw.mono fun g => g.2.1
    nice_f := .of_forall (shade_vanishes h).nice
    eqn := hw.mono fun g => g.2.2
    tang := paint_tang h hT
    tang_f := shade_tang h hT
    orig := h
    near := n.of_within
    small := hr.mono (fun g => Ioc_subset_Icc_self g)
    exact_here := hr.mono fun g _ => exact_here g
  }
  exact k.result

end

section
open Filter Set Ultra Symbol PDE
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Normed FastCLM

/-!
## Smooth linear solver on the double

An application of the general whole-space stability theorem. Keep
coefficients fixed as parameter field, perturb around zero with
scaled forcing, and use linearity to scale the solution back up.
-/

namespace Whole
open SmoothBranching.Extensions

open ContinuousLinearMap

def sym : Submodule ℝ Coeff where
  carrier := {a | ∀ i, Sym (a i)}
  zero_mem' := fun _ => Sym.zero
  add_mem' h g i := (h i).add (g i)
  smul_mem' c _ h i := (h i).smul c

abbrev P := ↥sym

def read (i : Fin 4) : P →L[ℝ] EndS :=
  (ContinuousLinearMap.proj i).comp sym.subtypeL

lemma sym_read (a : P) (i) : Sym (read i a) :=
  a.property i

variable {a : P}

def inv (a : P) := (read 0 a).inverse

lemma invertible (ha : Pos (read 0 a)) : (read 0 a).IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo (read 0 a).toLinearMap ha.inj).toContinuousLinearEquiv, rfl⟩

lemma after_inv (ha : Pos (read 0 a)) (v) : read 0 a (inv a v) = v :=
  (invertible ha).self_apply_inverse v

lemma inv_cd (ha : Pos (read 0 a)) : ContDiffAt ℝ ∞ inv a :=
  (invertible ha).contDiffAt_map_inverse.comp a (read 0).contDiff.contDiffAt

def form (a : P) := pairSpin.comp (read 0 a)
def speed (i) (a : P) := -((inv a).comp (read i a))

lemma energy (ha : Pos (read 0 a)) : IsEnergy (form a) :=
  ⟨fun u v => (sym_read a 0 u v).trans (pdSpin.symm ..),
    fun _ hv => (pdSpin.symm ..).symm ▸ ha hv⟩

lemma speed_after (ha : Pos (read 0 a)) (i) (v) :
    read 0 a (speed i a v) = -read i a v := by
  change read 0 a (-(inv a (read i a v))) = _
  rw [map_neg, after_inv ha]

lemma speed_sym (ha : Pos (read 0 a)) (i) : IsSym (form a) (speed i a) := by
  intro u v
  change pairSpin (read 0 a _) v = pairSpin (read 0 a _) _
  rw [sym_read a 0 u, speed_after ha, speed_after ha, map_neg, map_neg, neg_apply, sym_read]

def sys : VarSymSystem P Spin where
  dom := {z | Pos (read 0 z.1)}
  A i z := speed i.succ z.1
  F _ := 0
  B z := form z.1
  open_dom := isOpen_pos.preimage ((read 0).continuous.comp continuous_fst)
  smooth_A i z hz := by
    apply ContDiffAt.contDiffWithinAt
    exact (((inv_cd hz).clm_comp (read i.succ).contDiff.contDiffAt).neg).comp z contDiffAt_fst
  smooth_F := contDiff_const.contDiffOn
  smooth_B := (contDiff_const.clm_comp ((read 0).contDiff.comp contDiff_fst)).contDiffOn
  energy _ hz := energy hz
  sym i _ hz := speed_sym hz i.succ

variable {A : V 4 → Coeff} {p : V 4 → P} {x : V 4}

lemma resid (hx : (p x : Coeff) = A x) (ha : Pos (read 0 (p x))) (u) :
    read 0 (p x) (sys.resid p u x) = action A u x := by
  change read 0 (p x) (pd 0 u x -
    (∑ i : Fin 3, speed i.succ (p x) (pd i.succ u x)) - 0) = _
  rw [sub_zero, map_sub, map_sum]
  simp only [speed_after ha, Finset.sum_neg_distrib, sub_neg_eq_add]
  rw [action, Fin.sum_univ_succ, ← hx]
  rfl

lemma resid_zero (p) : sys.resid p (fun _ => 0) = fun _ => 0 := by
  funext x
  simp [VarSymSystem.resid, pd, sys]

lemma tends {g : V 4 → Spin} {n : ℕ∞ω} (hg : ContDiff ℝ n g) (p) :
    TendsCOn n (𝓝[>] (0:ℝ)) (fun c x => c • g x)
      (sys.resid p (fun _ => 0)) (slab univ) := by
  rw [resid_zero]
  intro x _
  have h : Tendsto (fun c => c) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hz : ContDiff ℝ n (fun z : ℝ × Spin => z.1 • z.2) :=
    contDiff_fst.smul contDiff_snd
  simpa using (((tendsCAt_const h).prodMk
    (hg.contDiffAt (x := x)).tendsCAt).andThen hz.contDiffAt.tendsCAt)

lemma parameter (hc : ContDiff ℝ ∞ A) (hp : PerOn univ A) (hs : ∀ x i, Sym (A x i)) :
    ∃ p : V 4 → P, ContDiff ℝ ∞ p ∧ PerOn univ p ∧ ∀ x, (p x : Coeff) = A x := by
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (LinearMap.id : P →ₗ[ℝ] P)
  refine ⟨_, L.toContinuousLinearMap.contDiff.comp hc,
    fun t ht y n => congrArg L (hp t ht y n), fun x => ?_⟩
  exact congrArg Subtype.val (DFunLike.congr_fun hL ⟨A x, hs x⟩)

lemma scale {u : V 4 → Spin} (hu : DifferentiableAt ℝ u x) (c : ℝ) :
    action A (fun y => c • u y) x = c • action A u x := by
  rw [action, action, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd, pd, show (fun y => c • u y) = c • u from rfl,
    (hu.hasFDerivAt.const_smul c).fderiv, smul_apply, map_smul]

variable {f : V 4 → Spin} {t : ℝ}

lemma solve [VarSymAPI] (ht : 0 < t)
    (hc : ContDiff ℝ ∞ A) (hp : PerOn univ A) (hs : ∀ x i, Sym (A x i))
    (ha : ∀ x, Pos (A x 0)) (hf : ContDiff ℝ ∞ f) (hfp : PerOn univ f) :
    ∃ u, PerOn (Ioo (-t) t) u ∧ ∀ x ∈ slab (Ioo (-t) t),
      ContDiffAt ℝ ∞ u x ∧ (x 0 = 0 → u x = 0) ∧ action A u x = f x := by
  obtain ⟨p, pc, pp, e⟩ := parameter hc hp hs
  have ok x : Pos (read 0 (p x)) :=
    show Pos ((p x : Coeff) 0) from (e x).symm ▸ ha x
  let g x := inv (p x) (f x)
  have gc : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.mpr fun x =>
    ((inv_cd (ok x)).comp x pc.contDiffAt).clm_apply hf.contDiffAt
  have gp : PerOn univ g := fun s h y n =>
    congrArg₂ (fun a v => inv a v) (pp s h y n) (hfp s h y n)
  obtain ⟨u, _, hu⟩ := VarSymAPI.solve sys (k := 6) le_rfl isOpen_univ (subset_univ _)
    (show (0:ℝ) ∈ Ioo (-t) t from ⟨neg_lt_zero.mpr ht, ht⟩) pp
    (u₀ := fun _ => 0) (d := fun _ _ => 0)
    (fun _ _ _ _ => rfl) contDiff_const.contDiffOn (fun x _ => ok x)
    (fun _ _ => (pc.contDiffAt.of_le (cast_le_infty 16)).tendsCAt)
    (fun _ _ => contDiffAt_const.tendsCAt)
    (tends (gc.of_le (cast_le_infty 16)) p)
    (.of_forall fun c => ⟨pp, fun _ _ => rfl,
      fun s h y n => congrArg (c • ·) (gp s h y n)⟩)
  obtain ⟨c, (hc : 0 < c), per, _, _, bottom, eqn, more⟩ :=
    ((eventually_mem_nhdsWithin).and hu).exists
  refine ⟨fun x => c⁻¹ • u c x, (fun s h y n => congrArg (c⁻¹ • ·) (per s h y n)), ?_⟩
  intro x hx
  have cd := (more pc.contDiffOn contDiff_const
    ((contDiff_const (c := c)).smul gc).contDiffOn).contDiffAt
    ((isOpen_slab isOpen_Ioo).mem_nhds hx)
  refine ⟨(contDiffAt_const (c := c⁻¹)).smul cd, fun hz => ?_, ?_⟩
  · have k := congrFun bottom (sp x)
    rw [slice, ← hz, tx_sp] at k
    simp [k]
  · rw [scale (cd.differentiableAt (by simp)), ← resid (e x) (ok x), eqn hx, map_smul,
      inv_smul_smul₀ hc.ne', after_inv (ok x)]

end Whole

/-!
## The double for static inputs

For periodic extension we fold all coordinates into the box. Across
seams that hit edges the coefficients are simply constant. Seam
purporting to hit a wall only? There we instead use that the
transformation registering reflection is invisible on static data and
that data are independent of the normal coordinate locally.
-/

namespace Double

open Function

abbrev Data := Coeff × Spin

/-- Transformation for reflecting the equations. -/
def flipOne (i : Fin 4) (S : EndS) := if i=1 then -S else S

def flip (R : EndS) (d : Data) : Data :=
  (fun i => flipOne i (R * d.1 i * R), R d.2)

def OK (d : Data) := (∀ i, Sym (d.1 i)) ∧ Pos (d.1 0)

variable {R : EndS} {d : Data}

lemma flip_cd : ContDiff ℝ ∞ (flip R) := by
  refine (contDiff_pi.mpr fun i => ?_).prodMk (R.contDiff.comp contDiff_snd)
  have h : ContDiff ℝ ∞ (fun x : Data => R * x.1 i * R) :=
    (contDiff_const.clm_comp (contDiff_pi.mp contDiff_fst i)).clm_comp contDiff_const
  unfold flipOne
  split
  · exact h.neg
  · exact h

lemma flip_ok (hm : Mirror R) (h : OK d) : OK (flip R d) := by
  refine ⟨fun i => ?_, h.2.conj hm⟩
  change Sym (flipOne ..)
  unfold flipOne
  split
  · exact ((h.1 i).conj hm.sym).neg
  · exact (h.1 i).conj hm.sym

lemma flip_frozen {a : Coeff} (hm : Mirror R) (h : Frozen a) (ha : Anti R a) :
    flip R (a, 0) = (a, 0) := by
  refine Prod.ext (funext fun i => ?_) (map_zero _)
  change flipOne i (R * a i * R) = a i
  fin_cases i
  · change R * a 0 * R = a 0
    rw [h.first, mul_one, hm.sq]
  · change -(R * a 1 * R) = a 1
    rw [ha.conj hm, neg_neg]
  · change R * a 2 * R = a 2
    rw [h.two, mul_zero, zero_mul]
  · change R * a 3 * R = a 3
    rw [h.three, mul_zero, zero_mul]

def roll (t : ℝ) := t - round t

lemma roll_periodic (t) (k : ℤ) : roll (t+k) = roll t := by
  simp [roll]

lemma roll_bound (t) : |roll t| ≤ 1/2 := abs_sub_round t

lemma abs_roll_ct : Continuous (fun t => |roll t|) := by
  have lip (x y) : |roll x| - |roll y| ≤ |x-y| := by
    rw [sub_le_iff_le_add]
    exact (round_le x (round y)).trans (abs_sub_le ..)
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨lip x y, (lip y x).trans_eq (abs_sub_comm ..)⟩

variable {t : ℝ}

lemma roll_self (ht : |t| < 1/2) : roll t = t := by
  obtain ⟨l, h⟩ := abs_lt.mp ht
  simp [roll, round_eq_zero_iff.mpr ⟨l.le, h⟩]

lemma abs_roll_self (ht : |t| ≤ 1/2) : |roll t| = |t| := by
  rcases (abs_le.mp ht).2.eq_or_lt with rfl|h
  · simp [roll, round_two_inv]; norm_num
  · simp [roll, round_eq_zero_iff.mpr ⟨(abs_le.mp ht).1, h⟩]

lemma roll_cd (ht : |roll t| < 1/2) : ContDiffAt ℝ ∞ roll t := by
  let k := round t
  have h : ∀ᶠ y in 𝓝 t, |y-(k:ℝ)| < 1/2 :=
    (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds ht
  apply (contDiffAt_id.sub (contDiffAt_const (c := (k:ℝ)))).congr_of_eventuallyEq
  filter_upwards [h] with y hy
  exact (by simpa using roll_periodic (y-k) k : roll y = roll (y-k)).trans (roll_self hy)

def cap (T t : ℝ) := max (-T) (min t T)

lemma cap_ct (T) : Continuous (cap T) :=
  continuous_const.max (continuous_id.min continuous_const)

variable {T : ℝ}

lemma cap_bound (hT : 0 < T) : |cap T t| ≤ T :=
  abs_le.mpr ⟨le_max_left .., max_le (by linarith) (min_le_right ..)⟩

lemma cap_self (ht : |t| ≤ T) : cap T t = t := by
  obtain ⟨l, h⟩ := abs_le.mp ht
  rw [cap, min_eq_left h, max_eq_right l]

lemma cap_cd (ht : |cap T t| < T) : ContDiffAt ℝ ∞ (cap T) t := by
  rw [cap, abs_lt, lt_max_iff, max_lt_iff] at ht
  have k : t ∈ Ioo (-T) T :=
    ⟨(lt_min_iff.mp (ht.1.resolve_left (lt_irrefl _))).1,
      (min_lt_iff.mp ht.2.2).resolve_right (lt_irrefl _)⟩
  apply contDiffAt_id.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds k] with y hy
  exact cap_self (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)

open CEFE

def sew (T z : ℝ) (x : V 4) : V 4 :=
  row4 (cap T (x 0)) z (roll (x 2)) (roll (x 3))

def fold (T) (x : V 4) := sew T |roll (x 1)| x

lemma fold_box (hT : 0 < T) (x) : fold T x ∈ box T :=
  mem_box.mpr ⟨cap_bound hT, ⟨abs_nonneg _, roll_bound _⟩, roll_bound _, roll_bound _⟩

variable {x : V 4}

lemma fold_update (z : ℝ) :
    update (fold T x) 1 z = sew T z x := by
  funext i
  fin_cases i <;> rfl

lemma sew_cd (hT : 0 < T) (he : ¬ Edge T (fold T x)) (z) :
    ContDiffAt ℝ ∞ (sew T z) x := by
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · have h : |cap T (x 0)| < T :=
      (cap_bound hT).lt_of_ne fun g => he (.inl g)
    exact (cap_cd h).comp (f := fun x => x 0) x (contDiff_apply ..).contDiffAt
  · exact contDiffAt_const
  · have h : |roll (x 2)| < 1/2 := (roll_bound _).lt_of_ne fun g => he (.inr (.inl g))
    exact (roll_cd h).comp x (contDiff_apply ..).contDiffAt
  · have h : |roll (x 3)| < 1/2 := (roll_bound _).lt_of_ne fun g => he (.inr (.inr g))
    exact (roll_cd h).comp x (contDiff_apply ..).contDiffAt

lemma insert_z (T) (z : V 4 → ℝ) :
    (fun y => update (sew T 0 y) 1 (z y)) = fun y => sew T (z y) y := by
  funext y i
  fin_cases i <;> rfl

lemma fold_ct (hT : 0 < T) (he : ¬ Edge T (fold T x)) :
    ContinuousAt (fold T) x := by
  have k := ((cd_update 1).continuous.continuousAt.comp
    ((sew_cd hT he 0).continuousAt.prodMk
      (abs_roll_ct.comp (continuous_apply 1)).continuousAt))
  simp only [Function.comp_def, insert_z] at k
  exact k

lemma fold_cd (hT : 0 < T) (he : ¬ Edge T (fold T x)) (hw : ¬ Wall (fold T x)) :
    ContDiffAt ℝ ∞ (fold T) x ∧
    ∀ᶠ y in 𝓝 x, (roll (y 1) < 0 ↔ roll (x 1) < 0) := by
  have hl : |roll (x 1)| < 1/2 := (roll_bound _).lt_of_ne fun g => hw (.inr g)
  have hn : roll (x 1) ≠ 0 := fun g => hw (.inl (abs_eq_zero.mpr g))
  have c := (roll_cd hl).comp (f := fun x => x 1) x (contDiff_apply ..).contDiffAt
  constructor
  · have k := (cd_update 1).contDiffAt.comp x ((sew_cd hT he 0).prodMk (c.norm ℝ hn))
    simp only [Function.comp_def, insert_z] at k
    exact k
  · rcases hn.lt_or_gt with h|h
    · exact (c.continuousAt.eventually (gt_mem_nhds h)).mono fun _ g => iff_of_true g h
    · exact (c.continuousAt.eventually (lt_mem_nhds h)).mono fun _ g =>
        iff_of_false (not_lt_of_gt g) (not_lt_of_gt h)

lemma fold_abs (i) : Continuous (fun y => |fold T y i|) := by
  fin_cases i
  · exact ((cap_ct T).comp (continuous_apply 0)).abs
  · exact (abs_roll_ct.comp (continuous_apply 1)).abs
  · exact abs_roll_ct.comp (continuous_apply 2)
  · exact abs_roll_ct.comp (continuous_apply 3)

lemma edge_collar (hT : 0 < T) (he : Edge T (fold T x))
    (P : V 4 → Prop) (h : ∀ z ∈ box T, Edge T z → ∀ᶠ u in 𝓝 z, P u) :
    ∀ᶠ y in 𝓝 x, P (fold T y) := by
  refine eventually_iff_near.mpr fun y hy => ?_
  obtain ⟨z, hz, n⟩ := isCompact_box.exists_near (.of_forall (fold_box hT y))
  have e i : |z i| = |fold T x i| :=
    (n.map_nhds (continuous_apply i).abs.continuousAt).unique
      (hy.map_nhds (fold_abs i).continuousAt)
  exact n (h z hz (by simpa only [Edge, e]))

structure UniformData (T : ℝ) (R : EndS) (F : V 4 → Data) (d : Data) : Prop where
  time : 0 < T
  mirror : Mirror R
  nice : Nice T F
  ok : ∀ x ∈ box T, OK (F x)
  edge : ∀ x ∈ box T, Edge T x → ∀ᶠ y in 𝓝 x, F y = d
  fixed : ∀ x ∈ box T, Wall x → flip R (F x) = F x
  freeze : ∀ x ∈ box T, Wall x → ∀ᶠ y in 𝓝 x, F y = F (update y 1 (x 1))

def blanket (T) (R) (F : V 4 → Data) (x) :=
  if roll (x 1) < 0 then flip R (F (fold T x)) else F (fold T x)

variable {F : V 4 → Data}

namespace UniformData

variable (h : UniformData T R F d)
include h

lemma edge_eq (hx : x ∈ box T) (he : Edge T x) : F x = d :=
  (h.edge x hx he).self_of_nhds

lemma fixed_d : flip R d = d := by
  have p := h.time
  have x : low T ∈ box T :=
    ⟨le_rfl, fun i => (low_lt_high p i).le⟩
  have e : Edge T (low T) :=
    .inl (by change |-T| = T; rw [abs_neg, abs_of_pos p])
  rw [← h.edge_eq x e]
  exact h.fixed _ x (.inl rfl)

lemma valid : OK (blanket T R F x) := by
  unfold blanket
  have k := h.ok _ (fold_box h.time x)
  split
  · exact flip_ok h.mirror k
  · exact k

lemma cd_edge (he : Edge T (fold T x)) :
    ContDiffAt ℝ ∞ (blanket T R F) x := by
  refine (contDiffAt_const (c := d)).congr_of_eventuallyEq ?_
  filter_upwards [edge_collar h.time he (fun y => F y = d) h.edge] with y hy
  simp [blanket, hy, h.fixed_d]

lemma cd_wall (he : ¬ Edge T (fold T x)) (hw : Wall (fold T x)) :
    ContDiffAt ℝ ∞ (blanket T R F) x := by
  have b := fold_box h.time x
  refine ((h.nice (sew T (fold T x 1) x) b).comp x
    (sew_cd h.time he (fold T x 1))).congr_of_eventuallyEq ?_
  filter_upwards [(fold_ct h.time he).eventually (h.freeze _ b hw)] with y hy
  have by' := update_box (fold_box h.time y) (mem_box_iff.mp b 1)
  have k := h.fixed _ by' (by simpa [Wall] using hw)
  rw [fold_update] at hy k
  simp only [blanket, hy, k, ite_self, Function.comp_apply]

lemma cd : ContDiff ℝ ∞ (blanket T R F) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases he : Edge T (fold T y)
  · exact h.cd_edge he
  by_cases hw : Wall (fold T y)
  · exact h.cd_wall he hw
  obtain ⟨cd, n⟩ := fold_cd h.time he hw
  have k := (h.nice _ (fold_box h.time y)).comp y cd
  by_cases hs : roll (y 1) < 0
  · refine ((flip_cd (R := R)).contDiffAt.comp y k).congr_of_eventuallyEq ?_
    filter_upwards [n] with z hz
    exact ite_eq_left (hz.mpr hs)
  · refine k.congr_of_eventuallyEq ?_
    filter_upwards [n] with z hz
    exact ite_eq_right (mt hz.mp hs)

end UniformData

lemma blanket_per : PerOn univ (blanket T R F) := by
  intro s _ y n
  have k (i : Fin 3) :
      roll (tx s (y + latt n) i.succ) = roll (tx s y i.succ) := by
    simpa [latt] using roll_periodic (y i) (n i)
  have eq : fold T (tx s (y + latt n)) = fold T (tx s y) := by
    unfold fold sew
    erw [k 0, k 1, k 2]
    rfl
  erw [slice, slice, blanket, blanket, eq, k 0]
  rfl

def bounce : V 4 →L[ℝ] V 4 :=
  .pi fun i => if i=1 then -ContinuousLinearMap.proj i else ContinuousLinearMap.proj i

lemma interior_strict (hx : x ∈ interior (box T)) (i) :
    x i ∈ Ioo (low T i) (high T i) := by
  rw [box, ← pi_univ_Icc, interior_pi_set (toFinite _)] at hx
  simpa [interior_Icc] using hx i (mem_univ _)

lemma inside (hx : x ∈ interior (box T)) :
    blanket T R F x = F x ∧ blanket T R F (bounce x) = flip R (F x) := by
  obtain ⟨l, u⟩ : 0 < x 1 ∧ x 1 < 1/2 := interior_strict hx 1
  have e : |x 1| < 1/2 := by rw [abs_of_pos l]; exact u
  have a : roll (x 1) = x 1 := roll_self e
  have b : roll (bounce x 1) = -x 1 := roll_self (show |-x 1| < 1/2 from (abs_neg _).trans_lt e)
  have c : cap T (x 0) = x 0 := cap_self (mem_box.mp (interior_subset hx)).1
  have g : roll (x 2) = x 2 := roll_self (abs_lt.mpr (interior_strict hx 2))
  have h : roll (x 3) = x 3 := roll_self (abs_lt.mpr (interior_strict hx 3))
  have e1 : fold T x = x := by
    unfold fold sew
    rw [a, c, g, h, abs_of_pos l]
    funext i; fin_cases i <;> rfl
  have e2 : fold T (bounce x) = fold T x := by
    unfold fold sew
    rw [b, abs_neg, a]
    rfl
  rw [blanket, blanket, e2, e1, a, b, ite_eq_right l.not_gt, ite_eq_left (neg_lt_zero.mpr l)]
  exact ⟨rfl, rfl⟩

lemma UniformData.agree (h : UniformData T R F d) (hx : x ∈ box T) :
    blanket T R F x = F x ∧ blanket T R F (bounce x) = flip R (F x) := by
  let : NeBot (𝓝[interior (box T)] x) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_interior_box h.time])
  obtain ⟨y, n⟩ := exists_near (𝓝[interior (box T)] x)
  have c := h.cd.continuous
  have k := n.of_within.map_nhds (h.nice _ hx).continuousAt
  have e := n.mem_of_within.mono (fun hy => inside (R := R) (F := F) hy)
  exact ⟨(n.of_within.map_nhds c.continuousAt).eq_of_eq k (e.mono And.left),
    (n.of_within.map_nhds (c.comp bounce.continuous).continuousAt).eq_of_eq
      (k.map_nhds flip_cd.continuous.continuousAt) (e.mono And.right)⟩

variable {A : V 4 → Coeff} {f : V 4 → Spin}

lemma uniform (hT : 0 < T) (h : Input T R A f) (hs : Static T A f) :
    ∃ d, UniformData T R (fun x => (A x, f x)) d := by
  obtain ⟨a, e⟩ := h.const
  refine ⟨(a, 0), hT, h.mirror, fun _ hx => (h.nice _ hx).prodMk (h.vanishes.nice _ hx),
    fun x hx => ⟨h.sym _ hx, (h.good _ hx).pos⟩, ?_, ?_, ?_⟩
  · exact fun x hx he => (e x hx he).mono fun _ g => Prod.ext g.1 g.2
  · intro x hx hw
    obtain ⟨k, n⟩ := hs x hx hw
    rw [n.self_of_nhds.2]
    exact flip_frozen h.mirror k (h.wall _ hx hw)
  · intro x hx hw
    obtain ⟨_, n⟩ := hs x hx hw
    have c := ((cd_update 1).continuous.comp
      (continuous_id.prodMk (continuous_const (y := x 1)))).tendsto x
    simp only [Function.comp_def, id_eq, update_eq_self] at c
    filter_upwards [n, c.eventually n] with y e g
    exact Prod.ext e.1 (e.2.trans g.2.symm)

/-! ## Symmetrizing solutions -/

def reflect (R : EndS) (u : V 4 → Spin) (x : V 4) :=
  R (u (bounce x))

lemma bounce_slab {I} (hx : x ∈ slab I) : bounce x ∈ slab I := hx

lemma bounce_single (i) :
    bounce (Pi.single i 1) = if i=1 then -(Pi.single i 1) else Pi.single i 1 := by
  funext j
  by_cases hi : i=1
  · subst i
    by_cases hj : j=1
    · subst j; rfl
    · simp [bounce, hj]
  · by_cases hj : j=1
    · subst j; simp [bounce, hi, Ne.symm hi]
    · simp [bounce, hi, hj]

variable {u : V 4 → Spin}

lemma reflect_pd (hu : DifferentiableAt ℝ u (bounce x)) (i) :
    pd i (reflect R u) x =
      if i=1 then -R (pd i u (bounce x)) else R (pd i u (bounce x)) := by
  have g := R.hasFDerivAt.comp x (hu.hasFDerivAt.comp x bounce.hasFDerivAt)
  change fderiv ℝ (R ∘ u ∘ bounce) x _ = _
  rw [g.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, bounce_single]
  split
  · rw [map_neg, map_neg]; rfl
  · rfl

lemma reflect_action (hm : Mirror R) {B : V 4 → Coeff}
    (hb : ∀ i, B (bounce x) i = flipOne i (R * A x i * R))
    (hu : DifferentiableAt ℝ u (bounce x)) :
    action A (reflect R u) x = R (action B u (bounce x)) := by
  rw [action, action, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reflect_pd hu, hb]
  unfold flipOne
  split
  · rw [map_neg, neg_apply, map_neg,
      mul_apply_eq_comp, mul_apply_eq_comp, hm.twice]
  · rw [mul_apply_eq_comp, mul_apply_eq_comp, hm.twice]

lemma bounce_wall {I} (hp : PerOn I u) (hx : x ∈ slab I) (hw : Wall x) :
    u (bounce x) = u x := by
  obtain ⟨k, e⟩ : ∃ k : ℤ, -(x 1) = x 1 + k := by
    rcases hw with h|h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨-1, by rw [h]; norm_num⟩
  let n : Freq := Pi.single 0 k
  have g : bounce x = x + latt4 n := by
    funext i
    fin_cases i
    · change x 0 = x 0 + 0
      simp
    · exact e
    · change x 2 = x 2 + ((0:ℤ):ℝ)
      simp
    · change x 3 = x 3 + ((0:ℤ):ℝ)
      simp
  rw [g, hp.add_latt4 hx]

lemma action_add {v : V 4 → Spin} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    action A (u+v) x = action A u x + action A v x := by
  unfold action pd
  rw [fderiv_add hu hv]
  simp only [add_apply, map_add, Finset.sum_add_distrib]

lemma static_solve [VarSymAPI] : StaticSolvable := by
  intro T R A f hT h hs
  let F x := (A x, f x)
  obtain ⟨d, hF⟩ := uniform hT h hs
  let B x := (blanket T R F x).1
  let g x := (blanket T R F x).2
  let I := Ioo (-(T+1)) (T+1)
  have sub : box T ⊆ slab I := by
    intro x hx
    obtain ⟨e, k⟩ := abs_le.mp (mem_box.mp hx).1
    show x 0 ∈ I
    constructor <;> linarith
  obtain ⟨u, per, hu⟩ := Whole.solve (A := B) (f := g) (add_pos hT zero_lt_one) hF.cd.fst
    (fun t ht y n => congrArg Prod.fst (blanket_per t ht y n))
    (fun _ => hF.valid.1) (fun _ => hF.valid.2) hF.cd.snd
    (fun t ht y n => congrArg Prod.snd (blanket_per t ht y n))
  let v := reflect R u
  let w x := (1/2:ℝ) • (u+v) x
  have ucd : Nice T u := fun _ hx => (hu _ (sub hx)).1
  have vcd : Nice T v := fun x hx => R.contDiff.contDiffAt.comp x
    ((hu _ (bounce_slab (sub hx))).1.comp x bounce.contDiff.contDiffAt)
  have wcd : Nice T w := fun x hx =>
    (contDiffAt_const (c := (1/2:ℝ))).smul ((ucd x hx).add (vcd x hx))
  have eq : EqOn (action A w) f (box T) := by
    intro x hx
    obtain ⟨e, k⟩ := hF.agree hx
    obtain ⟨cd, _, vb⟩ := hu _ (bounce_slab (sub hx))
    have ueq : action A u x = f x := by
      have ea : B x = A x := congrArg Prod.fst e
      rw [action, ← ea]
      exact (hu x (sub hx)).2.2.trans (congrArg Prod.snd e)
    have veq : action A v x = f x := by
      refine (reflect_action h.mirror (B := B) (fun i =>
        congrArg (fun d => d.1 i) k) (cd.differentiableAt (by simp))).trans ?_
      have eg : g (bounce x) = R (f x) := congrArg Prod.snd k
      rw [vb, eg, h.mirror.twice]
    unfold w
    rw [Whole.scale ((ucd.diff hx).add (vcd.diff hx)), action_add (ucd.diff hx) (vcd.diff hx),
      ueq, veq, smul_add, ← add_smul]
    norm_num
  refine ⟨w, vanishes_spin hT h.nice h.good wcd ?_ h.vanishes eq, ?_, eq⟩
  · intro x hx ht
    simp only [w, Pi.add_apply, v, reflect, (hu _ (sub hx)).2.1 ht,
      (hu _ (bounce_slab (sub hx))).2.1 ht, map_zero, add_zero, smul_zero]
  · intro x hx hw
    simp only [w, Pi.add_apply, v, reflect, bounce_wall per (sub hx) hw,
      map_smul, map_add, h.mirror.twice]
    rw [add_comm]

end Double

theorem makePicard [VarSymAPI] [Seeley.Theory] : Picard :=
  iterate (approximate Double.static_solve)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.Half.makePicard

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Half
