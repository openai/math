module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Solver.Lab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorTRayRotor

/-!
# The radial well and oscillator coordinate

Preparation of the density for the radial action.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Solver

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ZoomCalc.FPrice ZoomCalc.KRing ZoomCalc.ZMove KArith
open ZoomCalc

-- We use the Zoom theories as a package throughout the solver.

set_option linter.unusedSectionVars false
set_option genSizeOf false
set_option genInjectivity false

variable [Zoom] [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] [GenericTheory]
variable [Label]

open Set Function

/-! ## A localized version of the rotor's inversion lemma -/

section

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R]

theorem local_invert (U : Set A) (f d : A → K → K) (B : K) (w : ℝ) (w0 : 0 < w)
    (bp : 0 < B) (bu : Price (-w) B) (bl : Low w B)
    (stable : ∀ a ∈ U, disc w a ⊆ U)
    (fl : LiftsOn (uncurry f) (U ×ˢ Icc (-(2*B)) (2*B)))
    (dl : LiftsOn (uncurry d) (U ×ˢ Icc (-(2*B)) (2*B)))
    (slope : ∀ a ∈ U, ∀ x ∈ Icc (-(2*B)) (2*B),
      HasDifZ (f a) x 1 (d a x) ∧ 0 < d a x ∧ Price (-w) (d a x) ∧ Low w (d a x))
    (sign : ∀ a ∈ U, f a (-B) ≤ 0 ∧ 0 ≤ f a B)
    (fair : ∀ a ∈ U, ∀ x ∈ Icc (-B) B, FairZ w (a,x) (uncurry f)) :
    ∃ r : A → K, LiftsOn r U ∧ ∀ a ∈ U, r a ∈ Icc (-B) B ∧ f a (r a) = 0 ∧
      FairZ (16*w) a r := by
  classical
  let I := Icc (-(2*B)) (2*B)
  have sub : Icc (-B) B ⊆ I := Icc_subset_Icc (by karith [bp]) (by karith [bp])
  have z : 0 ∈ I := sub ⟨by karith [bp], bp.le⟩
  let clip := fun x => min (max (-(2*B)) x) (2*B)
  have cp (x) : clip x ∈ I := ⟨le_min (le_max_left ..) (z.1.trans z.2), min_le_right ..⟩
  let h a x := d a (clip x)
  let G a x := if a ∈ U then (∫ᶻ t in 0..x, h a t) + f a 0 else x
  have hl : LiftsOn (uncurry h) (U ×ˢ univ) :=
    dl.comp (.pair (.fst .id) ((LiftsOn.const _ |>.max (.snd .id)).min (.const _)))
      (fun _ hx => ⟨hx.1,cp _⟩)
  have gl : LiftsOn (uncurry G) (U ×ˢ univ) := by
    refine ((liftsOn_boxZ (f:=fun z : A × K => h z.1) (.const (0:K)) ((.snd .id)) (hl.comp (.pair (.fst (.fst .id)) (.snd .id))
      (fun _ hx => ⟨hx.1.1,trivial⟩))).add (fl.comp (.pair (.fst .id) (.const 0))
        (fun _ hx => ⟨hx.1,z⟩))).congr ?_
    exact fun _ p => (ite_eq_left p.1).symm
  have hl' {a} (ha : a ∈ U) : Lifts (h a) :=
    hl.comp (.pair (.const a) .id) (fun _ _ => ⟨ha,trivial⟩)
  have ge {a x} (ha : a ∈ U) (hx : x ∈ I) : G a x = f a x := by
    rw [show G a x = _ from ite_eq_left ha]
    have j : uIcc 0 x ⊆ I := uIcc_subset_Icc z hx
    rw [integralZ_eq_sub (f:=f a) (fl.comp (.pair (.const a) .id)
      (fun _ ht => ⟨ha,j ht⟩)) ((hl' ha).restrict _), sub_add_cancel]
    intro t ht
    have m := j (uIoo_subset_uIcc_self ht)
    have c : clip t = t := by unfold clip; rw [max_eq_right m.1,min_eq_left m.2]
    unfold h
    rw [c]
    exact (slope _ ha _ m).1
  let e := mon (-(2*w))
  have ep : 0 < e := mon_pos _
  have ev : ExactPrice (-(2*w)) e := .mon _
  have stairs (a) : Stair e (G a) := by
    by_cases ha : a ∈ U
    · refine ⟨ep,gl.comp (.pair (.const a) .id) (fun _ _ => ⟨ha,trivial⟩), fun x => ?_⟩
      unfold G
      simp only [ite_eq_left ha]
      refine ⟨h a x, ?_, ?_, ?_⟩
      · unfold h; zprice +sign [ep,ev,w0,(slope a ha _ (cp x)).2]
      · unfold h; zprice +sign [ep,ev,w0,(slope a ha _ (cp x)).2]
      · exact ((hasDifZ_primitive (hl' ha) (subset_univ _) .univ).add (.const _)).congr_value
          (add_zero _)
    · unfold G
      simp only [ite_eq_right ha]
      have l : e⁻¹ ≤ 1 ∧ 1 ≤ e := by zprice +sign [ep,ev,w0]
      exact ⟨ep,.id,fun _ => ⟨_,l.1,l.2,.id⟩⟩
  choose r root using fun a => (stairs a).root
  refine ⟨r, ?_, fun a ha => ?_⟩
  · obtain ⟨F,L⟩ := gl
    obtain ⟨E,he⟩ := exists_reads e
    exact ⟨fun a => Stair.seek E (fun x => F (a,x)), fun a p A ra =>
      (stairs a).reads_seek (root a) he (F:=fun x => F (A,x)) (fun x _ _ rx =>
        L (a:=(a,x)) ⟨p,trivial⟩ (ra.pair rx))⟩
  obtain ⟨x,m,fx⟩ := intermediate_valueZ (f:=f a)
    (fl.comp (.pair (.const a) .id) (fun _ ht =>
      ⟨ha, sub (by rwa [uIcc_of_le (by karith [bp] : -B ≤ B)] at ht)⟩))
    (mem_uIcc.mpr (.inl (sign a ha)))
  rw [uIcc_of_le (by karith [bp] : -B ≤ B)] at m
  have : x = r a := (stairs a).inj (by rw [ge ha (sub m),fx,root])
  subst x
  refine ⟨m, fx, ?_⟩
  rw [show 16*w = 8*(2*w) by ring]
  refine stairFair stairs root ev.price (by zprice +sign [bu,w0,m.1,m.2]) ?_
  apply FairZ.mono _ (by linarith : w ≤ 2*w)
  refine (fair a ha _ m).congr ?_
  rintro ⟨b,x⟩ h
  have hd := mem_disc.mp h
  have k : High w (x-r a) := hd.snd
  have j : -B ≤ x-r a ∧ x-r a ≤ B := by zprice +sign [bl,bp,k]
  exact (ge (stable a ha hd.fst) ⟨by karith [m.1,j.1], by karith [m.2,j.2]⟩).symm

end

variable [TransferTheory] [FilterTheory]

/-! ## Shifted well and center -/

def pitch := {i : K | Price (40*α) (i-1)}
abbrev radial := m.wellDomain

variable {i x y : K}

theorem pitch_w (h : i ∈ pitch) : Warm i := by
  have d : High 0 (i-1) := Price.high h (by linarith [ap])
  rw [← sub_add_cancel i 1]
  exact ⟨_,by norm_num,d.shadows.add .one⟩

theorem pitch_disc (h : i ∈ pitch) {v} (l : 40*α ≤ v) : disc v i ⊆ pitch :=
  fun _ d => ((mem_disc.mp d).mono l).price.sub_trans h

theorem r_lim (h : Limited x) : x ∈ radial := h.price.mono (by linarith [ap])

theorem r_disc (h : x ∈ radial) {v} (l : 0 ≤ v) : disc v x ⊆ radial := by
  change Price (-(70*α)) x at h
  intro y d; change Price (-(70*α)) y; zprice [h,mem_disc.mp d,l,ap]

theorem r_seg (h : x ∈ radial) (k : y ∈ radial) : uIcc x y ⊆ radial := by
  change Price (-(70*α)) (_ : K) at h k
  intro z m
  change Price (-(70*α)) z
  rcases mem_uIcc.mp m with l|l <;> zprice +sign [h,k,l.1,l.2]

theorem Wfair (h : x ∈ radial) : FairZ (70*α) x m.W :=
  have a : 0 ≤ 70*α := by linarith [ap]
  ⟨a,(ms.hol x h).mono (disc_anti a),fun _ d =>
    Wprice (r_disc h a d) (r_disc h a d) (neg_nonpos.mpr a)⟩

theorem W'fair (h : x ∈ radial) : FairZ (2*(70*α)) x m.W' := (Wfair h).dif .one

theorem lifts_diff {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {f : A → K} {s : Set A} {r} (l : LiftsOn f s)
    (h : ∀ a ∈ s, disc r a ⊆ s ∧ Hol f (disc r a)) (v : A) :
    LiftsOn (fun a => difZ f a v) s :=
  (l.difZ_local h).comp (f:=fun a => (a,v)) (.pair .id (.const v)) (fun _ m => ⟨m,trivial⟩)

theorem W'lift : LiftsOn m.W' radial :=
  lifts_diff ms.lifts (fun _ h => ⟨r_disc h le_rfl, ms.hol _ h⟩) 1

theorem W''lift : LiftsOn m.W'' radial :=
  lifts_diff W'lift (fun _ h => ⟨r_disc h (W'fair h).nonneg,(W'fair h).hol⟩) 1

def U (i x : K) := m.W x + (i^2-1)*coeff x/(2*τ^2)
def tail (i x : K) := (i^2-1)*m.a/m.R x^3
def V (i x : K) := m.W' x - tail i x
def Z (i x : K) := m.W'' x + 3*τ^2*tail i x/m.R x

theorem well_lift :
    LiftsOn (uncurry U) (pitch ×ˢ radial) ∧
    LiftsOn (uncurry V) (pitch ×ˢ radial) ∧
    LiftsOn (uncurry Z) (pitch ×ˢ radial) := by
  have r : LiftsOn (fun z => m.R z.2) (pitch ×ˢ radial) := by unfold Model.R; zmove
  have t : LiftsOn (uncurry tail) (pitch ×ˢ radial) := by
    unfold uncurry tail
    zmove [r]; exact fun _ h => pow_ne_zero _ (Rw h.2).nz
  refine ⟨?_,(W'lift.comp (.snd .id) (fun _ h => h.2)).sub t,?_⟩
  · unfold uncurry U coeff; zmove [ms.lifts,r]
    · exact fun _ h => h.2
    · exact fun _ h => pow_ne_zero _ (Rw h.2).nz
  · unfold uncurry Z; zmove [t,W''lift,r]
    · exact fun _ h => h.2
    · exact fun _ h => (Rw h.2).nz

theorem well_idfair (p : i ∈ pitch) (h : x ∈ radial) :
    FairZ (70*α) (i,x) (fun z => z) :=
  FairZ.id (by linarith [ap]) (.pair (by zprice [(pitch_w p).unit,ap]) h)

theorem Rfair (h : x ∈ radial) : FairZ (100*α) x m.R :=
  ((FairZ.const₀ ms.mid.price).plus ((FairZ.const₀
    (show Price 0 (τ^2) by zprice [τval,ap])).mul
      (FairZ.id (p:=70*α) (by linarith [ap]) h))).mono (by linarith [ap])

theorem coeff_fair (h : x ∈ radial) : FairZ (1000*α) x coeff :=
  ((FairZ.const₀ aw.unit.price).div ((Rfair h).pow 2) ((Rw h).pow 2).unit.low).mono
    (by push_cast; linarith [ap])

theorem well_fair (p : i ∈ pitch) (h : x ∈ radial) :
    FairZ (10^4*α) (i,x) (uncurry U) ∧ FairZ (10^4*α) (i,x) (uncurry V) ∧
    FairZ (10^4*α) (i,x) (uncurry Z) := by
  have l := well_idfair p h
  have d := (l.fst.pow 2).minus FairZ.one
  have a := l.snd.thenZ (Rfair h)
  have b := l.snd.thenZ (coeff_fair h)
  have t := (d.mul (.const₀ aw.unit.price)).div (a.pow 3) ((Rw h).pow 3).unit.low
  have k : ExactPrice (200*α) (2*τ^2) := by zprice [τval]
  have g : Price 0 (2*τ^2) := by zprice [k,ap]
  have r : Price 0 (3*τ^2) := by zprice [τval,ap]
  refine ⟨((l.snd.thenZ (Wfair h)).plus ((d.mul b).div (.const₀ g) k.low)).mono ?_,
    ((l.snd.thenZ (W'fair h)).minus t).mono ?_,
    ((l.snd.thenZ ((W'fair h).dif .one)).plus (((FairZ.const₀ r).mul t).div a
      (Rw h).unit.low)).mono ?_⟩ <;> push_cast <;> linarith [ap]

theorem V_dif (i : K) (h : x ∈ radial) : HasDifZ (V i) x 1 (Z i x) := by
  have r : HasDifZ m.R x 1 (τ^2) :=
    ((HasDifZ.const m.mid).add ((HasDifZ.const (τ^2)).mul .id)).congr_value (by simp)
  have w : HasDifZ m.W' x 1 (m.W'' x) := (W'fair h).holAt.hasDifZ 1
  have n := (Rw h).nz
  refine (w.sub ((HasDifZ.const ((i^2-1)*m.a)).div (r.pow 3)
    (pow_ne_zero _ n))).congr_value ?_
  unfold Z tail
  norm_num
  kring [n]

variable {A : Type} [Add A] [SMul K A] {z v : A}

theorem dif_chain {f : A → K} {g : K → K} {a b : K}
    (l : HasDifZ f z v a) (k : HasDifZ g (f z) 1 b) :
    HasDifZ (fun t => g (f t)) z v (a*b) := by
  have h : LimZ (puncturedZ (0:K)) (fun t => f (z+t • v) - f z) 0 := by
    simpa using l.limZ_value.sub (.const (f z))
  rw [hasDifZ_iff_limZ] at l ⊢
  apply (l.mul (k.limZ_slopeZ.comp h.tendsto)).congr
  refine Filter.Eventually.of_forall fun t => ?_
  have d := smul_slopeZ g (f z) 1 (f (z+t • v) - f z)
  simp only [smul_eq_mul,mul_one,add_sub_cancel] at d ⊢
  rw [mul_assoc,d]

theorem U_dif {i x : A → K} {p q}
    (l : HasDifZ i z v p) (k : HasDifZ x z v q) (h : x z ∈ radial) :
    HasDifZ (fun t => U (i t) (x t)) z v (q * V (i z) (x z) +
      p * (coeff (x z)*i z)/τ^2) := by
  have d : HasDifZ (fun t => m.R (x t)) z v (τ^2*q) :=
    ((HasDifZ.const m.mid).add ((HasDifZ.const (τ^2)).mul k)).congr_value (by simp)
  have n := (Rw h).nz
  have c := (HasDifZ.const m.a).div (d.pow 2) (pow_ne_zero _ n)
  have u : HasDifZ m.W (x z) 1 (m.W' (x z)) := (Wfair h).holAt.hasDifZ _
  refine ((dif_chain k u).add ((((l.pow 2).sub (.const 1)).mul c).div (.const (2*τ^2))
    (mul_ne_zero two_ne_zero (pow_ne_zero _ τp.ne')))).congr_value ?_
  unfold V coeff tail
  norm_num
  kring [n,τp.ne']

theorem Ud (i : K) (h : x ∈ radial) : HasDifZ (U i) x 1 (V i x) :=
  (U_dif (.const _) .id h).congr_value (by simp)

theorem tail_small (p : i ∈ pitch) (h : x ∈ radial) : High 0 (tail i x) := by
  have b := (pitch_w p).unit
  change Price (40*α) (i-1) at p
  unfold tail
  rw [show i^2-1 = (i-1)*(i+1) by kring]
  zprice [b,p,(Rw h).unit,ap,aw.unit]

theorem Warm.add_small (h : Warm x) (e : High 0 y) : Warm (x+y) :=
  let ⟨_,p,l⟩ := h
  ⟨_,by simpa, l.add e.shadows⟩

theorem Zw (p : i ∈ pitch) (l : Limited x) : Warm (Z i x) := by
  have h := r_lim l
  obtain ⟨_,s⟩ := l
  obtain ⟨_,_,k⟩ := ms.limits
  have w : Warm (m.W'' x) := ⟨_,k.convex _,(k.reads s).2.2⟩
  refine w.add_small ?_
  zprice [τval,tail_small p h,(Rw h).unit,ap]

theorem V_far : ∃ B, Warm B ∧ ∀ i ∈ pitch, ∀ x ∈ radial,
    (B ≤ x → Warm (V i x)) ∧ (x ≤ -B → Warm (-V i x)) := by
  obtain ⟨b,p,t⟩ := ms.tails
  have w : Warm (K.real b) := ⟨_,p,.real _⟩
  refine ⟨_,w,fun i l x h => ?_⟩
  obtain ⟨a,r,s⟩ := t x h
  have lim := Limited.of_bound a
  constructor
  · intro e
    rw [V,sub_eq_add_neg]
    exact (w.inv.mono (r e) lim).add_small (tail_small l h).neg
  · intro e
    rw [show -V i x = -(m.W' x) + tail i x by unfold V; kring]
    exact (w.inv.mono (by karith [s e]) lim.neg).add_small (tail_small l h)

def Centered (C : K → K) : Prop :=
  LiftsOn C pitch ∧ ∀ i ∈ pitch, Limited (C i) ∧ V i (C i) = 0 ∧ FairZ (10^6*α) i C

theorem ic_lim (h : Limited x) (k : y ∈ Icc (-x) x) : Limited y :=
  h.of_abs_le ((abs_le.mpr k).trans (le_abs_self _))

theorem center_exists : ∃ C, Centered C := by
  obtain ⟨B,w,t⟩ := V_far
  have l := (Warm.two.mul w).lim
  have sub : pitch ×ˢ Icc (-(2*B)) (2*B) ⊆ pitch ×ˢ radial :=
    fun _ h => ⟨h.1,r_lim (ic_lim l h.2)⟩
  obtain ⟨C,lc,hc⟩ := local_invert pitch V Z B (10^4*α) (by linarith [ap]) w.pos
    (by zprice [w.unit,ap]) (by zprice [w.unit,ap])
    (fun _ h => pitch_disc h (by linarith [ap]))
    (well_lift.2.1.mono sub) (well_lift.2.2.mono sub)
    (fun i p _ k =>
      have a := Zw p (ic_lim l k)
      ⟨V_dif i (r_lim (ic_lim l k)),a.pos,by zprice [a.unit,ap]⟩)
    (fun i p => ⟨neg_nonneg.mp ((t i p _ (r_lim w.lim.neg)).2 le_rfl).pos.le,
      ((t i p _ (r_lim w.lim)).1 le_rfl).pos.le⟩)
    (fun _ p _ k => (well_fair p (r_lim (ic_lim w.lim k))).2.1)
  exact ⟨C,lc,fun i p => ⟨ic_lim w.lim (hc i p).1,(hc i p).2.1,
    (hc i p).2.2.mono (by linarith [ap])⟩⟩

def C := center_exists.choose
theorem centered : Centered C := center_exists.choose_spec
theorem Clim (p : i ∈ pitch) : Limited (C i) := (centered.2 i p).1
theorem Cr (p : i ∈ pitch) : C i ∈ radial := r_lim (Clim p)

theorem Cv (p : i ∈ pitch) : V i (C i) = 0 := (centered.2 i p).2.1
theorem Cfair (p : i ∈ pitch) : FairZ (10^6*α) i C := (centered.2 i p).2.2

/-! ## Comparison with a reference well -/

def floorVal (i : K) := U i (C i)
def refScale (i x : K) := K.sqrt (1+(x-C i)^2)

theorem ref_sq (i x) : refScale i x ^2 = 1+(x-C i)^2 :=
  K.sq_sqrt (add_nonneg zero_le_one (sq_nonneg _))

theorem ref_pos (i x) : 0 < refScale i x := by
  unfold refScale
  zprice +sign []

theorem ref_one (i x) : 1 ≤ refScale i x :=
  le_of_sq_le_sq (by rw [ref_sq, one_pow]; exact le_add_of_nonneg_right (sq_nonneg _))
    (ref_pos ..).le

theorem ref_low (i x) : Low 0 (refScale i x) := by zprice +sign [ref_one i x]

theorem ref_w (p : i ∈ pitch) (l : Limited x) : Warm (refScale i x) := by
  have k : Warm (1+(x-C i)^2) := Warm.one.mono (le_add_of_nonneg_right (sq_nonneg _))
    (Warm.one.lim.add ((l.sub (Clim p)).pow _))
  exact k.sqrt

theorem ref_center (i) : refScale i (C i) = 1 := by simp [refScale]

theorem umean {f d : K → K} (e : x ≠ y) (l : LiftsOn f (uIcc x y))
    (k : ∀ t ∈ uIoo x y, HasDifZ f t 1 (d t)) :
    ∃ t ∈ uIoo x y, f y - f x = d t * (y-x) := by
  rcases lt_or_gt_of_ne e with h|h
  · rw [uIcc_of_lt h] at l
    rw [uIoo_of_lt h] at k ⊢
    exact mean_valueZ h l k
  · rw [uIcc_of_gt h] at l
    rw [uIoo_of_gt h] at k ⊢
    obtain ⟨t,m,j⟩ := mean_valueZ h l k
    exact ⟨t,m,by kring [j]⟩

theorem lim_between (h : Limited x) (k : Limited y) {t} (m : t ∈ uIcc x y) :
    Limited t := by
  apply ic_lim (h.abs.add k.abs)
  rcases mem_uIcc.mp m with l|l <;> constructor <;>
    karith [l.1,l.2,le_abs_self x,le_abs_self y,neg_le_abs x,neg_le_abs y]

theorem huge (l : ¬ Limited x) (k : Limited y) (p : 0 ≤ x) : y < x := by
  by_contra! h
  exact l (ic_lim k ⟨by karith [h,p],h⟩)

theorem warm_hypot {r : K} (h : 1 ≤ x) (p : 0 < r) (k : r^2 = 1+x^2) :
    Warm (r/x) := by
  have xp := one_pos.trans_le h
  have l : 1 ≤ r/x := (le_div_iff₀ xp).2 (by
    rw [one_mul]
    exact le_of_sq_le_sq (by karith [k]) p.le)
  have u : r/x ≤ 2 := (div_le_iff₀ xp).2 (le_of_sq_le_sq (by
    rw [k,mul_pow]; nlinarith) (mul_pos two_pos xp).le)
  exact Warm.one.mono l (ic_lim Warm.two.lim ⟨by karith [l],u⟩)

theorem V_ratio (p : i ∈ pitch) (h : x ∈ radial) (e : x ≠ C i) :
    Warm (V i x * (refScale i x / (x-C i))) := by
  have c := Clim p
  by_cases l : Limited x
  · have sub := r_seg (Cr p) h
    obtain ⟨t,m,k⟩ := umean (f:=V i) (d:=Z i) (Ne.symm e)
      (well_lift.2.1.comp (f:=fun t => (i,t)) (.pair (.const i) .id)
        (fun _ ht => ⟨p,sub ht⟩))
      (fun _ ht => V_dif i (sub (uIoo_subset_uIcc_self ht)))
    rw [Cv p, sub_zero] at k
    rw [show V i x * (refScale i x / (x-C i)) = Z i t * refScale i x by
      kring [k, sub_ne_zero.mpr e]]
    exact (Zw p (lim_between c l (uIoo_subset_uIcc_self m))).mul (ref_w p l)
  obtain ⟨B,w,t⟩ := V_far
  rcases le_total 0 x with g|g
  · exact ((t i p x h).1 (huge l w.lim g).le).mul
      (warm_hypot (by karith [huge l (c.add Warm.one.lim) g]) (ref_pos i x) (ref_sq i x))
  · have b : ¬ Limited (-x) := fun k => l (by simpa using k.neg)
    have hv := (t i p x h).2 (by karith [huge b w.lim (neg_nonneg.mpr g)])
    have k : 1 ≤ -(x-C i) := by karith [huge b (Warm.one.lim.sub c) (neg_nonneg.mpr g)]
    simpa only [div_neg,neg_mul_neg] using hv.mul
      (warm_hypot k (ref_pos i x) (by rw [neg_sq,ref_sq]))

theorem U_compare (p : i ∈ pitch) (h : x ∈ radial) :
    ∃ w, Warm w ∧ U i x - floorVal i = w * (refScale i x - 1) := by
  by_cases e : x = C i
  · exact ⟨1, Warm.one, by simp [e,floorVal,ref_center]⟩
  have sub := r_seg (Cr p) h
  let A := refScale i x - 1
  let B := U i x - floorVal i
  let f t := A*U i t - B*refScale i t
  let d t := A*V i t - B*((t-C i)/refScale i t)
  have l : LiftsOn f (uIcc (C i) x) :=
    ((LiftsOn.const A).mul (well_lift.1.comp (f:=fun t => (i,t)) (.pair (.const i) .id)
      (fun _ ht => ⟨p,sub ht⟩))).sub ((LiftsOn.const B).mul
        (((LiftsOn.const 1).add ((LiftsOn.id.sub (.const (C i))).pow 2)).sqrt))
  have k (t) (m : t ∈ uIoo (C i) x) : HasDifZ f t 1 (d t) := by
    have r : HasDifZ (refScale i) t 1 ((t-C i)/refScale i t) := by
      refine (((HasDifZ.const 1).add ((HasDifZ.id.sub (.const (C i))).pow 2)).sqrt
        (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))).congr_value ?_
      unfold refScale; norm_num; ring
    refine (((HasDifZ.const A).mul (Ud i (sub (uIoo_subset_uIcc_self m)))).sub
      ((HasDifZ.const B).mul r)).congr_value ?_
    simp [d]
  obtain ⟨t,m,g⟩ := umean (Ne.symm e) l k
  have j : f x - f (C i) = 0 := by
    unfold f A B floorVal; rw [ref_center]; kring
  have q := (mul_eq_zero.mp (g.symm.trans j)).resolve_right (sub_ne_zero.mpr e)
  have n : t ≠ C i := by rintro rfl; simp at m
  refine ⟨_,V_ratio p (sub (uIoo_subset_uIcc_self m)) n,?_⟩
  change B = _ * A
  unfold d at q
  kring [q,sub_ne_zero.mpr n,(ref_pos i t).ne']

/-! ## Divided difference -/

def path (i x t : K) := C i + t*(x-C i)
def fill (a : K × K) (t : K) := 2*(1-t)*Z a.1 (path a.1 a.2 t)
def rho (i x : K) := integralZ unitZ (fill (i,x))

theorem path_r (p : i ∈ pitch) (h : x ∈ radial) {t} (k : t ∈ unitZ.set) :
    path i x t ∈ radial := by
  change Price (-(70*α)) x at h
  change Price (-(70*α)) (C i + t*(x-C i))
  zprice [h,(Clim p).price,price_unit k,ap]

theorem fill_lift : LiftsOn (uncurry fill) ((pitch ×ˢ radial) ×ˢ unitZ.set) := by
  let T := (pitch ×ˢ radial) ×ˢ (unitZ : MeasureZ K).set
  have l : LiftsOn (fun y => C y.1.1) T :=
    centered.1.comp (.fst (.fst .id)) (fun _ h => h.1.1)
  have k : LiftsOn (fun y => path y.1.1 y.1.2 y.2) T :=
    l.add ((LiftsOn.id.snd).mul ((LiftsOn.id.fst.snd).sub l))
  have z := well_lift.2.2.comp (.pair (.fst (.fst .id)) k)
    (fun _ h => ⟨h.1.1,path_r h.1.1 h.1.2 h.2⟩)
  simp only [uncurry] at z
  unfold uncurry fill
  exact ((LiftsOn.const 2).mul ((LiftsOn.const 1).sub (.snd .id))).mul z

theorem fill_slice {y} (h : y ∈ pitch ×ˢ radial) :
    LiftsOn (fill y) unitZ.set :=
  fill_lift.comp (.pair (.const y) .id) (fun _ k => ⟨h,k⟩)

theorem rho_lift : LiftsOn (uncurry rho) (pitch ×ˢ radial) :=
  fill_lift.integralZ_finite

theorem tray_disc (p : i ∈ pitch) (h : x ∈ radial) {v} (k : 40*α ≤ v) :
    disc v (i,x) ⊆ pitch ×ˢ radial :=
  fun _ d => ⟨pitch_disc p k (mem_disc.mp d).fst,
    r_disc h (by linarith [ap]) (mem_disc.mp d).snd⟩

theorem rho_fair (p : i ∈ pitch) (h : x ∈ radial) :
    FairZ (10^8*α) (i,x) (uncurry rho) := by
  have f (t) (k : t ∈ unitZ.set) : FairZ (10^8*α) (i,x) (fun y => fill y t) := by
    have a := well_idfair p h
    have c := a.fst.thenZ (Cfair p)
    have r := c.plus ((FairZ.const₀ (price_unit k)).mul (a.snd.minus c))
    have z := (a.fst.zipZ r).thenZ (well_fair p (path_r p h k)).2.2
    simp only [uncurry] at z
    unfold fill path
    have l : Price 0 (2*(1-t)) := by zprice [price_unit k]
    exact ((FairZ.const₀ l).mul z).mono (by linarith [ap])
  have l := tray_disc p h (by linarith [ap] : 40*α ≤ 10^8*α)
  refine ⟨by linarith [ap], hol_integralZ (f:=fill) (fun t k => (f t k).hol)
    (fun _ d => (fill_slice (l d)).integrableZ),fun _ d => ?_⟩
  exact (price_integralZ_finite (p:=0) (by rw [unitZ_mass]; exact .one)
    (fill_slice (l d)) (fun t k => (f t k).bound _ d)).mono (by simp)

theorem unit_ftc {f d : K → K} (l : LiftsOn f unitZ.set) (k : LiftsOn d unitZ.set)
    (h : ∀ t ∈ unitZ.set, HasDifZ f t 1 (d t)) :
    integralZ unitZ d = f 1 - f 0 := by
  have e : (unitZ : MeasureZ K).set = uIcc 0 1 := by
    rw [unitZ_set_k, uIcc_of_le zero_le_one]
  rw [e] at l k h
  exact integralZ_eq_sub l k (fun _ m => h _ (uIoo_subset_uIcc_self m))

theorem rho_C (i) : rho i (C i) = Z i (C i) := by
  let w := Z i (C i)
  have h : integralZ unitZ (fun t : K => 2*(1-t)*w) =
      (-((1-1)^2*w)) - (-((1-0)^2*w)) := by
    refine unit_ftc (f:=fun t => -((1-t)^2*w)) (by zmove) (by zmove) (fun t _ => ?_)
    refine ((((HasDifZ.const 1).sub .id).pow 2).mul (.const w)).neg.congr_value ?_
    norm_num
  unfold rho fill path
  simpa [w] using h

theorem rho_sq (p : i ∈ pitch) (h : x ∈ radial) :
    rho i x * (x-C i)^2 = 2*(U i x - floorVal i) := by
  let r := x-C i
  let g t := 2*(U i (path i x t)+(1-t)*r*V i (path i x t))
  have l : LiftsOn (fun t => (i,path i x t)) unitZ.set := by unfold path; zmove
  have k : MapsTo (fun t => (i,path i x t)) unitZ.set (pitch ×ˢ radial) :=
    fun _ d => ⟨p,path_r p h d⟩
  have u := well_lift.1.comp l k
  have v := well_lift.2.1.comp l k
  simp only [uncurry] at u v
  have gl : LiftsOn g unitZ.set :=
    (LiftsOn.const 2).mul (u.add ((((LiftsOn.const 1).sub .id).mul (.const r)).mul v))
  rw [rho,← integralZ_mul_const,unit_ftc gl
    ((fill_slice ⟨p,h⟩).mul (.const _))]
  · simp [g,path,Cv p,floorVal,mul_sub]
  intro t d
  have s : HasDifZ (path i x) t 1 r :=
    ((HasDifZ.const (C i)).add (HasDifZ.id.mul (.const r))).congr_value (by simp)
  have j := path_r p h d
  have b := dif_chain s (Ud i j)
  have c := dif_chain s (V_dif i j)
  refine ((HasDifZ.const 2).mul (b.add ((((HasDifZ.const 1).sub .id).mul
    (.const r)).mul c))).congr_value ?_
  simp only [fill,r]
  kring

theorem rho_ratio (p : i ∈ pitch) (h : x ∈ radial) :
    Warm (rho i x * (refScale i x+1)) := by
  by_cases e : x = C i
  · rw [e,ref_center,rho_C]
    exact (Zw p (Clim p)).mul (Warm.one.add .one)
  obtain ⟨w,l,k⟩ := U_compare p h
  rw [show rho i x * (refScale i x+1) = 2*w by
    kring [rho_sq p h,k,ref_sq i x,sub_ne_zero.mpr e]]
  exact Warm.two.mul l

theorem rho_pos (p : i ∈ pitch) (h : x ∈ radial) : 0 < rho i x := by
  zprice +sign [(rho_ratio p h).pos,ref_pos i x]

theorem ref_price (p : i ∈ pitch) (h : x ∈ radial) : Price (-(70*α)) (refScale i x) := by
  change Price (-(70*α)) x at h
  zprice [ref_sq i x,h,(Clim p).price,ap]

theorem rho_low (p : i ∈ pitch) (h : x ∈ radial) : Low (70*α) (rho i x) := by
  zprice [(rho_ratio p h).unit, ref_price p h,ap]

/-! ## Oscillator coordinate -/

def Y (i x : K) := (x-C i)*(rho i x).sqrt
def Y' (i x : K) := difZ (uncurry Y) (i,x) (0,1)

theorem Ylift : LiftsOn (uncurry Y) (pitch ×ˢ radial) := by
  have r := rho_lift.sqrt
  simp only [uncurry] at r
  unfold uncurry Y
  exact (LiftsOn.id.snd.sub (centered.1.comp (.fst .id) (fun _ h => h.1))).mul r

theorem Yfair (p : i ∈ pitch) (h : x ∈ radial) :
    FairZ (10^9*α) (i,x) (uncurry Y) := by
  have a := well_idfair p h
  have r := (rho_fair p h).sqrt (rho_low p h)
  simp only [uncurry] at r
  unfold uncurry Y
  exact ((a.snd.minus (a.fst.thenZ (Cfair p))).mul r).mono (by linarith [ap])

theorem Y'lift : LiftsOn (uncurry Y') (pitch ×ˢ radial) := by
  change LiftsOn (fun z => difZ (uncurry Y) z (0,1)) (pitch ×ˢ radial)
  exact lifts_diff Ylift (r:=10^9*α) (fun ⟨_,_⟩ h =>
    ⟨tray_disc h.1 h.2 (by linarith [ap]),(Yfair h.1 h.2).hol⟩) _

theorem Y'fair (p : i ∈ pitch) (h : x ∈ radial) :
    FairZ (2*(10^9*α)) (i,x) (uncurry Y') :=
  (Yfair p h).dif (v:=(0,1)) (.pair .zero .one)

theorem Yd (p : i ∈ pitch) (h : x ∈ radial) : HasDifZ (Y i) x 1 (Y' i x) :=
  ((HasDifZ.const i).pair .id).comp (g:=uncurry Y) (Yfair p h).holAt

theorem Y'_C (p : i ∈ pitch) : Y' i (C i) = (rho i (C i)).sqrt := by
  have h := Cr p
  have d := (((HasDifZ.const i).pair (HasDifZ.id (x:=C i) (v:=1))).comp
    (g:=uncurry rho) (rho_fair p h).holAt).sqrt (rho_pos p h)
  have e := (Yd p h).uniq ((HasDifZ.id.sub (.const (C i))).mul d)
  simpa only [uncurry,sub_zero,one_mul,sub_self,zero_mul,add_zero] using e

theorem Y_sq (p : i ∈ pitch) (h : x ∈ radial) :
    Y i x ^ 2 = 2*(U i x-floorVal i) := by
  rw [Y,mul_pow,K.sq_sqrt (rho_pos p h).le,mul_comm,rho_sq p h]

theorem Y'_eq (p : i ∈ pitch) (h : x ∈ radial) : Y i x * Y' i x = V i x := by
  have k := ((Yd p h).pow 2).congr (g:=fun t => 2*(U i t - floorVal i)) ?_
  · have d := k.uniq ((HasDifZ.const 2).mul ((Ud i h).sub (.const _)))
    norm_num at d
    kring [d]
  · exact Filter.mem_of_superset (disc_mem_nhdsZ 0) fun _ d => Y_sq p (r_disc h le_rfl d)

theorem Y'_ratio (p : i ∈ pitch) (h : x ∈ radial) :
    Warm (Y' i x * (rho i x).sqrt * refScale i x) := by
  by_cases e : x = C i
  · rw [e,Y'_C p,ref_center,mul_one, ← sq,K.sq_sqrt (rho_pos p (Cr p)).le,rho_C]
    exact Zw p (Clim p)
  have k := V_ratio p h e
  rw [← Y'_eq p h,Y] at k
  exact (show (x-C i) * (rho i x).sqrt * Y' i x * (refScale i x / (x-C i)) =
    Y' i x * (rho i x).sqrt * refScale i x by kring [sub_ne_zero.mpr e]) ▸ k

theorem Y'_pos (p : i ∈ pitch) (h : x ∈ radial) : 0 < Y' i x := by
  zprice +sign [(Y'_ratio p h).pos,ref_pos i x,rho_pos p h]

theorem Y_est (p : i ∈ pitch) (h : x ∈ radial) {u : ℝ} (l : 0 ≤ u)
    (b : Price (-(2*u)) x) :
    Price (-u) (Y i x) ∧ Price 0 (Y' i x) ∧ Low u (Y' i x) := by
  obtain ⟨w,a,k⟩ := U_compare p h
  have r : Price (-(2*u)) (refScale i x) := by zprice [ref_sq i x,b,(Clim p).price,l]
  constructor
  · zprice [r,k,a.unit,Y_sq p h,l]
  · zprice +sign [r,ref_one i x,rho_pos p h,(rho_ratio p h).unit,(Y'_ratio p h).unit,l]

theorem Y_rev (p : i ∈ pitch) (h : x ∈ radial) {u : ℝ} (l : 0 ≤ u)
    (b : Price (-u) (Y i x)) : Price (-(2*u)) x := by
  obtain ⟨w,a,k⟩ := U_compare p h
  have r : Price (-(2*u)) (refScale i x) := by zprice [k,a.unit,l,b,Y_sq p h]
  zprice [r,ref_sq i x,(Clim p).price,l]

theorem lim_sq (h : Limited (x^2)) : Limited x := by
  apply ic_lim (Warm.one.lim.add h)
  constructor <;> nlinarith [sq_nonneg (x+1),sq_nonneg (x-1)]

theorem Y_rev_lim (p : i ∈ pitch) (h : x ∈ radial) (l : Limited (Y i x)) : Limited x := by
  obtain ⟨w,a,k⟩ := U_compare p h
  have r : Limited (refScale i x) := by
    rw [show refScale i x = Y i x ^ 2 * (2*w)⁻¹ + 1 by kring [k,a.nz,Y_sq p h]]
    exact ((l.pow _).mul (Warm.two.mul a).inv.lim).add Warm.one.lim
  rw [← sub_add_cancel x (C i)]
  have k' := (r.pow 2).sub Warm.one.lim
  rw [ref_sq,add_sub_cancel_left] at k'
  exact (lim_sq k').add (Clim p)

theorem Y_inj (p : i ∈ pitch) : Set.InjOn (Y i) radial := by
  intro x h y k e
  by_contra d
  have sub := r_seg h k
  obtain ⟨t,m,j⟩ := umean (f:=Y i) (d:=Y' i) d
    (Ylift.comp (f:=fun x => (i,x)) (.pair (.const i) .id) (fun _ a => ⟨p,sub a⟩))
    (fun _ a => Yd p (sub (uIoo_subset_uIcc_self a)))
  rw [e,sub_self] at j
  exact mul_ne_zero (Y'_pos p (sub (uIoo_subset_uIcc_self m))).ne'
    (sub_ne_zero.mpr (Ne.symm d)) j.symm

/-! ## Inversion -/

def osc := {y : K | Price (-(20*α)) y}

def Inverse (X : K × K → K) : Prop :=
  LiftsOn X (pitch ×ˢ osc) ∧ ∀ i ∈ pitch, ∀ y ∈ osc,
    X (i,y) ∈ radial ∧ Y i (X (i,y)) = y ∧ FairZ (10^14*α) (i,y) X

theorem osc_disc (h : y ∈ osc) {v} (l : 0 ≤ v) : disc v y ⊆ osc := by
  change Price (-(20*α)) y at h
  intro x d; change Price (-(20*α)) x; zprice [h,mem_disc.mp d,l,ap]

theorem osc_sign (p : i ∈ pitch) (k : y ∈ osc) (x₀ : K)
    (b : ExactPrice (-(60*α)) x₀) :
    (0 < x₀ → y ≤ Y i x₀) ∧ (x₀ < 0 → Y i x₀ ≤ y) := by
  have h : x₀ ∈ radial := b.price.mono (by linarith [ap])
  have j : Low (-(25*α)) (Y i x₀) := by
    by_contra e
    have l := Y_rev p h (by linarith [ap] : 0 ≤ 25*α) (by zprice [e])
    zprice [l,b,ap]
  change Price (-(20*α)) y at k
  constructor <;> intro e <;> unfold Y at j ⊢ <;>
    zprice +sign [e,b,(Clim p).price,rho_pos p h,j,k,ap]

theorem inverse_exists : ∃ X, Inverse X := by
  let b := mon (-(60*α))
  have bp : 0 < b := mon_pos _
  have bv : ExactPrice (-(60*α)) b := .mon _
  let T := (pitch ×ˢ osc) ×ˢ Icc (-(2*b)) (2*b)
  have sub : Icc (-(2*b)) (2*b) ⊆ radial := by
    intro x h; change Price (-(70*α)) x; zprice +sign [h.1,h.2,bv,ap]
  have sub' : Icc (-b) b ⊆ radial := by
    intro x h; change Price (-(70*α)) x; zprice +sign [h.1,h.2,bv,ap]
  have l : LiftsOn (fun z => (z.1.1,z.2)) T := by zmove
  have k : MapsTo (fun z => (z.1.1,z.2)) T (pitch ×ˢ radial) :=
    fun _ h => ⟨h.1.1,sub h.2⟩
  refine Exists.elim (local_invert (pitch ×ˢ osc) (fun a x => Y a.1 x - a.2)
    (fun a x => Y' a.1 x) b (10^12*α) (by linarith [ap]) bp (by zprice [bv,ap])
    (by zprice [bv,ap]) (fun _ h _ d =>
      ⟨pitch_disc h.1 (by linarith [ap]) (mem_disc.mp d).fst,
       osc_disc h.2 (by linarith [ap]) (mem_disc.mp d).snd⟩)
    (by
      have z := Ylift.comp l k
      simp only [uncurry] at z ⊢
      exact z.sub (.snd (.fst .id)))
    (by
      have z := Y'lift.comp l k
      simp only [uncurry] at z ⊢
      exact z) ?_ ?_ ?_) ?_
  rotate_right
  · rintro X ⟨lx,kx⟩
    refine ⟨X,lx,fun i p y h => ?_⟩
    obtain ⟨r,e,u⟩ := kx (i,y) ⟨p,h⟩
    exact ⟨sub' r,sub_eq_zero.mp e,u.mono (by linarith [ap])⟩
  · rintro ⟨i,y⟩ ⟨p,_⟩ x h
    have g := sub h
    obtain ⟨_,u,v⟩ := Y_est p g (by linarith [ap] : 0 ≤ 35*α) (by
      rw [show 2*(35*α) = 70*α by ring]; exact g)
    exact ⟨((Yd p g).sub (.const _)).congr_value (sub_zero _),
      Y'_pos p g,u.mono (by linarith [ap]),v.mono (by linarith [ap])⟩
  · exact fun _ h => ⟨sub_nonpos.mpr ((osc_sign h.1 h.2 _ bv.neg).2 (neg_lt_zero.mpr bp)),
      sub_nonneg.mpr ((osc_sign h.1 h.2 _ bv).1 bp)⟩
  · rintro ⟨i,y⟩ ⟨p,q⟩ x h
    have g := sub' h
    change Price (-(20*α)) y at q
    have a := FairZ.id (x:=((i,y),x)) (by linarith [ap] : 0 ≤ 70*α)
      (.pair (.pair ((pitch_w p).unit.price.mono (by linarith [ap])) (by zprice [q,ap])) g)
    have f := (a.fst.fst.pair a.snd).thenZ (Yfair p g)
    simp only [uncurry] at f ⊢
    exact (f.minus a.fst.snd).mono (by linarith [ap])

def X := inverse_exists.choose
theorem invX : Inverse X := inverse_exists.choose_spec
theorem Xr (p : i ∈ pitch) (k : y ∈ osc) : X (i,y) ∈ radial := (invX.2 i p y k).1
theorem YX (p : i ∈ pitch) (k : y ∈ osc) : Y i (X (i,y)) = y := (invX.2 i p y k).2.1
theorem XY (p : i ∈ pitch) (h : x ∈ radial) (k : Y i x ∈ osc) : X (i,Y i x) = x :=
  Y_inj p (Xr p k) h (YX p k)

theorem Xfair (p : i ∈ pitch) (k : y ∈ osc) : FairZ (10^14*α) (i,y) X :=
  (invX.2 i p y k).2.2

def density (z : K × K) := (Y' z.1 (X z))⁻¹

theorem Xd (p : i ∈ pitch) (k : y ∈ osc) :
    HasDifZ (fun t => X (i,t)) y 1 (density (i,y)) := by
  have d := ((HasDifZ.const i).pair (HasDifZ.id (x:=y) (v:=1))).comp
    (g:=X) (Xfair p k).holAt
  have e := (dif_chain d (Yd p (Xr p k))).congr (g:=fun t => t)
    (Filter.mem_of_superset (disc_mem_nhdsZ 0) (fun _ h => YX p (osc_disc k le_rfl h)))
  have b := e.uniq .id
  refine d.congr_value ?_
  change _ = (Y' i (X (i,y)))⁻¹
  kring [b]

theorem density_lift : LiftsOn density (pitch ×ˢ osc) := by
  have z := Y'lift.comp (.pair (.fst .id) invX.1) (fun _ h => ⟨h.1,Xr h.1 h.2⟩)
  simp only [uncurry] at z
  unfold density
  exact z.inv fun _ h => (Y'_pos h.1 (Xr h.1 h.2)).ne'

theorem X_est (p : i ∈ pitch) (k : y ∈ osc) {u : ℝ} (l : 0 ≤ u) (b : Price (-u) y) :
    Price (-(2*u)) (X (i,y)) ∧ Price (-u) (density (i,y)) ∧ Low 0 (density (i,y)) ∧
      0 < density (i,y) := by
  have a := Y_rev p (Xr p k) l (by rw [YX p k]; exact b)
  refine ⟨a,?_⟩
  simp only [density]
  zprice +sign [Y'_pos p (Xr p k), Y_est p (Xr p k) l a]

theorem density_fair (p : i ∈ pitch) (k : y ∈ osc) : FairZ (10^16*α) (i,y) density := by
  have a := FairZ.id (x:=(i,y)) (by linarith [ap] : 0 ≤ 20*α)
    (.pair (by zprice [(pitch_w p).unit,ap]) k)
  have g := (a.fst.zipZ (Xfair p k)).thenZ (Y'fair p (Xr p k))
  simp only [uncurry] at g
  obtain ⟨b,-⟩ := X_est p k (u:=20*α) (by linarith [ap]) k
  unfold density
  exact (g.inv (Y_est p (Xr p k) (by linarith [ap]) b).2.2).mono (by linarith [ap])

/-! ## Saturation and rotor -/

def bump (x : K) := (1+x).smoothTransition * (1-x).smoothTransition
def sat (v : ℝ) (x : K) := x * bump (x * mon (-v))
def pin (v : ℝ) (i : K) := 1 + sat v (i-1)

theorem bump_price (x) : Price 0 (bump x) := by unfold bump; fprice [Price.smoothTransition]

theorem bump_edge (h : bump x ≠ 0) : -1 < x ∧ x < 1 := by
  constructor
  · by_contra! e; exact h (by rw [bump,K.smoothTransition.zero_of_nonpos (by karith [e]),zero_mul])
  · by_contra! e
    have k : 1-x ≤ 0 := by karith [e]
    exact h (by rw [bump,K.smoothTransition.zero_of_nonpos k,mul_zero])

theorem bump_one (h : High 0 x) : bump x = 1 := by
  unfold bump
  have a := K.smoothTransition.one_of_small (a:=1+x) (by simpa using h.neg)
  have b := K.smoothTransition.one_of_small (a:=1-x) (by simpa)
  rw [a,b,mul_one]

theorem bump_lift : Lifts bump := by unfold bump; zmove

theorem bump_hol (x) : Hol bump (disc 0 x) := by
  unfold bump
  exact ((hol_smoothTransition (1+x)).comp ((Hol.const 1).add .id) (fun _ d =>
    mem_disc.mpr (by simpa using mem_disc.mp d))).mul
      ((hol_smoothTransition (1-x)).comp ((Hol.const 1).sub .id) (fun _ d =>
        mem_disc.mpr (by simpa using (mem_disc.mp d).sub_symm)))

theorem sat_id {w} (h : High w x) : sat w x = x := by
  rw [sat,bump_one (by zprice [h]),mul_one]

theorem sat_price (w x) : Price w (sat w x) := by
  unfold sat
  by_cases h : bump (x*mon (-w)) = 0
  · rw [h,mul_zero]; exact .zero
  zprice +sign [bump_edge h,bump_price (x*mon (-w))]

theorem sat_lift (w) : Lifts (sat w) :=
  LiftsOn.id.mul (bump_lift.comp (LiftsOn.id.mul (.const (mon (-w)))) (fun _ _ => trivial))

theorem sat_fair {w b} (x) (l : -b ≤ w) (u : w ≤ b) : FairZ b x (sat w) := by
  refine ⟨by linarith, Hol.id.mul ((bump_hol (x*mon (-w))).comp
    (Hol.id.mul (.const _)) ?_),fun _ _ => (sat_price ..).mono l⟩
  intro y d
  change High 0 (y*mon (-w) - x*mon (-w))
  rw [← sub_mul]; zprice [mem_disc.mp d,u]

theorem pin_price (w i) : Price w (pin w i - 1) := by simpa [pin] using sat_price w (i-1)

theorem pin_id {w} (h : High w (i-1)) : pin w i = i := by simp [pin,sat_id h]

theorem pin_lift (w) : Lifts (pin w) :=
  (LiftsOn.const 1).add ((sat_lift w).comp (LiftsOn.id.sub (.const 1)) (fun _ _ => trivial))

theorem pin_fair {w} (l : 0 ≤ w) (i) : FairZ w i (pin w) :=
  (FairZ.one.mono l).add ((sat_fair (i-1) (by linarith : -w ≤ w) le_rfl).pull
    (Hol.id.sub (.const 1)) (fun _ d => mem_disc.mpr (by simpa using mem_disc.mp d)))

def rotor : Rotor where
  center i := C (pin (40*α) i)
  density z := density (pin (40*α) z.1, sat (-(15*α)) z.2)

abbrev fee : ℝ := 10^20*α
abbrev margin : K := (s.t^18)⁻¹

theorem fee_pos : 0 < fee := mul_pos (by norm_num) ap
theorem margin_pos : 0 < margin := inv_pos.mpr (pow_pos tp _)
theorem margin_val : ExactPrice (-(18*α)) margin := by unfold margin; zprice [tval]

theorem rotor_ok : rotor.Ok margin fee := by
  let f := pin (40*α)
  let k := sat (-(15*α))
  have p i : f i ∈ pitch := pin_price _ _
  have b y : Price (-(15*α)) (k y) := sat_price _ _
  have h y : k y ∈ osc := (b y).mono (by linarith [ap])
  have a i : FairZ (40*α) i f := pin_fair (by linarith [ap]) _
  have c y : FairZ (40*α) y k := sat_fair _ (by linarith [ap]) (by linarith [ap])
  have d i : FairZ fee i rotor.center :=
    ((a i).thenZ (Cfair (p i))).mono (by unfold fee; linarith [ap])
  have j (z : K × K) : FairZ fee z rotor.density := by
    have e : FairZ (40*α) z (fun w => (f w.1,k w.2)) :=
      ((a z.1).pull (z:=z) (.fst .id) (fun _ t => (mem_disc.mp t).fst)).pair
        ((c z.2).pull (z:=z) (.snd .id) (fun _ t => (mem_disc.mp t).snd))
    exact (e.thenZ (density_fair (p z.1) (h z.2))).mono (by unfold fee; linarith [ap])
  refine ⟨⟨centered.1.comp (pin_lift _) (fun _ _ => p _),fun i _ => (d i).hol,
      fun i _ => (d i).price⟩,
    ⟨?_,fun z _ => (j z).hol,fun z _ => (j z).price⟩, ?_, ?_⟩
  · exact density_lift.comp (.pair ((pin_lift _).comp (.fst .id) (fun _ _ => trivial))
      ((sat_lift _).comp (.snd .id) (fun _ _ => trivial))) (fun _ _ => ⟨p _,h _⟩)
  · intro i
    change |C (f i)| ≤ margin
    zprice +sign [(Clim (p i)).price,margin_val,margin_pos,ap]
  · intro z
    change _ ≤ density (f z.1,k z.2) ∧ density (f z.1,k z.2) ≤ _
    zprice +sign [(X_est (p z.1) (h z.2) (by linarith [ap]) (b z.2)).2,
      margin_val,margin_pos,ap]

variable [ActionTheory]

theorem action : rotor.Action s margin fee :=
  ActionTheory.action ms.bounds rotor_ok (by zprice +sign [margin_pos,margin_val,ap]) fee_pos.le
    (by unfold fee; zprice [tval,ap]) (by unfold fee; zprice [margin_val,ap])

def Trim (i : K) : Prop := High (40*α) (i-1)
def Row (y : K) : Prop := Price (-(14*α)) y

theorem Trim.pitch (p : Trim i) : i ∈ pitch := High.price p
theorem Trim.w (p : Trim i) : Warm i := pitch_w p.pitch
theorem Row.osc (h : Row y) : y ∈ osc := Price.mono h (by linarith [ap])

theorem rotor_density (p : Trim i) (h : Row y) : rotor.density (i,y) = density (i,y) := by
  have b : High (-(15*α)) y := Price.high h (by linarith [ap])
  change density (pin (40*α) i, sat (-(15*α)) y) = _
  rw [pin_id p,sat_id b]

theorem rotor_X (p : Trim i) (h : Row y) : rotor.X i y = X (i,y) := by
  have e : rotor.X i 0 = X (i,0) := by
    have k : (0:K) ∈ osc := by change Price (-(20*α)) (0:K); exact .zero
    have g : Y i (C i) = 0 := by simp [Y]
    have d := XY p.pitch (Cr p.pitch) (by rw [g]; exact k)
    rw [Rotor.X,zero_mul,add_zero]; rw [g] at d
    change C (pin (40*α) i) = _
    rw [pin_id p,d]
  have row {t} (m : t ∈ uIcc 0 y) : Row t := by
    unfold Row at *
    rcases mem_uIcc.mp m with m|m <;> zprice +sign [h,m.1,m.2]
  have l : LiftsOn (rotor.X i) (uIcc 0 y) :=
    action.X.lifts.comp (f:=fun t => (i,t)) (.pair (.const i) .id) (fun _ _ => trivial)
  have d : rotor.X i y - X (i,y) = rotor.X i 0 - X (i,0) := by
    apply eq_of_hasDifZ_zero (f:=fun t => rotor.X i t - X (i,t))
      (l.sub (invX.1.comp (.pair (.const i) .id) (fun _ m => ⟨p.pitch,(row m).osc⟩)))
    intro t m
    have k := row (uIoo_subset_uIcc_self m)
    exact ((action.X_y i t).sub (Xd p.pitch k.osc)).congr_value
      (by rw [rotor_density p k,sub_self])
  rwa [e,sub_self,sub_eq_zero] at d

theorem rotor_Y (p : Trim i) (h : x ∈ radial) (b : Row (Y i x)) :
    rotor.Y i x = Y i x := by
  have e := action.YX i (Y i x)
  rwa [rotor_X p b, XY p.pitch h b.osc] at e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Solver
