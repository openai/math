import OAI.Geometry.Manifold.InverseFunction
import OAI.Geometry.Skein.SeparatingCut.AmbientIsotopy

/-!
Smooth increasing changes of height supported in an interval can match two ordered lists and agree
locally with translations at the specified points.
-/

/-! ## Height changes for `Ambient` -/

namespace OAI.Geometry.Skein.SeparatingCut.Reparametrization

open scoped ContDiff _root_.Topology _root_.Manifold
open Function Set Filter
noncomputable section

@[ext]
structure TimeChange (l h : ℝ) where
  diff : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞
  mono : StrictMono diff
  supported : ∀ x ∉ Ioo l h, (diff : ℝ → ℝ) =ᶠ[𝓝 x] id

namespace TimeChange
variable {l h : ℝ} (f : TimeChange l h)

instance : CoeFun (TimeChange l h) (fun _ => ℝ → ℝ) := ⟨(⇑·.diff)⟩

lemma inj : Injective (f : ℝ → ℝ) := f.mono.injective

lemma surj : Surjective (f : ℝ → ℝ) := f.diff.surjective

lemma fixed (x : ℝ) (e : x ∉ Ioo l h) : f x = x := (f.supported x e).self_of_nhds

@[simp] lemma low : f l = l := f.fixed _ (by simp)

protected def refl (l h) : TimeChange l h where
  diff := Diffeomorph.refl _ _ _
  mono := strictMono_id
  supported _ _ := EventuallyEq.rfl

protected def trans (g : TimeChange l h) : TimeChange l h where
  diff := f.diff.trans g.diff
  mono := g.mono.comp f.mono
  supported x e := by
    filter_upwards [f.supported x e, g.supported x e] with y hy gy
    change g.diff (f.diff y) = id y
    rw [show f.diff y = y from hy]
    exact gy

protected def inv : TimeChange l h where
  diff := f.diff.symm
  mono := fun x y e => f.mono.lt_iff_lt.mp (by rwa [f.diff.apply_symm_apply, f.diff.apply_symm_apply])
  supported x e := by
    filter_upwards [f.supported x e] with y y₁
    apply f.diff.injective
    change f.diff (f.diff.symm y) = f.diff y
    rw [f.diff.apply_symm_apply]
    exact (show f.diff y = y from y₁).symm

@[simp] lemma refl_apply (x) : TimeChange.refl l h x = x := rfl

@[simp] lemma trans_apply (g : TimeChange l h) (x) : (f.trans g) x = g (f x) := rfl

@[simp] lemma inv_apply (x) : f.inv (f x) = x := f.diff.symm_apply_apply x

@[simp] lemma apply_inv (x) : f (f.inv x) = x := f.diff.apply_symm_apply x

lemma smooth : ContDiff ℝ ∞ (f : ℝ → ℝ) := f.diff.contMDiff.contDiff

lemma speed (x) : 0 < deriv (f : ℝ → ℝ) x := by
  refine lt_of_le_of_ne (f.mono.monotone.deriv_nonneg) ?_
  intro g
  have hm := ((f.inv.smooth.differentiable (by simp) (f x)).hasDerivAt).comp x
    ((f.smooth.differentiable (by simp) x).hasDerivAt)
  change HasDerivAt ((f.inv : ℝ → ℝ) ∘ (f : ℝ → ℝ)) _ x at hm
  rw [show (f.inv : ℝ → ℝ) ∘ (f : ℝ → ℝ) = id from funext (fun x => f.inv_apply x)] at hm
  have e := hm.unique (hasDerivAt_id' x)
  rw [← g, mul_zero] at e
  exact zero_ne_one e

protected def ofSpeed (φ : ℝ → ℝ) (s : ContDiff ℝ ∞ φ) (p : ∀ x, 0 < deriv φ x)
    (k : ∀ x ∉ Ioo l h, φ =ᶠ[𝓝 x] id) : TimeChange l h := by
  have hl : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ φ :=
    fun x => Manifold.isLocalDiffeomorphAt_of_hasFDerivAt univ_mem s.contDiffOn
    (((s.differentiable (by simp) x).hasDerivAt).hasFDerivAt_equiv (p x).ne')
  have hm := strictMono_of_deriv_pos p
  have hs : Surjective φ := fun x => by
    by_cases e : x ∈ Ioo l h
    · have v :=
        isPreconnected_Icc.image φ (show ContinuousOn φ (Icc l h) from s.continuous.continuousOn)
      have b := e.1.trans e.2
      have t : l ∈ φ '' Icc l h := ⟨l, ⟨le_rfl, b.le⟩, (k l (by simp)).self_of_nhds⟩
      have u : h ∈ φ '' Icc l h := ⟨h, ⟨b.le, le_rfl⟩, (k h (by simp)).self_of_nhds⟩
      obtain ⟨y, _, hy⟩ := v.ordConnected.out t u (Ioo_subset_Icc_self e)
      exact ⟨y, hy⟩
    exact ⟨x, (k _ e).self_of_nhds⟩
  exact ⟨IsLocalDiffeomorph.diffeomorphOfBijective hl ⟨hm.injective, hs⟩, hm, k⟩

-- Control around faces with **unit** slope for endpoint padding.
def LocalTranslation (x : ℝ) : Prop := (f : ℝ→ℝ) =ᶠ[𝓝 x] fun y => y+(f x-x)

@[simp] lemma refl_localTranslation (x) : (TimeChange.refl l h).LocalTranslation x := by
  simp [LocalTranslation]; exact EventuallyEq.rfl

lemma stay_localTranslation {x : ℝ} (e : x ∉ Ioo l h) : f.LocalTranslation x := by
  simp [LocalTranslation, f.fixed x e]; exact f.supported x e

lemma trans_localTranslation (g : TimeChange l h) {x : ℝ} (b : f.LocalTranslation x)
    (c : g.LocalTranslation (f x)) :
    (f.trans g).LocalTranslation x := by
  unfold LocalTranslation
  filter_upwards [b, f.smooth.continuous.continuousAt.eventually c] with y hy cy
  change g (f y) = y+(g (f x)-x)
  rw [show g (f y) = f y+(g (f x)-f x) from cy, show f y = y+(f x-x) from hy]
  ring

lemma inv_localTranslation {x : ℝ} (b : f.LocalTranslation x) : f.inv.LocalTranslation (f x) := by
  unfold LocalTranslation; rw [inv_apply]
  have ht : Tendsto (f.inv : ℝ → ℝ) (𝓝 (f x)) (𝓝 x) := by
    have v : Tendsto (f.inv : ℝ→ℝ) (𝓝 (f x)) (𝓝 (f.inv (f x))) :=
      f.inv.smooth.continuous.continuousAt (x := f x)
    rwa [inv_apply] at v
  filter_upwards [ht.eventually b] with y hy
  change f (f.inv y) = f.inv y + _ at hy
  rw [apply_inv] at hy
  linarith

def expand (l' h' : ℝ) (e : Ioo l h ⊆ Ioo l' h') : TimeChange l' h' :=
  ⟨f.diff, f.mono, fun x t => f.supported x (mt (@e x) t)⟩

end TimeChange

end

end OAI.Geometry.Skein.SeparatingCut.Reparametrization

/-! Isotopy along a time change, with stationary endpoints. -/

namespace OAI.Geometry.Skein.SeparatingCut.Reparametrization.TimeChange

open scoped ContDiff _root_.Topology _root_.Manifold
open Function Set Filter
noncomputable section

variable {l h : ℝ} (f : TimeChange l h)

def interpolate (s : ℝ) (x : ℝ) : ℝ := x + Real.smoothTransition s * (f x - x)

@[simp] lemma interpolate_zero (x) : f.interpolate 0 x = x := by
  simp [interpolate, Real.smoothTransition.zero]

@[simp] lemma interpolate_one (x) : f.interpolate 1 x = f x := by
  simp [interpolate, Real.smoothTransition.one]

lemma interpolate_stay (x : ℝ) (e : x ∉ Ioo l h) : ∀ᶠ y in 𝓝 x, ∀ s, f.interpolate s y = y := by
  filter_upwards [f.supported x e] with y t s
  simp [interpolate, show f y = y from t]

lemma interpolate_joint : ContDiff ℝ ∞ (Function.uncurry f.interpolate) :=
  contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((f.smooth.comp contDiff_snd).sub contDiff_snd))

lemma interpolate_smooth (s) : ContDiff ℝ ∞ (f.interpolate s) :=
  contDiff_id.add (contDiff_const.mul (f.smooth.sub contDiff_id))

lemma interpolate_speed (s x) : 0 < deriv (f.interpolate s) x := by
  have u :=
    (hasDerivAt_id' x).add ((((f.smooth.differentiable (by simp) x).hasDerivAt).sub
          (hasDerivAt_id' x)).const_mul (Real.smoothTransition s))
  rw [show deriv (f.interpolate s) x = _ from u.deriv]
  have g := Real.smoothTransition.nonneg s
  have w := Real.smoothTransition.le_one s
  have b := f.speed x
  rcases g.eq_or_lt with e|e
  · rw [← e]; norm_num
  nlinarith [mul_pos e b]

def step (s : ℝ) : TimeChange l h :=
  TimeChange.ofSpeed (f.interpolate s) (f.interpolate_smooth s) (f.interpolate_speed s)
    (fun x e => (f.interpolate_stay x e).mono fun _ i => i s)

@[simp] lemma step_val (s x) : f.step s x = f.interpolate s x := rfl

@[simp] lemma step_zero : f.step 0 = TimeChange.refl _ _ := by
  refine TimeChange.ext (Diffeomorph.ext fun x => ?_)
  exact f.interpolate_zero x

@[simp] lemma step_one : f.step 1 = f := by
  refine TimeChange.ext (Diffeomorph.ext fun x => ?_)
  exact f.interpolate_one x

private lemma inverse_smooth : ContDiff ℝ ∞ (fun y : ℝ × ℝ => ((f.step y.1).inv y.2)) := by
  let g (y : ℝ × ℝ) := (y.1, (f.step y.1) y.2)
  have H : ContDiff ℝ ∞ g := contDiff_fst.prodMk f.interpolate_joint
  have n : Bijective g := by
    constructor
    · rintro ⟨a, b⟩ ⟨c, d⟩ t; obtain ⟨rfl, h⟩ := Prod.mk.inj t; dsimp only at h; congr; exact (f.step _).inj h
    rintro ⟨a, b⟩; obtain ⟨c, rfl⟩ := (f.step a).surj b; exact ⟨(a, c), rfl⟩
  let d (y : ℝ × ℝ) := fderiv ℝ g y
  have hg : ∀ y, HasFDerivAt g (d y) y := fun y => (H.differentiable (by simp) y).hasFDerivAt
  have hd (y : ℝ × ℝ) : LinearMap.ker (d y).toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨r, t⟩ (e : d y (r, t) = 0)
    obtain ⟨s, x⟩ := y
    let π := ContinuousLinearMap.fst ℝ ℝ ℝ
    have pf := π.hasFDerivAt.comp (s, x) (hg (s, x))
    change HasFDerivAt Prod.fst (π.comp (d (s, x))) _ at pf
    have pp : π.comp (d (s, x)) = π := pf.unique π.hasFDerivAt
    have hr : r = 0 := by
      have v := congrArg Prod.fst e
      change (π.comp (d (s, x))) (r, t) = 0 at v; rw [pp] at v; exact v
    subst r
    let I := ContinuousLinearMap.inr ℝ ℝ ℝ
    have ii : HasDerivAt (fun t' : ℝ => (s, t')) ((0 : ℝ), 1) x :=
      (hasDerivAt_const x s).prodMk (hasDerivAt_id' x)

    have hgf := (hg (s, x)).comp_hasDerivAt x ii
    have hp : HasDerivAt (fun t' : ℝ => (s, (f.step s) t')) (0, deriv (f.interpolate s) x) x :=
      (hasDerivAt_const x s).prodMk ((f.interpolate_smooth s).differentiable (by simp) x).hasDerivAt
    have v : d (s, x) (0, 1) = (0, deriv (f.interpolate s) x) := hgf.unique hp
    have ht : t = 0 := by
      have vv : (0,t) = t • ((0,1):ℝ×ℝ) := by simp
      rw [vv, map_smul, v] at e
      have := congrArg Prod.snd e
      change t * deriv (f.interpolate s) x = 0 at this
      exact (mul_eq_zero.mp this).resolve_right (f.interpolate_speed s x).ne'
    subst t; rfl
  have hl : IsLocalDiffeomorph 𝓘(ℝ, ℝ×ℝ) 𝓘(ℝ, ℝ×ℝ) ∞ g := by
    intro y
    have i := LinearMap.ker_eq_bot.mp (hd y)
    let u :=
      (LinearEquiv.ofBijective (d y).toLinearMap ⟨i, LinearMap.surjective_of_injective
            i⟩).toContinuousLinearEquiv
    exact Manifold.isLocalDiffeomorphAt_of_hasFDerivAt (φ := u) univ_mem H.contDiffOn (hg y)
  let p := IsLocalDiffeomorph.diffeomorphOfBijective hl n
  have hS := contDiff_snd.comp p.symm.contMDiff.contDiff (n := (∞ : WithTop ℕ∞))
  convert! hS using 1
  refine funext fun y => ?_
  have t := p.apply_symm_apply y
  change ((p.symm y).1, (f.step _ ) _) = y at t
  have q := congrArg Prod.snd t
  have r := congrArg Prod.fst t
  dsimp only at q r; rw [r] at q

  rw [← show (f.step y.1) (p.symm y).2 = y.2 from q, (f.step _).inv_apply]
  rfl

lemma step_toOrdinary : ContDiff ℝ ∞ (fun y : ℝ × ℝ => ((f.step y.1).inv y.2)) := f.inverse_smooth

end

end OAI.Geometry.Skein.SeparatingCut.Reparametrization.TimeChange

/-! Transitivity on ordered lists, with specified translation germs. -/

namespace OAI.Geometry.Skein.SeparatingCut.Reparametrization.TimeChange

open scoped ContDiff _root_.Topology _root_.Manifold
open Function Set Filter
noncomputable section

variable {l h : ℝ}

private lemma local_transport (x : ℝ) (u : x ∈ Ioo l h) : ∀ᶠ y in 𝓝 x,
    ∃ T : TimeChange l h, T x = y ∧ T.LocalTranslation x := by
  obtain ⟨a, ha, hx⟩ := exists_between u.1
  obtain ⟨b, hb, hb'⟩ := exists_between hx
  obtain ⟨d, dx, hd⟩ := exists_between u.2
  obtain ⟨c, cx, hc⟩ := exists_between dx
  let B (z) := fade c d z * fade (-b) (-a) (-z)
  have sm : ContDiff ℝ ∞ B := (fade.smooth c d).mul ((fade.smooth (-b) (-a)).comp contDiff_neg)
  have e (z) (i : z ∈ Icc b c) : B z=1 := by unfold B; rw [fade.lower hc i.2,fade.lower (neg_lt_neg hb) (neg_le_neg i.1),one_mul]
  have q (z) (i : z ∉ Ioo a d) : B z = 0 := by
    rcases le_or_gt z a with k|k
    · unfold B; rw [fade.upper (neg_lt_neg hb) (neg_le_neg k), mul_zero]
    have i2 : d ≤ z := not_lt.mp (fun v => i ⟨k, v⟩)
    unfold B; rw [fade.upper hc i2, zero_mul]
  have q' (z) (i : z ∉ Icc a d) : B =ᶠ[𝓝 z] 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds (show z ∈ (Icc a d)ᶜ from i)] with v hv
    exact q v (mt (fun k => Ioo_subset_Icc_self k) hv)
  obtain ⟨R, hR⟩ :=
    ((isCompact_Icc (α := ℝ) (a := a) (b := d)).image (continuous_abs.comp
          (sm.continuous_deriv (by simp)))).bddAbove
  let M := max R 1
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have estimate (z) : |deriv B z| ≤ M := by
    by_cases t : z ∈ Icc a d
    · exact (hR (show |deriv B z| ∈ _ '' _ from mem_image_of_mem _ t)).trans (le_max_left ..)
    rw [(q' _ t).deriv_eq, deriv_zero, Pi.zero_apply, abs_zero]; exact hm.le
  filter_upwards [Metric.ball_mem_nhds x (one_div_pos.mpr hm)] with y hy
  have p : |y-x| < (1:ℝ)/M := by rwa [Metric.mem_ball,Real.dist_eq] at hy
  let F t := t + (y-x)* B t
  have w : ContDiff ℝ ∞ F := contDiff_id.add (contDiff_const.mul sm)
  have j (z) : 0 < deriv F z := by
    have m := (hasDerivAt_id' z).add (((sm.differentiable (by simp) _).hasDerivAt).const_mul (y-x))
    rw [show deriv F z = _ from m.deriv]
    have t : |(y-x) * deriv B z|<1 := by
      rw [abs_mul]; exact ((mul_le_mul_of_nonneg_left (estimate z) (abs_nonneg _)).trans_lt ((lt_div_iff₀ hm).mp p))
    exact (by linarith [(abs_lt.mp t).1])
  let v (t : ℝ) (r : t ∉ Ioo l h) : F =ᶠ[𝓝 t] id := by
    filter_upwards [q' t (fun i => r ⟨ha.trans_le i.1, i.2.trans_lt hd⟩)] with s hs
    simp [F, show B s = 0 from hs]
  let T := TimeChange.ofSpeed _ w j v
  have gx : B x = 1 := e x ⟨hb'.le, cx.le⟩
  have gy : T x=y := by change F x=y; simp [F,gx]
  refine ⟨T, gy, ?_⟩
  unfold LocalTranslation; rw [gy]
  filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo b c from ⟨hb', cx⟩)] with s hs
  change F s = _; simp [F, e s (Ioo_subset_Icc_self hs)]

lemma move_one (x y : ℝ) (u : x ∈ Ioo l h) (v : y ∈ Ioo l h) :
    ∃ T : TimeChange l h, T x = y ∧ T.LocalTranslation x := by
  -- Clopen (in open).
  let s := Ioo l h
  let A := { y : ℝ | ∃ T : TimeChange l h, T x=y ∧ T.LocalTranslation x }
  have xs : x ∈ A := ⟨TimeChange.refl _ _, rfl, refl_localTranslation _⟩
  have q (z) (i : z ∈ s) : ∀ᶠ t : ℝ in 𝓝 z, t ∈ A ↔ z ∈ A := by
    filter_upwards [local_transport z i] with t ⟨W, g, k⟩
    constructor
    · rintro ⟨M, b, c⟩; rw [← g] at b
      refine ⟨M.trans
          W.inv, by rw [trans_apply, b, inv_apply], M.trans_localTranslation W.inv c (b ▸ W.inv_localTranslation k)⟩
    rintro ⟨M, b, c⟩; exact ⟨M.trans W, by rw [trans_apply, b, g], M.trans_localTranslation W c (b ▸ k)⟩
  have o : IsOpen (A ∩ s) := isOpen_iff_mem_nhds.mpr fun z h => by
    filter_upwards [q z h.2, isOpen_Ioo.mem_nhds h.2] with t v g
    exact ⟨v.mpr h.1, g⟩
  have o' : IsOpen (Aᶜ ∩ s) := isOpen_iff_mem_nhds.mpr fun z h => by
    filter_upwards [q z h.2, isOpen_Ioo.mem_nhds h.2] with t v g
    exact ⟨mt v.mp h.1, g⟩
  by_contra w
  obtain ⟨i, _, b, c⟩ := isPreconnected_Ioo _ _ o o'
    (by rw [← union_inter_distrib_right, A.union_compl_self]; simp [s]) ⟨_, u, xs, u⟩ ⟨_, v, w, v⟩
  exact c.1 b.1

/-- Ordered transitivity with padding germs. -/
inductive OrderedWithin : (l h : ℝ) → List ℝ → List ℝ → Prop
| nil l h : OrderedWithin l h [] []
| cons {l h a b u v} (ha : a∈Ioo l h) (hb : b∈Ioo l h) (rest : OrderedWithin l h u v)
    (afteru : ∀ i ∈ u, a < i) (afterv : ∀ i ∈ v, b < i) : OrderedWithin l h (a::u) (b::v)

namespace OrderedWithin

lemma transport {α β} (e : OrderedWithin l h α β) {l' h'} (f g : ℝ → ℝ) (u : StrictMono f)
    (v : StrictMono g)
    (x : ∀ i ∈ α, f i ∈ Ioo l' h') (y : ∀ i ∈ β, g i ∈ Ioo l' h') :
    OrderedWithin l' h' (α.map f) (β.map g) := by
  induction e with
  | nil => exact OrderedWithin.nil ..
  | cons a b rest c d ih =>
    apply OrderedWithin.cons (x _ List.mem_cons_self) (y _ List.mem_cons_self)
      (ih (fun i k => x _ (List.mem_cons_of_mem _ k)) (fun i k => y _ (List.mem_cons_of_mem _ k)))
    · intro i w; obtain ⟨i, j, rfl⟩ := List.mem_map.mp w; exact u (c _ j)
    intro i w; obtain ⟨i, j, rfl⟩ := List.mem_map.mp w; exact v (d _ j)

lemma left_mem {α β} (e : OrderedWithin l h α β) : ∀ i ∈ α, i ∈ Ioo l h := by
  induction e with
  | nil => simp
  | cons a b _ _ _ ih => simp_all

lemma right_mem {α β} (e : OrderedWithin l h α β) : ∀ i ∈ β, i ∈ Ioo l h := by
  induction e with
  | nil => simp
  | cons a b _ _ _ ih => simp_all

end OrderedWithin

lemma move_list {u v : List ℝ} (w : OrderedWithin l h u v) :
    ∃ T : TimeChange l h, u.map (T : ℝ→ℝ) = v ∧ ∀ i ∈ u, T.LocalTranslation i := by
  induction u generalizing l v with
  | nil => cases w; exact ⟨TimeChange.refl _ _,rfl,by simp⟩
  | cons a u ih =>
    cases w with
    | @cons _ b _ v ha hb k p q =>
      obtain ⟨c, cl, c'⟩ := exists_between (lt_min ha.1 hb.1)
      have ca := lt_of_lt_of_le c' (min_le_left ..)
      have cb := lt_of_lt_of_le c' (min_le_right ..)
      have bound (w : List ℝ) (x) (v₁ : x < h) (w₁ : ∀ i ∈ w, x < i) :
          ∃ A, x < A ∧ A ≤ h ∧ ∀ i ∈ w, A ≤ i := by
        induction w with
        | nil => exact ⟨h,v₁, le_rfl,by simp⟩
        | cons z w e =>
          obtain ⟨A, k, t, u⟩ := e (fun i v => w₁ _ (List.mem_cons_of_mem _ v))
          exact ⟨min A z, lt_min k (w₁ z List.mem_cons_self), (min_le_left ..).trans t,
            fun i v => (List.mem_cons.mp v).elim (fun g => g ▸ min_le_right ..) fun g =>
              (min_le_left ..).trans (u i g)⟩
      have w (x) (g : x ∈ Ioo l h) (z : List ℝ) (e : ∀i ∈ z, x < i) (w : c < x) :
          ∃ T : TimeChange l h, T x = c ∧ T.LocalTranslation x ∧ ∀i ∈ z, T i = i ∧ T.LocalTranslation i := by
        obtain ⟨A, s, t, b⟩ := bound z x g.2 e
        obtain ⟨M, d, j⟩ := move_one x c (show x ∈ Ioo l A from ⟨g.1, s⟩) ⟨cl, w.trans s⟩
        refine ⟨M.expand l h (Ioo_subset_Ioo le_rfl t), d, j, fun i v => ?_⟩
        have r : i ∉ Ioo l A := fun k => k.2.not_ge (b i v)
        exact ⟨M.fixed _ r, M.stay_localTranslation r⟩
      obtain ⟨P, P₁, P₂, P₃⟩ := w a ha u p ca
      obtain ⟨Q, Q₁, Q₂, Q₃⟩ := w b hb v q cb
      obtain ⟨M, M₁, M₂⟩ := ih (show OrderedWithin c h u v from by
        simpa using k.transport id id strictMono_id strictMono_id
          (l' := c) (h' := h)
          (fun i v => (show i ∈ Ioo c h from ⟨ca.trans (p i v), (k.left_mem i v).2⟩))
          (fun i t => (show i ∈ Ioo c h from ⟨cb.trans (q i t), (k.right_mem i t).2⟩)))
      let N := M.expand l h (Ioo_subset_Ioo cl.le le_rfl)
      have j (i : ℝ) : N i = M i := rfl
      have U i (t : i ∈ u) : M i ∈ v := M₁ ▸ List.mem_map_of_mem (f:=⇑M.diff) t
      have A i (t : i ∈ v) : Q.inv i = i := by
        have E := Q.inv_apply i; rwa [(Q₃ i t).1] at E
      have B : Q.inv c = b := Q₁ ▸ Q.inv_apply b
      refine ⟨P.trans (N.trans Q.inv), ?_, fun i t => ?_⟩
      · change (P.trans (N.trans Q.inv) a) :: _ = _
        congr 1
        · rw [trans_apply, P₁, trans_apply, j, M.low, B]
        calc
          List.map (⇑(P.trans (N.trans Q.inv)).diff) u = u.map (⇑M.diff) := by
            apply List.map_congr_left; intro i t
            change Q.inv (M (P i)) = M i
            rw [(P₃ i t).1, A _ (U i t)]
          _ = v := M₁
      rcases List.mem_cons.mp t with rfl|t
      · refine P.trans_localTranslation _ P₂ ?_
        rw [P₁]
        refine N.trans_localTranslation _ (show M.LocalTranslation c from M.stay_localTranslation
            (by simp)) ?_
        rw [j, M.low, ← Q₁]; exact Q.inv_localTranslation Q₂
      refine P.trans_localTranslation _ (P₃ i t).2 ?_
      rw [(P₃ i t).1]
      refine N.trans_localTranslation _ (M₂ i t) ?_
      rw [j]; have hq := Q₃ _ (U i t)
      have hi := Q.inv_localTranslation hq.2
      rwa [hq.1] at hi

end

end OAI.Geometry.Skein.SeparatingCut.Reparametrization.TimeChange
