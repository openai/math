module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeTotal

/-!
# Gradient calculus for the reflected field

`KS2.grad` and `Through.gradAdj`:
linearity, prices and regularity (including joint liftability and arcs);
orthogonal covariance of grad and rotational covariance of both grad and gradAdj.

For the covariance, it's convenient to write grad as the differential
of the degree-zero extension to ambient space.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Set Matrix

local notation "V3" => Fin 3 → K
variable [Zoom] {r p : ℝ} {A R : Type} [Reps A R] {s : Set A}

namespace GradCalc

theorem cross_dot (u v w : V3) : cross3 u v ⬝ᵥ w = u ⬝ᵥ cross3 v w :=
  let hu := Reads.rep u
  let hv := Reads.rep v
  let hw := Reads.rep w
  ((hu.cross3 hv).kdot hw).eq (hu.kdot (hv.cross3 hw)) (.of_forall (cross3_dot ..))

theorem cross_add (u v w : V3) : cross3 u (v + w) = cross3 u v + cross3 u w :=
  let hu := Reads.rep u
  let hv := Reads.rep v
  let hw := Reads.rep w
  (hu.cross3 (hv.add hw)).eq ((hu.cross3 hv).add (hu.cross3 hw)) (.of_forall (cross3_add ..))

theorem cross_smul (u v : V3) (c : K) : cross3 u (c • v) = c • cross3 u v :=
  let hu := Reads.rep u
  let hv := Reads.rep v
  let hc := Reads.rep c
  (hu.cross3 (hc.smul hv)).eq (hc.smul (hu.cross3 hv)) (.of_forall (cross3_smul ..))

theorem cross_form (i : Fin 3) :
    ∃ j k, ∀ u v : V3, cross3 u v i = u j * v k - u k * v j := by
  fin_cases i
  · exact ⟨1, 2, fun _ _ => rfl⟩
  · exact ⟨2, 0, fun _ _ => rfl⟩
  · exact ⟨0, 1, fun _ _ => rfl⟩

theorem arc_cross {f g : K → V3} (hf : Arc f) (hg : Arc g) :
    Arc (fun t => cross3 (f t) (g t)) := by
  intro i
  obtain ⟨j, k, e⟩ := cross_form i
  simp only [e]
  exact .sub ((hf.apply j).mul (hg.apply k)) ((hf.apply k).mul (hg.apply j))

theorem price_cross {u v : V3} (hu : Price p u) (hv : Price r v) :
    Price (p + r) (cross3 u v) := by
  intro i
  obtain ⟨j, k, e⟩ := cross_form i
  rw [e]
  exact .sub ((hu.apply j).mul (hv.apply k)) ((hu.apply k).mul (hv.apply j))

theorem lifts_cross {f g : A → V3} (hf : LiftsOn f s) (hg : LiftsOn g s) :
    LiftsOn (fun t => cross3 (f t) (g t)) s := by
  refine .pi fun i => ?_
  obtain ⟨j, k, e⟩ := cross_form i
  simp only [e]
  exact .sub ((hf.apply j).mul (hg.apply k)) ((hf.apply k).mul (hg.apply j))

theorem reg_cross [Arcs A] [KClose A] {f g : A → V3}
    (hf : RegularZ r f s) (hg : RegularZ r g s) :
    RegularZ r (fun t => cross3 (f t) (g t)) s :=
  ⟨lifts_cross hf.lifts hg.lifts, fun _ hx _ ha m =>
    arc_cross (hf.hol _ hx ha m) (hg.hol _ hx ha m)⟩

section
variable [KmanTheory]

theorem lifts_snd : LiftsOn (fun z : A × KS2 => z.2.1) (s ×ˢ univ) :=
  (tightZ_ksph_val 2).lifts_univ.comp LiftsOn.id.snd fun _ _ => mem_univ _

theorem price_deriv (hr : 0 ≤ r) {f : KS2 → K} (hf : RegularZ r f univ)
    (hp : Price p f) (i : Fin 3) : Price (p - r) (kRderiv i f) := by
  simpa only [Nat.cast_one, one_mul] using!
    (fun x => (WidthOp.get (kRderiv i)).price hr (hf.hol x (mem_univ _))
      (fun y _ => hp.apply y) x mem_kBall)

theorem lifts_deriv (hr : 0 ≤ r) {f : A → KS2 → K}
    (hf : ∀ a ∈ s, RegularZ r (f a) univ)
    (hl : LiftsOn (Function.uncurry f) (s ×ˢ univ)) (i : Fin 3) :
    LiftsOn (fun z => kRderiv i (f z.1) z.2) (s ×ˢ univ) :=
  (LiftOp.get (kRderiv i)).liftsOn hr
    (fun _ _ ha _ _ => ⟨ha.1, mem_univ _⟩)
    (fun _ x ha => (hf _ ha.1).hol x (mem_univ _)) hl

theorem arc_deriv (hr : 0 ≤ r) {f : K → KS2 → K}
    (hf : ∀ t ∈ delta, RegularZ r (f t) univ)
    (ha : Arc f) (i : Fin 3) :
    Arc (fun t => kRderiv i (f t)) :=
  fun x => (WidthOp.get (kRderiv i)).arc hr
    (fun _ ht => (hf _ ht).hol x (mem_univ _))
    (fun y _ => ha.apply y) x mem_kBall

end
end GradCalc

open GradCalc
variable [KmanTheory]

namespace KS2
variable {f : KS2 → K}

theorem grad_reg (hr : 0 ≤ r) (hf : RegularZ r f univ) :
    RegularZ r (grad f) univ :=
  reg_cross (.pi fun i => hf.op (kRderiv i) hr) ((tightZ_ksph_val _).regularZ hr)

theorem grad_smooth (hf : SmoothZ f univ) : SmoothZ (grad f) univ :=
  let ⟨_, hr, h⟩ := hf.exists_regularZ_ge 0
  (grad_reg hr h).smoothZ

theorem grad_price (hr : 0 ≤ r) (hf : RegularZ r f univ) (hp : Price p f) :
    Price (p - r) (grad f) := by
  intro x
  rw [← add_zero (p - r)]
  exact price_cross (fun i => (price_deriv hr hf hp i).apply x) (exactPrice_ksph_val x).price

theorem grad_lifts (hr : 0 ≤ r) {f : A → KS2 → K}
    (hf : ∀ a ∈ s, RegularZ r (f a) univ)
    (hl : LiftsOn (Function.uncurry f) (s ×ˢ univ)) :
    LiftsOn (fun z => grad (f z.1) z.2) (s ×ˢ univ) :=
  lifts_cross (.pi fun i => lifts_deriv hr hf hl i) lifts_snd

theorem grad_arc (hr : 0 ≤ r) {f : K → KS2 → K}
    (hf : ∀ t ∈ delta, RegularZ r (f t) univ)
    (ha : Arc f) :
    Arc (fun t => grad (f t)) :=
  fun x => arc_cross (fun i => (arc_deriv hr hf ha i).apply x) (.const _)

theorem grad_dif (hf : SmoothZ f univ) (x : KS2) (v : V3) :
    HasDifZ (fun a => f (KSph.toSph a)) x.1 v (grad f x ⬝ᵥ v) := by
  obtain ⟨_, h⟩ := hf
  rw [grad, cross_dot, dotProduct_comm]
  exact hasDifZ_pull_ks2 (h.hol _ (mem_univ _)) v

private theorem grad_eq (hf : SmoothZ f univ) (x : KS2) (w : V3)
    (h : ∀ v, HasDifZ (fun a => f (KSph.toSph a)) x.1 v (w ⬝ᵥ v)) :
    grad f x = w := by
  funext i
  rw [← dotProduct_single_one (grad f x) i, ← (grad_dif hf x _).difZ, (h _).difZ,
    dotProduct_single_one]

theorem grad_add (hf : SmoothZ f univ) {g : KS2 → K} (hg : SmoothZ g univ) :
    grad (f + g) = grad f + grad g := by
  funext x
  refine grad_eq (hf.add hg) x (grad f x + grad g x) fun v => ?_
  rw [add_dotProduct]
  exact (grad_dif hf x v).add (grad_dif hg x v)

theorem grad_smul (hf : SmoothZ f univ) (c : K) :
    grad (c • f) = c • grad f := by
  funext x
  refine grad_eq ((SmoothZ.const c).smul hf) x (c • grad f x) fun v => ?_
  rw [smul_dotProduct]
  exact (grad_dif hf x v).const_smul c

theorem frame_eq (hf : SmoothZ f univ) (x : KS2) :
    (fun i => kRderiv i f x) = cross3 x.1 (grad f x) := by
  funext i
  rw [kRderiv, (grad_dif hf x _).difZ, kRframe, dotProduct_comm, cross_dot, single_one_dotProduct]

theorem frame_dif (hf : SmoothZ f univ) (i : Fin 3) (x : KS2) :
    HasDifZ (fun a => f (KSph.toSph a)) x.1 (kRframe i x) (kRderiv i f x) := by
  rw [kRderiv, (grad_dif hf x _).difZ]
  exact grad_dif hf x _

omit [KmanTheory] in
private theorem toSph_orth (T : Matrix (Fin 3) (Fin 3) K) (g : KS2 → KS2)
    (orth : ∀ v, (T *ᵥ v) ⬝ᵥ (T *ᵥ v) = v ⬝ᵥ v)
    (act : ∀ x : KS2, (g x).1 = T *ᵥ x.1)
    (a : V3) (ha : a ≠ 0) :
    KSph.toSph (T *ᵥ a) = g (KSph.toSph a) := by
  have h : krad (T *ᵥ a) = krad a :=
    (sq_eq_sq₀ (krad_nonneg _) (krad_nonneg _)).mp (by rw [krad_sq, krad_sq, orth])
  apply Subtype.ext
  apply smul_right_injective _ (KSph.krad_ne ha)
  dsimp only
  rw [act, ← mulVec_smul, KSph.krad_smul_toSph, ← h, KSph.krad_smul_toSph]

theorem grad_orth (hf : SmoothZ f univ)
    (T : Matrix (Fin 3) (Fin 3) K) (g : KS2 → KS2)
    (orth : ∀ v, (T *ᵥ v) ⬝ᵥ (T *ᵥ v) = v ⬝ᵥ v)
    (act : ∀ x : KS2, (g x).1 = T *ᵥ x.1)
    (tight : TightZ g) (x : KS2) :
    grad (f ∘ g) x = Tᵀ *ᵥ grad f (g x) := by
  refine grad_eq (hf.pre tight (mapsTo_univ ..)) x _ fun v => ?_
  have d := grad_dif hf (g x) (T *ᵥ v)
  rw [act] at d
  have d' : HasDifZ (fun a => f (KSph.toSph (T *ᵥ a))) x.1 v
      (grad f (g x) ⬝ᵥ T *ᵥ v) := by
    simpa only [HasDifZ, mulVec_add, mulVec_smul] using d
  rw [mulVec_transpose, ← dotProduct_mulVec]
  refine d'.congr (Filter.mem_of_superset (disc_mem_nhdsZ 0) ?_)
  intro a ha
  have he : ExactPrice 0 a := add_sub_cancel x.1 a ▸ (exactPrice_ksph_val x).add ha
  exact congrArg f (toSph_orth T g orth act a he.ne_zero)

theorem grad_odd (hf : SmoothZ f univ) (he : ∀ x, f (-x) = f x) (x : KS2) :
    grad f (-x) = -grad f x := by
  have h := grad_orth hf (-1) (fun y => -y)
    (fun v => by rw [neg_mulVec, one_mulVec, neg_dotProduct, dotProduct_neg, neg_neg])
    (fun y => by rw [neg_mulVec, one_mulVec]; rfl)
    (tightZ_ksph_neg 2) (-x)
  have e : f ∘ (fun y => -y) = f := funext he
  rw [e, transpose_neg, transpose_one, neg_mulVec, one_mulVec] at h
  have e : - -x = x := Subtype.ext (neg_neg x.1)
  simpa only [e] using h

theorem rot_tight (q : KS3) : TightZ (rotate q) := by
  have aux (f : KS3 → KS2 → KS2) (h : TightZ (Function.uncurry f)) : TightZ (f q) :=
    h.comp_univ (f := fun x => (q, x)) (.pair (.const q) .id)
  exact aux rotate tightZ_ks2_rotate

theorem grad_rotate (hf : SmoothZ f univ) (q : KS3) (x : KS2) :
    grad (f ∘ rotate q) x = (KS3.rotate q)ᵀ *ᵥ grad f (rotate q x) :=
  grad_orth hf _ _ (fun v => KS3.rotate_dot q v v) (fun _ => rfl) (rot_tight q) x

end KS2

namespace GradCalc
omit [KmanTheory]

theorem rot_cross (q : KS3) (u v : V3) :
    q.rotate *ᵥ cross3 u v = cross3 (q.rotate *ᵥ u) (q.rotate *ᵥ v) :=
  let hq := Reads.rep q
  let hu := Reads.rep u
  let hv := Reads.rep v
  (hq.rotate_mulVec (hu.cross3 hv)).eq
    ((hq.rotate_mulVec hu).cross3 (hq.rotate_mulVec hv)) (.of_forall (S3.rotate_cross3 ..))

theorem unrot_rot (q : KS3) (v : V3) :
    q.rotateᵀ *ᵥ q.rotate *ᵥ v = v := by
  funext i
  rw [← dotProduct_single_one (q.rotateᵀ *ᵥ _) i, mulVec_transpose, ← dotProduct_mulVec,
      KS3.rotate_dot, dotProduct_single_one]

theorem rot_unrot (q : KS3) (v : V3) :
    q.rotate *ᵥ q.rotateᵀ *ᵥ v = v := by
  have e : q.rotate * q.rotateᵀ = 1 := by
    rw [mul_eq_one_comm]
    exact ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, unrot_rot, one_mulVec]
  rw [mulVec_mulVec, e, one_mulVec]

theorem mixed (q : KS3) (u v : V3) :
    cross3 u (q.rotateᵀ *ᵥ v) = q.rotateᵀ *ᵥ cross3 (q.rotate *ᵥ u) v := by
  rw [← unrot_rot q (cross3 u _), rot_cross, rot_unrot]

end GradCalc

theorem KS2.rotate_kRderiv {f : KS2 → K} (hf : SmoothZ f univ) (q : KS3) (x : KS2) :
    (fun i => kRderiv i (f ∘ rotate q) x) =
      q.rotateᵀ *ᵥ (fun i => kRderiv i f (rotate q x)) := by
  rw [frame_eq (f := f ∘ rotate q) (hf.pre (rot_tight q) (mapsTo_univ ..)),
      frame_eq hf, grad_rotate hf]
  exact mixed q _ _

namespace Wave.Through

variable {J L : KS2 → V3}

private def f (J : KS2 → V3) (i : Fin 3) (x : KS2) : K :=
  cross3 x.1 (J x) i

private theorem reg_f (hr : 0 ≤ r) (h : RegularZ r J univ) (i : Fin 3) :
    RegularZ r (f J i) univ :=
  (reg_cross ((tightZ_ksph_val _).regularZ hr) h).apply i

private theorem smooth_f (h : SmoothZ J univ) (i : Fin 3) :
    SmoothZ (f J i) univ :=
  let ⟨_, hr, h⟩ := h.exists_regularZ_ge 0
  (reg_f hr h i).smoothZ

theorem gradAdj_regular (hr : 0 ≤ r) (h : RegularZ r J univ) :
    RegularZ r (gradAdj J) univ :=
  .neg (.sum fun i _ => (reg_f hr h i).op (kRderiv i) hr)

theorem gradAdj_smooth (h : SmoothZ J univ) :
    SmoothZ (gradAdj J) univ :=
  let ⟨_, hr, h⟩ := h.exists_regularZ_ge 0
  (gradAdj_regular hr h).smoothZ

theorem gradAdj_price (hr : 0 ≤ r) (h : RegularZ r J univ) (hp : Price p J) :
    Price (p - r) (gradAdj J) := by
  have pf (i : Fin 3) : Price p (f J i) := by
    intro x
    rw [← zero_add p]
    exact (price_cross (exactPrice_ksph_val x).price (hp.apply x)).apply i
  exact fun x => .neg (.sum fun i _ => (price_deriv hr (reg_f hr h i) (pf i) i).apply x)

theorem gradAdj_lifts (hr : 0 ≤ r) {J : A → KS2 → V3}
    (hf : ∀ a ∈ s, RegularZ r (J a) univ)
    (hl : LiftsOn (Function.uncurry J) (s ×ˢ univ)) :
    LiftsOn (fun z => gradAdj (J z.1) z.2) (s ×ˢ univ) :=
  .neg (.sum fun i _ => lifts_deriv hr (fun _ ha => reg_f hr (hf _ ha) i)
    ((lifts_cross lifts_snd hl).apply i) i)

theorem gradAdj_arc (hr : 0 ≤ r) {J : K → KS2 → V3}
    (hf : ∀ t ∈ delta, RegularZ r (J t) univ)
    (ha : Arc J) :
    Arc (fun t => gradAdj (J t)) :=
  fun x => .neg (.sum fun i _ => (arc_deriv hr (fun _ ht => reg_f hr (hf _ ht) i)
    (fun y => (arc_cross (.const _) (ha.apply y)).apply i) i).apply x)

omit [KmanTheory] in
private theorem compute (J : KS2 → V3) (x : KS2) :
    gradAdj J x = -∑ i, kRderiv i (f J i) x := rfl

theorem gradAdj_add (h : SmoothZ J univ) (k : SmoothZ L univ) :
    gradAdj (J + L) = gradAdj J + gradAdj L := by
  funext x
  rw [Pi.add_apply, compute, compute, compute, ← neg_add, ← Finset.sum_add_distrib]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
  have e : f (J + L) i = f J i + f L i := funext fun y => congrFun (cross_add ..) i
  rw [e]
  exact ((KS2.frame_dif (smooth_f h i) i x).add (KS2.frame_dif (smooth_f k i) i x)).difZ

theorem gradAdj_smul (h : SmoothZ J univ) (c : K) :
    gradAdj (c • J) = c • gradAdj J := by
  funext x
  rw [Pi.smul_apply, compute, compute, smul_neg, Finset.smul_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
  have e : f (c • J) i = c • f J i := funext fun y => congrFun (cross_smul ..) i
  rw [e]
  exact ((KS2.frame_dif (smooth_f h i) i x).const_smul c).difZ

theorem gradAdj_rotate (h : SmoothZ J univ) (q : KS3) (x : KS2) :
    gradAdj (fun y => q.rotateᵀ *ᵥ J (KS2.rotate q y)) x =
      gradAdj J (KS2.rotate q x) := by
  let R := KS2.rotate q
  let M y := q.rotateᵀ *ᵥ J (R y)
  have e (i) : f M i = fun y => ∑ j, q.rotate j i • f J j (R y) :=
    funext fun y => congrFun (mixed q y.1 _) i
  have d (i) :
      kRderiv i (f M i) x = ∑ j, q.rotate j i • kRderiv i (f J j ∘ R) x := by
    rw [e]
    refine HasDifZ.difZ (.sum fun j _ => ?_)
    exact (KS2.frame_dif ((smooth_f h j).pre (KS2.rot_tight q)
      (mapsTo_univ ..)) i x).const_smul _
  rw [compute M, compute]
  simp only [d]
  rw [Finset.sum_comm]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  change (q.rotate *ᵥ (fun i => kRderiv i (f J j ∘ KS2.rotate q) x)) j = _
  rw [KS2.rotate_kRderiv (smooth_f h j), rot_unrot]

end Wave.Through

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
