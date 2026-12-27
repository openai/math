module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Split

/-!
# Two-sided spectral gap for the vertical operator
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace CY
open Common.Hodge

variable {p : Nat.Primes} {I J K : Band}

open S Band Step
open scoped Fast

/-- Cut at level k(a+1), i.e. high slots have slot index n ≥ a+1. -/
structure Wave (s : Step p) (J : Band) (a : ℕ) : Prop where
  h : Ready p J a

namespace Wave

variable {s : Step p} {a : ℕ} (w : Wave s J a) (b : Slot p a)

def inc (_w : Wave s J a) (b : Slot p a) : s.L J b.n →L[ℚ_[p]] S p J :=
  (ContinuousLinearMap.mul ℚ_[p] _ (s.phase J b.n b.i)).comp (s.L J b.n).toSubmodule.subtypeL

lemma norm_inc (x) : ‖w.inc b x‖ = ‖x‖ :=
  s.norm_phase_mul (w.h.mono b.le) _ _

lemma atom_inc (j) : s.atom J (b,j) = w.inc b (lm p J (s.k b.n) j) := rfl

def d : s.L J b.n →L[ℚ_[p]] s.L J b.n :=
  s.op (w.h.mono b.le) b.i

lemma act (x) : s.D (w.inc b x) = w.inc b (w.d b x) :=
  s.D_phase (w.h.mono b.le) _ _

lemma d_base (z : b.i = 0) (x) : (w.d b x).val = s.D x.val := by
  rw [d,coe_op,desk_apply,z]
  simp [D_apply]

lemma d_upper (x) : ‖w.d b x‖ ≤ B.radX p J.lo (b.n+1) * ‖x‖ := by
  have r := w.h.mono b.le
  by_cases z : b.i = 0
  · change ‖(w.d b x).val‖ ≤ _
    rw [d_base _ _ z,norm_boundary,res_D,res_D]
    exact max_le
      ((s.D_level (r.sub J.pt_lo) (res_mem (s.rk r) _ x.property)).trans
        (mul_le_mul s.δ_lt.le (norm_res ..) (norm_nonneg _) (Ready.rad_pos ..).le))
      ((s.D_level (r.sub J.pt_hi) (res_mem (s.rk r) _ x.property)).trans
        (mul_le_mul (s.δ_lt.le.trans ((rad_anti ..).antitone J.le))
          (norm_res ..) (norm_nonneg _) (Ready.rad_pos ..).le))
  exact (s.op_norms r (show New p b.i from ⟨Nat.pos_of_ne_zero z,b.bound⟩) x).2

def unit (hb : a < b.n) : s.L J b.n ≃L[ℚ_[p]] s.L J b.n :=
  ContinuousLinearEquiv.ofBijective (w.d b)
    (LinearMap.ker_eq_bot.mpr (s.inj_op (w.h.mono b.le) (b.new hb)))
    (LinearMap.range_eq_top.mpr (s.surj_op (w.h.mono b.le) (b.new hb)))

def slot (m : ℕ) : s.L J b.n →L[ℚ_[p]] s.L J b.n :=
  if hb : a < b.n then ((w.unit b hb).symm.toContinuousLinearMap)^m else 0

lemma slot_zero (x) : w.slot b 0 x = if a < b.n then x else 0 := by
  by_cases h : a < b.n <;> simp [slot,h]

lemma slot_low (hb : ¬ a < b.n) (m) : w.slot b m = 0 := _root_.dite_eq_right hb

lemma d_slot (m x) : w.d b (w.slot b (m+1) x) = w.slot b m x := by
  unfold slot
  split
  · rw [pow_succ', mul_apply_eq_comp]
    exact ContinuousLinearEquiv.apply_symm_apply (w.unit b _) _
  · simp

lemma slot_d (m x) : w.slot b (m+1) (w.d b x) = w.slot b m x := by
  unfold slot
  split
  next hb =>
    rw [pow_succ,mul_apply_eq_comp,
      show (w.unit b hb).symm.toContinuousLinearMap (w.d b x)=x from
        (w.unit b hb).symm_apply_apply x]
  · simp

lemma slot_bound (m x) :
    ‖w.slot b m x‖ ≤ (B.radX p J.hi (a+2))⁻¹ ^ m * ‖x‖ := by
  have pos := Ready.rad_pos p J.hi (a+2)
  by_cases hb : a < b.n
  · induction m with
    | zero => simp [slot_zero,hb]
    | succ m ih =>
      rw [pow_succ',mul_assoc,le_inv_mul_iff₀ pos]
      exact (mul_le_mul_of_nonneg_right ((rad_mono ..).monotone
        (show a+2 ≤ b.n+1 by omega)) (norm_nonneg _)).trans
          ((s.op_norms (w.h.mono b.le) (b.new hb) _).1.trans
          ((congrArg norm (w.d_slot b m x)).trans_le ih))
  rw [slot_low _ _ hb,zero_apply,norm_zero]
  positivity

/-- Inverse powers on high frequencies; F(0) is the projector. -/
def F (m : ℕ) : S p J →L[ℚ_[p]] S p J :=
  (s.frame w.h).extend fun z => w.inc z.1 (w.slot z.1 m (lm p J _ z.2))

lemma F_inc (m x) : w.F m (w.inc b x) = w.inc b (w.slot b m x) := by
  suffices e : (w.F m).comp (w.inc b) = (w.inc b).comp (w.slot b m) from
    DFunLike.congr_fun e x
  refine (level_frame (s.rk (w.h.mono b.le))).ext (fun j => ?_)
  exact (s.frame w.h).extend_e _
    (d := (B.radX p J.hi (a+2))⁻¹ ^ m)
    (by rintro ⟨b',i⟩; rw [w.atom_inc,norm_inc,norm_inc]; exact slot_bound ..) (b,j)

lemma F_bound (m x) :
    ‖w.F m x‖ ≤ (B.radX p J.hi (a+2))⁻¹ ^ m * (B.radX p J.hi a)⁻¹ * ‖x‖ :=
  have pos := Ready.rad_pos p J.hi (a+2)
  ContinuousLinearMap.le_of_opNorm_le _
    ((s.frame w.h).op_le (w.F m) (by positivity)
      (by rintro ⟨b,i⟩; rw [w.atom_inc,F_inc,norm_inc,norm_inc]; exact slot_bound ..)) x

abbrev P := w.F 0

lemma P_inc (x) : w.P (w.inc b x) = if a < b.n then w.inc b x else 0 := by
  rw [P,F_inc,slot_zero]; split <;> simp

lemma on_inc (f g : S p J →L[ℚ_[p]] S p J)
    (h : ∀ b x, f (w.inc b x)=g (w.inc b x)) (x) : f x=g x :=
  DFunLike.congr_fun ((s.frame w.h).ext (by rintro ⟨b,i⟩; rw [w.atom_inc,h])) x

lemma D_F (m x) : s.D (w.F (m+1) x) = w.F m x :=
  w.on_inc (s.D.comp (w.F (m+1))) _ (by intros; simp [F_inc,act,d_slot]) x

lemma F_D (m x) : w.F (m+1) (s.D x) = w.F m x :=
  w.on_inc ((w.F (m+1)).comp s.D) _ (by intros; simp [act,F_inc,slot_d]) x

lemma P_F (m x) : w.P (w.F m x) = w.F m x := by
  refine w.on_inc (w.P.comp (w.F m)) (w.F m) ?_ x
  intro b y
  rw [ContinuousLinearMap.comp_apply,F_inc,P_inc]
  split
  · rfl
  next h => simp [slot_low _ _ h]

lemma F_P (m x) : w.F m (w.P x) = w.F m x := by
  refine w.on_inc ((w.F m).comp w.P) (w.F m) ?_ x
  intro b y
  rw [ContinuousLinearMap.comp_apply,P_inc]
  split
  · rfl
  next h => rw [map_zero,F_inc,slot_low _ _ h]; simp


lemma P_D (x) : w.P (s.D x)=s.D (w.P x) := by
  rw [show w.P x = w.F (0+1) (s.D x) from (w.F_D ..).symm,w.D_F]

/-- Positive powers on low frequencies. -/
def G : ℕ → S p J →L[ℚ_[p]] S p J
  | 0 => .id _ _ - w.P
  | m+1 => (G m).comp s.D

lemma G0 (x) : w.G 0 x = x - w.P x := rfl

lemma G_D (m x) : w.G m (s.D x) = w.G (m+1) x := rfl

lemma D_G (m x) : s.D (w.G m x) = w.G (m+1) x := by
  rw [← G_D]
  induction m generalizing x with
  | zero => rw [G0,G0,map_sub,P_D]
  | succ _ ih => rw [← G_D,← G_D,ih]

lemma low_atom (m x) :
    ‖w.G m (w.inc b x)‖ ≤ B.radX p J.lo (a+1) ^ m * ‖x‖ := by
  have pos := Ready.rad_pos p J.lo (a+1)
  by_cases hb : a < b.n
  · have z : w.G m (w.inc b x)=0 := by
      induction m generalizing x with
      | zero => rw [G0,P_inc,_root_.ite_eq_left hb,sub_self]
      | succ _ ih => rw [← G_D,act,ih]
    rw [z,norm_zero]; positivity
  have e := le_antisymm (not_lt.mp hb) b.le
  induction m generalizing x with
  | zero =>
    rw [G0, P_inc, _root_.ite_eq_right hb, sub_zero, pow_zero, one_mul]
    exact (w.norm_inc b x).le
  | succ m ih =>
    rw [← G_D,act,pow_succ,mul_assoc]
    have t := w.d_upper b x
    rw [show B.radX p J.lo (b.n+1) = B.radX p J.lo (a+1) by rw [e]] at t
    exact (ih _).trans (mul_le_mul_of_nonneg_left t (by positivity))

lemma G_bound (m x) :
    ‖w.G m x‖ ≤ B.radX p J.lo (a+1) ^ m * (B.radX p J.hi a)⁻¹ * ‖x‖ := by
  have pos := pow_nonneg (Ready.rad_pos p J.lo (a+1)).le m
  refine ContinuousLinearMap.le_of_opNorm_le _ ((s.frame w.h).op_le (w.G m) pos ?_) x
  rintro ⟨b,i⟩
  rw [w.atom_inc,norm_inc]
  exact w.low_atom b m _


include w in
lemma ready : Ready p J (s.k (a+1)) := s.rk (w.h.mono (Nat.le_succ _))

lemma low (x) : x - w.P x ∈ s.L J (a+1) := by
  refine closure_minimal ?_ (level_closed.preimage (continuous_id.sub w.P.cont)) ((s.frame w.h).dense x)
  intro _ hx
  refine Submodule.span_induction
    (p := fun y _ => y - w.P y ∈ s.L J (a+1)) ?_ (by simp)
    (fun y z _ _ y' z' => by rw [map_add,add_sub_add_comm]; exact add_mem y' z')
    (fun _ _ _ y => by rw [map_smul,← smul_sub]; exact Subalgebra.smul_mem _ y _) hx
  rintro _ ⟨⟨b,i⟩,rfl⟩
  rw [w.atom_inc,P_inc,← w.atom_inc]
  split
  · simp
  next h => rw [sub_zero]; exact (s.grow w.h (b,i) (show b.n<a+1 by omega)).1

lemma tail (x) : IsTail (s.k (a+1)) (w.P x) := by
  intro y hy
  let f := residue.comp ((ContinuousLinearMap.mul ℚ_[p] _ y).comp w.P)
  have e : f = 0 := by
    refine (s.frame w.h).ext ?_
    rintro ⟨b,i⟩
    change residue (y*w.P _) = 0
    rw [w.atom_inc,P_inc,← w.atom_inc]
    split
    next lt =>
      rw [mul_comm,atom,mul_assoc]
      exact s.zero (w.h.mono b.le) (b.new lt)
        (mul_mem (mon_mem _ _) (level_mono w.ready (s.km.monotone lt) hy))
    · simp
  exact DFunLike.congr_fun e x

include w in
lemma disjoint {x} (hx : x ∈ s.L J (a+1)) (t : IsTail (s.k (a+1)) x) : x=0 := by
  apply nondeg
  intro y
  have := t _ (w.low y)
  rwa [sub_mul,map_sub,mul_comm (w.P y),w.tail y x hx,sub_zero] at this

lemma eq {x y} (hl : x-y ∈ s.L J (a+1)) (t : IsTail (s.k (a+1)) y) : w.P x=y := by
  apply sub_eq_zero.mp
  apply w.disjoint
  · exact (show w.P x-y=x-y-(x-w.P x) by abel) ▸ sub_mem hl (w.low x)
  intro z hz
  rw [mul_sub,map_sub,w.tail x z hz,t z hz,sub_self]

lemma eq_self {x} (t : IsTail (s.k (a+1)) x) : w.P x=x :=
  w.eq (by simp) t

lemma eq_zero {x} (hx : x ∈ s.L J (a+1)) : w.P x=0 :=
  w.eq (by rwa [sub_zero]) (fun _ _ => by simp)

lemma P_mul {x} (hx : x ∈ s.L J (a+1)) (y) : w.P (x*y)=x*w.P y := by
  apply w.eq
  · rw [← mul_sub]; exact mul_mem hx (w.low y)
  intro z hz
  rw [←mul_assoc]
  exact w.tail y _ (mul_mem hz hx)

lemma P_gal (g : Gp p) (x) : w.P (gal g x) = gal g (w.P x) := by
  apply w.eq
  · rw [←map_sub]
    exact gal_mem w.ready _ (w.low x)
  intro z hz
  rw [← residue_gal g⁻¹,map_mul,← gal_mul,inv_mul_cancel,
    show gal 1 (w.P x)=w.P x from Subtype.ext (one_smul ..),
    w.tail x _ (gal_mem w.ready _ hz),mul_zero]

lemma D_gal (s : Step p) (g : Gp p) (x : S p J) : s.D (gal g x) = gal g (s.D x) := by
  rw [D_apply,D_apply,gal_comm,map_sub]

lemma G_gal (m) (g : Gp p) (x) : w.G m (gal g x)=gal g (w.G m x) := by
  induction m with
  | zero => rw [G0,G0,P_gal,map_sub]
  | succ _ ih => rw [← D_G, ← D_G,ih,D_gal]

lemma F_gal (m) (g : Gp p) (x) : w.F m (gal g x)=gal g (w.F m x) := by
  induction m with
  | zero => exact w.P_gal ..
  | succ m ih =>
    have e : s.D (w.F (m+1) (gal g x))=s.D (gal g (w.F (m+1) x)) := by
      rw [D_F,ih,D_gal,D_F]
    have e' := congrArg (w.F (0+1)) e
    rw [F_D,F_D,P_gal,P_F,P_F] at e'
    exact e'

end Wave

open Filter Topology

lemma wave_eventually (s : Step p) (J : Band) : ∀ᶠ a in atTop, Wave s J a :=
  (Ready.eventually_ready p J).mono fun _ h => ⟨h⟩

lemma remap (s : Step p) {P : ℕ → Prop} (h : ∀ᶠ a in atTop, P (s.k (a+1))) :
    ∀ᶠ n in atTop, P n := by
  rw [← map_add_atTop_eq_nat (1+(s.b+1)), eventually_map]
  simpa [Step.k,add_assoc] using h

lemma split_frequency (p : Nat.Primes) (J : Band) :
    ∀ᶠ n : ℕ in atTop, ∀ x : S p J, ∃ y ∈ level p J n, IsTail n (x-y) := by
  obtain ⟨s,_⟩ := Step.exists_step p 1 (by decide)
  apply remap s
  filter_upwards [wave_eventually s J] with a w
  exact fun x => ⟨_,w.low x,by rw [sub_sub_cancel]; exact w.tail x⟩

lemma tendsto_rad (p : Nat.Primes) (r : Rad) :
    Tendsto (B.radX p r) atTop (𝓝 1) := by
  have p1 := Ready.p1 p
  have z : Tendsto (B.valX p r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt p1)
  unfold B.radX
  simpa using (tendsto_const_nhds (x := (p.val:ℝ))).rpow z.neg
    (Or.inl (by positivity))


/-- Wave cost bound: all three operators cost ≤η. -/
structure Fine (s : Step p) (J : Band) (a : ℕ) (η : ℝ) : Prop extends Wave s J a where
  small : (B.radX p J.hi (a+2))⁻¹ * (B.radX p J.hi a)⁻¹ ≤ η

lemma fine_eventually (s : Step p) (J : Band) (η : ℝ) (hη : 1 < η) :
    ∀ᶠ a in atTop, Fine s J a η := by
  have h : Tendsto (fun a => (B.radX p J.hi (a+2))⁻¹ * (B.radX p J.hi a)⁻¹) atTop (𝓝 1) := by
    have t := (tendsto_rad p J.hi).inv₀ one_ne_zero
    simpa using (t.comp (tendsto_add_atTop_nat 2)).mul t
  filter_upwards [wave_eventually s J,h.eventually (ge_mem_nhds hη)] with a w le
  exact ⟨w,le⟩

namespace Fine

variable {s : Step p} {a : ℕ} {η : ℝ} (w : Fine s J a η)

include w in
lemma cost : (B.radX p J.hi a)⁻¹ ≤ η :=
  le_trans (le_mul_of_one_le_left (inv_pos.mpr (Ready.rad_pos ..)).le
    ((one_le_inv₀ (Ready.rad_pos ..)).mpr (Ready.rad_lt_one ..).le)) w.small

lemma P_le (x) : ‖w.P x‖ ≤ η * ‖x‖ := by
  apply le_trans (w.F_bound 0 x)
  rw [pow_zero,one_mul]
  exact mul_le_mul_of_nonneg_right w.cost (norm_nonneg _)

lemma G_le (x) : ‖x-w.P x‖ ≤ η * ‖x‖ := by
  apply le_trans (w.G_bound 0 x)
  rw [pow_zero,one_mul]
  exact mul_le_mul_of_nonneg_right w.cost (norm_nonneg _)

lemma F_le (x) : ‖w.F 1 x‖ ≤ η * ‖x‖ := by
  apply le_trans (w.F_bound 1 x)
  rw [pow_one]
  exact mul_le_mul_of_nonneg_right w.small (norm_nonneg _)

end Fine

end CY
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
