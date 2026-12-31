module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Drum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer.Packets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Steering: coupling to the radial response kernel

At arbitrary angular cutoff. We verify that the drum meets
the control requirement `Device.Ready` of Packets, simultaneously
for a scalar and a vector sensor. As a function of (v',v,Z),
the sensor must be (v',−Z) plus any linear contribution from v.

A dual constraint seeing the scalar can be tested at homogeneous
degree 2 in (energy,z). The direct response sees the sy-stress.
Also the first jet (in q) sees the yy-stress, with a coefficient
such that these two signals reinforce one another inside the
triangle of `Steer.Moment`. The angular test can target the
yy-component at the corner, giving full detection.

If insensitive to the scalar we need degree 3, where there is
a response via the y-angular stress. Again we can target the
relevant components via the angular test.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer.Coupling

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix RealArith

open Set Sphere Spec Matrix
open Spec.Drum (Strike pitch strike)
open Real (cos sin)
open scoped Real ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed Spec.Tempo
sb_fix_matrix

variable {m : ℕ}

@[expose] public section

abbrev Mix (m : ℕ) := Data m →L[ℝ] Scalar m × Vec m

def Fair (q : Mix m) : Prop := ∀ a z, q (a, 0, z) = (a, -z)

def sense (q : Mix m) : Strike m →L[ℝ] Scalar m × Vec m :=
  q.comp (pitch.restrictScalars ℝ)

def device (q : Mix m) (d : Drum m) : Device (Source m) (Drum.Reg m) (Scalar m × Vec m) where
  B y := (d.B y).restrictScalars ℝ
  sensor := (sense q).comp (strike.restrictScalars ℝ)

def pairing (m : ℕ) : Pairing (Source m) :=
  ((Source.pick m).restrictScalars ℝ).comp
    (.pi fun g => joinPair.comp (.proj g))

end

/-! ## Projected packets -/

abbrev Study := Fin 2 → SO → ℝ

variable (L : Lane) {a : Study}

def projected (m : ℕ) (a : Study) (k : Keys) (z : ℝ) :=
  L.packetProjection (pairing m) a k z

def linked (a : Study) (k : Keys) (z : ℝ) (g : SO) :=
  joinPair (fun i => L.packet (a i) k z g)

lemma linked_part (a : Study) (k z g i j n) :
    Spec.part n (linked L a k z g i j) = L.packet (a n) k z g i j := by
  fin_cases n <;> rfl

lemma part_ext {x y : ℂ} (h : ∀ n, Spec.part n x = Spec.part n y) : x = y :=
  Complex.ext (h 0) (h 1)

lemma front (m : ℕ) (a : Study) (k z) :
    (projected L m a k z).1 =
      (Angular.pick scalarFiber m (fun g => linked L a k z g 1 1),
       Angular.pick scalarFiber m (fun g => linked L a k z g 0 1),
       Angular.pick vecFiber m (fun g j => linked L a k z g 1 j.succ.succ)) := by
  change (Source.pick m (linked L a k z)).1 = _
  rw [Source.pick_apply, Source.pickSlots_apply, Data.pick_apply]
  rfl

lemma tf (m : ℕ) (a : Study) (k z) :
    (projected L m a k z).2.2 =
      Angular.pick tfFiber m (fun g => (slots (linked L a k z g)).2.2) := by
  change (Source.pick m (linked L a k z)).2.2 = _
  rw [Source.pick_apply, Source.pickSlots_apply]

lemma sy (ha : Legal m a) (k z) :
    (projected L m a k z).1.2.1 = (k.2.1 * z) • (projected L m a k z).1.1 := by
  rw [front]
  dsimp only
  rw [← ContinuousLinearMap.map_smul_of_tower]
  congr 1
  funext g
  apply part_ext; intro n
  rw [Pi.smul_apply, map_smul, linked_part, linked_part, L.packet_sy (ha n), smul_eq_mul]

lemma yA (ha : Legal m a) (k z) :
    (projected L m a k z).1.2.2 = z • (projected L m a k 1).1.2.2 := by
  rw [front, front]
  dsimp only
  rw [← ContinuousLinearMap.map_smul_of_tower]
  congr 1
  funext g j
  apply part_ext; intro n
  rw [Pi.smul_apply, Pi.smul_apply, map_smul, linked_part, linked_part, L.packet_yA (ha n),
    smul_eq_mul]

lemma tf_congr {A B : CMat 4 4}
    (h : ∀ i j : Fin 2, A i.succ.succ j.succ.succ = B i.succ.succ j.succ.succ) :
    (slots A).2.2 = (slots B).2.2 := by
  have e : A 2 2 = B 2 2 := h 0 0
  have f : A 3 3 = B 3 3 := h 1 1
  simp [slots, h, e, f]

lemma TF_scale (ha : Legal m a) (k z) :
    (projected L m a k z).2.2 = z^2 • (projected L m a k 1).2.2 := by
  rw [tf, tf, ← ContinuousLinearMap.map_smul_of_tower]
  congr 1
  funext g
  change _ = (z^2 • slotsL (linked L a k 1 g)).2.2
  rw [← ContinuousLinearMap.map_smul_of_tower]
  apply tf_congr; intro i j
  apply part_ext; intro n
  rw [Matrix.smul_apply, map_smul, linked_part, linked_part, L.packet_AB (ha n), smul_eq_mul]

/-! ### Targeting projected slots at the corner -/

lemma scalar (x : Scalar m) :
    ∃ a, Legal m a ∧ (projected L m a L.corner 0).1.1 = x := by
  let r := L.gain L.corner * (2 * π)
  let v := r⁻¹ • x
  let a n g := Spec.part n (v (g * (L.shift L.corner)⁻¹))
  have ha : Legal m a := fun n => (v.poly.rot_right _).map (Spec.part n).toLinearMap
  have eq : (fun g => linked L a L.corner 0 g 1 1) = Angular.val (r • v) := by
    funext g
    apply part_ext; intro n
    rw [linked_part, Angular.real_smul_apply, map_smul]
    exact L.corner_yy (ha n) g (Spec.part n (v g)) (fun θ => by
      unfold a
      rw [mul_inv_cancel_right, v.frame (SO.phase_ang _ _)])
  refine ⟨a, ha, ?_⟩
  rw [front, eq, Angular.pick_val]
  exact smul_inv_smul₀ (by unfold r; have := L.gain_pos; positivity) _

lemma phase_test (v : Spec.Vec m) (g : SO) (n θ) :
    Spec.part n (v (g * SO.phase θ) 0) =
      cos θ * Spec.part n (v g 0) + sin θ * Spec.part n (v g 1) := by
  rw [← v.frame (SO.phase_ang _ _).symm, rel_phase]
  simp [SO.rot2, mulVec, dotProduct, Fin.sum_univ_two,
    -Complex.ofReal_cos, -Complex.ofReal_sin, part_real_mul]

lemma vector (x : Spec.Vec m) :
    ∃ a, Legal m a ∧ (projected L m a L.corner 1).1.2.2 = x := by
  let r := -(L.gain L.corner * π)
  let v := r⁻¹ • x
  let a n g := Spec.part n (v (g * (L.shift L.corner)⁻¹) 0)
  have ha : Legal m a := fun n =>
    (v.poly.rot_right _).map ((Spec.part n).toLinearMap.comp (LinearMap.proj 0))
  have eq : (fun g (j : Fin 2) => linked L a L.corner 1 g 1 j.succ.succ) =
      Angular.val (r • v) := by
    funext g j
    apply part_ext; intro n
    rw [linked_part, Angular.real_smul_apply, Pi.smul_apply, map_smul]
    exact L.corner_yA (ha n) g (fun k => Spec.part n (v g k)) (fun θ => by
      simpa only [a, mul_inv_cancel_right] using phase_test v g n θ) j
  refine ⟨a, ha, ?_⟩
  rw [front, eq, Angular.pick_val]
  exact smul_inv_smul₀ (neg_ne_zero.mpr (mul_ne_zero L.gain_pos.ne' Real.pi_pos.ne')) _

/-! ## Testing a scalar response kernel

R below is viewed as a function of `x=q`, tested on
the actual packet at energy e and ray parameter z.
-/

abbrev Test (m : ℕ) := Scalar m × Vec m →L[ℝ] ℝ
abbrev Kernel (m : ℕ) := ℝ → Source m →L[ℝ] ℝ

def left (p : Test m) : Scalar m →L[ℝ] ℝ :=
  p.comp (.inl ..)

def right (p : Test m) : Vec m →L[ℝ] ℝ :=
  p.comp (.inr ..)

lemma sum_parts (p : Test m) (v w) : p (v, w) = left p v + right p w := by
  rw [show (v, w) = (v, 0) + (0, w) by simp, map_add]
  rfl

structure Trait (p : Test m) (R : Kernel m) : Prop where
  cd : ContDiffAt ℝ 2 R 0
  center (T) : R 0 T = -left p T.1.2.1
  yy (T) (hz : T.1.2 = 0) (ht : T.2.2 = 0) :
    deriv R 0 T = L.κ⁻¹ * ((1 - L.κ) * left p T.1.1)
  wind (h : left p = 0) (T) (hz : T.1.2.1 = 0) (ht : T.2.2 = 0) :
    deriv R 0 T = L.κ⁻¹ * (-(2 * right p T.1.2.2))

def load (m : ℕ) (a : Study) (v : ℝ × ℝ) :=
  projected L m a (L.key v) v.2

/-- Packet with z in pennon alone frozen at 1. -/
def top (m : ℕ) (a : Study) (v : ℝ × ℝ) :=
  projected L m a (L.key v) 1

local notation "C" f => ContDiffAt ℝ 0 f (0, 0)

lemma cd_load (ha : Legal m a) : C (load L m a) :=
  ((L.cd_packetProjection (pairing m) ha contDiff_snd.snd.fst).of_le (by decide)).comp_contDiffAt _
    (L.cd_key.of_le (by decide))

lemma cd_top (ha : Legal m a) : C (top L m a) :=
  ((L.cd_packetProjection (pairing m) ha contDiff_const).of_le (by decide)).comp_contDiffAt _
    (L.cd_key.of_le (by decide))

def leading (T : Source m) : Source m := ((T.1.1, 0), T.2.1, 0)

def excess (m : ℕ) (a : Study) (v : ℝ × ℝ) : Source m :=
  ((0, v.1 • (load L m a v).1.1, (top L m a v).1.2.2), 0, v.2 • (top L m a v).2.2)

lemma cd_excess (ha : Legal m a) : C (excess L m a) :=
  (contDiffAt_const.prodMk ((contDiffAt_fst.smul (cd_load L ha).fst.fst).prodMk
    (cd_top L ha).fst.snd.snd)).prodMk
      (contDiffAt_const.prodMk (contDiffAt_snd.smul (cd_top L ha).snd.snd))

lemma load_split (ha : Legal m a) (v) :
    load L m a v = leading (load L m a v) + v.2 • excess L m a v := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
  all_goals simp [load, leading, excess, top]
  · rw [sy L ha, smul_smul, mul_comm]; rfl
  · rw [yA L ha]
  · rw [TF_scale L ha, smul_smul, sq]

def response (R : Kernel m) (a : Study) (v : ℝ × ℝ) :=
  R (back v.1 v.2) (load L m a v)

def amplitude (p : Test m) (a : Study) (v : ℝ × ℝ) :=
  left p (load L m a v).1.1

def coef := L.κ⁻¹ * (1 - L.κ)

lemma coef_pos : 0 < coef L := by
  have h := Access.weight_ge L
  rw [L.weight_eq, le_div_iff₀ L.κ_pos] at h
  exact mul_pos (inv_pos.mpr L.κ_pos) (by rarith [h])

variable {L} {R : Kernel m} {p : Test m}

lemma Trait.center_load (h : Trait L p R) (ha : Legal m a) (v) :
    R 0 (load L m a v) = -(v.1 * v.2 * amplitude L p a v) := by
  rw [h.center, load, sy L ha, map_smul]
  rfl

lemma Trait.jet_load (h : Trait L p R) (ha : Legal m a) (v) :
    deriv R 0 (load L m a v) =
      coef L * amplitude L p a v + v.2 * deriv R 0 (excess L m a v) := by
  rw [load_split L ha, map_add, h.yy _ rfl rfl, map_smul, coef, mul_assoc]
  rfl

/-- Formula for the homogeneous test. After extracting the term
with scalar amplitude, the remainder still has a factor of q, here
e² u (u/2 − 1) with u=z/e, and one more z. -/
lemma Trait.formula (h : Trait L p R) (ha : Legal m a) :
    ∃ B : ℝ × ℝ → ℝ, (C B) ∧
      (∀ e u, response L R a (e, e*u) =
        e^2 * (u * ((u/2 - 1) * coef L - 1) * amplitude L p a (e, e*u) +
          e * (u^2 * (u/2 - 1) * B (e, e*u)))) ∧
      (left p = 0 → B (0, 0) = L.κ⁻¹ * (-(2 * right p (top L m a (0, 0)).1.2.2))) := by
  obtain ⟨R₁, c₁, jet, e₁⟩ := Steer.Pulse.extract (m := 1) h.cd
  obtain ⟨R₂, c₂, -, e₂⟩ := Steer.Pulse.extract (m := 0) c₁
  refine ⟨fun v => deriv R 0 (excess L m a v) +
    (v.2/2 - v.1) * R₂ (back v.1 v.2) (load L m a v), ?_, ?_, ?_⟩
  · refine (contDiffAt_const.clm_apply (cd_excess L ha)).add
      (((contDiffAt_snd.div_const _).sub contDiffAt_fst).mul
        ((ContDiffAt.comp _ (g := R₂) ?_ Steer.Pulse.cd_back).clm_apply (cd_load L ha)))
    simpa [back] using c₂
  · intro e u
    dsimp only
    rw [response, e₁, e₂, jet]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [h.center_load ha, h.jet_load ha]
    unfold back
    dsimp only
    rarith
  · intro z
    dsimp only
    rw [h.wind z _ (by simp [excess]) (by simp [excess])]
    simp [excess]

lemma blow {F : ℝ × ℝ → ℝ} (c : C F) (u : ℝ) :
    ContDiffAt ℝ 0 (fun v : ℝ × ℝ => F (v.1, v.1*v.2)) (0, u) := by
  refine ContDiffAt.comp _ (g := F) ?_ (contDiffAt_fst.prodMk (contDiffAt_fst.mul contDiffAt_snd))
  rwa [zero_mul]

lemma Trait.focus_yy (h : Trait L p R) (ha : Legal m a)
    (hn : amplitude L p a (0, 0) < 0) :
    Focus 1 (response L R a) := by
  have c : C (amplitude L p a) :=
    contDiffAt_const.clm_apply (cd_load L ha).fst.fst
  obtain ⟨B, cd, eq, -⟩ := h.formula ha
  refine ⟨fun v => v.2 * ((v.2/2 - 1) * coef L - 1) * amplitude L p a (v.1, v.1*v.2) +
    v.1 * (v.2^2 * (v.2/2 - 1) * B (v.1, v.1*v.2)), fun u => ?_, fun u hu => ?_, eq⟩
  · refine (ContDiffAt.mul ?_ (blow c u)).add (contDiffAt_fst.mul
      (ContDiffAt.mul ?_ (blow cd u))) <;> fun_prop
  · simp only [zero_mul, add_zero]
    have hb := mul_neg_of_neg_of_pos (show u/2 - 1 < 0 by rarith [hu.2]) (coef_pos L)
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hu.1 (by rarith [hb])) hn

lemma Trait.focus_yA (h : Trait L p R) (ha : Legal m a) (z : left p = 0)
    (pos : 0 < right p (top L m a (0, 0)).1.2.2) :
    Focus 2 (response L R a) := by
  obtain ⟨B, cd, eq, b⟩ := h.formula ha
  refine ⟨fun v => v.2^2 * (v.2/2 - 1) * B (v.1, v.1*v.2), fun u => ?_,
    fun u hu => ?_, fun e u => ?_⟩
  · refine ContDiffAt.mul ?_ (blow cd u)
    fun_prop
  · simp only [zero_mul, b z]
    exact mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (sq_pos_of_pos hu.1) (by rarith [hu.2]))
      (mul_neg_of_pos_of_neg (inv_pos.mpr L.κ_pos) (by rarith [pos]))
  · simp [eq, amplitude, z]
    rarith

lemma positive_test {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E →L[ℝ] ℝ} (ne : f ≠ 0) : ∃ x, 0 < f x := by
  by_contra! h
  exact ne (ContinuousLinearMap.ext fun x => le_antisymm (h x)
    (by simpa using h (-x)))

lemma Trait.focus (h : Trait L p R) (ne : p ≠ 0) :
    ∃ a j, Legal m a ∧ j ≤ 2 ∧ Focus j (response L R a) := by
  by_cases z : left p = 0
  · have nr : right p ≠ 0 := by
      intro r
      apply ne
      apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
      simp [sum_parts, z, r]
    obtain ⟨v, pos⟩ := positive_test nr
    obtain ⟨a, ha, eq⟩ := vector L v
    exact ⟨a, 2, ha, le_rfl, h.focus_yA ha z (eq.symm ▸ pos)⟩
  · obtain ⟨v, pos⟩ := positive_test z
    obtain ⟨a, ha, eq⟩ := scalar L (-v)
    refine ⟨a, 1, ha, by decide, h.focus_yy ha ?_⟩
    change left p (projected L m a L.corner 0).1.1 < 0
    rw [eq, map_neg]
    exact neg_neg_of_pos pos

/-! ## Drum specialization -/

def listen (L : Lane) (d : Drum m) (q : Mix m) (p : Test m) : Kernel m :=
  fun x => (p.comp (device q d).sensor).comp ((device q d).B (L.Y x))

variable {d : Drum m} {q : Mix m} {δ : ℝ} {n : ℕ}

lemma listen_apply (x : ℝ) (T : Source m) :
    listen L d q p x T = p (q (pitch (strike (d.B (L.Y x) T)))) := rfl

lemma trait (h : d.Good L.q L.c δ n) (fair : Fair q)
    (cd : ContDiffAt ℝ 6 (device q d).B L.c) :
    Trait L p (listen L d q p) := by
  have c : ContDiffAt ℝ 6 (listen L d q p) 0 :=
    contDiffAt_const.clm_comp (ContDiffAt.comp _ (g := (device q d).B)
      (by rwa [L.Y_zero]) (L.cd_Y L.q_anchor.le))
  have jet (T : Source m) (hy : T.1.2.1 = 0) (ht : T.2.2 = 0) :
      ∃ v, deriv (listen L d q p) 0 T =
        L.κ⁻¹ * (left p v - 2 * right p T.1.2.2) ∧
        (T.1.2.2 = 0 → v = (1 - L.κ) • T.1.1) := by
    obtain ⟨v, dv, eq⟩ := h.jet T hy ht
    rw [(L.deriv_q (L.c_lt.trans L.m_lt)).deriv, L.slope_c] at eq
    refine ⟨v, ?_, eq⟩
    have dx := L.deriv_Y L.q_anchor.le
    rw [L.Y_zero, L.slope_c] at dx
    rw [← L.Y_zero] at dv
    have e : HasDerivAt (fun x => listen L d q p x T) _ 0 :=
      p.hasFDerivAt.comp_hasDerivAt _ (q.hasFDerivAt.comp_hasDerivAt _ (dv.scomp _ dx))
    have f := ((c.differentiableAt (by decide)).hasDerivAt.clm_apply
      (hasDerivAt_const 0 T)).unique e
    rw [map_zero, add_zero, map_smul, map_smul, fair, sum_parts] at f
    rw [f, map_neg, map_smul, smul_eq_mul, smul_eq_mul, ← sub_eq_add_neg]
  refine ⟨c.of_le (by decide), ?_, ?_, ?_⟩
  · intro T
    rw [listen_apply, L.Y_zero, h.center]
    change p (q (_, 0, 0)) = _
    rw [fair, sum_parts]
    simp
  · intro T z ht
    have zy := congrArg Prod.fst z
    have za : T.1.2.2 = 0 := congrArg Prod.snd z
    obtain ⟨v, eq, ev⟩ := jet T zy ht
    rw [eq, ev za, za, map_zero, mul_zero, sub_zero, map_smul, smul_eq_mul]
  · intro z T zy ht
    obtain ⟨v, eq, -⟩ := jet T zy ht
    simp [eq, z]

public theorem ready (hn : 6 ≤ n) (h : d.Good L.q L.c δ n)
    (hc : L.Collar δ) (fair : Fair q) :
    (device q d).Ready L (pairing m) m δ := by
  have hn' : (6 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have cd : ∀ y ∈ L.band δ, ContDiffAt ℝ 6 (device q d).B y := fun y hy =>
    (ContinuousLinearMap.restrictScalarsL ℂ (Source m) (Drum.Reg m) ℝ ℝ).contDiff.comp_contDiffAt _
      ((h.regB y hy).of_le hn')
  exact ⟨hc, cd, fun _ ne => (trait h fair (cd _ hc.center)).focus ne⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Steer.Coupling
