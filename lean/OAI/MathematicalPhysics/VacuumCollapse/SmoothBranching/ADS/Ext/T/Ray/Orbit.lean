module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorTRayMoment

/-!
# Deck translations, scaling and the wheel action

Moves used in the optical integral. Also how to check vanishing drift of
such an integral. In the main case its square near a point is

`(J-αP)² + (I-βP)²`,

and the Hamiltonian on that wheel orbit is invariant in directions
transverse to the resonant line (directions annihilating `(1,α,β)`).
In the transition we may change this formula, provided the Hamiltonian is
now itself invariant under the whole wheel.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Set Ultra

section
variable {F : Type} [Field F]

theorem basept_add (a b c d a' b' c' d' : F) :
    basept a b c d + basept a' b' c' d' = basept (a+a') (b+b') (c+c') (d+d') := by
  funext i; fin_cases i <;> rfl

theorem basept_zero : basept 0 0 0 (0 : F) = 0 := by funext i; fin_cases i <;> rfl

theorem move_move (t a b t' a' b' : F) (z) :
    move t a b (move t' a' b' z) = move (t'+t) (a'+a) (b'+b) z := by
  simp [move,add_assoc,basept_add]

theorem move_zero (z : DeckPt F) : move 0 0 0 z = z := by simp [move,basept_zero]

theorem move_comm (t a b t' a' b' : F) (z) :
    move t a b (move t' a' b' z) = move t' a' b' (move t a b z) := by
  rw [move_move,move_move,add_comm t,add_comm a,add_comm b]

theorem zoom_move (r t a b : F) (z) :
    Plate.zoom r (move t a b z) = move t a b (Plate.zoom r z) := rfl

theorem P_zoom (r : F) (z) : P (Plate.zoom r z) = r * P z := rfl
theorem J_zoom (r : F) (z) : J (Plate.zoom r z) = r * J z := rfl
theorem b_zoom (r : F) (z) : b (Plate.zoom r z) = r * b z := rfl
theorem pos_zoom (r : F) (z) : pos (Plate.zoom r z) = pos z := rfl

theorem P_move (t a b : F) (z) : P (move t a b z) = P z := rfl
theorem j_move (t a b : F) (z) : j (move t a b z) = j z := rfl
theorem pos_move (t a b : F) (z) : pos (move t a b z) = pos z := add_zero _

theorem j_zoom {r : F} (n : r ≠ 0) (z) : j (Plate.zoom r z) = j z :=
  mul_div_mul_left _ _ n

namespace Rig
variable (s : Rig F)
theorem k_move (t a b z) : s.k (move t a b z) = s.k z := rfl

theorem k_zoom {r} (n : r ≠ 0) (z) : s.k (Plate.zoom r z) = s.k z := by
  rw [k,k,P_zoom,b_zoom,mul_left_comm s.q,mul_div_mul_left _ _ n]

theorem translate_add (a b z) : s.translate (a+b) z = s.translate a (s.translate b z) := by
  unfold translate
  simp only [Pi.add_apply,move_move]
  congr 1 <;> ring

theorem translate_zero (z) : s.translate 0 z = z := by simp [translate,move_zero]

variable [LinearOrder F]

theorem table_zoom {r} (n : r ≠ 0) (a z) :
    s.Table a (Plate.zoom r z) ↔ s.Table a z := by
  simp [Table,pos_zoom,j_zoom n,k_zoom _ n]

theorem table_move (t a b c z) : s.Table c (move t a b z) ↔ s.Table c z := by
  simp [Table,pos_move,j_move,k_move]

namespace Bounds
variable {s : Rig F} (h : s.Bounds)
include h

theorem q_pos : 0 < s.q := h.t_pos.trans_le h.q.1
theorem u_pos : 0 < s.u := h.t_pos.trans_le h.u.1
variable [IsStrictOrderedRing F]

theorem L_ne : s.L ≠ 0 :=
  abs_pos.mp ((inv_pos.mpr (pow_pos h.t_pos _)).trans_le h.L.1)

theorem edge_pos : 0 < s.edge := (inv_pos.mpr h.t_pos).trans_le h.edge

theorem tiny : s.t < 1 := h.small.trans_lt (by norm_num)

theorem table_mono {a b z} (m : s.Table a z) (l : a ≤ b) : s.Table b z :=
  have r := mul_le_mul_of_nonneg_right l h.edge_pos.le
  ⟨m.1.trans l,m.2.1.trans r,m.2.2.trans r⟩

end Bounds
end Rig
end

variable [Zoom]

namespace Rig
variable (s : Rig K)

theorem act_add (a b z) : s.act (a+b) z = s.act a (s.act b z) := by
  rw [act,smul_add,translate_add]; rfl

theorem act_zero (z) : s.act 0 z = z := by rw [act,smul_zero,translate_zero]

theorem act_move (a t x y z) :
    s.act a (move t x y z) = move t x y (s.act a z) :=
  move_comm ..

theorem act_zoom (a r z) : s.act a (Plate.zoom r z) = Plate.zoom r (s.act a z) := rfl

/-- Wheel parameters for displacements `x`, `y` in ζ, φ and turn t. -/
def offset (x y t : K) := triple ((x+y)/circle) ((y/s.L)/circle) (t/circle)

theorem offset_dot (n) (x y t) :
    pairZ n (s.offset x y t) =
      (n 0*x + s.freq n 1*y + n 2*t)/circle := by
  simp only [pairZ_pi,pairZ_k,offset,Fin.sum_univ_three,triple_0,triple_1,triple_2,freq]
  ring

end Rig

namespace Rotor
variable (g : Rotor) (s : Rig K)

theorem point_move (t x y z) : g.point s (move t x y z) = g.point s z := by
  simp [point,j_move,pos_move,Rig.k_move]

theorem point_zoom {r} (n : r ≠ 0) (z) : g.point s (Plate.zoom r z) = g.point s z := by
  simp [point,j_zoom n,pos_zoom,Rig.k_zoom _ n]

theorem turn_P (t z) : P (g.turn s t z) = P z := rfl

theorem turn_J (t z) : J (g.turn s t z) = J z := rfl

theorem turn_move (a t x y z) :
    g.turn s a (move t x y z) = move t x y (g.turn s a z) := by
  simp only [turn,j_move,point_move]
  simp only [move,Pi.add_apply,basept_0,basept_1,basept_2,basept_add,add_zero]
  rw [add_right_comm (z.1 1) x,add_right_comm (z.1 2) y]
  rfl

theorem turn_zoom {r} (n : r ≠ 0) (a z) :
    g.turn s a (Plate.zoom r z) = Plate.zoom r (g.turn s a z) := by
  simp only [turn,j_zoom n,P_zoom,J_zoom,point_zoom _ _ n]
  rw [mul_left_comm s.q r,mul_assoc r]
  exact Prod.ext rfl (by funext i; fin_cases i <;> rfl)

theorem wheel_move (a t x y z) :
    g.wheel s a (move t x y z) = move t x y (g.wheel s a z) := by
  simp only [wheel,turn_move]
  exact move_comm ..

theorem wheel_zoom {r} (n : r ≠ 0) (a z) :
    g.wheel s a (Plate.zoom r z) = Plate.zoom r (g.wheel s a z) := by
  simp only [wheel,turn_zoom _ _ n,zoom_move]

theorem wheel_act (a b z) :
    g.wheel s a (s.act b z) = s.act b (g.wheel s a z) :=
  wheel_move ..

theorem wheel_P (a z) : P (g.wheel s a z) = P z := rfl

theorem wheel_offset (bd : s.Bounds) (x y t z) :
    g.wheel s (s.offset x y t) z = move 0 x y (g.turn s t z) := by
  simp only [wheel,Rig.offset,triple_0,triple_1,triple_2,
    mul_div_cancel₀ _ circle_ne,mul_div_cancel₀ _ bd.L_ne,add_sub_cancel_right]

namespace Action
variable {g : Rotor} {s : Rig K} {e : K} {w : ℝ} (h : g.Action s e w)
variable {z : E}
include h

theorem wheel_add (p : 0 < P z) (a b) :
    g.wheel s (a+b) z = g.wheel s a (g.wheel s b z) := by
  simp only [wheel,Pi.add_apply,mul_add,h.turn_add _ _ p,turn_move,move_move,zero_add]
  congr 1 <;> abel

theorem wheel_zero (p : 0 < P z) : g.wheel s 0 z = z := by
  simp [wheel,h.turn_zero p,move_zero]

theorem periodic {F : E → K} (d : Deck s F) (st : Autonomous F)
    (p : 0 < P z) : PeriodicZ (fun a => F (g.wheel s a z)) := by
  intro a b k
  dsimp only
  rw [add_comm a,h.wheel_add p]
  let y := g.wheel s a z
  have py : 0 < P y := p
  have v := h.turn_circle (cartInt_k.mp (cartInt_pi.mp k 2)) py
  let φ := s.L * (circle*b 1)
  let ζ := circle*b 0 - φ
  let t := (circle*b 2 - s.r*ζ - s.v*φ)/s.u
  change F (move 0 ζ φ (g.turn s (circle*b 2) y)) = F y
  rw [v,← st (z := move 0 ζ φ y) py t,move_move,zero_add,add_zero,add_zero]
  exact d py k

end Action

/-- The normalized actions agree, and even the oscillator points agree
up to rotation. -/
structure Same (z y : E) : Prop where
  ratio : j y = j z
  rot : ∃ a, g.point s y = spin a (g.point s z)

theorem same_move (t x y z) : g.Same s z (move t x y z) :=
  ⟨rfl,0,by rw [point_move,spin_zero]⟩

theorem same_zoom {r} (n : r ≠ 0) (z) : g.Same s z (Plate.zoom r z) :=
  ⟨j_zoom n _,0,by rw [point_zoom _ _ n,spin_zero]⟩

variable {g : Rotor} {s : Rig K} {e : K} {w : ℝ} {z y : E}

theorem Same.sq (k : g.Same s z y) :
    sqSize (g.point s y) = sqSize (g.point s z) := by
  obtain ⟨_,r⟩ := k.rot
  rw [r,sq_spin]

theorem Same.disk (k : g.Same s z y) (m) :
    g.onDisk s m y ↔ g.onDisk s m z := by rw [onDisk,onDisk,k.ratio,k.sq]

theorem Same.moment (k : g.Same s z y) (h : g.Action s e w) :
    g.moment (j y) (g.point s y) = g.moment (j z) (g.point s z) := by
  obtain ⟨_,r⟩ := k.rot
  rw [r,k.ratio,h.moment_spin]

theorem Action.same_wheel (h : g.Action s e w) (p : 0 < P z) (a) :
    g.Same s z (g.wheel s a z) := by
  refine ⟨rfl,?_⟩
  simp only [wheel,point_move]
  exact h.point_turn _ p

end Rotor

/-! ## Drift -/

section
variable [ArcTheory] {f g : E → K} {z : E}

theorem dPhase (h : HolAt f z) (v : E) :
    difZ f z v = v.1 0 * Plate.dt f z +
      (∑ i : Fin 3, v.1 i.succ * Plate.dx f z i) +
      ∑ i, v.2 i * Plate.dp f z i := by
  have e : v = v.1 0 • ((Pi.single 0 1,0) : E) +
        (∑ i : Fin 3, v.1 i.succ • ((Pi.single i.succ 1,0) : E)) +
        ∑ i, v.2 i • ((0,Pi.single i 1) : E) := by
    simp only [Fin.sum_univ_three]
    ext i <;> fin_cases i <;> simp
  nth_rw 1 [e]
  simp only [h.difZ_dir_add,h.difZ_dir_sum,h.difZ_dir_smul]
  rfl

theorem dDrift (h : HolAt f z) (k : HolAt g z) :
    Plate.drift g f z = Plate.dt f z - difZ g z (field f z) := by
  rw [Plate.drift,dPhase h,dPhase k]
  simp only [Plate.charVec,field,Fin.cons_zero,Fin.cons_succ,Pi.neg_apply,
    neg_mul,Finset.sum_neg_distrib]
  simp only [mul_comm]
  ring

theorem holDrift (h : HolAt f z) (k : HolAt g z) :
    HolAt (Plate.drift g f) z := by
  have l : HolAt (Plate.charVec g) z := by
    unfold Plate.charVec
    refine (holAt_pi_iff.mpr ?_).pair (HolAt.neg (holAt_pi_iff.mpr ?_))
    · intro i
      cases i using Fin.cases
      · simp only [Fin.cons_zero]
        exact .const _
      simp only [Fin.cons_succ]
      exact k.holAt_difZ_const _
    · intro i; exact k.holAt_difZ_const _
  exact (h.holAt_difZ _).comp (f := fun x => (x,Plate.charVec g x)) (HolAt.id.pair l)

theorem fill_radial (h : HolAt f z) (p : 0 < P z)
    (m : ∀ y, 0 < P y → b y ≠ 0 → f y = 0) : f z = 0 := by
  by_cases e : b z = 0
  · refine ((h.hasDifZ (0,triple 0 0 1)).limZ_value.congr (g := fun _ => 0) ?_).uniq (.const 0)
    unfold b at e
    filter_upwards [eventually_ne_puncturedZ] with t ht
    apply m
    · simpa [P] using p
    · simp [b,e,ht]
  exact m z p e

end

/-- A phase component. -/
def boost (t x y : K) : E := (basept t x y 0,0)

section

variable {f : E → K} {z : E}

theorem boost_move (a t x y : K) (z) :
    z + a • boost t x y = move (a*t) (a*x) (a*y) z := by
  refine Prod.ext (congrArg (z.1 + ·) ?_) ?_
  · funext i; fin_cases i <;> simp [boost]
  · simp [move,boost]

theorem boost_dif (t x y)
    (h : ∀ a, f (move (a*t) (a*x) (a*y) z) = f z) :
    difZ f z (boost t x y) = 0 := by
  rw [← difZ_line]
  simp only [boost_move,h]
  exact (HasDifZ.const _).difZ

theorem static_dt (h : ∀ t, f (move t 0 0 z) = f z) : Plate.dt f z = 0 := by
  have e : boost 1 0 0 = (Pi.single 0 1,0) := by
    refine Prod.ext ?_ rfl; funext i; fin_cases i <;> simp [boost]
  rw [Plate.dt,← e]
  exact boost_dif _ _ _ (by simp [h])

theorem boost_delta [ArcTheory] (k : HolAt f z) (t x y) :
    difZ f z (boost t x y) =
      t * Plate.dt f z + x * Plate.dx f z 0 + y * Plate.dx f z 1 := by
  rw [dPhase k]
  simp [boost,Fin.sum_univ_three,add_assoc]

/-- Integral equal to P in a neighborhood and Hamiltonian axially symmetric
at the point: that's enough. -/
theorem axial_drift [ArcTheory] (k : HolAt f z) (a : ∀ x, f (move 0 x 0 z) = f z)
    {Y : E → K} (eq : P =ᶠ[nhdsZ z] Y) : Plate.drift f Y z = 0 := by
  have h := boost_dif (z := z) (f := f) 0 1 0 (by simp [a])
  rw [boost_delta k,zero_mul,zero_mul,one_mul,zero_add,add_zero] at h
  have d : HasDifZ P z (Plate.charVec f z) (-Plate.dx f z 0) :=
    (HasDifZ.id (x := z) (v := Plate.charVec f z)).snd.apply 0
  rw [Plate.drift,(d.congr eq).difZ,h,neg_zero]

end

namespace Rotor.Action
variable [ArcTheory] {g : Rotor} {s : Rig K} {e : K} {w : ℝ} {z : E} {H : E → K}
variable (h : g.Action s e w)
include h

/-- Drift constraint on P,J,I combined. -/
theorem annihilate (bd : s.Bounds) (p : 0 < P z) (k : HolAt H z) (x y t)
    (a : ∀ u, H (g.wheel s (s.offset (u*x) (u*y) (u*t)) z) = H z) :
    x * P (Plate.charVec H z) + y * J (Plate.charVec H z) +
      t * Plate.drift H (g.I s) z = 0 := by
  have dt : Plate.dt (g.I s) z = 0 :=
    static_dt (by intro; simp only [Rotor.I,P_move,j_move,point_move])
  let f (u : K) := g.turn s (u*t) z + u • boost 0 x y
  have d := (h.turn_deriv p).dir_smul t
  rw [smul_eq_mul,mul_one] at d
  have d' : HasDifZ (fun u => g.turn s (u*t) z) 0 1 (t • field (g.I s) z) :=
    d.congr_line (Filter.Eventually.of_forall (fun _ => by simp))
  have v : HasDifZ f 0 1 (t • field (g.I s) z + boost 0 x y) := by
    apply d'.add
    exact (HasDifZ.id.smul' (.const (boost 0 x y))).congr_value (by simp)
  have ez : f 0 = z := by simp [f,h.turn_zero p]
  have eq : (fun u => H (f u)) = fun _ => H z := by
    funext u
    unfold f
    rw [boost_move,mul_zero,← wheel_offset _ _ bd,a]
  have r := v.comp (show HolAt H (f 0) from ez.symm ▸ k)
  rw [ez,eq,k.difZ_dir_add,k.difZ_dir_smul,boost_delta k,smul_eq_mul] at r
  rw [dDrift (h.I.holAt p) k,dt]
  change x * (-Plate.dx H z 0) + y * (-Plate.dx H z 1) + _ = _
  linear_combination -(r.uniq (.const (H z)))

theorem resonant_drift (bd : s.Bounds) (p : 0 < P z) (k : HolAt H z) (α β : K)
    (a : ∀ x y t, x+α*y+β*t = 0 →
      H (g.wheel s (s.offset x y t) z) = H z)
    {Y : E → K} (l : HolAt Y z) (n : Y z ≠ 0)
    (square : ∀ᶠ u in nhdsZ z,
      (J u - α*P u)^2 + (g.I s u - β*P u)^2 = (Y u)^2) :
    Plate.drift H Y z = 0 := by
  let v := Plate.charVec H z
  have r : J v = α * P v := by
    have e := h.annihilate bd p k (-α) 1 0 (fun u => a _ _ _ (by ring))
    unfold v; linear_combination e
  have q : difZ (g.I s) z v = β * P v := by
    have e := h.annihilate bd p k (-β) 0 1 (fun u => a _ _ _ (by ring))
    unfold Plate.drift at e
    unfold v; linear_combination e
  have vt := HasDifZ.id (x := z) (v := v)
  have P' : HasDifZ P z v (P v) := vt.snd.apply 0
  have J' : HasDifZ J z v (J v) := vt.snd.apply 1
  have d := (((J'.sub ((HasDifZ.const α).mul P')).pow 2).add
    ((((h.I.holAt p).hasDifZ v).sub ((HasDifZ.const β).mul P')).pow 2)).congr square
  have e := ((l.hasDifZ v).pow 2).uniq d
  rw [q,r] at e
  simp [n] at e
  exact e

private theorem axi (bd : s.Bounds) (p : 0 < P z) (k : HolAt H z)
    (a : ∀ t, H (g.wheel s t z) = H z) :
    Plate.dx H z 0 = 0 ∧ Plate.dx H z 1 = 0 ∧ Plate.drift H (g.I s) z = 0 := by
  have r (x y t) : x * (-Plate.dx H z 0) + y * (-Plate.dx H z 1) +
      t * Plate.drift H (g.I s) z = 0 :=
    h.annihilate bd p k x y t (fun _ => a _)
  exact ⟨by simpa using r 1 0 0, by simpa using r 0 1 0, by simpa using r 0 0 1⟩

omit h in
private theorem det_drift (H Y : E → K) (z) (l : HolAt Y z)
    (dt : Plate.dt Y z = 0)
    (a : Plate.dx H z 0 = 0) (b : Plate.dx H z 1 = 0)
    (c : Plate.dx Y z 0 = 0) (d : Plate.dx Y z 1 = 0) :
    Plate.drift H Y z =
      Plate.dp H z 2 * Plate.dx Y z 2 - Plate.dx H z 2 * Plate.dp Y z 2 := by
  rw [Plate.drift,dPhase l,dt]
  simp only [Plate.charVec,Fin.cons_succ,Pi.neg_apply]
  rw [Fin.sum_univ_three,Fin.sum_univ_three,a,b,c,d]
  ring

/-- Used in the transition. It's enough to check away from turning points,
as we will apply `fill_radial`. -/
theorem central_drift (bd : s.Bounds) (p : 0 < P z) (k : HolAt H z)
    (a : ∀ t, H (g.wheel s t z) = H z)
    {Y : E → K} (l : HolAt Y z)
    (c : ∀ t, Y (g.wheel s t z) = Y z)
    (st : ∀ t, Y (move t 0 0 z) = Y z)
    (n : Plate.dp (g.I s) z 2 ≠ 0) :
    Plate.drift H Y z = 0 := by
  obtain ⟨u,v,r⟩ := h.axi bd p k a
  obtain ⟨U,V,R⟩ := h.axi bd p l c
  have i := h.I.holAt p
  have t : Plate.dt (g.I s) z = 0 :=
    static_dt (by intro; simp only [Rotor.I,P_move,j_move,point_move])
  obtain ⟨m,M,_⟩ := h.axi bd p i (by
    intro t
    rw [Rotor.I,Rotor.I,wheel_P,(h.same_wheel p t).moment h])
  rw [det_drift _ _ z l (static_dt st) u v U V]
  rw [det_drift _ _ z i t u v m M] at r
  rw [det_drift _ _ z i t U V m M] at R
  apply (mul_eq_zero.mp _).resolve_left n
  linear_combination Plate.dp Y z 2 * r - Plate.dp H z 2 * R

end Rotor.Action

theorem Engine.regular_point
    [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory]
    [RenderIntegrationTheory] [TransferTheory] [FilterTheory]
    {g : Rotor} {s : Rig K} {e : K} {w : ℝ} {r : Hy Tape} {q : Hy ℝ}
    (h : Engine g e w r s q)
    {z : E} (p : 0 < P z) (n : b z ≠ 0) :
    Plate.dp (g.I s) z 2 ≠ 0 := by
  have u : (g.point s z).2 ≠ 0 := div_ne_zero n (mul_ne_zero h.q_pos.ne' p.ne')
  rw [Plate.dp,h.dI p.ne']
  simp [P,J,b,pos,u,(h.denAvgPos ..).ne']

/-! ## Orbit projections -/

abbrev C := Triple K

def realMode (g : Rotor) (s : Rig K) (F : E → K) (n : C) (z : E) : K :=
  (mode (g.wheel s) F n z).re

def project (g : Rotor) (s : Rig K) (F : E → K)
    (box : C) (mask : E → C → K) (z : E) :=
  ∫ᶻ n, mask z n * realMode g s F n z ∂gridBoxZ (-box) box

def axialMean (F : E → K) (z : E) :=
  ∫ᶻ a : K, F (move 0 (circle*a) 0 z) ∂unitZ

private theorem real_integral {A : Type} (μ : MeasureZ A) (f : A → KC) :
    (integralZ μ f).re = ∫ᶻ a, (f a).re ∂μ := map_integralZ μ f KC.reₗ

theorem realMode_eq (g s F n z) :
    realMode g s F n z = ∫ᶻ a, (circle * ((-n) ⬝ᵥ a)).cos * F (g.wheel s a z) ∂unitZ := by
  rw [realMode,mode,fourierCoeffZ_apply,real_integral]
  simp [smul_eq_mul,waveZ,KC.wave,pairZ_pi,dotProduct,circle]

/-- Project values on related orbits scale as expected. -/
theorem project_scale {g : Rotor} {s : Rig K} {F : E → K}
    {z y} {r} {mask : E → C → K}
    (h : ∀ a, F (g.wheel s a y) = r * F (g.wheel s a z))
    (m : mask y = mask z) (box) :
    project g s F box mask y = r * project g s F box mask z := by
  have k n : realMode g s F n y = r * realMode g s F n z := by
    rw [realMode_eq,realMode_eq,← integralZ_const_mul]
    exact integralZ_congr (fun _ _ => by rw [h,mul_left_comm _ r])
  rw [project,project,← integralZ_const_mul]
  exact integralZ_congr (fun _ _ => by rw [k,m,mul_left_comm _ r])

theorem box_price {p} {box n : C} (b : Price p box)
    (m : n ∈ (gridBoxZ (-box) box).set) : Price p n := by
  intro i
  obtain ⟨-,l,r⟩ := mem_gridBoxZ_set_k.mp (mem_gridBoxZ_set_pi.mp m i)
  exact (b i).of_abs_le ((abs_le.mpr ⟨l,r⟩).trans (le_abs_self _))

/-- Orbit Fourier hypotheses. -/
structure Orbit (g : Rotor) (s : Rig K) (F : E → K) (z : E) : Prop where
  periodic : PeriodicZ (fun a => KC.ofK (F (g.wheel s a z)))
  lifts : Lifts (fun a => KC.ofK (F (g.wheel s a z)))

namespace Rotor.Action
variable [FourierTheory] {g : Rotor} {s : Rig K} {e : K} {w : ℝ}
    {F : E → K} {z : E} (h : g.Action s e w)
include h

theorem mode_wheel (o : Orbit g s F z) (p : 0 < P z) {n} (k : CartInt n) (a) :
    mode (g.wheel s) F n (g.wheel s a z) =
      waveZ n a • mode (g.wheel s) F n z := by
  unfold mode
  simp only [← h.wheel_add p]
  exact fourierCoeffZ_translate o.lifts o.periodic a k

theorem mode_charge (o : Orbit g s F z) (p : 0 < P z)
    (ax : ∀ a x, F (move 0 x 0 (g.wheel s a z)) = F (g.wheel s a z))
    {n} (k : CartInt n) (m : mode (g.wheel s) F n z ≠ 0) : n 0 = 0 := by
  by_contra n0
  let t := (2 * n 0)⁻¹
  let a := triple t 0 0
  have v : waveZ n a = -1 := by
    convert KC.phase_pi using 1
    rw [waveZ,KC.wave]
    congr 1
    simp [pairZ_pi,a,Fin.sum_univ_three,t]
    field_simp
  have r : g.wheel s a z = move 0 (circle*t) 0 z := by
    simp [a,wheel,h.turn_zero p]
  have eq := h.mode_wheel o p k a
  rw [v,r,neg_smul,one_smul] at eq
  simp only [mode,wheel_move,ax] at eq
  apply m
  unfold mode
  linear_combination eq / 2

theorem project_invariant (o : Orbit g s F z) (p : 0 < P z)
    {mask : E → C → K} {box : C} (a)
    (m : mask (g.wheel s a z) = mask z)
    (q : ∀ n ∈ (gridBoxZ (-box) box).set, mask z n ≠ 0 → pairZ n a = 0) :
    project g s F box mask (g.wheel s a z) = project g s F box mask z := by
  apply integralZ_congr
  intro n k
  rw [m]
  dsimp only
  by_cases e : mask z n = 0
  · rw [e,zero_mul,zero_mul]
  rw [realMode,h.mode_wheel o p (mem_gridBoxZ_set.mp k).1,waveZ,q n k e,KC.wave_zero,one_smul]
  rfl

theorem project_eq [IntegrationTheory] (o : Orbit g s F z) (p : 0 < P z)
    {mask : E → C → K} {box : C}
    (keep : ∀ n, CartInt n → mode (g.wheel s) F n z ≠ 0 →
      n ∈ (gridBoxZ (-box) box).set ∧ mask z n = 1) :
    project g s F box mask z = F z := by
  obtain ⟨u,q⟩ := exists_price box
  have x := congrFun (synthZ_fourierCoeffZ o.lifts o.periodic
    ⟨u,fun n k m => box_price q (keep n k m).1⟩) 0
  rw [synthZ_zero_index,h.wheel_zero p,
    gridZ_eq_gridBoxZ ((lifts_fourierCoeffZ o.lifts).mono (subset_univ _))
      (fun n k m => (keep n k m).1)] at x
  have y := congrArg KC.re x
  rw [real_integral,KC.ofK_re] at y
  rw [← y]
  apply integralZ_congr
  intro n k
  change mask z n * realMode g s F n z = realMode g s F n z
  by_cases m : mode (g.wheel s) F n z = 0
  · simp [realMode,m]
  rw [(keep n (mem_gridBoxZ_set.mp k).1 m).2,one_mul]

end Rotor.Action

theorem axial_scale {F : E → K} {z y r}
    (h : ∀ x, F (move 0 x 0 y) = r * F (move 0 x 0 z)) :
    axialMean F y = r * axialMean F z := by
  rw [axialMean,axialMean,← integralZ_const_mul]
  exact integralZ_congr (fun _ _ => h _)

theorem axial_eq [IntegrationTheory] {F : E → K} {z}
    (h : ∀ x, F (move 0 x 0 z) = F z) : axialMean F z = F z := by
  simp [axialMean,h,integralZ_const,unitZ_mass]

theorem triple_int {a b c} (x : IntK a) (y : IntK b) (z : IntK c) :
    CartInt (triple a b c) := by
  rw [cartInt_pi]
  intro i; rw [cartInt_k]
  fin_cases i
  exact x
  exact y
  exact z

theorem deck_period {s : Rig K} {F : E → K} (d : Deck s F) (st : Autonomous F)
    {z} (p : 0 < P z) {a} (k : IntK a) :
    F (move 0 (circle*a) 0 z) = F z := by
  have r := d p (triple_int k .zero .zero)
  simp [Rig.act,Rig.translate] at r
  suffices ∀ t, F (move t (circle*a) 0 z) = F (move 0 (circle*a) 0 z) by
    rwa [this] at r
  intro t
  simpa [move_move] using st (z := move 0 (circle*a) 0 z) p t

theorem axial_shift [IntegrationTheory] {s : Rig K} {F : E → K}
    (d : Deck s F) (st : Autonomous F)
    {z} (p : 0 < P z)
    (l : Lifts (fun a => F (move 0 (circle*a) 0 z))) (x) :
    axialMean F (move 0 x 0 z) = axialMean F z := by
  have k : PeriodicZ (fun a => F (move 0 (circle*a) 0 z)) := by
    intro a b n
    simpa [move_move,mul_add] using
      deck_period d st (z := move 0 (circle*a) 0 z) p (cartInt_k.mp n)
  unfold axialMean
  rw [← unitZ_translate (x/circle) k l]
  simp [move_move,mul_add,mul_div_cancel₀ _ circle_ne,add_comm x]

/-! ## The projected graph and its integral

Conclusions for rather general resonance masks and measures of alignment.
This separates the exact symplectic calculations from resonance estimates,
width and lifting calculations.
-/

structure Bell where
  box : C
  mask : E → C → K
  rim : E → K
  gain : E → K

namespace Bell
variable (d : Bell) (s : Rig K) (g : Sheet)

def H (z : E) :=
  (1 - d.rim z) * axialMean g.target z +
    d.rim z * project g.rotor s g.target d.box d.mask z

def Y (z : E) := d.gain z * P z

def Silent (z : E) : Prop :=
  ∀ n ∈ (gridBoxZ (-d.box) d.box).set, d.mask z n ≠ 0 → n = 0

def Line (z : E) : Prop :=
  ∃ α β : K,
    (∀ n ∈ (gridBoxZ (-d.box) d.box).set, d.mask z n ≠ 0 →
      s.freq n 1 = n 0*α ∧ n 2 = n 0*β) ∧
    ∀ᶠ u in nhdsZ z, (J u - α*P u)^2 + (g.rotor.I s u - β*P u)^2 = d.Y u^2

structure Rings : Prop where
  same : ∀ ⦃z y⦄, 0 < P z → 0 < P y → g.rotor.Same s z y →
    d.rim y = d.rim z ∧ d.mask y = d.mask z ∧ d.gain y = d.gain z
  core : ∀ ⦃z⦄, 0 < P z → d.rim z = 1 → d.Silent z ∨ d.Line s g z
  outside : ∀ ⦃z⦄, 0 < P z → d.rim z ≠ 1 →
    d.Silent z ∧ ∀ᶠ u in nhdsZ z, d.gain u = 1
  positive : ∀ ⦃z⦄, 0 < P z → 0 < d.gain z

structure Captures : Prop where
  core : ∀ ⦃z⦄, 0 < P z → d.rim z ≠ 0 →
    g.rotor.onDisk s ((s.t^6)⁻¹) z
  outside : ∀ ⦃z⦄, 0 < P z → d.rim z ≠ 1 →
    ¬ g.rotor.onDisk s ((s.t^3)⁻¹) z
  zero : ∀ ⦃z⦄, 0 < P z →
    0 ∈ (gridBoxZ (-d.box) d.box).set ∧ d.mask z 0 = 1
  charged : ∀ ⦃z n⦄, 0 < P z → g.rotor.onDisk s ((s.t^3)⁻¹) z →
    CartInt n → g.Resonance s n z →
      n ∈ (gridBoxZ (-d.box) d.box).set ∧ d.mask z n = 1

namespace Rings

variable {d : Bell} {s : Rig K} {g : Sheet} {z : E}
variable (h : d.Rings s g)
include h

theorem H_conic (c : Conic g.target) : Conic (d.H s g) := by
  intro z r p q
  have k := h.same (y := Plate.zoom r z) p (mul_pos q p)
    (g.rotor.same_zoom s q.ne' z)
  have w a : g.target (g.rotor.wheel s a (Plate.zoom r z)) =
      r * g.target (g.rotor.wheel s a z) := by
    rw [Rotor.wheel_zoom _ _ q.ne']; exact c (by exact p) q
  rw [H,H,k.1,project_scale w k.2.1, axial_scale (z := z) (r := r) (fun x => c (z := move 0 x 0 z) p q)]
  ring

theorem Y_conic : Conic d.Y := by
  intro z r p q
  have k := h.same (y := Plate.zoom r z) p (mul_pos q p)
    (g.rotor.same_zoom s q.ne' z)
  rw [Y,Y,k.2.2,P_zoom,mul_left_comm]

theorem H_deck (c : Deck s g.target) : Deck s (d.H s g) := by
  intro z p a k
  have u := h.same (y := s.act a z) p p (g.rotor.same_move ..)
  have w b : g.target (g.rotor.wheel s b (s.act a z)) =
      1 * g.target (g.rotor.wheel s b z) := by
    rw [Rotor.wheel_act,one_mul]
    exact c (by exact p) k
  have v x : g.target (move 0 x 0 (s.act a z)) =
      1 * g.target (move 0 x 0 z) := by
    rw [← Rig.act_move,one_mul]; exact c (by exact p) k
  rw [H,H,u.1,project_scale w u.2.1,axial_scale v,one_mul,one_mul]

theorem Y_deck : Deck s d.Y := by
  intro z p a k
  rw [Y,Y,(h.same (y := s.act a z) p p (g.rotor.same_move ..)).2.2]; rfl

variable [FourierTheory] [IntegrationTheory]
variable {e : K} {w : ℝ}

theorem outer_shift (A : g.rotor.Action s e w) (bd : s.Bounds)
    (dc : Deck s g.target) (st : Autonomous g.target)
    (o : Orbit g.rotor s g.target z) (l : Lifts (fun a => g.target (move 0 (circle*a) 0 z)))
    (p : 0 < P z) (out : d.rim z ≠ 1) (x) :
    d.H s g (move 0 x 0 z) = d.H s g z := by
  let t := s.offset x 0 0
  have k := h.same (y := g.rotor.wheel s t z) p p (A.same_wheel p t)
  have m := A.project_invariant o p (box := d.box) t k.2.1 (by
    intro n u v; rw [(h.outside p out).1 n u v]; simp)
  have v : g.rotor.wheel s t z = move 0 x 0 z := by
    rw [Rotor.wheel_offset _ _ bd,A.turn_zero p]
  rw [v] at k m
  rw [H,H,k.1,m,axial_shift dc st p l]

theorem drift [ArcTheory] (A : g.rotor.Action s e w) (bd : s.Bounds)
    (dc : Deck s g.target) (st : Autonomous g.target)
    (o : Orbit g.rotor s g.target z) (l : Lifts (fun a => g.target (move 0 (circle*a) 0 z)))
    (p : 0 < P z) (hh : HolAt (d.H s g) z) (hy : HolAt d.Y z)
    (n : Plate.dp (g.rotor.I s) z 2 ≠ 0) :
    Plate.drift (d.H s g) d.Y z = 0 := by
  by_cases eq : d.rim z ≠ 1
  · apply axial_drift hh (h.outer_shift A bd dc st o l p eq)
    filter_upwards [(h.outside p eq).2] with u v
    rw [Y,v,one_mul]
  rw [not_ne_iff] at eq
  have k t := h.same (y := g.rotor.wheel s t z) p p (A.same_wheel p t)
  have inv t (q : ∀ n ∈ (gridBoxZ (-d.box) d.box).set, d.mask z n ≠ 0 → pairZ n t = 0) :
      d.H s g (g.rotor.wheel s t z) = d.H s g z := by
    rw [H,H,(k t).1,eq,A.project_invariant o p _ (k t).2.1 q]
    simp
  rcases h.core p eq with s | ⟨α,β,r,v⟩
  · apply A.central_drift bd p hh _ hy _ _ n
    · intro t; exact inv t (by intro n u v; rw [s n u v]; simp)
    · intro t; rw [Y,Y,(k t).2.2]; rfl
    · intro t; rw [Y,Y,(h.same (y := move t 0 0 z) p p (g.rotor.same_move ..)).2.2]; rfl
  · refine A.resonant_drift bd p hh α β ?_ hy (mul_pos (h.positive p) p).ne' v
    intro x y t e
    apply inv
    intro n u k
    obtain ⟨u,v⟩ := r n u k
    rw [Rig.offset_dot,u,v]
    linear_combination n 0 * e / circle

end Rings

theorem Captures.exact [FourierTheory] [IntegrationTheory]
    {d : Bell} {s : Rig K} {g : Sheet} {e : K} {w : ℝ} {z : E}
    (h : d.Captures s g) (A : g.rotor.Action s e w)
    (o : Orbit g.rotor s g.target z) (norm : g.Normal s)
    (p : 0 < P z) : d.H s g z = g.target z := by
  have r (n : d.rim z ≠ 0) :
      project g.rotor s g.target d.box d.mask z = g.target z := by
    apply A.project_eq o p
    intro k a m
    by_cases eq : k = 0
    · subst k; exact h.zero p
    have c := norm.inner p (h.core p n) a eq m
    refine h.charged p ?_ a c
    by_contra off
    refine c.charged (A.mode_charge o p ?_ a m)
    intro t x
    exact norm.outer (z := g.rotor.wheel s t z) p
      (fun u => off (((A.same_wheel p t).disk _).mp u)) 0 x
  unfold H
  by_cases eq : d.rim z = 1
  · rw [r (by rw [eq]; exact one_ne_zero),eq]; ring
  rw [axial_eq (fun x => norm.outer p (h.outside p eq) 0 x)]
  by_cases n : d.rim z = 0
  · rw [n]; ring
  rw [r n]; ring

end Bell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray
