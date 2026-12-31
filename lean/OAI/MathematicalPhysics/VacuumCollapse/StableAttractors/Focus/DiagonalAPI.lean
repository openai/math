module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.PencilMaps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Rows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyAPI

/-!
# Wave pencil identities and diagonal law (V K2–4)

* Scaling between outer and axial conventions.
* Exact deletion identity between full and regularized wave residuals.
* At a standing base, wave diagonal splits as a slow linearized residual
  plus transport on the amplitude (and amplitude linearized residual
  times p, absent in outer diagonal). At null base, eikonal diagonal.
* By polynomiality these give exact changes of any series coefficient
  when inputs change leaving all earlier ticks fixed.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

open ER

variable {R : Type*} [CommRing R]

/-! ### Scaling -/

namespace Pencil
variable (P : Pencil R) {s v : R}

theorem scale_p (s v : R) : (P.scale s v).p = v * P.p := by
  simp [p, scale]

theorem scale_G (s v : R) : (P.scale s v).G = P.G := by
  funext i
  simp [G, scale, Slot.weight]

theorem scale_q (s v : R) : (P.scale s v).q = P.q := by
  funext i
  simp [q, scale, Slot.weight]

theorem scale_A (s v : R) : (P.scale s v).A = s • P.A := by
  funext i
  simp [A, scale, Slot.weight]

theorem scale_ddot (s v : R) : (P.scale s v).ddot = s • P.ddot := by
  funext i
  simp [ddot, scale, Slot.weight]

theorem scale_drive (s v : R) : (P.scale s v).drive = s^2 • P.drive := by
  funext i
  simp [drive, scale, Slot.weight, Port.weight]

theorem scale_slow (s v : R) : (P.scale s v).slow = P.slow.scale s := by
  funext i
  cases i <;> simp [slow, Inp.mk, Inp.scale, IdI.weight, G, G1, G2, settings, scale,
    Slot.weight, Port.weight]

theorem scale_g (h : s*v = 1) : (P.scale s v).g = P.g := by
  funext i
  simp [g, scale_p, scale_G, scale_A]
  linear_combination P.p * P.A i * h

theorem scale_g1 (h : s*v = 1) :
    (P.scale s v).g1 = s • P.g1 := by
  funext i j
  simp [g1, G1, p, A1, q, dot, scale, Slot.weight]
  linear_combination s * P .p * P (.A1 i j) * h

theorem scale_g2 (h : s*v = 1) :
    (P.scale s v).g2 = s^2 • P.g2 := by
  funext i j k
  simp [g2, G2, p, A2, q1, dot, q, dot1, scale, Slot.weight]
  linear_combination s^2 * P .p * P (.A2 i j k) * h

theorem scale_regular (h : s*v = 1) :
    (P.scale s v).regular = P.regular.scale s := by
  rw [regular, regular, scale_g _ h, scale_g1 _ h, scale_g2 _ h]
  funext i
  cases i <;> simp [Inp.mk, Inp.scale, IdI.weight, settings, scale, Slot.weight, Port.weight]

theorem scale_total (h : s*v = 1) (a : R) :
    (P.scale s v).total (s*a) = (P.total a).scale s := by
  simp only [total, scale_g P h, scale_g1 P h, scale_g2 P h, scale_q, scale_ddot]
  funext i
  cases i <;> simp [Inp.mk, Inp.scale, IdI.weight, settings, scale, Slot.weight, Port.weight]
  ring

variable [Algebra ℚ R]

theorem scale_eik (s v : R) : (P.scale s v).eik = P.eik := by
  rw [eik, eik, scale_G, scale_q]

omit [Algebra ℚ R] in
private theorem bil_smul (r : R) (g : Ten R) (x y : Four R) :
    Raw.bil (r • g) x y = r * Raw.bil g x y := by
  simp [Raw.bil, unpack, Finset.mul_sum, mul_assoc]

theorem scale_wave (h : s*v = 1) :
    (P.scale s v).wave = s^2 • P.wave := by
  rw [wave, wave, scale_G, scale_drive, scale_regular P h, scale_g P h, scale_A,
    scale_q, scale_ddot, bil_smul, Inp.num_scale, Inp.den_scale]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem scale_full (h : s*v = 1) (a : R) :
    (P.scale s v).full (s*a) = s^2 • P.full a := by
  rw [full, full, scale_G, scale_drive, scale_total P h, Inp.num_scale, Inp.den_scale]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Pencil

variable [Algebra ℚ R]

/-! ### Driven diagonal -/

open DualNumber

theorem driven_eq_zero {j : Inp R} {u b : Ten R} {r : R}
    (hu : Raw.IsInv j.g u) (hr : unpack u 0 0 * r = 1)
    (he : j.F u r = b) :
    driven j b = 0 := by
  rw [driven, Inp.num_eq_F hu hr, he, sub_self]

private def first : PolyRel Unit R[ε] R :=
  mapPoly (TrivSqZeroExt.fstHom R R R).toRingHom

omit [Algebra ℚ R] in
private theorem dual_mul_zero (a b : R[ε]) (x y : R)
    (ha : a.fst = x) (hb : b.fst = 0) (hd : b.snd = y) :
    a*b = ⟨0, x*y⟩ := by
  ext
  · simp [hb]
  · rw [snd_mul, ha, hb, hd, mul_zero, add_zero]
    rfl

theorem driven_var {j : Inp R} {u b : Ten R} {r : R}
    (hu : Raw.IsInv j.g u) (hr : unpack u 0 0 * r = 1)
    (he : j.F u r = b) (k : Inp R) (c : Ten R) :
    driven (withVar j k) (withVar b c) =
      withVar 0 (j.den • (j.linF u r k - c)) := by
  rw [driven, Inp.num_eq_F (j := withVar j k) (hu.withVar k.g)
    (Raw.mul_withR _ hr _), ← smul_sub]
  funext i
  refine dual_mul_zero _ _ _ _ ?_ ?_ rfl
  · exact Inp.den.polyrel first 0 (fun _ => withVar j k) j (fun _ => rfl)
  · apply sub_eq_zero.mpr
    have hf := Inp.F.polyrel first 0 0
      (fun _ => withVar j k) j (fun _ => rfl)
      (fun _ => withU u k.g) u (fun _ => rfl)
      (fun _ => withR u r k.g) r rfl i
    rw [he] at hf
    exact hf

theorem den_mul {j : Inp R} {u : Ten R} {r : R}
    (hu : Raw.IsInv j.g u) (hr : unpack u 0 0 * r = 1) :
    j.den * r = Raw.det j.g ^ 2 := by
  rw [Inp.den, Raw.adj_eq hu]
  change _ * (Raw.det _ * unpack u 0 0) * _ = _
  rw [mul_assoc, mul_assoc, hr, mul_one, sq]

/-! ### Wave diagonal -/

namespace Pencil
variable {P : Pencil R} {u : Ten R} {r : R}

omit [Algebra ℚ R] in
theorem Quiet.regular (h : P.Quiet) : P.regular = P.slow := by
  have hm : P.g = P.G := by simp [g, h.A]
  have h1 : P.g1 = P.G1 := funext fun s => by simp [g1, h.A1, h.dot]
  have h2 : P.g2 = P.G2 :=
    funext fun s => funext fun t => by simp [g2, h.A2, h.dot, h.dot1]
  rw [Pencil.regular, slow, hm, h1, h2]

theorem Standing.wave (h : P.Standing u r) : P.wave = 0 := by
  rw [Pencil.wave, h.toQuiet.regular, h.ddot, smul_zero, sub_zero]
  change _ • driven P.slow P.drive = _
  rw [driven_eq_zero (j := P.slow) h.inv h.norm h.eq, smul_zero]

/-- Mixed jets of the amplitude coming from differentiating the phase. -/
@[expose] def mixedJet (P : Pencil R) (h : Ten R) (dh : Four (Ten R)) : Inp R :=
  Inp.mk 0 (fun s => P.q s • h)
    (fun s t => P.q1 s t • h + P.q s • dh t + P.q t • dh s) 0

omit [Algebra ℚ R] in
set_option backward.isDefEq.respectTransparency.types false in
private theorem regular_var (h : P.Quiet) (Q : Pencil R) :
    regular (withVar P Q) =
      withVar P.slow (Q.slow + P.p • Q.amp + P.mixedJet Q.dot Q.dot1) := by
  have hA (i) : P (.A i) = 0 := congrFun h.A i
  have hA1 (s i) : P (.A1 s i) = 0 := congrFun (congrFun h.A1 s) i
  have hA2 (s t i) : P (.A2 s t i) = 0 := congrFun (congrFun (congrFun h.A2 s) t) i
  have hd (i) : P (.dot i) = 0 := congrFun h.dot i
  have hd1 (s i) : P (.dot1 s i) = 0 := congrFun (congrFun h.dot1 s) i
  funext i
  cases i <;> ext <;>
    simp [regular, slow, amp, mixedJet, Inp.mk, g, g1, g2, G, G1, G2, A, A1, A2,
      p, q, q1, dot, dot1, settings, withVar, hA, hA1, hA2, hd, hd1, add_assoc]

theorem via_mixedJet (P : Pencil R) (u h : Ten R) (dh : Four (Ten R)) :
    P.transport u h dh = Raw.wave u (P.mixedJet h dh).q +
      Raw.eFirst P.G u P.G1 P.slow.a (P.mixedJet h dh).p := by
  unfold transport
  refine congrArg (· + Raw.eFirst _ _ _ _ _) ?_
  funext i
  have symm :
      (∑ s, ∑ t, unpack u s t * (P.q s * dh t i)) =
        ∑ s, ∑ t, unpack u s t * (P.q t * dh s i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [unpack_swap]
  simp only [mixedJet, Inp.q, Inp.mk, Raw.wave, two_smul, Raw.mv, trQ, Pi.add_apply,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    symm, Finset.sum_mul, mul_assoc]
  abel

private theorem lin_mixed (hu : Raw.IsInv P.G u) (r : R) (h : Ten R) (dh : Four (Ten R)) :
    P.slow.linF u r (P.mixedJet h dh) = r • P.transport u h dh := by
  rw [Inp.linF_decomp (j := P.slow) hu]
  have hz : Inp.mk (P.mixedJet h dh).g 0 0 (P.mixedJet h dh).data = 0 := by
    funext i; cases i <;> rfl
  rw [hz, (P.slow.linF_linear u r).map_zero, add_zero, via_mixedJet]
  rfl

omit [Algebra ℚ R] in
set_option backward.isDefEq.respectTransparency.types false in
private theorem correction (h : P.Quiet) (Q : Pencil R)
    (d : R[ε]) (x y : Four R[ε]) :
    (d * Raw.bil (A (withVar P Q)) x y) • ddot (withVar P Q) = 0 := by
  have ha (i) : P (.A i) = 0 := congrFun h.A i
  have hb : (Raw.bil (A (withVar P Q)) x y).fst = 0 := by
    simp [Raw.bil, unpack, A, withVar, ha, TrivSqZeroExt.fst_sum]
  have hc (i) : (ddot (withVar P Q) i).fst = 0 := congrFun h.ddot i
  ext <;> simp [hb, hc]

omit [Algebra ℚ R] in
private theorem dual_smul (a : R[ε]) (b : Ten R) :
    a • withVar 0 b = withVar 0 (a.fst • b) := by
  funext i
  exact dual_mul_zero a (withVar 0 b i) _ _ rfl rfl rfl

theorem wave_var (h : P.Standing u r) (Q : Pencil R) :
    wave (withVar P Q) = withVar 0 (P.waveDiag u r Q) := by
  have hd : (Raw.det (G (withVar P Q))).fst = Raw.det P.G :=
    Raw.det.polyrel first (fun _ => G (withVar P Q)) P.G fun _ => rfl
  rw [wave, correction h.toQuiet, sub_zero, regular_var h.toQuiet]
  change _ • driven _ (withVar P.drive Q.drive) = _
  rw [driven_var (j := P.slow) h.inv h.norm h.eq, dual_smul, hd, waveDiag,
    (P.slow.linF_linear u r).map_add, lin_mixed h.inv, add_sub_right_comm,
    smul_smul, smul_add, smul_smul]
  have hm : Raw.det P.G * P.slow.den * r = Raw.det P.G ^ 3 := by
    rw [mul_assoc, den_mul (j := P.slow) h.inv h.norm]
    change Raw.det P.G * Raw.det P.G ^ 2 = _
    exact (pow_succ' _ 2).symm
  rw [hm]

/-- Wave diagonal law (deleted equation; outer or inner). -/
theorem step_wave (h : P.Standing u r)
    {Q : Pencil R} {X Y : Pencil (Rows R)} {i : Tone} (hi : i ≠ 0)
    (step : ∀ s, Rows.Step i (X s) (Y s) (P s) (Q s))
    (s : IdS) :
    Rows.Step i (X.wave s) (Y.wave s) 0 (P.waveDiag u r Q s) := by
  have H := wave.polyrel (Rows.Step.poly hi) (fun b => cond b X Y) (withVar P Q) step s
  rw [wave_var h] at H
  exact H

/-! ### Eikonal diagonal -/

theorem eik_eq (hu : Raw.IsInv P.G u) :
    P.eik = Raw.det P.G * Raw.quad u P.q := by
  rw [eik, Raw.quad, Raw.adj_eq hu, bil_smul]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem quad_snd (u h : Ten R) (x y : Four R) :
    (Raw.quad (withU u h) (withVar x y)).snd =
      2 * Raw.bil u x y - Raw.quad h (Raw.mv u x) := by
  rw [← Raw.quad_raiseBoth, two_mul]
  conv_rhs => lhs; rhs; rw [Raw.bil_comm]
  simp only [Raw.quad, Raw.bil, TrivSqZeroExt.snd_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [withU, withVar, unpack]
  ring

theorem eik_var (hu : Raw.IsInv P.G u) (hn : Raw.quad u P.q = 0) (Q : Pencil R) :
    eik (withVar P Q) = ⟨0, P.eikDiag u Q⟩ := by
  rw [eik_eq (P := withVar P Q) (hu.withVar Q.G), eikDiag]
  refine dual_mul_zero _ _ _ _ ?_ ?_ (quad_snd _ _ _ _)
  · exact Raw.det.polyrel first (fun _ => G (withVar P Q)) P.G fun _ => rfl
  · rw [← hn]
    exact Raw.quad.polyrel first 0 0
      (fun _ => withU u Q.G) u (fun _ => rfl)
      (fun _ => q (withVar P Q)) P.q (fun _ => rfl)

/-- Eikonal diagonal law at null base. -/
theorem step_eik (hu : Raw.IsInv P.G u) (hn : Raw.quad u P.q = 0)
    {Q : Pencil R} {X Y : Pencil (Rows R)} {i : Tone} (hi : i ≠ 0)
    (step : ∀ s, Rows.Step i (X s) (Y s) (P s) (Q s)) :
    Rows.Step i X.eik Y.eik 0 (P.eikDiag u Q) := by
  have H := eik.polyrel (Rows.Step.poly hi) (fun b => cond b X Y) (withVar P Q) step
  rw [eik_var hu hn] at H
  exact H

/-! ### Restoring the deleted wave term -/

variable (P)

private theorem resolvent :
    P.p * Raw.bil P.A (Raw.mv (Raw.adj P.G) P.q) (Raw.mv (Raw.adj P.g) P.q) =
      Raw.det P.g * P.eik - Raw.det P.G * Raw.quad (Raw.adj P.g) P.q := by
  let x := Raw.mv (Raw.adj P.G) P.q
  let y := Raw.mv (Raw.adj P.g) P.q
  have hm : Raw.bil P.g x y - Raw.bil P.G x y = P.p * Raw.bil P.A x y := by
    simp [g, Raw.bil, unpack, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [← hm, Raw.bil_comm P.G, ← Raw.dot_mv, ← Raw.dot_mv]
  dsimp only [x, y]
  rw [Raw.mv_mv_adj, Raw.mv_mv_adj, dotProduct_smul, dotProduct_smul]
  rw [dotProduct_comm, Raw.dot_mv, dotProduct_comm, Raw.dot_mv]
  rfl

private theorem reduced_total (a : R) (u : Ten R) :
    (P.total a).reduced u = P.regular.reduced u + (a * Raw.quad u P.q) • P.ddot := by
  unfold Inp.reduced Raw.reduced
  have hw : Raw.wave u (P.total a).q =
      Raw.wave u P.regular.q + (a * Raw.quad u P.q) • P.ddot := by
    funext i
    simp only [Raw.wave, Inp.q, regular, total, Inp.mk, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_add, Finset.sum_add_distrib, Raw.quad, Raw.bil, add_right_inj,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hw, add_right_comm]
  rfl

private theorem num_total (a : R) :
    (P.total a).num = P.regular.num +
      (Raw.det P.g * (a * Raw.quad (Raw.adj P.g) P.q)) • P.ddot := by
  let u := Raw.adj P.g
  let d := Raw.det P.g
  have hz : Raw.quad 0 P.q = 0 := by simp [Raw.quad, Raw.bil, unpack]
  have hn : Raw.quad (-u) P.q = -Raw.quad u P.q := by
    simp [Raw.quad, Raw.bil, unpack, Finset.sum_neg_distrib]
  change (P.total a).homogen u d =
    P.regular.homogen u d + (d * (a * Raw.quad u P.q)) • P.ddot
  funext i
  simp only [Inp.homogen, reduced_total, hz, hn, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination d * (a * Raw.quad u P.q) * P.ddot i *
    (half_add_half : (half : R) + half = 1)

/-- Exact deletion identity, without any metric-invertibility requirement. -/
theorem full_eq {a : R} (ha : P.p * a = 1) :
    P.full a = P.wave + (a * P.eik * Raw.det P.g ^ 2) • P.ddot := by
  have hr :
      Raw.bil P.A (Raw.mv (Raw.adj P.G) P.q) (Raw.mv (Raw.adj P.g) P.q) =
        a * (Raw.det P.g * P.eik - Raw.det P.G * Raw.quad (Raw.adj P.g) P.q) := by
    rw [← resolvent, ← mul_assoc, mul_comm a P.p, ha, one_mul]
  rw [full, wave, hr, num_total,
    show (P.total a).den = P.regular.den from rfl]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem full_eq_wave {a : R} (ha : P.p * a = 1) (he : P.eik = 0) :
    P.full a = P.wave := by
  rw [full_eq P ha, he, mul_zero, zero_mul, zero_smul, add_zero]

/-! ### Specializations -/
variable {P}

private theorem transport_via_lin (hu : Raw.IsInv P.G u) (h : Ten R) (dh : Four (Ten R)) :
    P.transport u h dh = P.slow.linF u 1 (P.mixedJet h dh) := by
  rw [lin_mixed hu, one_smul]

theorem transport_add (hu : Raw.IsInv P.G u) (g h : Ten R)
    (dg dh : Four (Ten R)) :
    P.transport u (g+h) (dg+dh) =
      P.transport u g dg + P.transport u h dh := by
  have hm : P.mixedJet (g+h) (dg+dh) = P.mixedJet g dg + P.mixedJet h dh := by
    funext i
    cases i <;> simp [mixedJet, Inp.mk, smul_add] <;> ring
  simp only [transport_via_lin hu, hm, (P.slow.linF_linear u 1).map_add]

theorem transport_smul (hu : Raw.IsInv P.G u) (a : R) (h : Ten R) (dh : Four (Ten R)) :
    P.transport u (a • h) (a • dh) = a • P.transport u h dh := by
  have hm : P.mixedJet (a • h) (a • dh) = a • P.mixedJet h dh := by
    funext i
    cases i <;> simp [mixedJet, Inp.mk] <;> ring
  simp only [transport_via_lin hu, hm, (P.slow.linF_linear u 1).map_smul]

theorem transport_zero (hu : Raw.IsInv P.G u) :
    P.transport u 0 0 = 0 := by
  simpa using transport_smul hu 0 0 0

theorem standing_flat (hu : Raw.IsInv P.G u) (hr : unpack u 0 0 * r = 1)
    (hq : P.Quiet) (hslow : P.slow = Inp.mk P.G 0 0 0) (hd : P.drive = 0) :
    P.Standing u r :=
  ⟨hq, hu, hr, by rw [hslow, hd, Inp.F_flat]⟩

theorem transport_flat (P : Pencil R) (u : Ten R)
    (hslow : P.slow = Inp.mk P.G 0 0 0) (h : Ten R) (dh : Four (Ten R)) :
    P.transport u h dh =
      (2 : R) • (∑ s, Raw.mv u P.q s • dh s) + P.trQ u • h := by
  have h1 : P.G1 = 0 := congrArg Inp.p hslow
  have ha : P.slow.a = 0 := congrArg Inp.a hslow
  rw [transport, h1, ha, Raw.eFirst_flat, add_zero]

theorem waveDiag_flat (hu : Raw.IsInv P.G u) (hr : unpack u 0 0 * r = 1)
    (hslow : P.slow = Inp.mk P.G 0 0 0) (Q : Pencil R)
    (hs : Q.settings = 0) (hd : Q.drive = 0) :
    P.waveDiag u r Q = (Raw.det P.G ^ 3) •
      (Raw.wave u (Q.G2 + P.p • Q.A2) + P.transport u Q.dot Q.dot1) := by
  have hm : Q.slow + P.p • Q.amp =
      Inp.mk (Q.G + P.p • Q.A) (Q.G1 + P.p • Q.A1) (Q.G2 + P.p • Q.A2) 0 := by
    funext i
    cases i
    · rfl
    · rfl
    · rfl
    · simp [slow, amp, Inp.mk, hs]
  rw [waveDiag, hm, hd, sub_zero, hslow, Inp.linF_flat, smul_smul, mul_assoc,
    den_mul (j := Inp.mk P.G 0 0 0) hu hr, smul_add, pow_succ' _ 2]
  rfl

end Pencil

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
