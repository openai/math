module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Trace.Triangular
public import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPScriStability

/-!
# Triangular scri constraints: Weyl part and complete identification

As for the connection part (`Triangular`), solve the vanishing
of tangential curvature. This determines the whole state in canonical
gauge, modulo the choice of the three charges.

Then rewrite the tangential Bianchi equations as the Weyl cascade.
By `Transport` this is equivalent to the charge laws, which in turn
allow exact integral solution on generators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Trace

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ComplexConjugate ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open Filter
open scoped Topology

open AP.Extensions

variable {e : ℝ} {L : Tilt} {S : Beam} {s : Pt → State} {p : Sky} {x : State}

/-! ### Fc fixes Weyl zero and one -/

lemma x_zero (x : State) : x.x 0 = X := by
  rw [State.x_row, Complex.ofReal_zero, zero_smul, add_zero]

lemma Aligned.chi (h : Aligned x) (ℓ) (n) :
    parts (x.chi 0 ℓ n) = (ℓ * x.ψ n, 0, -x.ψ (n+1)) := by
  unfold State.chi
  simp only [h.z, x_zero, rc_basis, flip_1]
  simp only [basis1, basis2, parts, wed, y_0, y_1, y_2, quad_0, quad_1, quad_2,
    X_0, X_1, X_2, mul_zero, sub_zero, mul_one, zero_sub, mul_neg, add_zero, zero_add]
  rw [mul_comm]

lemma Canon.fc (h : Canon e L S p x) (ℓ) :
    parts (x.fc 0 ℓ) = -(ℓ * x.ψ 0, 0, -x.ψ 1) := by
  unfold State.fc
  simp only [h.a, wed_zero, mul_zero]
  rw [parts_sub, parts_zero, zero_sub, h.aligned.chi]

lemma Ready.curl_C (hr : Ready L S p) (e) :
    spinCurl e (Crow e L S) p = (lam L p * weyl0 L S p, 0, -weyl1 e L S p) := by
  simp only [spinCurl, Crow, quad_1, quad_0, quad_2, dvS_const, dz_const, dzBar_const,
    dvS_conj, hr.dv (dot L S), dzBar_conj, map_mul, conj_lam, mul_zero, sub_zero, zero_sub]
  rfl

structure Written (e : ℝ) (L : Tilt) (S : Beam) (s : Pt → State) (p : Sky) : Prop where
  ready : Ready L S p
  diff : DifferentiableAt ℝ s (here p)
  near : ∀ᶠ q in 𝓝 p, Canon e L S q (s (here q))

lemma Written.at_pt (h : Written e L S s p) : Canon e L S p (s (here p)) :=
  h.near.self_of_nhds

lemma Written.fc (h : Written e L S s p) :
    slot e L s p 2 = 0 ↔ (s (here p)).ψ 0 = weyl0 L S p ∧ (s (here p)).ψ 1 = weyl1 e L S p := by
  rw [slot_c, h.at_pt.fc, lam_def, curl_here h.diff.state_c (h.near.mono fun _ h => h.c),
    h.ready.curl_C, ← sub_eq_add_neg, sub_eq_zero, eq_comm,
    Prod.mk.injEq, Prod.mk.injEq, and_iff_right rfl, mul_right_inj' h.ready.nz, neg_inj]

/-! ### Fq

Fq is real. The involution on the trio of components swaps
the last two frame indices; thus swaps components 01 and 02 while
sending 12 to its negative (besides conjugating).
The algebraic terms are symmetrizations. We'll also use this form
for the curl, grouping terms so all derivatives of the lapse cancel.
-/

def swap (u : Trio) : Trio := (conj u.2.1, conj u.1, -conj u.2.2)

def sym (u : Trio) : Trio := u + swap u

lemma parts_swap {r : TwoForm} (h : r 2 1 = -r 1 2) :
    parts (fun i j => conj (r (flip i) (flip j))) = swap (parts r) := by
  simp only [parts, swap, flip_0, flip_1, flip_2, h, map_neg]

lemma swap_add (u v) : swap (u+v) = swap u + swap v := by
  simp only [swap, Prod.fst_add, Prod.snd_add, map_add, neg_add, Prod.mk_add_mk]

lemma sym_add (u v) : sym (u+v) = sym u + sym v := by
  rw [sym, sym, sym, swap_add, add_add_add_comm]

lemma sym_eq (a b c) :
    sym (a,b,c) = (a + conj b, b + conj a, c - conj c) := by
  rw [sub_eq_add_neg]
  rfl

lemma parts_wed_rc (u v) : parts (wed (rc u) (rc v)) = swap (parts (wed u v)) := by
  rw [← parts_swap (wed_comm ..)]
  exact congrArg parts (funext fun i => funext fun j => wed_rc ..)

lemma Aligned.fq (h : Aligned x) (ℓ) :
    parts (x.fq 0 ℓ) = sym (parts (wed x.c x.t)) - sym (ℓ * x.ψ 1, 0, -x.ψ 2) := by
  unfold State.fq
  simp only [h.rc_a, wed_zero, neg_zero, zero_add]
  rw [parts_sub, parts_sub, parts_add, parts_wed_rc, parts_swap (x.chi_comm ..),
    h.chi, sub_sub]
  rfl

lemma wedge_CT (e L S p) :
    parts (wed (Crow e L S p) (Trow e L S p)) =
      (-(liftDip e L p * conj (dot L S p)), -(sphere e * liftDip e L p),
        S p * conj (dot L S p)) := by
  simp only [parts, wed, Crow, Trow, quad_0, quad_1, quad_2, zero_mul, mul_zero,
    zero_sub, sub_zero]
  rw [mul_comm (liftDip ..), mul_comm (S p)]

def tidal (e : ℝ) (S : Beam) (p : Sky) : ℂ :=
  (e:ℂ)^2 * conj (dz (dz S) p)

lemma Ready.dvGrad (hr : Ready L S p) (e) :
    conj (dvS (gradE e S) p) = liftDip e L p * conj (dot L S p) + lam L p * weyl1 e L S p := by
  unfold gradE
  rw [dvS_const_mul, hr.dvz, map_mul, map_add, map_mul, map_mul, Complex.conj_ofReal,
    starRingEnd_self_apply, conj_lam, mul_add, ← mul_assoc, liftDip, weyl1,
    mul_left_comm _ (lam L p)]

lemma tidal_eq (e S p) : tidal e S p = e * conj (dz (gradE e S) p) := by
  unfold tidal gradE
  rw [dz_const_mul, map_mul, Complex.conj_ofReal, ← mul_assoc, pow_two]

lemma conj_W (e L p) : conj (W e L p) = W e L p := by
  simp only [W, map_sub, map_mul, map_pow, Complex.conj_ofReal, conj_sphere, conj_lam]

lemma dz_W (e L p) : dz (W e L) p = conj (dzBar (W e L) p) := by
  rw [← dz_conj]
  simp only [conj_W]

lemma dzBar_W (e L) (hu : p.2 ≠ 0) :
    dzBar (W e L) p = -(sphere e * dip L p) := by
  rw [← dzBar_lam L hu, ← dzBar_const_mul, ← dzBar_neg]
  simp only [W, dzBar, ethBar, sub_eq_add_neg, fderiv_const_add]

lemma curl_Q_raw (e L S p) :
    spinCurl e (Qrow e L S) p =
      sym (conj (dvS (gradE e S) p), -(e * dzBar (W e L) p), -tidal e S p) := by
  simp only [sym_eq, spinCurl, Qrow, quad_0, quad_1, quad_2, dvS_conj, dz_W, dzBar_conj,
    tidal_eq, map_neg, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  rw [neg_sub_neg, add_comm (-_), ← sub_eq_add_neg, ← sub_eq_add_neg]

lemma Ready.curl_Q (hr : Ready L S p) (e) :
    spinCurl e (Qrow e L S) p + sym (parts (wed (Crow e L S p) (Trow e L S p))) =
      sym (lam L p * weyl1 e L S p, 0, -weyl2 e L S p 0) := by
  have h2 : -weyl2 e L S p 0 = -tidal e S p + S p * conj (dot L S p) := by
    rw [weyl2, Complex.ofReal_zero, add_zero, neg_sub, sub_eq_add_neg, add_comm, tidal]
  rw [curl_Q_raw, hr.dvGrad, dzBar_W _ _ hr.u, mul_neg, neg_neg,
    mul_left_comm _ (sphere e), ← liftDip, wedge_CT, ← sym_add,
    Prod.mk_add_mk, Prod.mk_add_mk, add_neg_cancel, h2, add_right_comm, add_neg_cancel, zero_add]

def remainder (e : ℝ) (L : Tilt) (S : Beam) (p : Sky) (x : State) : ℂ :=
  x.ψ 2 - weyl2 e L S p 0

private lemma sym_cancel (a b c) :
    sym (a,0,-b) - sym (a,0,-c) = 0 ↔ conj (c-b) = c-b := by
  rw [sub_eq_zero, sym_eq, sym_eq, Prod.mk.injEq, and_iff_right rfl, Prod.mk.injEq,
    and_iff_right rfl, map_neg, map_neg, neg_sub_neg, neg_sub_neg, map_sub]
  rw [eq_comm]
  exact sub_eq_sub_iff_sub_eq_sub

lemma Written.fq (h : Written e L S s p) (h1 : (s (here p)).ψ 1 = weyl1 e L S p) :
    slot e L s p 4 = 0 ↔
      conj (remainder e L S p (s (here p))) = remainder e L S p (s (here p)) := by
  rw [slot_q, curl_here h.diff.state_q (h.near.mono fun _ h => h.q), h.at_pt.aligned.fq,
    h.at_pt.c, h.at_pt.t, h1, ← add_sub_assoc, h.ready.curl_Q, lam_def, remainder, sym_cancel]

lemma remainder_emit (e L S p b) : remainder e L S p (emit e L S p b) = b.mass := by
  rw [remainder, emit_ψ2, weyl2, weyl2, Complex.ofReal_zero, add_zero, add_sub_cancel_left]

lemma Canon.encodes (h : Canon e L S p x) (h0 : x.ψ 0 = weyl0 L S p)
    (h1 : x.ψ 1 = weyl1 e L S p)
    (h2 : conj (remainder e L S p x) = remainder e L S p x) :
    Encodes e L S p x := by
  let b := unemit e L S p x
  have hm : remainder e L S p (emit e L S p b) = remainder e L S p x :=
    (remainder_emit ..).trans (Complex.conj_eq_iff_re.mp h2)
  refine ⟨b, State.ext_ψ (h.conn (canon_emit ..)) (fun j hj => ?_)⟩
  interval_cases j
  · exact h0
  · exact h1
  · exact sub_left_inj.mp hm.symm
  · rfl
  · rfl

lemma psi_encodes (h : Encodes e L S p x) :
    x.ψ 0 = weyl0 L S p ∧ x.ψ 1 = weyl1 e L S p ∧
      conj (remainder e L S p x) = remainder e L S p x := by
  obtain ⟨_,rfl⟩ := h
  rw [remainder_emit]
  exact ⟨rfl,rfl,Complex.conj_ofReal _⟩

/-- Assuming the connection encoding in a scri neighborhood, tangential
curvature at the point is equivalent to full encoding there. -/
theorem Written.iff (h : Written e L S s p) :
    (∀ k, slot e L s p k = 0) ↔ Encodes e L S p (s (here p)) := by
  have hc := h.at_pt
  constructor
  · intro hF
    obtain ⟨h0,h1⟩ := h.fc.mp (hF 2)
    exact hc.encodes h0 h1 ((h.fq h1).mp (hF 4))
  · intro hx k
    obtain ⟨h0,h1,h2⟩ := psi_encodes hx
    cases k using FslotCases
    · exact (fa_iff h.diff hc.aligned (h.near.mono fun _ h => h.a)).mpr hc.corner
    · exact (fb_iff h.diff (h.near.mono fun _ h => h.aligned)).mpr hc.a
    · exact h.fc.mpr ⟨h0,h1⟩
    · exact (ft_iff h.ready h.diff hc.aligned hc.a hc.corner
        (h.near.mono fun _ h => h.t)).mpr ⟨hc.c,hc.q⟩
    · exact (h.fq h1).mpr h2
    · exact (fy_gauge_iff h.ready hx.gauge hx.shear).mpr hc.t

/-- The intrinsic constraints identify a canonical-gauge state. -/
theorem Ready.recover (hr : Ready L S p) (h : ∀ᶠ q in 𝓝 p, Incoming e L S s q) :
    Encodes e L S p (s (here p)) := by
  obtain ⟨hs,hF,_⟩ := h.self_of_nhds
  have w : Written e L S s p := ⟨hr,hs, by
    filter_upwards [hr.ev,h.eventually_nhds] with q r h
    exact r.recover_canon h⟩
  exact w.iff.mp (slots_zero hF)

/-! ### Bianchi

With connection prescribed, the tangential Bianchi equations B are
equivalent to the cascade of charge sources. This comparison does
not require scri information near the point (beyond differentiability).
-/

lemma Aligned.det (h : Aligned x) : x.det 0 = 1 := by
  rw [State.det, h.z, basis1, quad_1, quad_2, map_one, map_zero, sub_zero]

lemma Aligned.Z (h : Aligned x) : x.Z 0 = basis 1 := by
  simp only [State.Z, h.z, h.det, basis1, quad_1, quad_2, map_one, map_zero, neg_zero,
    Complex.ofReal_one, div_one, Complex.ofReal_zero, zero_mul]

lemma Aligned.Y (h : Aligned x) (ℓ) : x.Y 0 ℓ = (ℓ:ℂ)⁻¹ • basis 0 := by
  rw [State.Y_row, h.z, basis1, quad_0, map_zero, Complex.ofReal_zero,
    zero_mul, zero_smul, zero_smul, zero_smul, sub_zero, sub_zero, sub_zero]

lemma Canon.nabLow (h : Canon e L S p x) (j i) :
    x.nabLow 0 j i = -(j * Trow e L S p i * x.ψ (j-1)) := by
  simp only [State.nabLow, h.a, h.aligned.k, h.t, Pi.zero_apply, Complex.ofReal_zero,
    mul_zero, zero_mul, sub_zero, zero_sub]

lemma B_eq (hc : Canon e L S p (s (here p))) (hn : tilt L p ≠ 0)
    (hs : DifferentiableAt ℝ s (here p)) (j) :
    lam L p * B e (lapse L) s (here p) j =
      dvS (fun q => (s (here q)).ψ (j+1)) p -
        source e L S j (fun q => (s (here q)).ψ (j-1)) (fun q => (s (here q)).ψ j) p := by
  have hn' : lam L p ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  rw [B, here_w, lapse_here, hc.aligned.Y, hc.aligned.Z, rc_basis, flip_1,
    pair_smul_right, pair_basis_right, pair_basis_right, lam_def, mul_sub,
    mul_inv_cancel_left₀ hn', source_eq e hn]
  simp only [nab, Pi.add_apply, here_w, hc.nabLow, Trow, quad_0, quad_2,
    Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, liftDip,
    D_here₀ (hs.state_ψ _), D_here₂ (hs.state_ψ _)]
  ring

lemma B_iff (hx : Encodes e L S p (s (here p))) (hn : tilt L p ≠ 0)
    (hs : DifferentiableAt ℝ s (here p)) :
    (∀ j, j < 4 → B e (lapse L) s (here p) j = 0) ↔
      Cascade e L S (fun q => s (here q)) p := by
  have hn' : lam L p ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  refine forall_congr' (fun j => forall_congr' fun _ => ?_)
  rw [← sub_eq_zero (b := source ..), ← B_eq (canon_encodes hx) hn hs, mul_eq_zero,
    or_iff_right hn']

lemma scri_of_cascade (hr : Ready L S p) (hs : DifferentiableAt ℝ s (here p))
    (h : ∀ᶠ q in 𝓝 p, Encodes e L S q (s (here q)))
    (hw : Cascade e L S (fun q => s (here q)) p) :
    ScriAt e (lapse L) s (here p) := by
  have w : Written e L S s p := ⟨hr,hs,h.mono fun _ => canon_encodes⟩
  have hx := h.self_of_nhds
  exact ⟨hx.gauge.good hr.pos, of_slots_zero (w.iff.mpr hx), (B_iff hx hr.ne hs).mpr hw,
    congrFun hx.gauge.dyad 0⟩

/-! ### Closed intervals

Recovering even the transport on a closed interval, once pointwise
encoding is known, just takes some care with one-sided derivatives.
-/

variable {I : Set ℝ} {a : ℝ} {b : Q → Bill}

lemma Cascade.congr {f g : Sky → State} (h : Cascade e L S f p)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (hv : p.1 ∈ I) (hu : p.2 ≠ 0) (hI : UniqueDiffWithinAt ℝ I p.1)
    (he : ∀ q : Sky, q.1 ∈ I → q.2 ≠ 0 → f q = g q) :
    Cascade e L S g p := by
  have he' (j : ℕ) (q : Sky) (hv : q.1 ∈ I) (hu : q.2 ≠ 0) : (f q).ψ j = (g q).ψ j := by
    rw [he q hv hu]
  have hd (j : ℕ) : dvS (fun q => (f q).ψ j) p = dvS (fun q => (g q).ψ j) p :=
    hI.eq_deriv I (hd_dvS (hf.state_ψ j)).hasDerivWithinAt
      ((hd_dvS (hg.state_ψ j)).hasDerivWithinAt.congr
        (fun t ht => he' _ (t,p.2) ht hu) (he' _ p hv hu))
  intro j hj
  rw [← hd, h j hj]
  exact source_congr (U := {u | u ≠ 0}) (isOpen_ne.mem_nhds hu) rfl rfl
    (he' _ p hv hu) (fun u => he' _ (p.1,u) hv)

def charges (e : ℝ) (L : Tilt) (S : Beam) (s : Pt → State) (p : Sky) : Bill :=
  unemit e L S p (s (here p))

lemma Ready.cdCharges (hr : Ready L S p) (e) (hs : ContDiffAt ℝ 1 s (here p)) :
    ContDiffAt ℝ 1 (charges e L S s) p :=
  (cd_unemit (k := 1) e hr.cdS (hr.cdL.of_le (by decide)) hr.u hr.ne (s (here p))).comp p
    (f := fun q => (q,s (here q)))
    (contDiffAt_id.prodMk (hs.comp p contDiff_here.contDiffAt))

lemma Ready.cdEmit (hr : Ready L S p) (e) {c : Sky → Bill} (hc : ContDiffAt ℝ 1 c p) :
    ContDiffAt ℝ 1 (fun q => emit e L S q (c q)) p :=
  (cd_emit (k := 1) e hr.cdS (hr.cdL.of_le (by decide)) hr.u hr.ne (c p)).comp p
    (f := fun q => (q,c q)) (contDiffAt_id.prodMk hc)

lemma Ready.laws (hr : Ready L S p) (hv : p.1 ∈ I) (hI : UniqueDiffWithinAt ℝ I p.1)
    (hs : ContDiffAt ℝ 1 s (here p)) (hF : ScriAt e (lapse L) s (here p))
    (hx : ∀ q : Sky, q.1 ∈ I → q.2 ≠ 0 → Encodes e L S q (s (here q))) :
    Laws e L S (charges e L S s) p := by
  have hc := hr.cdCharges e hs
  have hw := (B_iff (hx p hv hr.u) hr.ne (hs.differentiableAt one_ne_zero)).mp hF.b
  exact (hr.cascade_iff e (hc.differentiableAt one_ne_zero)).mp <|
    hw.congr ((hs.comp p contDiff_here.contDiffAt).differentiableAt one_ne_zero)
      ((hr.cdEmit e hc).differentiableAt one_ne_zero)
      hv hr.u hI (fun q hv hu => (hx q hv hu).eq)

/-- On a closed interval, given pointwise identification, recover
the whole prescription from just its starting charges. -/
lemma recover_broadcast (h : Live L S (uIcc a p.1)) (hu : p.2 ≠ 0)
    (hs : ∀ q : Sky, q.1 ∈ uIcc a p.1 → q.2 ≠ 0 → ContDiffAt ℝ 1 s (here q) ∧
      ScriAt e (lapse L) s (here q) ∧ Encodes e L S q (s (here q)))
    (hb : ∀ u, u ≠ 0 → b u = charges e L S s (a,u)) :
    s (here p) = broadcast e L S a b p := by
  rw [(hs p right_mem_uIcc hu).2.2.eq]
  apply congrArg (emit e L S p)
  change charges e L S s p = _
  by_cases ha : a = p.1
  · subst a
    exact (pay_self e L S p.1 b p.2).trans (hb _ hu) |>.symm
  · refine recover_pay hu (fun q hv u => ?_) hb
    obtain ⟨hd,hF,_⟩ := hs q hv u
    have hr := ready_of_live h hv u
    exact ⟨hr.cdCharges e hd, hr.laws hv (uniqueDiffOn_uIcc ha _ hv) hd hF
      (fun r v w => (hs r v w).2.2)⟩

/-- Pay solves the laws and the prescribed trace satisfies the constraints. -/
lemma sound (e) (h : Live L S (uIcc a p.1)) (hb : Cash b) (hu : p.2 ≠ 0) :
    Sound e L S a b p := by
  have hr := ready_of_live h right_mem_uIcc hu
  have hc := h.cd_pay e hb hu
  have hs := h.cd_broadcast e hb hu
  have hw := h.laws e hb hu
  exact ⟨hw, hc, hs, scri_of_cascade hr
    ((contDiffAt_fill hs).differentiableAt (by decide))
    (.of_forall (fun q => encodes_broadcast e L S a b q))
    ((hr.cascade_iff e (hc.differentiableAt (by decide))).mpr hw)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Trace
