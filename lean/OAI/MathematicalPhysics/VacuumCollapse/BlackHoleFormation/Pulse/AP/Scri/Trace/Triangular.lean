module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Transport
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemCurvature

/-! # Triangular scri constraints: connection part

At w=0 the tangential curvatures have three components 01,02,12.
We group these (`parts`) and solve the tangential equations, assuming
dyad and boost alignment, in order:

1. Fb iff a normalized;
2. Fy prescribes two parts of t; gauge and shear then give t;
3. Fa gives two components of c;
4. Ft now prescribes the remaining c and all of q;
5. Fc and Fq give Weyl scalars zero and one, and Weyl scalar two
   up to a real correction (next file).

Steps may require alignment or previous normalizations in a scri
neighborhood (to differentiate); we also use step 2 without
expansion normalization, when relating to the geometry.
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

abbrev TwoForm := Fin 4 → Fin 4 → ℂ
abbrev Trio := ℂ × ℂ × ℂ

def parts (r : TwoForm) : Trio := (r 0 1, r 0 2, r 1 2)

lemma parts_add (r t : TwoForm) : parts (fun i j => r i j + t i j) = parts r + parts t := rfl
lemma parts_sub (r t : TwoForm) : parts (fun i j => r i j - t i j) = parts r - parts t := rfl
lemma parts_zero : parts (fun _ _ => 0) = 0 := rfl

variable {e : ℝ} {L : Tilt} {S : Beam} {s : Pt → State} {p : Sky}

def slot (e : ℝ) (L : Tilt) (s : Pt → State) (p : Sky) (k : Fin 6) : Trio :=
  parts fun i j => F e (lapse L) s (here p) i j k

lemma slots_zero (h : ScriAt e (lapse L) s (here p)) (k) : slot e L s p k = 0 := by
  have h0 : (0 : Fin 4) ≠ 3 := by decide
  have h1 : (1 : Fin 4) ≠ 3 := by decide
  have h2 : (2 : Fin 4) ≠ 3 := by decide
  dsimp only [slot, parts]
  rw [h.curv _ _ h0 h1, h.curv _ _ h0 h2, h.curv _ _ h1 h2]
  rfl

lemma of_slots_zero (h : ∀ k, slot e L s p k = 0) (i j : Fin 4) (hi : i ≠ 3) (hj : j ≠ 3) :
    F e (lapse L) s (here p) i j = 0 := by
  have h1 : F e (lapse L) s (here p) 0 1 = 0 := funext fun k => congrArg Prod.fst (h k)
  have h2 : F e (lapse L) s (here p) 0 2 = 0 := funext fun k => congrArg (·.2.1) (h k)
  have h3 : F e (lapse L) s (here p) 1 2 = 0 := funext fun k => congrArg (·.2.2) (h k)
  cases i using quadCases <;> cases j using quadCases
  · exact F_self ..
  · exact h1
  · exact h2
  · exact (hj rfl).elim
  · rw [F_comm, h1, neg_zero]
  · exact F_self ..
  · exact h3
  · exact (hj rfl).elim
  · rw [F_comm, h2, neg_zero]
  · rw [F_comm, h3, neg_zero]
  · exact F_self ..
  · exact (hj rfl).elim
  all_goals exact (hi rfl).elim

lemma here_w (p : Sky) : (here p).w = 0 := rfl
lemma lapse_here (L p) : lapse L (here p) = tilt L p := rfl

lemma slot_a : slot e L s p 0 =
    parts (curl e (fun q => (s q).a) (here p)) +
      parts ((s (here p)).fa e 0 (tilt L p)) := rfl

lemma slot_b : slot e L s p 1 =
    parts (curl e (fun q => (s q).b) (here p)) +
      parts ((s (here p)).fb 0 (tilt L p)) := rfl

lemma slot_c : slot e L s p 2 =
    parts (curl e (fun q => (s q).c) (here p)) +
      parts ((s (here p)).fc 0 (tilt L p)) := rfl

lemma slot_t : slot e L s p 3 =
    parts (curl e (fun q => (s q).t) (here p)) +
      parts ((s (here p)).ft 0 (tilt L p)) := rfl

lemma slot_q : slot e L s p 4 =
    parts (curl e (fun q => (s q).q) (here p)) +
      parts ((s (here p)).fq 0 (tilt L p)) := rfl

lemma slot_y : slot e L s p 5 =
    parts (curl e (fun q => y (lapse L q)) (here p)) +
      parts ((s (here p)).fy (tilt L p)) := rfl

/-! ### Differentiating along scri -/

lemma D_here₀ {f : Pt → ℂ} (hs : DifferentiableAt ℝ f (here p)) :
    D e f (here p) 0 = dvS (fun q => f (here q)) p := by
  have path : HasDerivAt (fun v => here (v,p.2)) AP.dv p.1 :=
    (((hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ (0:ℝ))).prodMk (hasDerivAt_const _ p.2) : _)
  exact ((hs.hasFDerivAt.comp_hasDerivAt p.1 (f := fun v => here (v,p.2)) path).deriv.symm : _)

lemma D_here₁ {f : Pt → ℂ} (hs : DifferentiableAt ℝ f (here p)) :
    D e f (here p) 1 = e * dz (fun q => f (here q)) p := D_1 hs

lemma D_here₂ {f : Pt → ℂ} (hs : DifferentiableAt ℝ f (here p)) :
    D e f (here p) 2 = e * dzBar (fun q => f (here q)) p := D_2 hs

def spinCurl (e : ℝ) (g : Sky → Row) (p : Sky) : Trio :=
  (dvS (fun q => g q 1) p - e * dz (fun q => g q 0) p,
   dvS (fun q => g q 2) p - e * dzBar (fun q => g q 0) p,
   e * dz (fun q => g q 2) p - e * dzBar (fun q => g q 1) p)

lemma curl_here {f : Pt → Row} {g : Sky → Row} (hs : DifferentiableAt ℝ f (here p))
    (he : (fun q => f (here q)) =ᶠ[𝓝 p] g) :
    parts (curl e f (here p)) = spinCurl e g p := by
  have h (i) : DifferentiableAt ℝ (fun q => f q i) (here p) := differentiableAt_pi.mp hs i
  have hr (i) : (fun q => f (here q) i) =ᶠ[𝓝 p] (fun q => g q i) := he.fun_comp (· i)
  simp only [parts, curl, D_here₀ (h _), D_here₁ (h _), D_here₂ (h _),
    dvS_congr (hr _), dz_congr (hr _), dzBar_congr (hr _), spinCurl]

lemma spinCurl_const (e : ℝ) (A : Row) (p : Sky) : spinCurl e (fun _ => A) p = 0 := by
  simp only [spinCurl, dvS_const, dz_const, dzBar_const, mul_zero, sub_self, Prod.mk_zero_zero]

/-! ### Fb fixes a -/

structure Aligned (x : State) : Prop where
  z : x.z 0 = basis 1
  k : x.k 0 = 0

variable {x : State}

lemma aligned_of_gauge (h : Gauge x) : Aligned x := ⟨h.dyad, h.boost⟩

lemma Aligned.b (h : Aligned x) : x.b = -basis 1 := by
  rw [← h.z, State.z_row, Complex.ofReal_zero, zero_smul, add_zero, neg_neg]

lemma Aligned.rc_a (h : Aligned x) : x.a + rc x.a = 0 := by
  rw [← h.k, State.k_row, Complex.ofReal_zero, zero_smul, add_zero]

lemma basis1 : basis 1 = quad 0 1 0 0 := by funext i; cases i using quadCases <;> rfl
lemma basis2 : basis 2 = quad 0 0 1 0 := by funext i; cases i using quadCases <;> rfl

lemma Aligned.fb (h : Aligned x) (ℓ) :
    parts (x.fb 0 ℓ) = (-(2 * x.a 0), 0, 2 * x.a 2) := by
  simp only [parts, State.fb, Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), zero_mul,
    add_zero, h.b, wed, Pi.neg_apply, basis1, quad_0, quad_1, quad_2, neg_zero, mul_one,
    mul_zero, sub_zero, mul_neg, zero_sub, neg_neg]

lemma Aligned.fb_zero_iff (h : Aligned x) (ℓ) : parts (x.fb 0 ℓ) = 0 ↔ x.a = 0 := by
  rw [h.fb, Prod.mk_eq_zero, neg_eq_zero, mul_eq_zero, or_iff_right two_ne_zero,
    Prod.mk_eq_zero, and_iff_right rfl, mul_eq_zero, or_iff_right two_ne_zero]
  constructor
  · rintro ⟨h0,h2⟩
    funext i
    cases i using quadCases
    · exact h0
    · have h1 := congrFun h.rc_a 1
      rw [Pi.add_apply, rc_1, h2, map_zero, add_zero] at h1
      exact h1
    · exact h2
    · rfl
  · intro ha
    rw [ha]
    exact ⟨rfl,rfl⟩

lemma fb_iff (hs : DifferentiableAt ℝ s (here p)) (h : ∀ᶠ q in 𝓝 p, Aligned (s (here q))) :
    slot e L s p 1 = 0 ↔ (s (here p)).a = 0 := by
  rw [slot_b, curl_here hs.state_b (h.mono fun _ h => h.b), spinCurl_const,
    zero_add, h.self_of_nhds.fb_zero_iff]

/-! ### Fy fixes shift and twist -/

lemma wed_zero (v : Row) (i j) : wed 0 v i j = 0 := by
  simp only [wed, Pi.zero_apply, zero_mul, sub_zero]

lemma Aligned.wedge (h : Aligned x) (v) : parts (wed x.b v) = (v 0, 0, -v 2) := by
  simp only [h.b, basis1, parts, wed, Pi.neg_apply, quad_0, quad_1, quad_2,
    neg_zero, zero_mul, neg_one_mul, zero_sub, neg_neg, sub_zero]

lemma Aligned.wedge' (h : Aligned x) (v) : parts (wed (rc x.b) v) = (0, v 0, v 1) := by
  rw [h.b, rc_neg, rc_basis, flip_1, basis2]
  simp only [parts, wed, Pi.neg_apply, quad_0, quad_1, quad_2,
    neg_zero, zero_mul, neg_one_mul, zero_sub, neg_neg, sub_zero]

lemma Aligned.fy (h : Aligned x) (ℓ) :
    parts (x.fy ℓ) = (conj (x.t 0), x.t 0, x.t 1 - conj (x.t 1)) := by
  unfold State.fy
  simp only [h.rc_a, wed_zero, zero_add]
  rw [parts_add, h.wedge, h.wedge', Prod.mk_add_mk, Prod.mk_add_mk, rc_0, rc_2,
    add_zero, zero_add, add_comm, sub_eq_add_neg]

def liftDip (e : ℝ) (L : Tilt) (p : Sky) : ℂ := e * dip L p

lemma curl_y (hu : p.2 ≠ 0) (hl : DifferentiableAt ℝ (lapse L) (here p)) :
    parts (curl e (fun q => y (lapse L q)) (here p)) =
      (-conj (liftDip e L p), -liftDip e L p, 0) := by
  rw [curl_here hl.ap_y (g := fun q => y (tilt L q)) .rfl]
  simp only [spinCurl, y_1, y_0, y_2, dvS_const, dz_const, dzBar_const, zero_sub,
    mul_zero, sub_zero, dz_tilt L hu, dzBar_tilt L hu, liftDip, dip, map_mul,
    Complex.conj_ofReal]

lemma fy_iff (hu : p.2 ≠ 0) (hl : DifferentiableAt ℝ (lapse L) (here p))
    (h : Aligned (s (here p))) :
    slot e L s p 5 = 0 ↔
      (s (here p)).t 0 = liftDip e L p ∧ conj ((s (here p)).t 1) = (s (here p)).t 1 := by
  rw [slot_y, curl_y hu hl, h.fy, Prod.mk_add_mk, Prod.mk_add_mk, zero_add,
    Prod.mk_eq_zero, Prod.mk_eq_zero, sub_eq_zero, neg_add_eq_zero, neg_add_eq_zero]
  exact ⟨fun ⟨_,a,b⟩ => ⟨a.symm,b.symm⟩, fun ⟨a,b⟩ => ⟨congrArg _ a.symm, a.symm, b.symm⟩⟩

lemma Ready.dl (hr : Ready L S p) : DifferentiableAt ℝ (lapse L) (here p) :=
  (contDiffAt_lapse hr.cdL hr.u).differentiableAt (by decide)

def Trow (e : ℝ) (L : Tilt) (S : Beam) (p : Sky) : Row :=
  quad (liftDip e L p) 0 (S p) 0

lemma row_eq {v : Row} {a b c d : ℂ} :
    v = quad a b c d ↔ v 0 = a ∧ v 1 = b ∧ v 2 = c ∧ v 3 = d := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    funext i
    cases i using quadCases <;> rfl

lemma fy_gauge_iff (hr : Ready L S p) (hg : Gauge (s (here p)))
    (hs : (s (here p)).t 2 = S p) :
    slot e L s p 5 = 0 ↔ (s (here p)).t = Trow e L S p := by
  rw [fy_iff hr.u hr.dl (aligned_of_gauge hg), Trow, row_eq,
    and_congr_right_iff, Complex.conj_eq_iff_re, hg.expansion, Complex.ofReal_zero,
    and_iff_left (And.intro hs (s _).t_3)]
  exact fun _ => eq_comm

/-! ### Fa fixes first c components -/

def sphere (e : ℝ) : ℂ := (e:ℂ)^2 / 2

lemma conj_sphere (e) : conj (sphere e) = sphere e := by
  simp only [sphere, map_div₀, map_ofNat, map_pow, Complex.conj_ofReal]

lemma sphere_wedge (r : ℂ) :
    parts (fun i j => r * wed (basis 1) (basis 2) i j) = (0,0,r) := by
  simp only [parts, wed, basis1, basis2, quad_0, quad_1, quad_2, mul_zero,
    sub_zero, mul_one]

lemma Aligned.fa (h : Aligned x) (e ℓ) :
    parts (x.fa e 0 ℓ) = (x.c 0, 0, sphere e - x.c 2) := by
  unfold State.fa
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  rw [parts_add, sphere_wedge, h.wedge, Prod.mk_add_mk, Prod.mk_add_mk, zero_add, zero_add,
    sphere, sub_eq_add_neg]

lemma fa_iff (hs : DifferentiableAt ℝ s (here p)) (h : Aligned (s (here p)))
    (ha : ∀ᶠ q in 𝓝 p, (s (here q)).a = 0) :
    slot e L s p 0 = 0 ↔ (s (here p)).c 0 = 0 ∧ (s (here p)).c 2 = sphere e := by
  rw [slot_a, curl_here hs.state_a (g := fun _ => 0) ha, spinCurl_const, zero_add, h.fa,
    Prod.mk_eq_zero, Prod.mk_eq_zero, and_iff_right rfl, sub_eq_zero, eq_comm (a := sphere e)]

/-! ### Ft fixes c and q -/

def W (e : ℝ) (L : Tilt) (p : Sky) : ℂ :=
  (e:ℂ)^2 * (L p.1).1 - sphere e * lam L p

def gradE (e : ℝ) (S : Beam) (p : Sky) : ℂ := e * dz S p

def Crow (e : ℝ) (L : Tilt) (S : Beam) (p : Sky) : Row :=
  quad 0 (conj (dot L S p)) (sphere e) 0

def Qrow (e : ℝ) (L : Tilt) (S : Beam) (p : Sky) : Row :=
  quad (W e L p) (conj (gradE e S p)) (gradE e S p) 0

lemma emit_Q (e L S p b) : (emit e L S p b).q = Qrow e L S p := by
  rw [emit_q, Qrow, W, sphere, lam, gradE, map_mul, Complex.conj_ofReal, mul_sub,
    ← mul_div_assoc, div_mul_eq_mul_div]

lemma Ready.curl_T (hr : Ready L S p) (e) :
    spinCurl e (Trow e L S) p =
      (lam L p * sphere e - W e L p, lam L p * dot L S p, gradE e S p) := by
  simp only [spinCurl, Trow, liftDip, quad_0, quad_1, quad_2, dvS_const, hr.dv S,
    dzBar_const, dz_const_mul, dzBar_const_mul, dz_dip L hr.u, dzBar_dip L hr.u,
    mul_zero, sub_zero]
  congr 1
  unfold W sphere
  ring

lemma wedge_y (v) (ℓ) : parts (wed (rc v) (y ℓ)) =
    (-(ℓ * conj (v 2)), -(ℓ * conj (v 1)), 0) := by
  simp only [parts, wed, y_0, y_1, y_2, mul_zero, sub_zero, zero_sub, rc_1, rc_2]
  rw [mul_comm (conj _), mul_comm (conj _)]

lemma Aligned.ft (h : Aligned x) (ha : x.a = 0) (ℓ) :
    parts (x.ft 0 ℓ) = (x.q 0 - ℓ * conj (x.c 2), -(ℓ * conj (x.c 1)), -x.q 2) := by
  unfold State.ft
  simp only [ha, rc_zero, sub_zero, wed_zero, zero_add, Complex.ofReal_zero, zero_mul, add_zero]
  rw [parts_add, h.wedge, wedge_y, Prod.mk_add_mk, Prod.mk_add_mk, zero_add, add_zero,
    sub_eq_add_neg]

lemma q_eq_iff : x.q = Qrow e L S p ↔ x.q 0 = W e L p ∧ x.q 2 = gradE e S p := by
  rw [Qrow, row_eq]
  exact ⟨fun ⟨q0,_,q2,_⟩ => ⟨q0,q2⟩, fun ⟨q0,q2⟩ => ⟨q0,
    (congrFun x.rc_q.symm 1).trans (congrArg _ q2), q2, rfl⟩⟩

private lemma conj_flip (z w : ℂ) : z = conj w ↔ w = conj z := by
  constructor <;> rintro rfl <;> rw [starRingEnd_self_apply]

lemma lam_def (L p) : (tilt L p : ℂ) = lam L p := rfl

lemma ft_iff (hr : Ready L S p) (hs : DifferentiableAt ℝ s (here p)) (h : Aligned (s (here p)))
    (ha : (s (here p)).a = 0)
    (hc : (s (here p)).c 0 = 0 ∧ (s (here p)).c 2 = sphere e)
    (ht : (fun q => (s (here q)).t) =ᶠ[𝓝 p] Trow e L S) :
    slot e L s p 3 = 0 ↔
      (s (here p)).c = Crow e L S p ∧ (s (here p)).q = Qrow e L S p := by
  rw [slot_t, curl_here hs.state_t ht, hr.curl_T, h.ft ha, hc.2, conj_sphere, lam_def,
    Prod.mk_add_mk, Prod.mk_add_mk, Prod.mk_eq_zero, Prod.mk_eq_zero, sub_add_sub_cancel',
    sub_eq_zero, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_eq_zero, sub_eq_zero,
    mul_right_inj' hr.nz, conj_flip, Crow, row_eq, q_eq_iff]
  exact ⟨fun ⟨q0,c1,q2⟩ => ⟨⟨hc.1,c1,hc.2,rfl⟩,q0,q2.symm⟩,
    fun ⟨⟨_,c1,_,_⟩,q0,q2⟩ => ⟨q0,c1,q2.symm⟩⟩

/-! ### Recovery of connection -/

structure Canon (e : ℝ) (L : Tilt) (S : Beam) (p : Sky) (x : State) : Prop where
  aligned : Aligned x
  a : x.a = 0
  t : x.t = Trow e L S p
  c : x.c = Crow e L S p
  q : x.q = Qrow e L S p

lemma canon_emit (e L S p b) : Canon e L S p (emit e L S p b) :=
  ⟨aligned_of_gauge (gauge_emit ..), emit_a .., rfl, rfl, emit_Q ..⟩

lemma canon_encodes (h : Encodes e L S p x) : Canon e L S p x := by
  obtain ⟨b,rfl⟩ := h
  exact canon_emit ..

lemma Canon.corner (h : Canon e L S p x) : x.c 0 = 0 ∧ x.c 2 = sphere e := by
  rw [h.c]
  exact ⟨rfl,rfl⟩

lemma Canon.conn {y : State} (h : Canon e L S p x) (g : Canon e L S p y) : x.conn = y.conn :=
  Conn.ext (h.a.trans g.a.symm) (h.aligned.b.trans g.aligned.b.symm)
    (h.c.trans g.c.symm) (h.t.trans g.t.symm) (h.q.trans g.q.symm)

def Incoming (e : ℝ) (L : Tilt) (S : Beam) (s : Pt → State) (p : Sky) : Prop :=
  DifferentiableAt ℝ s (here p) ∧ ScriAt e (lapse L) s (here p) ∧
    Gauge (s (here p)) ∧ (s (here p)).t 2 = S p

lemma Ready.recover_canon (hr : Ready L S p) (h : ∀ᶠ q in 𝓝 p, Incoming e L S s q) :
    Canon e L S p (s (here p)) := by
  have hb : ∀ᶠ q in 𝓝 p, Aligned (s (here q)) := h.mono fun _ h => aligned_of_gauge h.2.2.1
  have ha : ∀ᶠ q in 𝓝 p, (s (here q)).a = 0 := by
    filter_upwards [h,hb.eventually_nhds] with q h b
    exact (fb_iff h.1 b).mp (slots_zero h.2.1 _)
  have ht : (fun q => (s (here q)).t) =ᶠ[𝓝 p] Trow e L S := by
    filter_upwards [h,hr.ev] with q h r
    exact (fy_gauge_iff r h.2.2.1 h.2.2.2).mp (slots_zero h.2.1 _)
  have b := hb.self_of_nhds
  have a := ha.self_of_nhds
  obtain ⟨hs,hF,_⟩ := h.self_of_nhds
  have c := (fa_iff hs b ha).mp (slots_zero hF _)
  have cq := (ft_iff hr hs b a c ht).mp (slots_zero hF _)
  exact ⟨b,a,ht.eq_of_nhds,cq.1,cq.2⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Trace
