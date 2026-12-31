module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rad.RadQ
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.FourthRadSpaceTime
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.LProbe.CalcProbeLarge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.LProbe.CalcProbeProd

/-!
# Space, time and L² in Q

Continuing the algebra of regular spacetime fields (`Rad.Q`), within the
proof of the radiative solver.

* Spatial Fourier multipliers commute with temporal multiplication and trace.
* Temporal support; short-time L² bounds.
* Pointwise testing (`samples`) for L².
* Slab integration in Q (`flux`): integration by parts, orthogonality, pairing.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rad.Q

set_option autoImplicit false

open Scale Torus
open scoped ComplexConjugate

open Extensions
open scoped Price

variable {K : Scale} {z w : Q K} {f g : ℋ (X 4 → ℂ)}
variable {a b : ℝ} {k : ℋ (Z 4)}

/-! ## Space and time -/

/-- Symbol depending only on the spatial lattice point. -/
@[expose] def Spatial (d : (ℋ (Z 4)) → K.A ℂ) : Prop :=
  ∀ k l : ℋ (Z 4), Ev (tailZ k = tailZ l) → d k = d l

section

variable {T : Op K} {d : (ℋ (Z 4)) → K.A ℂ}

lemma Diag.comm_spatial (h : Diag T d) (hs : Spatial d) (F : Op K)
    (hf : ∀ z (k : ℋ (Z 4)), Sp (F z) k →
      ∃ l : ℋ (Z 4), Sp z l ∧ Ev (tailZ l = tailZ k)) (z : Q K) :
    T (F z) = F (T z) := by
  apply cf_ext
  intro k
  rw [h]
  symm
  by_contra hn
  obtain ⟨l, hl, he⟩ := hf (T z - d k • z) k (by
    rw [Sp, map_sub, map_sub, map_smul, map_smul, smul_eq_mul]; exact sub_ne_zero.mpr hn)
  exact hl (by rw [map_sub, h, hs l k he, map_smul, smul_eq_mul, sub_self])

end

/-- Purely temporal (zero spatial lattice frequency). -/
@[expose] def Time (z : Q K) : Prop :=
  Fq (fun k => Ev (tailZ k = 0)) z

lemma Time.tails (hw : Time w) (hk : Sp (w*z) k) :
    ∃ l : ℋ (Z 4), Sp z l ∧ Ev (tailZ l = tailZ k) := by
  obtain ⟨j, hj, hl⟩ := hk.of_mul
  refine ⟨k-j, hl, ?_⟩
  evt [hw j hj] with he
  change tailZ k - tailZ j = _
  rw [he, sub_zero]

lemma Time.dv (hw : Time w) (i : Fin 3) : dv i.succ w = 0 :=
  dv_eq_zero _ _ fun _ hk => by evt [hw _ hk] with h; exact congrFun h i

lemma time_of_dv (h : ∀ i : Fin 3, dv i.succ w = 0) : Time w := by
  intro k hk
  have : Ev (∀ i : Fin 3, k i.succ = 0) :=
    Ev.forall_finite.mpr fun i => zero_of_dv_eq_zero _ (h i) hk
  evt [this]; exact funext this

lemma Diag.comm_time {T : Op K} {d : (ℋ (Z 4)) → K.A ℂ}
    (h : Diag T d) (hs : Spatial d) (hw : Time w) (z : Q K) :
    T (w*z) = w * T z :=
  h.comm_spatial hs (mx w) (fun _ _ hk => hw.tails hk) z

/-! ### Evaluation -/

lemma eval_congr {x y : ℋ (X 4)} (h : Ev (x = y)) (z : Q K) : eval x z = eval y z := by
  rw [z.r.eval, z.r.eval]
  exact asc_congr (by evt [h]; rw [h])

lemma eval_step (x : ℋ (X 4)) (k : ℋ (Z 4)) (z : Q K) :
    eval (x + step k) z = eval x z := by
  rw [z.r.eval, z.r.eval]
  exact asc_congr (by evt [z.r.reg.per] with hp; exact hp _ _)

lemma ext_cube (h : ∀ x : ℋ (X 4), Ev (x ∈ cube 4) → eval x z = eval x w) : z = w := by
  apply ext
  intro x
  let k : ℋ (Z 4) := (existsUnique_cube x).exists.choose
  rw [← eval_step x k, ← eval_step x k w]
  exact h _ (by evt []; exact (existsUnique_cube x).exists.choose_spec)

/-! ### Temporal trace -/

private def slice (u : ℋ ℝ) (z : Q K) : Q K :=
  mk K (overU (atU u z.rep))

private lemma slice_eval (u : ℋ ℝ) (z : Q K) (x : ℋ (X 4)) :
    eval x (slice u z) = eval (X.cons u (X.tail x)) z := by
  rw [slice, (rep_mk (z.r.reg.atU u).overU).eval, z.r.eval]
  rfl

/-- Trace at an internal time, lifted constantly in time. -/
def tr (u : ℋ ℝ) : Q K →ₐ[K.A ℂ] Q K where
  toFun := slice u
  map_zero' := ext fun x => by rw [slice_eval, map_zero, map_zero]
  map_one' := ext fun x => by rw [slice_eval, map_one, map_one]
  map_mul' _ _ := ext fun _ => by simp only [slice_eval, map_mul]
  map_add' _ _ := ext fun _ => by simp only [slice_eval, map_add]
  commutes' _ := ext fun _ => by rw [slice_eval, AlgHom.commutes, AlgHom.commutes]

section

variable {u : ℋ ℝ}

lemma eval_tr (u : ℋ ℝ) (z : Q K) (x : ℋ (X 4)) :
    eval x (tr u z) = eval (X.cons u (X.tail x)) z :=
  slice_eval ..

lemma Rep.tr (hz : Rep f z) (u : ℋ ℝ) : Rep (overU (atU u f)) (tr u z) := by
  refine ⟨(hz.reg.atU u).overU, fun x => ?_⟩
  rw [eval_tr, hz.eval]
  rfl

lemma Sp.of_tr (hk : Sp (tr u z) k) :
    Ev (k 0 = 0) ∧ ∃ l : ℋ (Z 4), Sp z l ∧ Ev (tailZ l = tailZ k) := by
  obtain ⟨h₀, hs⟩ := ((z.r.tr u).sp.mp hk).of_overU (z.r.reg.atU u)
  obtain ⟨l, he, hl⟩ := hs.of_atU z.r.reg
  exact ⟨h₀, l, z.r.sp.mpr hl, he⟩

@[simp] lemma tr_tr (u v : ℋ ℝ) (z : Q K) : tr u (tr v z) = tr v z :=
  ext fun _ => by simp only [eval_tr, X.tail_cons]

lemma eval_tr_self (z : Q K) (x : ℋ (X 4)) :
    eval x (tr (x 0) z) = eval x z := by
  simp only [eval_tr, X.cons_tail]

lemma tr_ext (h : ∀ u : ℋ ℝ, tr u z = tr u w) : z = w :=
  ext fun x => by rw [← eval_tr_self, h, eval_tr_self]

lemma Diag.comm_tr {T : Op K} {d : (ℋ (Z 4)) → K.A ℂ}
    (h : Diag T d) (hs : Spatial d) (u : ℋ ℝ) (z : Q K) :
    T (tr u z) = tr u (T z) :=
  h.comm_spatial hs (tr u).toLinearMap (fun _ _ hk => hk.of_tr.2) z

lemma dv_spatial (K : Scale) (i : Fin 3) :
    Spatial (fun k => ii K * ar K (lat k i.succ)) := by
  intro k l he
  dsimp only
  congr 1
  apply ar_congr
  evt [he]
  exact congrArg (fun v : Z 3 => lat v i) he

lemma dv_tr (u : ℋ ℝ) (i : Fin 3) (z : Q K) :
    dv i.succ (tr u z) = tr u (dv i.succ z) :=
  (dv_diag _).comm_tr (dv_spatial _ _) _ _

@[simp] lemma dv_zero_tr (u : ℋ ℝ) (z : Q K) : dv 0 (tr u z) = 0 :=
  dv_eq_zero _ _ fun _ hk => hk.of_tr.1

lemma Rep.l_over {f : ℋ (X 3 → ℂ)} (hz : Rep (overU f) z) (hf : K.RegT f) :
    L a z ↔ K.L2T a f := by
  have he : Ev (n2t (overU f) = n2t f) := by
    evt [hf.continuous_cplx] with hc; exact n2t_overU hc
  exact hz.l.trans ⟨fun h => h.bd.congr he, fun h => h.overU hf⟩

lemma Rep.l_tr (hz : Rep f z) (u : ℋ ℝ) :
    L a (Q.tr u z) ↔ K.L2T a (atU u f) :=
  (hz.tr u).l_over (hz.reg.atU u)

end

open scoped Real

lemma tr_restrict (z : Q K) (t : ℋ ℝ) :
    ∃ u : ℋ ℝ, Ev (-π ≤ u ∧ u ≤ π) ∧ tr t z = tr u z := by
  have : Ev (∃ u ∈ Set.Ioc (-π) π, atU u z.rep = atU t z.rep) := by
    evt [z.r.reg.per] with hp
    exact hp.restrict_time t
  obtain ⟨u, hu⟩ := Ev.exists_iff.mp this
  refine ⟨u, by evt [hu]; exact ⟨hu.1.1.le, hu.1.2⟩, ?_⟩
  exact (z.r.tr t).eq ((z.r.tr u).congr (by evt [hu]; rw [hu.2]))

/-! ### Temporal support -/

/-- Supported on a temporal interval at zero of power-size at most `a`,
within the fundamental cube. -/
@[expose] def Short (a : ℝ) (z : Q K) : Prop :=
  ∀ x : ℋ (X 4), Ev (x ∈ cube 4) → eval x z ≠ 0 → K.Bd a (x 0)

lemma Short.mul (hz : Short a z) (w : Q K) : Short a (w*z) :=
  fun x hx h => hz x hx (fun hn => h (by rw [map_mul, hn, mul_zero]))

lemma short_iff_tr :
    Short a z ↔ ∀ u : ℋ ℝ, Ev (u ∈ Set.Ioc (-π) π) → tr u z ≠ 0 → K.Bd a u := by
  constructor
  · intro hz u hu hn
    by_contra h
    apply hn
    apply ext_cube
    intro x hx
    rw [eval_tr, map_zero]
    by_contra hn'
    have := hz (X.cons u (X.tail x)) (by
      evt [hx, hu]
      rw [← X.cons_tail x, cons_cube_iff] at hx
      exact (cons_cube_iff ..).mpr ⟨hu, hx.2⟩) hn'
    exact h (by simpa only [X.cons_zero] using this)
  · intro h x hx he
    apply h _ (by evt [hx]; exact hx _)
    exact fun hn => he (by rw [← eval_tr_self, hn, map_zero])

lemma Short.diag (hz : Short a z) {T : Op K} {d : (ℋ (Z 4)) → K.A ℂ}
    (h : Diag T d) (hs : Spatial d) : Short a (T z) :=
  short_iff_tr.mpr fun u hu hn => short_iff_tr.mp hz u hu
    (fun he => hn (by rw [← h.comm_tr hs, he, map_zero]))

lemma L.of_short (hz : ∀ u : ℋ ℝ, L a (tr u z)) (hs : Short b z) : L (a+b/2) z :=
  z.r.l.mpr <| L2T.of_atU_small (fun u => (z.r.l_tr u).mp (hz u)) z.r.reg
    fun x hx hn => hs x hx ((z.r.eval_zero _).not.mpr hn)

/-! ## Pointwise testing for L² bounds

In proving the steering exclusion we have a number of pointwise cases,
each of which bounds a prospective L² error by various other fields,
themselves estimated only in L². We can reason simultaneously about
such L² bounds using pointwise evaluations in the asymptotic field, as
long as the power in the bound is treated as `a + r` where `a` is the
actual L² cost and `r` is a common nonnegative shift (accommodating
concentration on sets of power-small measure). This is expressed with
a filter `samples K`:
* `L.test`: from `L a z`, at a typical sample (point and shift), we
  have the shifted pointwise bound.
* `L.of_test`: conversely, such a bound at a typical sample suffices
  for the L² bound.
* `LM.test`: furthermore if a is the precise L² exponent, frequently
  one gets the matching lower pointwise estimate as well.
-/

open _root_.Filter MeasureTheory

structure Sample where
  x : ℋ (X 4)
  cube : Ev (x ∈ cube 4)
  r : ℝ
  nonneg : 0 ≤ r

/-- Testing filter: read an L² probe, when its budget has a power size,
as the sample shifted by that exponent. -/
def samples (K : Scale) : Filter Sample :=
  (lProbe (μ 4)).bind fun q => Filter.principal {p | Ev (p.x = q.x) ∧ K.Mag p.r q.b}

lemma L.test (hz : L a z) : ∀ᶠ p in samples K, A.Bd (a+p.r) (eval p.x z) := by
  have h : K.g.LTwo (μ 4) z.rep (K.val ^ a) := by
    refine Gauge.LTwo.of_norm2 ?_ (Bd.dom (z.r.l.mp hz))
    evt [z.r.reg.continuous_cplx] with hc
    exact integrable_μ (hc.norm.pow 2)
  rw [samples, eventually_bind]
  filter_upwards [h] with q h
  rw [eventually_principal]
  rintro p ⟨e, hr⟩
  rw [eval_congr e, z.r.eval]
  exact (of_dom_bd h ((K.pow_mag a).bd.mul hr.bd)).asc

private lemma test_large (hm : ∀ x : ℋ (X 4), K.Modt (f x)) (hf : K.Lo a (n2t f)) :
    ∃ᶠ p in samples K, K.Lo (a+p.r) (f p.x) := by
  rw [samples, frequently_bind]
  have detects : ∃ᶠ q in lProbe (μ 4), ordinary.Dom (n2t f * q.b) ‖f q.x‖ :=
    LProbe.norm2_detect hf.ne_zero
  refine (detects.and_eventually ((LProbe.one_le _).and (LProbe.ae (.all (ae_cube 4))))).mono ?_
  rintro q ⟨detect, hq, hx⟩
  -- Detection ensures moderate budget: divide by the nonnegligible norm.
  have gm : K.Modt q.b := by
    obtain ⟨_, hb⟩ := hm q.x
    refine (hf.inv.mul (of_dom_bd detect.of_ordinary hb.norm)).modt.congr ?_
    evt [hf.ne_zero] with hn; rw [inv_mul_cancel_left₀ hn]
  have lo : K.Lo 0 q.b :=
    Lo.of_ge (by evt [hq]; rw [Real.rpow_zero]; exact hq.trans (le_abs_self _))
  obtain ⟨r, hr⟩ := gm.mag lo.not_negl
  rw [frequently_principal]
  exact ⟨⟨q.x, hx, r, lo.le hr.bd⟩, ⟨.all rfl, hr⟩,
    Lo.of_dom ((hf.mul hr.lo).dom.trans detect.of_ordinary.norm)⟩

lemma LM.test (hz : LM a z) : ∃ᶠ p in samples K, A.Lo (a+p.r) (eval p.x z) :=
  (test_large z.r.val (z.r.lm.mp hz).lo).mono fun p hp => by rwa [z.r.eval, asc_lo (z.r.val _)]

lemma l2_of_test (hm : ∀ x : ℋ (X 4), K.Modt (f x))
    (h : ∀ᶠ p in samples K, K.Bd (a+p.r) (f p.x)) :
    K.L2T a f := by
  by_contra hn
  obtain ⟨b, hb, hi⟩ := not_bd_iff.mp hn
  obtain ⟨p, hp, h⟩ := ((test_large hm hi).and_eventually h).exists
  price [hp.le h]

lemma L.of_test (h : ∀ᶠ p in samples K, A.Bd (a+p.r) (eval p.x z)) : L a z := by
  apply z.r.l.mpr
  apply l2_of_test z.r.val
  filter_upwards [h] with p hp
  rwa [z.r.eval, asc_bd (z.r.val _)] at hp

lemma cost_cancel {x y : K.A ℂ} (hx : A.Lo a x) (h : A.Bd b (x*y)) :
    A.Bd (b-a) y := by
  have e := hx.inv.mul h
  rw [← mul_assoc, inv_mul_cancel₀ hx.ne_zero, one_mul] at e
  exact e.mono (by price)

lemma L.cancel (h : L b (w*z))
    (hw : ∀ x : ℋ (X 4), A.Lo a (eval x w)) : L (b-a) z := by
  apply L.of_test
  filter_upwards [h.test] with p hp
  rw [map_mul] at hp
  exact (cost_cancel (hw p.x) hp).mono (by price)

lemma LM.find_small (hz : LM a z) (h : L b (w*z)) {c : ℝ} (hc : b-a ≤ c) :
    ∃ x : ℋ (X 4), A.Bd c (eval x w) := by
  obtain ⟨p, hp, hb⟩ := (hz.test.and_eventually h.test).exists
  rw [map_mul, mul_comm] at hb
  exact ⟨_, (cost_cancel hp hb).mono (by price)⟩

/-! ## Slab integrals

These descend to the algebra and are bounded on products of L². Their
kernel includes fields whose power spectrum has no zero-spatial mode.
This yields both integration by parts and orthogonality statements.
-/

structure Slab where
  left : ℋ ℝ
  right : ℋ ℝ
  valid : Ev (-π ≤ left ∧ left ≤ right ∧ right ≤ π)

@[expose] def Slab.full : Slab where
  left := -π
  right := π
  valid := by evt []; exact ⟨le_rfl, neg_le_self Real.pi_pos.le, le_rfl⟩

@[expose] def Slab.integral (s : Slab) (f : ℋ (X 4 → ℂ)) : ℋ ℂ :=
  ∫ x, f x ∂slabMeasure 3 s.left s.right

variable (s : Slab)

private lemma integral_mul_bd (hz : Rep f z) (hw : Rep g w)
    (ha : L a z) (hb : L b w) : K.Bd (a+b) (s.integral (f * g)) := by
  apply ((hz.l.mp ha).bd.mul (hw.l.mp hb).bd).mono_left
  unfold Slab.integral
  evt [hz.reg.continuous_cplx, hw.reg.continuous_cplx] with hf hg
  exact (integral_cs hf hg (fun x => (norm_mul (f x) (g x)).le)).trans (le_abs_self _)

private lemma integral_bd (hz : Rep f z) (ha : L a z) :
    K.Bd a (s.integral f) := by
  simpa only [mul_one, add_zero] using integral_mul_bd s hz Rep.one ha U.one.toL

lemma Rep.integral_modt (hz : Rep f z) : K.Modt (s.integral f) :=
  let ⟨_, h⟩ := exists_l z
  (integral_bd s hz h).modt

lemma Rep.integrable (hz : Rep f z) :
    Ev (Integrable f (slabMeasure 3 s.left s.right)) := by
  evt [hz.reg.int_fc] with h; exact h.restrict

private def flux0 (z : Q K) := K.asc (s.integral z.rep)

private lemma flux_aux (hz : Rep f z) : flux0 s z = K.asc (s.integral f) := by
  apply (asc_eq (z.r.integral_modt _) (hz.integral_modt _)).mpr
  intro a
  apply (integral_bd s (z.r.sub hz) (a := a) (by rw [sub_self]; exact L.zero)).congr
  unfold Slab.integral
  evt [z.r.integrable s, hz.integrable s] with h₁ h₂
  exact integral_sub h₁ h₂

/-- Normalized torus integral over a slab. -/
def flux : Q K →ₗ[K.A ℂ] K.A ℂ where
  toFun := flux0 s
  map_add' z w := by
    rw [flux_aux s (z.r.add w.r)]
    refine (asc_congr ?_).trans (asc_add (z.r.integral_modt _) (w.r.integral_modt _))
    unfold Slab.integral
    evt [z.r.integrable s, w.r.integrable s] with h₁ h₂
    exact integral_add h₁ h₂
  map_smul' c z := by
    change _ = c * flux0 s z
    rw [flux_aux s (z.r.smul_rep c), flux_aux s z.r]
    have h := asc_mul c.rep_modt (z.r.integral_modt s)
    rw [A.asc_rep] at h
    rw [← h]
    apply asc_congr
    unfold Slab.integral
    evt []
    exact integral_smul c.rep z.rep

lemma Rep.flux (hz : Rep f z) : flux s z = K.asc (s.integral f) :=
  flux_aux s hz

lemma flux_bar (z : Q K) : flux s (bar z) = A.conj (flux s z) := by
  rw [z.r.bar.flux, z.r.flux, ← asc_conj (z.r.integral_modt _)]
  apply asc_congr
  unfold Slab.integral
  evt []
  exact integral_conj

lemma L.flux_mul (hz : L a z) (hw : L b w) :
    A.Bd (a+b) (flux s (z*w)) := by
  rw [(z.r.mul w.r).flux]
  exact (integral_mul_bd s z.r w.r hz hw).asc

lemma flux_eq_zero
    (h : ∀ k : ℋ (Z 4), Sp z k → ¬ Ev (tailZ k = 0)) :
    flux s z = 0 := by
  let d : ℋ (Set (Z 4)) := {j | tailZ j = 0}
  have hz : proj d z = 0 := by
    apply eq_zero_of_sp
    intro k hk
    exact h _ hk.of_proj (sp_proj.mp hk).2
  suffices flux s z = flux s (proj d z) from this.trans (by rw [hz, map_zero])
  rw [z.r.flux, (z.r.proj d).flux]
  apply asc_congr
  unfold Slab.integral
  evt [s.valid, z.r.reg.continuous_cplx, (z.r.reg.project d).continuous_cplx,
    z.r.reg.select_atU 0] with hs hc hp he
  rw [integral_slab hc hs.1 hs.2.2, integral_slab hp hs.1 hs.2.2]
  congr 1
  funext u
  simp [d, he, fc, atU]

lemma flux_dv (i : Fin 3) (z : Q K) : flux s (dv i.succ z) = 0 := by
  apply flux_eq_zero
  intro k hk h
  exact hk.ne_zero_of_dv (by evt [h]; exact congrFun h i)

lemma flux_ortho (z w : Q K)
    (h : ∀ k l : ℋ (Z 4), Sp z k → Sp w l → ¬ Ev (tailZ k = tailZ l)) :
    flux s (z * bar w) = 0 := by
  apply flux_eq_zero
  intro k hk he
  obtain ⟨l, hl, hw⟩ := hk.of_mul
  exact h _ _ hl hw.of_bar (by
    evt [he]
    change tailZ l = -(tailZ k - tailZ l)
    rw [he, zero_sub, neg_neg])

lemma flux_full (z : Q K) : flux .full z = cf 0 z := by
  rw [z.r.flux, z.r.cf]
  apply asc_congr
  unfold Slab.integral
  evt []
  change ∫ x, z.rep x ∂slabMeasure 3 (-π) π = _
  have h : slabMeasure 3 (-π) π = μ 4 := by
    exact Measure.restrict_eq_self_of_ae_mem ((ae_cube 4).mono (fun _ hx => hx 0))
  rw [h]
  simp [fc]

lemma flux_full_dv (i : Fin 4) (z : Q K) : flux .full (dv i z) = 0 := by
  rw [flux_full, cf_dv]
  simp

lemma mass_eq (hz : Rep f z) :
    flux .full (z*bar z) = ar K (n2t f) ^ 2 := by
  rw [flux_full, (hz.mul hz.bar).cf, ar_eq hz.modt_n2t, ← asc_pow (modt_real hz.modt_n2t)]
  apply asc_congr
  evt []
  rw [← Complex.ofReal_pow, n2t_sq, ← integral_complex_ofReal]
  simp [fc, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma LM.mass (hz : LM a z) : A.Mag (2*a) (flux .full (z*bar z)) := by
  rw [mass_eq z.r, sq, two_mul]
  have h := ar_mag (z.r.lm.mp hz)
  exact h.mul h

lemma L.of_mass (h : A.Bd (2*a) (flux .full (z*Q.bar z))) : L a z := by
  apply L.absorb
  intro t ht hz
  exact (hz.mass.lo.le h).not_gt (by price)

private lemma fc_zero_over {f : X 3 → ℂ} (h : Continuous (overU f)) :
    fc (overU f) 0 = ∫ y, f y ∂μ 3 := by
  simpa [fc, overU] using integral_slice h

lemma Rep.mass_over {f : ℋ (X 3 → ℂ)} (hz : Rep (overU f) z) (hf : K.RegT f) :
    Q.flux .full (z*Q.bar z) = ar K (n2t f) ^ 2 := by
  rw [mass_eq hz]
  congr 1
  apply ar_congr
  evt [hf.continuous_cplx] with h; exact n2t_overU h

@[simp] lemma tr_bar (z : Q K) (u : ℋ ℝ) :
    tr u (bar z) = bar (tr u z) :=
  ext fun _ => by rw [eval_tr, eval_bar, eval_bar, eval_tr]

lemma flux_time (z : Q K) :
    ar K (2 * π) * flux s (dv 0 z) =
    flux .full (tr s.right z) - flux .full (tr s.left z) := by
  rw [(z.r.dv 0).flux, flux_full, flux_full]
  rw [ar_eq (K.const_bd _).modt,
    ← asc_mul (K.const_bd _).modt ((z.r.dv 0).integral_modt _)]
  rw [(z.r.tr s.right).cf, (z.r.tr s.left).cf,
    ← asc_sub ((z.r.tr _).reg.modt_fc _) ((z.r.tr _).reg.modt_fc _)]
  apply asc_congr
  unfold Slab.integral
  evt [s.valid, z.r.diff, (z.r.dv 0).reg.continuous_cplx,
    (z.r.tr s.right).reg.continuous_cplx, (z.r.tr s.left).reg.continuous_cplx]
    with hs hd hc hr hl
  rw [slab_ftc hd.continuous hc (fun _ _ => (hd _).along_time)
        hs.1 hs.2.1 hs.2.2,
    ← Complex.real_smul, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul, fc_zero_over hr, fc_zero_over hl]
  rfl

/-! ### Pairing -/

section

variable (r : Slab)

/-- Spacetime pairing over a time interval. -/
@[expose] def pairQ (v w : Q K) : K.A ℂ := flux r (v * bar w)

lemma L.pairQ {a b : ℝ} {v w : Q K} (hz : L a v) (hw : L b w) :
    A.Bd (a+b) (pairQ r v w) := hz.flux_mul r hw.bar

variable (x y v : Q K)

lemma conj_pairQ : A.conj (pairQ r x y) = pairQ r y x := by
  rw [pairQ, pairQ, ← flux_bar, map_mul, bar_bar, mul_comm]

lemma pairQ_mul : pairQ r x (y*v) = pairQ r (bar y * x) v := by
  rw [pairQ, pairQ, map_mul bar, ← mul_assoc, mul_comm x]

lemma pairQ_add_left : pairQ r (x+y) v = pairQ r x v + pairQ r y v := by
  simp only [pairQ, add_mul, map_add]

lemma pairQ_add_right : pairQ r x (y+v) = pairQ r x y + pairQ r x v := by
  simp only [pairQ, map_add, mul_add]

lemma pairQ_sub_left : pairQ r (x-y) v = pairQ r x v - pairQ r y v := by
  simp only [pairQ, sub_mul, map_sub]

lemma pairQ_sub_right : pairQ r x (y-v) = pairQ r x y - pairQ r x v := by
  simp only [pairQ, map_sub, mul_sub]

@[simp] lemma pairQ_zero_left : pairQ r 0 x = 0 := by
  rw [pairQ, zero_mul, map_zero]

@[simp] lemma pairQ_zero_right : pairQ r x 0 = 0 := by
  simp [pairQ]

lemma pairQ_smul_left (c : K.A ℂ) : pairQ r (c • x) y = c * pairQ r x y := by
  rw [pairQ, pairQ, smul_mul_assoc, map_smul, smul_eq_mul]

lemma pairQ_smul_right (c : K.A ℂ) : pairQ r x (c • y) = A.conj c * pairQ r x y := by
  rw [pairQ, pairQ, bar_smul, mul_smul_comm, map_smul, smul_eq_mul]

lemma pairQ_full_dv (i : Fin 4) :
    pairQ .full (dv i x) y + pairQ .full x (dv i y) = 0 := by
  rw [pairQ, pairQ, ← map_add, bar_dv, ← dv_mul, flux_full_dv]

lemma pairQ_time :
    ar K (2*π) * (pairQ r (dv 0 x) y + pairQ r x (dv 0 y)) =
      pairQ .full (tr r.right x) (tr r.right y) - pairQ .full (tr r.left x) (tr r.left y) := by
  simp only [pairQ]
  rw [← map_add, bar_dv, ← dv_mul, flux_time, map_mul (tr r.left),
    map_mul (tr r.right), tr_bar, tr_bar]

end

/-! ### Positivity

A little positivity calculus suffices for the energy estimate; we won't
need an actual order instance. -/

/-- Nonnegative real asymptotic scalar. -/
@[expose] def ANonneg (c : K.A ℂ) : Prop :=
  ∃ x : ℋ ℝ, K.Modt x ∧ Ev (0 ≤ x) ∧ ar K x = c

namespace ANonneg

variable {c d : K.A ℂ}

lemma const {x : ℝ} (hx : 0 ≤ x) : ANonneg (ar K x) :=
  ⟨x, (K.const_bd _).modt, by evt []; exact hx, rfl⟩

lemma add (hc : ANonneg c) (hd : ANonneg d) : ANonneg (c+d) := by
  obtain ⟨x, hx, hx', rfl⟩ := hc
  obtain ⟨y, hy, hy', rfl⟩ := hd
  exact ⟨x+y, hx.add hy, by evt [hx', hy']; exact add_nonneg hx' hy', ar_add hx hy⟩

lemma mul (hc : ANonneg c) (hd : ANonneg d) : ANonneg (c*d) := by
  obtain ⟨x, hx, hx', rfl⟩ := hc
  obtain ⟨y, hy, hy', rfl⟩ := hd
  exact ⟨x*y, hx.mul hy, by evt [hx', hy']; exact mul_nonneg hx' hy', ar_mul hx hy⟩

lemma bd_left (hc : ANonneg c) (hd : ANonneg d) (h : A.Bd a (c+d)) :
    A.Bd a c := by
  obtain ⟨x, hx, hx', rfl⟩ := hc
  obtain ⟨y, hy, hy', rfl⟩ := hd
  rw [← ar_add hx hy, ar_bd_iff (hx.add hy)] at h
  apply ar_bd
  apply h.mono_left
  evt [hx', hy']
  rw [Real.norm_of_nonneg hx']
  exact (le_add_of_nonneg_right hy').trans (le_abs_self _)

end ANonneg

lemma flux_positive {f : ℋ (X 4 → ℝ)} (hz : Rep (cx f) z)
    (hf : Ev (∀ x ∈ cube 4, x 0 ∈ Set.Ioc s.left s.right → 0 ≤ f x)) :
    ANonneg (flux s z) := by
  let c : ℋ ℝ := ∫ x, f x ∂slabMeasure 3 s.left s.right
  have he : Ev (Complex.ofReal c = s.integral (cx f)) := by
    unfold Slab.integral
    evt []; exact integral_complex_ofReal.symm
  have hc : K.Modt c := by
    obtain ⟨a, ha⟩ := hz.integral_modt s
    exact ⟨_, ha.mono_left (by evt [he]; rw [← he, Complex.norm_real])⟩
  refine ⟨c, hc, ?_, ?_⟩
  · evt [hf]
    apply integral_nonneg_of_ae
    have hs : MeasurableSet {x : X 4 | x 0 ∈ Set.Ioc s.left s.right} :=
      measurableSet_Ioc.preimage (measurable_pi_apply _)
    apply (ae_restrict_iff' hs).mpr
    exact (ae_cube 4).mono fun x hx => hf x hx
  · rw [ar_eq hc, hz.flux, asc_congr he]

lemma flux_mass_positive {f : ℋ (X 4 → ℝ)} (hz : Rep (cx f) z)
    (hf : Ev (∀ x ∈ cube 4, x 0 ∈ Set.Ioc s.left s.right → 0 ≤ f x)) (w : Q K) :
    ANonneg (flux s (z*(w*bar w))) := by
  apply flux_positive s (f := fun x => f x * ‖w.rep x‖^2)
  · apply (hz.mul (w.r.mul w.r.bar)).congr
    evt []
    funext
    simp [cx, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · evt [hf]
    exact fun x hx hi => mul_nonneg (hf x hx hi) (sq_nonneg _)

lemma mass_positive (z : Q K) : ANonneg (pairQ .full z z) := by
  rw [pairQ, mass_eq z.r, sq]
  have h : ANonneg (ar K (n2t z.rep)) :=
    ⟨_, z.r.modt_n2t, by evt []; exact n2t_nonneg _, rfl⟩
  exact h.mul h

/-! ### Spatial projections -/

/-- Lift a spatial frequency set. -/
@[expose] def liftSet (p : ℋ (Set (Z 3))) : ℋ (Set (Z 4)) :=
  tailZ ⁻¹' p

variable (p : ℋ (Set (Z 3)))

lemma proj_spatial : Spatial (fun k => K.asc ((liftSet p).indicator (fun _ => 1) k)) := by
  intro k l he
  apply asc_congr
  unfold liftSet
  evt [he]
  by_cases h : tailZ l ∈ p
  · rw [Set.indicator_of_mem, Set.indicator_of_mem]
    · exact h
    · exact Set.mem_preimage.mpr (he.symm ▸ h)
  · rw [Set.indicator_of_notMem, Set.indicator_of_notMem]
    · exact h
    · exact mt Set.mem_preimage.mp (he.symm ▸ h)

abbrev projS : Op K := proj (liftSet p)

lemma projS_comm_tr (t : ℋ ℝ) (z : Q K) :
    projS p (tr t z) = tr t (projS p z) :=
  (proj_diag _).comm_tr (proj_spatial p) t z

lemma projS_comm_time {z : Q K} (hz : Time z) (w : Q K) :
    projS p (z*w) = z * projS p w :=
  (proj_diag _).comm_time (proj_spatial p) hz w

lemma projS_univ (z : Q K) : projS Set.univ z = z :=
  proj_eq_iff.mpr (fun _ _ => by evt []; trivial)

lemma flux_projS (r : Slab) (z : Q K) {w : Q K} (hw : projS p w = w) :
    flux r (projS p z * bar w) = flux r (z * bar w) := by
  symm
  rw [← sub_eq_zero, ← map_sub, ← sub_mul]
  apply flux_ortho
  intro k l hk hl he
  have hp : Ev (tailZ l ∈ p) := proj_eq_iff.mp hw l hl
  apply (sp_sub_proj hk).2
  change Ev (tailZ k ∈ p)
  evt [he, hp]
  exact he.symm ▸ hp

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Rad.Q
