module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp.Blind.Lamp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Compass

Aperture localization and sound projection for axial stars.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp.Blind

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealArith

section

open ZoomCalc Wave Wave.Mem Pack
open ZoomCalc.Characteristic
open scoped ComplexConjugate

variable [Zoom]

open KSpin

theorem az_coord (a : K) :
    (KS3.az a).1 = arr4 0 0 (K.sin (a/2)) (K.cos (a/2)) :=
  let h := (Reads.rep a).div (.ofNat 2) two_ne_zero
  without_expected_type (KSph.reads_val_of (S3.az (rep a))).eq
    (.arr4 .zero .zero h.sin h.cos) (.of_forall rfl)

theorem az_mat (a : K) :
    qmat (KS3.az a).1 =
      mat2 (K.cos (a/2)) (- (↑(K.sin (a/2)) : KC)) (K.sin (a/2)) (K.cos (a/2)) := by
  rw [qmat_eq, az_coord]
  simp [qa,qb, show ∀ t : K, KC.mk t 0 = (t : KC) by intro t; ext <;> simp]

def jay := uprightJ 1

theorem jay_coord (z : Sp) : jay z = arr4 (-z 1) (z 0) (-z 3) (z 2) := by
  simp [jay,uprightJ]

theorem jay_spin (z : Sp) :
    asSpin (jay z) = arr2 (-asSpin z 1) (asSpin z 0) := by
  rw [jay_coord]
  funext i
  fin_cases i <;> ext <;> simp [asSpin]

def bank (a b : K) (z : Sp) := a • z + b • jay z

theorem spin_az (a : K) (z : Sp) :
    spin (KS3.az a) z = bank (K.cos (a/2)) (K.sin (a/2)) z := by
  apply asSpin_injective
  rw [spin_eq,asSpin_spMat,az_mat,bank]
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,mat2,jay_spin,KC.smul_def,add_comm]

theorem jay_eq : jay = spin (KS3.az K.pi) := by
  funext z
  rw [spin_az, K.cos_pi_div_two, K.sin_pi_div_two, bank, zero_smul, zero_add, one_smul]

theorem orth_jay : KOrth jay := jay_eq ▸ kOrth_spin _

theorem jay_jay (z : Sp) : jay (jay z) = -z := by
  rw [jay_coord,jay_coord]
  funext i
  fin_cases i <;> simp

theorem bank_bank (a b c d : K) (z : Sp) :
    bank a b (bank c d z) = bank (a*c-b*d) (b*c+a*d) z := by
  unfold bank
  rw [orth_jay.linear.map_add,orth_jay.linear.map_smul,orth_jay.linear.map_smul,jay_jay]
  module

theorem bank_comm (a b c d : K) (z : Sp) :
    bank a b (bank c d z) = bank c d (bank a b z) := by
  rw [bank_bank,bank_bank,mul_comm a c,mul_comm b d,mul_comm b c,mul_comm a d,add_comm]

theorem bank_spC (a b : K) (c : KC) (z : Sp) :
    bank a b (spC c z) = spC c (bank a b z) := by
  simp only [bank,jay_eq,spin_spC,spC_add,spC_smul]

theorem ray_add (s t : Sky) (z : Sp) :
    ray (s+t) z = ray s (ray t z) := by
  simp only [ray,Prod.fst_add,Prod.snd_add,phase_eq_spC, spin_spC, KC.phase_add,
    mul_spC,spin_az,add_div,K.cos_add,K.sin_add,bank_bank]

theorem ray_zero (z : Sp) : ray 0 z = z := by
  simp [ray,spin_az,phase_eq_spC,bank]

theorem bank_ray (a b : K) (s : Sky) (z : Sp) :
    bank a b (ray s z) = ray s (bank a b z) := by
  rw [ray, ray, phase_eq_spC, phase_eq_spC, bank_spC, spin_az, spin_az, bank_comm]

def steer (a b : K) := bank (a/2) (b/2)

theorem graph_eq (p : Beacon) : p.line.graph = steer p.τ p.β := rfl

theorem bank_angle (a b : K) :
    ∃ u, knorm (a,b) * K.cos (u/2) = a ∧ knorm (a,b) * K.sin (u/2) = b := by
  have e : (KC.mk a b).abs = knorm (a,b) := by
    simp [knorm,pairZ_prod,pairZ_k,KC.abs,KC.normSq_apply,sq]
  obtain ⟨x,_,h⟩ := KC.exists_phase_Ico (KC.mk a b)
  rw [e] at h
  refine ⟨x*2, ?_⟩
  rw [mul_div_cancel_right₀ _ two_ne_zero]
  simpa using And.intro (congrArg KC.re h) (congrArg KC.im h)

def axisRay (a : K) : Sp → Sp := ray (a,0)

theorem axisRay_eq (a : K) (z : Sp) :
    axisRay a z = bank (K.cos (a/2)) (K.sin (a/2)) z := by
  simp [axisRay,ray,spin_az,phase_eq_spC]

theorem steer_eq {a b u : K} (e : knorm (a,b) * K.cos (u/2) = a)
    (f : knorm (a,b) * K.sin (u/2) = b) (z : Sp) :
    steer a b z = (knorm (a,b)/2) • axisRay u z := by
  simp only [steer, axisRay_eq, bank, smul_add, smul_smul, div_mul_eq_mul_div,e,f]

theorem norm_steer (a b : K) (z : Sp) :
    knorm (steer a b z) = (knorm (a,b)/2) * knorm z := by
  obtain ⟨_,e,f⟩ := bank_angle a b
  rw [steer_eq e f, knorm_smulK, abs_of_nonneg (div_nonneg (knorm_nonneg _) zero_le_two),
      axisRay,(orth_ray _).knorm]

theorem peel {m : ℝ} {x y : K} (h : Price m (x*y)) (l : Low 0 y) : Price m x := by
  simpa only [sub_zero,mul_div_cancel_right₀ _ l.ne_zero] using h.div l

theorem low_half {x : K} (h : Low 0 x) : Low 0 (x/2) := by
  simpa only [sub_zero] using h.div two.price two_ne_zero

theorem peel_steer {m : ℝ} {a b : K} {z : Sp}
    (l : Low 0 (a,b)) (h : Price m (steer a b z)) : Price m z := by
  have t := h.knorm
  rw [norm_steer,mul_comm] at t
  exact price_knorm_iff.mp (peel t (low_half (low_knorm_iff.mpr l)))

theorem sub_steer (a b c d : K) (z : Sp) :
    steer (a-c) (b-d) z = steer a b z - steer c d z := by
  simp only [steer, bank, sub_div, sub_smul]
  abel

theorem free_steer {a b : K} (h : Price 0 (a,b)) : FreeLin (steer a b) where
  add x y := by simp only [steer,bank,orth_jay.linear.map_add,smul_add]; abel
  smul t x := by simp only [steer,bank,orth_jay.linear.map_smul]; module
  price hz := by
    rw [← price_knorm_iff, norm_steer]
    simpa using (h.knorm.div two.low).mul hz.knorm

theorem norm_spC (c : KC) (z : Sp) :
    knorm (spC c z) = c.abs * knorm z := by
  obtain ⟨x,_,h⟩ := KC.exists_phase_Ico c
  nth_rw 1 [← h]
  rw [mul_spC, ofK_spC, knorm_smulK, abs_of_nonneg (KC.abs_nonneg _),
      (kOrth_spC (KC.abs_phase x)).knorm]

theorem norm_twC (c : KC) (B : Zond) :
    knorm (twC c B) = c.abs * knorm B := by
  refine (sq_eq_sq₀ (knorm_nonneg _) (mul_nonneg (KC.abs_nonneg _) (knorm_nonneg _))).mp ?_
  rw [knorm_sq,mul_pow,knorm_sq,pairZ_prod,pairZ_prod,twC]
  simp only [←knorm_sq,norm_spC,mul_pow,mul_add]

variable {r m n : ℝ} {ℓ : K} {p q : Beacon}

def off (p : Beacon) (B : Zond) := B.2 - p.line.graph B.1

theorem graph_free (h : p.Valid ℓ) : FreeLin p.line.graph :=
  free_steer ⟨h.time,h.radius.price⟩

theorem off_free (h : p.Valid ℓ) : FreeLin (off p) where
  add x y := by simp only [off, Prod.fst_add, Prod.snd_add,(graph_free h).add]; abel
  smul t x := by simp only [off, Prod.smul_fst,Prod.smul_snd,(graph_free h).smul,smul_sub]
  price hz := hz.snd.sub ((graph_free h).price hz.fst)

theorem off_twC (p : Beacon) (c : KC) (B : Zond) :
    off p (twC c B) = spC c (off p B) := by
  simp only [off,twC, graph_eq, steer,bank_spC,sub_eq_add_neg,spC_add,spC_neg]

/-! ## The stars -/

def lode : Sp := arr4 1 0 0 0

def reach (ℓ : K) (p : Beacon) := (2 * K.sqrt p.f) / ℓ

theorem norm_lode : knorm lode = 1 := by
  simp [knorm,lode,pairZ_pi,Fin.sum_univ_four,pairZ_k]

theorem lode_eq (p : Beacon) : p.post.V = lode := by
  norm_num [Post.V,Beacon.post,Beacon.line,lonSp,lode]

theorem reach_lode (ℓ : K) (p : Beacon) :
    (star0 ℓ p).1 = reach ℓ p • lode := by
  simp only [star0,Post.center,Post.Z,lode_eq,Prod.smul_fst,reach,
    smul_smul,div_eq_inv_mul]
  rfl

theorem star_graph (h : p.Valid ℓ) :
    (star0 ℓ p).2 = p.line.graph (star0 ℓ p).1 :=
  ((graph_free h).smul _ p.post.Z).symm

theorem starAt_graph (h : p.Valid ℓ) (s : Sky) :
    (starAt ℓ p s).2 = p.line.graph (starAt ℓ p s).1 := by
  simp only [starAt,roll,star_graph h,graph_eq,steer,bank_ray]

theorem off_zero (h : p.Valid ℓ) (s : Sky) :
    off p (starAt ℓ p s) = 0 := sub_eq_zero.mpr (starAt_graph h s)

theorem off_star (h : p.Valid ℓ) (q : Beacon) (s : Sky) :
    off q (starAt ℓ p s) =
      steer (p.τ-q.τ) (p.β-q.β) (starAt ℓ p s).1 := by
  rw [off,starAt_graph h,graph_eq,graph_eq,sub_steer]

structure North (r : ℝ) (ℓ : K) (p : Beacon) : Prop where
  valid : p.Valid ℓ
  pitch : ExactPrice r ℓ
  pos : 0 < ℓ
  rp : 0 < r

theorem Lamp.north {U : Screen} (h : Lamp r m ℓ p U) : North r ℓ p :=
  ⟨h.valid,h.pitch.price,h.pitch.pos,h.pitch.r_pos⟩

namespace North

variable (h : North r ℓ p)
include h

theorem reach_scale : ExactPrice (-r) (reach ℓ p) := by
  simpa [reach] using (two.mul (h.valid.freq.sqrt h.valid.pos.le)).div h.pitch

theorem base_price : Price (-r) (star0 ℓ p) := by
  have a : Price (-r) (star0 ℓ p).1 := by
    rw [← price_knorm_iff,reach_lode,knorm_smulK,norm_lode,mul_one]
    exact h.reach_scale.abs.price
  exact ⟨a,star_graph h.valid ▸ (graph_free h.valid).price a⟩

theorem price (s : Sky) : Price (-r) (starAt ℓ p s) :=
  (orth_roll s).price_iff.mpr h.base_price

theorem radius (s : Sky) : knorm (starAt ℓ p s).1 = reach ℓ p := by
  change knorm (ray s _) = _
  rw [(orth_ray s).knorm,reach_lode,knorm_smulK,norm_lode,mul_one]
  exact abs_of_nonneg (div_nonneg (mul_nonneg zero_le_two (K.sqrt_nonneg _)) h.pos.le)

end North

/-! ## Projection -/

def Hit (c : ℝ) (ℓ : K) (p q : Beacon) (s t : Sky) (B : Zond) (ξ : Y) :=
  Price c (twC (half ξ) B - starAt ℓ p s + starAt ℓ q t)

variable {c : ℝ} {s t s' t' : Sky} {B : Zond} {ξ : Y}

theorem weight_tw {ξ : Y} (h : Price c ξ) (b : Price 0 B) :
    Price c (twC (half ξ) B) := by
  rw [← price_knorm_iff, norm_twC, half_abs]
  simpa using (h.knorm.div two.low).mul b.knorm

theorem peel_freq {x : K} (l : Low 0 x) (h : Price c ((half ξ).abs * x)) : Price c ξ := by
  rw [half_abs, div_mul_eq_mul_div, mul_div_assoc] at h
  exact price_knorm_iff.mp (peel h (low_half l))

namespace Hit

theorem project (g : q.Valid ℓ) (h : Hit c ℓ p q s t B ξ) :
    Price c (spC (half ξ) (off q B) - off q (starAt ℓ p s)) := by
  have o := off_free g
  have a := o.price h
  rwa [o.add,o.sub,off_twC,off_zero g,add_zero] at a

theorem dia_freq (g : p.Valid ℓ) (l : Low 0 (off p B)) (h : Hit c ℓ p p s t B ξ) :
    Price c ξ := by
  have a := (h.project g).knorm
  rw [off_zero g, sub_zero, norm_spC] at a
  exact peel_freq (low_knorm_iff.mpr l) a

theorem dia_near (g : p.Valid ℓ) (b : Price 0 B) (l : Low 0 (off p B))
    (h : Hit c ℓ p p s t B ξ) :
    Price c ((starAt ℓ p t).1 - (starAt ℓ p s).1) := by
  have a := weight_tw (h.dia_freq g l) b
  unfold Hit at h
  rw [sub_add] at h
  have d := a.sub h
  rw [sub_sub_cancel] at d
  exact d.sub_symm.fst

theorem near_inner (h : Hit c ℓ p q s t B ξ) (i : Hit c ℓ p q s t' B ξ) :
    Price c ((starAt ℓ q t).1 - (starAt ℓ q t').1) := by
  have a := Price.sub h i
  rw [add_sub_add_left_eq_sub] at a
  exact a.fst

end Hit

structure Collision (r : ℝ) (ℓ : K) (p q : Beacon) (B : Zond) : Prop where
  left : North r ℓ p
  right : North r ℓ q
  gap : p.gap q
  horn : ExactPrice 0 B

namespace Collision

variable (g : Collision r ℓ p q B)
include g

theorem swing_price : Price 0 (p.τ-q.τ,p.β-q.β) :=
  ⟨g.left.valid.time.sub g.right.valid.time,
   g.left.valid.radius.price.sub g.right.valid.radius.price⟩

theorem near_outer (h : Hit 0 ℓ p q s t B ξ) (i : Hit 0 ℓ p q s' t' B ξ) :
    Price 0 ((starAt ℓ p s).1 - (starAt ℓ p s').1) := by
  have a := (h.project g.right.valid).sub_symm.sub_trans (i.project g.right.valid)
  rw [off_star g.left.valid, off_star g.left.valid, ← (free_steer g.swing_price).sub] at a
  exact peel_steer g.gap a

theorem freq (h : Hit 0 ℓ p q s t B ξ) : Price (-r) ξ := by
  have a := (Price.mono h (neg_nonpos.mpr g.left.rp.le)).sub (g.right.price t)
  rw [add_sub_cancel_right] at a
  have b := (a.add (g.left.price s)).knorm
  rw [sub_add_cancel, norm_twC] at b
  exact peel_freq (low_knorm_iff.mpr g.horn.low) b

def resonant (ℓ : K) (p q : Beacon) := knorm (p.τ-q.τ,p.β-q.β) / 2 * reach ℓ p

theorem resonant_low : Low (-r) (resonant ℓ p q) := by
  have a := low_half (low_knorm_iff.mpr g.gap)
  exact (zero_add (-r)) ▸ (a.mul g.left.reach_scale.low)

omit g in
theorem turn_price {x y : Sp} (h : Price c (x-y)) : Price c (knorm x - knorm y) := by
  refine h.knorm.of_abs_le ((abs_sub_le_iff.mpr ⟨?_,?_⟩).trans (le_abs_self _))
  · have a := knorm_add_le (x-y) y
    rw [sub_add_cancel] at a
    exact sub_le_iff_le_add.mpr a
  · have a := knorm_add_le (-(x-y)) x
    rw [knorm_neg,neg_sub,sub_add_cancel] at a
    exact sub_le_iff_le_add.mpr a

theorem ring_hit (h : Hit 0 ℓ p q s t B ξ) :
    Price 0 (knorm ξ * (knorm (off q B)/2) - resonant ℓ p q) := by
  have a := turn_price (h.project g.right.valid)
  rw [norm_spC,off_star g.left.valid,norm_steer,g.left.radius,half_abs,
      div_mul_eq_mul_div,mul_div_assoc] at a
  exact a

theorem loud (h : Hit 0 ℓ p q s t B ξ) : Low (-r) (knorm ξ * (knorm (off q B)/2)) := by
  have a := g.resonant_low.add ((g.ring_hit h).high (neg_lt_zero.mpr g.left.rp))
  rwa [add_sub_cancel] at a

theorem freq_low (h : Hit 0 ℓ p q s t B ξ) : Low (-r) (knorm ξ) := by
  intro i
  have b := ((off_free g.right.valid).price g.horn.price).knorm
  apply g.loud h
  rw [mul_comm]
  simpa only [sub_zero, zero_add] using (b.div two.low).mul_high i

theorem lane (h : Hit 0 ℓ p q s t B ξ) {ξ' : Y} (i : Hit 0 ℓ p q s' t' B ξ') :
    Price 0 (knorm ξ - knorm ξ') := by
  have a := (g.ring_hit h).sub_trans (g.ring_hit i).sub_symm
  rw [← sub_mul] at a
  refine peel a (fun j => g.loud h ?_)
  simpa using (g.freq h).knorm.mul_high j

end Collision

/-! ## Reading angles -/

theorem unwrap {x : K} (hx : |x| ≤ K.pi) (h : Price c (wrapAngle x)) : Price c x := by
  obtain ⟨i,j⟩ := abs_le.mp hx
  rcases j.eq_or_lt with rfl|j
  · simpa [wrapAngle_pi] using h.neg
  · rwa [wrapAngle_eq_of_phase rfl ⟨i,j⟩] at h

theorem from_sine {a : K} (ha : |a| ≤ K.pi) (h : Price c (K.sin (a/2))) : Price c a := by
  apply unwrap ha
  nth_rw 1 [show a = a/2 - -(a/2) by ring]
  rw [price_wrapAngle_sub_iff]
  rw [show KC.phase (a/2) - KC.phase (-(a/2)) =
      KC.mk 0 (K.sin (a/2)- -K.sin (a/2)) by ext <;> simp]
  exact Price.mk .zero (h.sub h.neg)

theorem phase_lode (a : K) : ray (0,a) lode = arr4 (K.cos a) 0 (K.sin a) 0 := by
  simp [ray,spin_az,bank,phase,lode,asReal,asSpin]

theorem meridian {a b : K} (ha : |a| ≤ K.pi) (hb : |b| ≤ K.pi)
    (h : Price c (ray (a,b) lode - lode)) : Price c (a,b) := by
  have g := (orth_ray (0,-b)).free
  have i := g.price h
  rw [g.sub, ← ray_add, phase_lode,
    show (0,-b)+(a,b) = (a,0) by simp,
    show ray (a,0) = axisRay a from rfl, axisRay_eq, bank, jay_coord] at i
  have pa : Price c a := from_sine ha (by simpa [lode] using i 1)
  refine ⟨pa,unwrap hb (price_wrapAngle_iff.mpr ?_)⟩
  rw [show KC.phase b - 1 = KC.mk (K.cos b - 1) (K.sin b) by ext <;> simp]
  have f : Price c (a/2-0) := by simpa using pa.div two.low
  have d : Price c (K.cos (a/2) - K.cos b) := by simpa [lode] using i 0
  exact Price.mk (d.sub_symm.sub_trans (by simpa using f.cos_sub)) (by simpa [lode] using i 2)

theorem North.sky_price (g : North r ℓ p) (s : Sky) {t : Sky}
    (i : |t.1| ≤ K.pi) (j : |t.2| ≤ K.pi)
    (h : Price c ((starAt ℓ p (s+t)).1 - (starAt ℓ p s).1)) :
    Price (r+c) t := by
  apply meridian i j
  change Price c (ray (s+t) _ - ray s _) at h
  rw [reach_lode,ray_add, ← (orth_ray s).linear.map_sub,(orth_ray s).price_iff,
    (orth_ray t).linear.map_smul, ← smul_sub] at h
  have a := g.reach_scale
  simpa [inv_smul_smul₀ a.low.ne_zero] using a.inv.price.smul h

/-! ## Integrating on the sky -/

variable {f : Sky → KC}

theorem sky_circle [IntegrationTheory] (l : Lifts f) :
    integralZ sky f = (2*K.pi)^2 • ∫ᶻ a, (∫ᶻ b, f (a,b) ∂circleZ) ∂circleZ := by
  rw [boxZ_prod (l.mono fun _ _ => trivial)]
  simp only [boxZ_eq_circleZ, integralZ_smul, smul_smul, sq]

abbrev turn := boxZ (0:K) (2*K.pi)

variable [IntegrationTheory]

theorem turn_translate {g : K → KC} (l : Lifts g) (p : PeriodicAngle g) (t : K) :
    ∫ᶻ x, g (x+t) ∂turn = integralZ turn g := by
  rw [boxZ_eq_circleZ, boxZ_eq_circleZ, circleZ_translate t p l]

theorem sky_translate (l : Lifts f) (d : Twisted f) (s : Sky) :
    ∫ᶻ t, f (t+s) ∂sky = integralZ sky f := by
  let g (a : K) := ∫ᶻ b, f (a,b) ∂turn
  have lg : Lifts g :=
    liftsOn_boxZ (.const _) (.const _) (l.mono fun _ _ => trivial)
  have inner (a c : K) : ∫ᶻ b, f (a,b+c) ∂turn = g a :=
    turn_translate (((LiftsOn.const a).pair .id).post l) (d.peri a) c
  have pg : PeriodicAngle g := by
    intro a k hk
    rw [← inner _ (K.pi*k)]
    simp only [d.deck _ _ hk,g]
  rw [boxZ_prod ((LiftsOn.id.add (.const s)).post l), boxZ_prod (l.mono fun _ _ => trivial)]
  change ∫ᶻ a, (∫ᶻ b, f (a+s.1,b+s.2) ∂turn) ∂turn = _
  simp_rw [inner]
  exact turn_translate lg pg _

theorem sky_center (l : Lifts f) (d : Twisted f) (s : Sky) :
    ∫ᶻ t, f (s+t) ∂slit K.pi = integralZ sky f := by
  let u := (-K.pi,-K.pi)
  rw [← sky_translate l d (s+u)]
  simp_rw [add_left_comm _ s u]
  rw [boxZ_translate (((LiftsOn.const s).add .id).post l)]
  rw [show (0,0) + u = u from zero_add _,
      show (2*K.pi,2*K.pi) + u = (K.pi,K.pi) by simp [u,two_mul]]

omit [IntegrationTheory] in
theorem sounds {A : Type} {μ : MeasureZ A} {g : A → KC} (h : integralZ μ g ≠ 0) :
    ∃ x ∈ μ.set, g x ≠ 0 := by
  by_contra! e
  exact h ((integralZ_congr (g := fun _ => 0) e).trans (integralZ_zero μ))

theorem narrow {a b : K} (ha : 0 ≤ a) (le : a ≤ b) {g : K → KC} (l : Lifts g)
    (h : ∀ x, |x| ≤ b → g x ≠ 0 → |x| < a) :
    integralZ (boxZ (-b) b) g = integralZ (boxZ (-a) a) g := by
  have left : integralZ (boxZ (-b) (-a)) g = 0 := by
    by_contra hn
    obtain ⟨x,hx,m⟩ := sounds hn
    rw [boxZ_set_k, Set.uIcc_of_le (neg_le_neg le)] at hx
    have i := h x (abs_le.mpr ⟨hx.1,hx.2.trans ((neg_le_self ha).trans le)⟩) m
    exact (abs_lt.mp i).1.not_ge hx.2
  have right : integralZ (boxZ a b) g = 0 := by
    by_contra hn
    obtain ⟨x,hx,m⟩ := sounds hn
    rw [boxZ_set_k, Set.uIcc_of_le le] at hx
    have e := abs_of_nonneg (ha.trans hx.1)
    exact (h x (e.trans_le hx.2) m).not_ge (hx.1.trans e.ge)
  rw [← boxZ_add_k (b := -a) (l.mono fun _ _ => trivial), left, zero_add,
      ← boxZ_add_k (b := a) (l.mono fun _ _ => trivial), right, add_zero]

theorem narrow_slit {a b : K} (ha : 0 ≤ a) (le : a ≤ b) (l : Lifts f)
    (h : ∀ x : Sky, |x.1| ≤ b → |x.2| ≤ b → f x ≠ 0 → |x.1| < a ∧ |x.2| < a) :
    integralZ (slit b) f = integralZ (slit a) f := by
  rw [boxZ_prod (l.mono fun _ _ => trivial), boxZ_prod (l.mono fun _ _ => trivial)]
  dsimp only
  rw [narrow ha le]
  · apply integralZ_congr
    intro x hx
    rw [boxZ_set_k, Set.uIcc_of_le (neg_le_self ha)] at hx
    exact narrow ha le (((LiftsOn.const x).pair .id).post l)
      (fun y i n => (h (x,y) ((abs_le.mpr hx).trans le) i n).2)
  · exact liftsOn_boxZ (.const _) (.const _) (l.mono fun _ _ => trivial)
  · intro x hx hn
    obtain ⟨y,hy,m⟩ := sounds hn
    rw [boxZ_set_k,Set.uIcc_of_le (neg_le_self (ha.trans le))] at hy
    exact (h (x,y) hx (abs_le.mpr hy) m).1

theorem scale_slit (l : Lifts f) (ℓ b : K) :
    ℓ^2 • ∫ᶻ t, f (ℓ • t) ∂slit b = integralZ (slit (ℓ*b)) f := by
  have card : Nat.card (Cart.Index Sky) = 2 := by
    change Nat.card (Unit ⊕ Unit) = 2
    simp
  rw [← card, boxZ_scale (l.mono fun _ _ => trivial)]
  simp only [Prod.smul_mk, smul_eq_mul,mul_neg,slit]

theorem North.aperture (g : North r ℓ p)
    (l : Lifts f) (d : Twisted f) (s : Sky) (hc : -n < c) (hr : n < r)
    (h : ∀ t, f t ≠ 0 → Price c ((starAt ℓ p t).1 - (starAt ℓ p s).1)) :
    integralZ sky f = ℓ^2 • ∫ᶻ t, f (s + ℓ • t) ∂slit (mon (-n)) := by
  have l' : Lifts (fun t => f (s+t)) := ((LiftsOn.const s).add .id).post l
  rw [← sky_center l d s, scale_slit l']
  have a := g.pitch.mul (ExactPrice.mon (-n))
  have pos := mul_pos g.pos (mon_pos (-n))
  refine narrow_slit pos.le ?_ l' ?_
  · have i := (a.price.high (by rarith [hr])).abs_lt ExactPrice.pi_const.low
    rw [abs_of_pos pos,abs_of_pos K.pi_pos] at i
    exact i.le
  · intro t ht hu hn
    have pt := g.sky_price s ht hu (h _ hn)
    have lt := add_lt_add_right hc r
    rw [← abs_of_pos pos]
    exact ⟨(pt.fst.high lt).abs_lt a.low,(pt.snd.high lt).abs_lt a.low⟩

theorem slit_mass (n : ℝ) : Price (-n + -n) (slit (mon (-n))).mass := by
  let b := mon (-n)
  have e := boxZ_prod (a := (-b,-b)) (b := (b,b)) (LiftsOn.const (1:K))
  simp only [integralZ_const, smul_eq_mul, mul_one,boxZ_mass_k] at e
  have pb := (Price.mon (-n)).sub (Price.mon (-n)).neg
  exact e ▸ pb.mul pb

theorem North.gain [GenericTheory] (g : North r ℓ p)
    (l : Lifts f) (d : Twisted f) (b : Price m f)
    (h : ∀ t s, f t ≠ 0 → f s ≠ 0 → Price 0 ((starAt ℓ p t).1 - (starAt ℓ p s).1)) :
    Price (2*r + m) (integralZ sky f) := by
  by_cases e : integralZ sky f = 0
  · exact e ▸ Price.zero
  obtain ⟨s,_,hs⟩ := sounds e
  refine Price.close (fun a ha => ?_)
  obtain ⟨n,hp,hn⟩ := exists_between (lt_min g.rp (show 0 < (2*r+m-a)/2 by rarith [ha]))
  rw [g.aperture l d s (neg_lt_zero.mpr hp) (lt_min_iff.mp hn).1 (fun t ht => h t s ht hs)]
  have p := price_integralZ_finite (slit_mass n)
    (((LiftsOn.const s).add ((LiftsOn.const ℓ).smul .id)).post l)
    (fun t _ => b (s+ℓ • t))
  refine ((g.pitch.price.pow 2).smul p).mono ?_
  norm_num
  rarith [(lt_min_iff.mp hn).2]

section

omit [IntegrationTheory]

variable {A R : Type} [Reps A R] {X : Set A}
variable {s : A → Sky} {W : A → Zond} {z : A → Sp}

theorem lifts_ray (h : LiftsOn s X) (g : LiftsOn z X) :
    LiftsOn (fun t => ray (s t) (z t)) X := by
  have a : LiftsOn (fun t => (s t).1/2) X := by
    simp only [div_eq_mul_inv]
    exact h.fst.mul (.const _)
  simp only [ray,phase_eq_spC,spin_az]
  exact free_spC.lifts h.snd.phase
    ((a.cos.smul g).add (a.sin.smul (orth_jay.free.lifts g)))

theorem lifts_roll (h : LiftsOn s X) (g : LiftsOn W X) :
    LiftsOn (fun t => roll (s t) (W t)) X :=
  (lifts_ray h g.fst).pair (lifts_ray h g.snd)

end

end

/-!
# Dyad tests on the packet

For probes away from the twistor graph we have an exact identity:
the two-angle average of the mixed Wigner density (narrow against
wide window) suffices. Indeed for near stars the wide window absorbs
the bra average around the ket; for far stars the pairing vanishes
for any function of the probe pairing, by zero characteristic
function. The needed star proximity follows by projecting along
the graph in phase space.

For two different packets this spectral argument gives a different
localization: the probe modes see only one distant thin annulus, and
for fixed frequency only a tight aperture in each sky. This yields
the optical interference bound.
-/

section

open ZoomCalc Wave Wave.Mem Pack
open ZoomCalc.Characteristic
open scoped ComplexConjugate

variable [Zoom]

variable {r m n : ℝ} {ℓ : K} {p q : Beacon} {U V : Screen}
variable {s t : Sky} {z : Sp} {B : Zond} {ξ : Y}
variable {P : Zond → KC}

section

variable [RotateTheory]

namespace Lamp
variable (h : Lamp r m ℓ p U)
include h

theorem window : Filtered m wick := wick_filtered.mono h.nn

variable [WarpTheory]

theorem spark (s : Sky) :
    Flash (10000*m) (2*r - 20000*m) (starAt ℓ p s) (light ℓ p wick U s) :=
  h.flash h.window s

theorem beam : Spread (r+10000*m) (light ℓ p wick U) :=
  h.spread h.window

variable [IntegrationTheory] [GenericTheory]

theorem band : Band (r+10000*m) (p.wave ℓ U) :=
  h.wave_band h.window wick_mass

end Lamp

def pulse (ℓ : K) (p q : Beacon) (U V : Screen) (P : Zond → KC) (s t : Sky) :=
  scan P (light ℓ p wick U s) (light ℓ q wick V t)

def beat (ℓ : K) (p q : Beacon) (U V : Screen) (P : Zond → KC) (s : Sky) :=
  integralZ sky (pulse ℓ p q U V P s)

variable [WarpTheory]

namespace Lamp

theorem twist_pulse (k : Lamp r m ℓ q V) (s : Sky) :
    Twisted (pulse ℓ p q U V P s) :=
  (k.twisted k.window).post _

theorem twist_beat (h : Lamp r m ℓ p U) :
    Twisted (beat ℓ p q U V P) :=
  (h.twisted h.window).post (fun x => ∫ᶻ t, scan P x (light ℓ q wick V t) ∂sky)

end Lamp

variable [IntegrationTheory] [GenericTheory] [PhaseTheory]

namespace Lamp

variable (h : Lamp r m ℓ p U) (k : Lamp r m ℓ q V)
include h k

theorem lifts_pulse (l : Lifts P) (s : Sky) :
    Lifts (pulse ℓ p q U V P s) :=
  Spread.lifts_scan (.const (h.beam.band s)) k.beam l

theorem lifts_beat (l : Lifts P) : Lifts (beat ℓ p q U V P) :=
  LiftsOn.integralZ_finite
    (((h.beam.comp LiftsOn.id.fst).lifts_scan (k.beam.comp LiftsOn.id.snd) l).restrict _)

theorem packet_band : Band (r+10000*m) (kwig (p.wave ℓ U) (q.wave ℓ V)) :=
  h.band.kwig k.band

end Lamp

variable [ElemTheory] [KIPTheory]

namespace Lamp

variable (h : Lamp r m ℓ p U) (k : Lamp r m ℓ q V)
include h k

theorem reconstruction (l : Lifts P) :
    scan P (p.wave ℓ U) (q.wave ℓ V) =
      (ℓ^2)⁻¹ • (ℓ^2)⁻¹ • integralZ sky (beat ℓ p q U V P) := by
  rw [h.wave_eq h.window wick_mass, k.wave_eq k.window wick_mass,
    scan_smul_left,scan_smul_right, h.beam.scan_left (k.beam.gather sky) l]
  simp_rw [k.beam.scan_right (h.beam.band _) l]
  rfl

variable [FourierTheory]

omit [GenericTheory] [KIPTheory] in
theorem hit_light
    (hn : heard (light ℓ p wick U s) (light ℓ q wick V t) z B ξ ≠ 0) :
    Hit (-(10000*m)) ℓ p q s t B ξ :=
  (h.spark s).frequency (k.spark t) hn

omit [GenericTheory] [KIPTheory] in
theorem hit_pulse (hn : pulse ℓ p q U V (flute z B ξ) s t ≠ 0) :
    Hit (-(10000*m)) ℓ p q s t B ξ :=
  h.hit_light k (by rw [heard_eq]; exact hn)

omit [GenericTheory] [KIPTheory] in
theorem hit_beat (hn : beat ℓ p q U V (flute z B ξ) s ≠ 0) :
    ∃ t, Hit (-(10000*m)) ℓ p q s t B ξ := by
  obtain ⟨t,_,ht⟩ := sounds hn
  exact ⟨t,h.hit_pulse k ht⟩

theorem hit (hn : heard (p.wave ℓ U) (q.wave ℓ V) z B ξ ≠ 0) :
    ∃ s t, Hit (-(10000*m)) ℓ p q s t B ξ := by
  rw [heard_eq,h.reconstruction k (lifts_flute z B ξ)] at hn
  obtain ⟨s,_,hs⟩ := sounds (right_ne_zero_of_smul (right_ne_zero_of_smul hn))
  exact ⟨s,h.hit_beat k hs⟩

omit k

theorem dia_freq (k : Lamp r m ℓ p V) (l : Low 0 (off p B))
    (hn : heard (p.wave ℓ U) (p.wave ℓ V) z B ξ ≠ 0) :
    Price (-(10000*m)) ξ := by
  obtain ⟨_,_,i⟩ := h.hit k hn
  exact i.dia_freq h.valid l

theorem dia_audible (k : Lamp r m ℓ p V) (l : Low 0 (off p B)) (z : Sp) :
    Audible (p.wave ℓ U) (p.wave ℓ V) z B :=
  ⟨(h.packet_band k).softZ.integrableZ, _, fun _ => h.dia_freq k l⟩

end Lamp

/-! ## Dyad -/

structure Mask (m : ℝ) (ℓ : K) (p : Beacon) (U V : Screen) (P : Zond → KC) : Prop where
  lifts : Lifts P
  near (s t : Sky) : pulse ℓ p p U V P s t ≠ 0 →
    Price (-(10000*m)) ((starAt ℓ p t).1 - (starAt ℓ p s).1)

namespace Rig

variable (g : Rig r m n ℓ p U V)
include g

theorem beat_blur (h : Mask m ℓ p U V P) (s : Sky) :
    beat ℓ p p U V P s =
      ℓ^2 • scan P (light ℓ p wick U s) (light ℓ p (veil n) V s) := by
  have j := g.left.north.aperture (n := n) (g.left.lifts_pulse g.right h.lifts s)
    (g.right.twist_pulse s) s
    (by rarith [g.gap,g.left.nn]) (by rarith [g.room,g.np]) (h.near s)
  rw [beat,j,veil, ← g.wr.blur g.wick_n (Price.mon (-n)) s,
    (g.right.beam.comp ((LiftsOn.const s).add ((LiftsOn.const ℓ).smul .id))).scan_right
      (g.left.beam.band s) h.lifts]
  rfl

end Rig

def glint (ℓ : K) (p : Beacon) (μ : Zond → KC) (P : Zond → KC) (s : Sky) (W : Zond) :=
  P (roll s (star0 ℓ p + W)) * μ W

variable [LinChangeTheory]

namespace Rig

variable (g : Rig r m n ℓ p U V)
include g

theorem beat_glint (h : Mask m ℓ p U V P) (s : Sky) :
    beat ℓ p p U V P s = ℓ^2 • (flux ℓ)^2 •
      integralZ volumeZ (glint ℓ p (cloud n ℓ p U V) P s) := by
  rw [g.beat_blur h, g.wl.lit_scan g.wick_n g.wr g.veil_n h.lifts]
  rfl

theorem dyad (h : Mask m ℓ p U V P) :
    scan P (p.wave ℓ U) (p.wave ℓ V) =
      (ℓ^2/(2*K.pi)^2) • ∫ᶻ W,
        (∫ᶻ s, P (roll s (star0 ℓ p + W)) ∂sky) * cloud n ℓ p U V W := by
  have l : Lifts (Function.uncurry (glint ℓ p (cloud n ℓ p U V) P)) :=
    ((lifts_roll LiftsOn.id.fst ((LiftsOn.const _).add LiftsOn.id.snd)).post h.lifts).mul
      (LiftsOn.id.snd.post g.cloud_band.lifts)
  rw [g.left.reconstruction g.right h.lifts,funext (g.beat_glint h),
      integralZ_smul, integralZ_smul, integralZ_swap (l.restrict _)]
  · simp only [glint, integral_mulc, smul_smul]
    rw [flux,div_pow]
    congr 1
    have := g.left.ne
    field_simp
  · refine (fam (fun s W hn => g.cloud_band.support W
      (right_ne_zero_of_mul hn))).uncurry_of_compact sky.compact_set

theorem axial (h : Mask m ℓ p U V P)
    (d : ∀ t W, P (twC (KC.phase t) W) = P W) :
    scan P (p.wave ℓ U) (p.wave ℓ V) =
      ℓ^2 • ∫ᶻ W, (∫ᶻ a, P (ℓ⁻¹ • axis a (p.post.center + ℓ • W)) ∂circleZ) *
        cloud n ℓ p U V W := by
  have e (W) : (∫ᶻ s, P (roll s (star0 ℓ p + W)) ∂sky) =
      (2*K.pi)^2 • ∫ᶻ a, P (ℓ⁻¹ • axis a (p.post.center + ℓ • W)) ∂circleZ := by
    rw [sky_circle ((lifts_roll .id (.const _)).post h.lifts)]
    have k (a b) :
        P (roll (a,b) (star0 ℓ p + W)) = P (ℓ⁻¹ • axis a (p.post.center + ℓ • W)) := by
      have f : KOrth (axis a) :=
        fun X Y => by simp only [axis,twSpin,pairZ_prod,kOrth_spin _ _ _]
      rw [← (f.free.smul ..),smul_add,inv_smul_smul₀ g.left.ne]
      exact d b (axis a (star0 ℓ p + W))
    simp_rw [k,circleZ_const]
  rw [g.dyad h]
  simp only [e, smul_mul_assoc, integralZ_smul]
  rw [smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ K.two_pi_pos.ne')]

end Rig

end

/-! ## Masks -/

section

variable {F : Sp → KC}

variable [RotateTheory] [WarpTheory] [IntegrationTheory] [PhaseTheory]

theorem position_mask (h : Lamp r m ℓ p U) (k : Lamp r m ℓ p V) (l : Lifts F) :
    Mask m ℓ p U V (fun W => F W.1) where
  lifts := LiftsOn.id.fst.post l
  near s t hn := by
    rw [pulse,scan_position (h.beam.band s).softZ (k.beam.band t).softZ l] at hn
    obtain ⟨w,_,hw⟩ := sounds hn
    have d := right_ne_zero_of_mul hw
    exact ((k.spark t).position (w := w) (fun e => d (by rw [e,kip_zero_left]))).sub_symm.sub_trans
      ((h.spark s).position (fun e => d (by rw [e,kip_zero_right])))

variable [GenericTheory] [KIPTheory] [ElemTheory] [LinChangeTheory]

theorem Rig.position (g : Rig r m n ℓ p U V)
    (l : Lifts F) (d : ∀ t x, F (KSpin.phase t x) = F x) :
    (∫ᶻ x, F x * kip (p.wave ℓ V x) (p.wave ℓ U x)) =
      ℓ^2 • ∫ᶻ W, (∫ᶻ a, F (ℓ⁻¹ • (axis a (p.post.center + ℓ • W)).1) ∂circleZ) *
        cloud n ℓ p U V W := by
  rw [← scan_position g.left.band.softZ g.right.band.softZ l]
  exact g.axial (position_mask g.left g.right l) (fun t W => d t W.1)

end

structure Clear (p : Beacon) (B : Zond) : Prop where
  price : Price 0 B
  off : Low 0 (off p B)

variable {α ε : K} {Z : Zond}

theorem free_horn (h : Price 0 α) : FreeLin (horn α) where
  add x y := Prod.ext (smul_add ..) rfl
  smul c x := Prod.ext (smul_comm α c x.1) rfl
  price hz := ⟨(h.smul hz.fst).mono (by simp),hz.snd⟩

theorem clear_horn (h : Sight α Z) (a : p.apart α Z) : Clear p (horn α Z) :=
  ⟨(free_horn h.scale).price h.price,a⟩

theorem antip_low (h : Low 0 z) : Low 0 (antip z) := by
  rw [← low_knorm_iff, orth_antip.knorm,low_knorm_iff]
  exact h

theorem exact_top (h : ExactPrice 0 z) : ExactPrice 0 (top z) :=
  ⟨free_top.price h.price,fun i => antip_low h.low i.snd⟩

theorem clear_top (h : ExactPrice 0 z) (p : Beacon) : Clear p (top z) where
  price := free_top.price h.price
  off := by
    simp only [off,top,graph_eq,steer,bank,orth_jay.free.zero,smul_zero,add_zero,sub_zero]
    exact antip_low h.low

theorem clear_lens (h : Sight α Z) (p : Beacon) : Clear p (top Z.1) :=
  clear_top ⟨h.price.fst,h.first⟩ p

theorem weight_phase (ε L α : K) (Z : Zond) (t : K) (W : Zond) :
    weight ε L α Z (twC (KC.phase t) W) = weight ε L α Z W := by
  simp only [weight, twX_twC_right, KC.normSq_mul,KC.normSq_phase, one_mul]
  simp only [detSq,twC,spdet_spC_right,KC.normSq_mul,KC.normSq_phase,one_mul]

theorem weight_zoom (he : ε ≠ 0) (hl : ℓ ≠ 0) (L α : K) (Z W : Zond) :
    ℓ^2 • (weight (ε/ℓ) L α Z (ℓ⁻¹ • W) : KC) = weight ε L α Z W := by
  have e := weight_smul he hl L α Z (ℓ⁻¹ • W)
  rw [smul_inv_smul₀ hl] at e
  rw [e, KC.ofK_mul, KC.smul_def]

section

variable [RotateTheory] [WarpTheory] [IntegrationTheory] [PhaseTheory] [ElemTheory] [FourierTheory]

theorem flute_mask (h : Lamp r m ℓ p U) (k : Lamp r m ℓ p V)
    (b : Clear p B) (z : Sp) (ξ : Y) :
    Mask m ℓ p U V (flute z B ξ) where
  lifts := lifts_flute ..
  near _ _ hn := (h.hit_pulse k hn).dia_near h.valid b.price b.off

variable [GenericTheory]

theorem weight_mask (h : Lamp r m ℓ p U) (k : Lamp r m ℓ p V)
    (he : ε ≠ 0) (L : K) (j : Sight α Z) (a : p.apart α Z) :
    Mask m ℓ p U V (fun W => weight ε L α Z W) where
  lifts := (lifts_weight he L α Z).ofK
  near s t hn := by
    by_contra i
    have s0 (B : Zond) (b : Clear p B) :
        heard (light ℓ p wick U s) (light ℓ p wick V t) Z.1 B = 0 := by
      funext ξ
      rw [heard_eq]
      exact not_ne_iff.mp (fun e => i ((flute_mask h k b Z.1 ξ).near s t e))
    exact hn (scan_silent he L ((h.beam.band s).kwig (k.beam.band t)).softZ.integrableZ
      (s0 _ (clear_lens j p)) (s0 _ (clear_horn j a)))

variable [KIPTheory] [LinChangeTheory] [PlaneTheory] [Wave.Mem.PolarTheory]

theorem Rig.optics (g : Rig r m n ℓ p U V)
    (j : Sight α Z) (a : p.apart α Z) (L : K) (u : ℝ) :
    ∃ b, ∀ ε : K, 0 < ε → Price b ε →
      Price u (afOpt L (p.wave ℓ U) (p.wave ℓ V) (probe α Z) -
        ∫ᶻ W, (∫ᶻ θ, weight ε L α Z (axis θ (p.post.center + ℓ • W)) ∂circleZ) •
          cloud n ℓ p U V W) := by
  obtain ⟨b,h⟩ := optic_clip
    (g.left.dia_audible g.right (clear_lens j p).off Z.1)
    (g.left.dia_audible g.right (clear_horn j a).off Z.1)
    j.pos g.left.ne L u
  refine ⟨b,fun ε e d => ?_⟩
  convert h ε e.ne' d using 2
  symm
  have f := g.axial (weight_mask g.left g.right (div_ne_zero e.ne' g.left.ne) L j a)
    (fun t W => congrArg KC.ofK (weight_phase _ _ _ _ t W))
  simp only [KC.smul_def]
  refine f.trans ?_
  rw [← integralZ_smul]
  apply integralZ_congr
  intro W _
  dsimp only
  rw [← KC.smul_def, ← integralZ_smul_const, ← smul_mul_assoc, ← integralZ_smul, ← integral_mulc]
  simp only [weight_zoom e.ne' g.left.ne,KC.smul_def]

end

/-! ## Crossed signals -/

structure Crossing (r : ℝ) (ℓ : K) (p q : Beacon) (U V : Screen) (B : Zond) : Prop where
  left : Lamp r 0 ℓ p U
  right : Lamp r 0 ℓ q V
  gap : p.gap q
  exact : ExactPrice 0 B

namespace Crossing

variable (c : Crossing r ℓ p q U V B)
include c

theorem field : Collision r ℓ p q B :=
  ⟨c.left.north,c.right.north,c.gap,c.exact⟩

variable [RotateTheory] [WarpTheory]

omit c in
theorem lit (h : Lamp r 0 ℓ p U) (s : Sky) :
    Flash 0 (2*r) (starAt ℓ p s) (light ℓ p wick U s) := by
  simpa using h.spark s

variable [IntegrationTheory] [PhaseTheory] [ElemTheory] [FourierTheory]

theorem pulse_hit (hn : pulse ℓ p q U V (flute z B ξ) s t ≠ 0) : Hit 0 ℓ p q s t B ξ := by
  simpa using c.left.hit_pulse c.right hn

theorem beat_hit (hn : beat ℓ p q U V (flute z B ξ) s ≠ 0) :
    ∃ t, Hit 0 ℓ p q s t B ξ := by
  simpa using c.left.hit_beat c.right hn

variable [GenericTheory] [KIPTheory]

theorem hit {ξ : Y} (hn : heard (p.wave ℓ U) (q.wave ℓ V) z B ξ ≠ 0) :
    ∃ s t, Hit 0 ℓ p q s t B ξ := by
  simpa using c.left.hit c.right hn

theorem freq (hn : heard (p.wave ℓ U) (q.wave ℓ V) z B ξ ≠ 0) : Price (-r) ξ := by
  obtain ⟨_,_,h⟩ := c.hit hn
  exact c.field.freq h

theorem lane (z : Sp) : Annulus r (heard (p.wave ℓ U) (q.wave ℓ V) z B) where
  radius ξ hn := by
    obtain ⟨_,_,h⟩ := c.hit hn
    exact ⟨(c.field.freq h).knorm, c.field.freq_low h⟩
  width ξ ξ' hn hn' := by
    obtain ⟨_,_,h⟩ := c.hit hn
    obtain ⟨_,_,i⟩ := c.hit hn'
    exact c.field.lane h i

theorem audible (z : Sp) : Audible (p.wave ℓ U) (q.wave ℓ V) z B :=
  ⟨(c.left.packet_band c.right).softZ.integrableZ, _, fun _ h => c.freq h⟩

theorem beat_price (hz : Price 0 z) (ξ : Y) :
    Price (2*r + 2*r) (beat ℓ p q U V (flute z B ξ)) := by
  intro s
  refine c.right.north.gain (c.left.lifts_pulse c.right (lifts_flute z B ξ) s)
    (c.right.twist_pulse s) ?_ ?_
  · intro t
    rw [pulse, ← heard_eq]
    exact (lit c.left s).heard_price c.left.pitch.r_pos.le (lit c.right t)
      (c.left.north.price s) (c.right.north.price t) hz B ξ
  · exact fun _ _ h i => (c.pulse_hit h).near_inner (c.pulse_hit i)

theorem price (hz : Price 0 z) : Price (2*r) (heard (p.wave ℓ U) (q.wave ℓ V) z B) := by
  intro ξ
  have l := lifts_flute z B ξ
  have i := c.left.north.gain (c.left.lifts_beat c.right l) c.left.twist_beat
    (c.beat_price hz ξ) (fun _ _ h i => by
      obtain ⟨_,x⟩ := c.beat_hit h
      obtain ⟨_,y⟩ := c.beat_hit i
      exact c.field.near_outer x y)
  rw [heard_eq,c.left.reconstruction c.right l]
  have p := (c.left.pitch.price.pow 2).inv.price
  exact (p.smul (p.smul i)).mono (by norm_num)

variable [PlaneTheory] [Wave.Mem.PolarTheory]

theorem log_price (hz : Price 0 z) :
    Price (r+2*r) (Edge.logCF (heard (p.wave ℓ U) (q.wave ℓ V) z B)) :=
  (c.lane z).price_log c.left.pitch.r_pos (c.audible z).soft (c.price hz)

omit c in
theorem optics (c : Crossing r ℓ p q U V (horn α Z)) (j : Sight α Z) (L : K) :
    Price (5*r/2) (afOpt L (p.wave ℓ U) (q.wave ℓ V) (probe α Z)) := by
  have d : Crossing r ℓ p q U V (top Z.1) :=
    ⟨c.left,c.right,c.gap,exact_top ⟨j.price.fst,j.first⟩⟩
  rw [optic_formula (Z := probe α Z) (d.audible Z.1) (c.audible Z.1)
    j.pos (probe_smul j.pos.ne' Z)]
  change Price _ (_ + _ • heard _ _ Z.1 _ 0)
  rw [(c.lane Z.1).zero,smul_zero,add_zero]
  have z := j.price.fst
  exact ((d.log_price z).sub (c.log_price z)).mono (by rarith [c.left.pitch.r_pos])

end Crossing

/-! ## With a fixed beacon -/

variable {Z B : K → Zond} {z : K → Sp}

theorem top_waver (h : Waver r Z) : Waver r (fun t => top (Z t).1) where
  arc := free_top.arc h.arc.fst
  high t ht := by
    obtain ⟨_,i,j⟩ := h.high t ht
    exact ⟨_,i,by rw [← free_top.sub]; exact free_top.price j.fst⟩

theorem horn_waver (ha : Price 0 α) (h : Waver r Z) :
    Waver r (fun t => horn α (Z t)) where
  arc := (free_horn ha).arc h.arc
  high t ht := by
    obtain ⟨_,i,j⟩ := h.high t ht
    exact ⟨_,i,by rw [← (free_horn ha).sub]; exact (free_horn ha).price j⟩

section

omit [Zoom]

variable {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A] {x y : A}

theorem stable_price (p : Price r y) (h : Price r (x-y)) : Price r x := by
  rw [← sub_add_cancel x y]
  exact h.add p

theorem stable_low (p : Low r y) (h : High r (x-y)) : Low r x := by
  rw [← add_sub_cancel y x]
  exact p.add h

theorem stable_exact (p : ExactPrice r y) (h : High r (x-y)) : ExactPrice r x :=
  ⟨stable_price p.price h.price,stable_low p.low h⟩

end

variable [WarpTheory] [RotateTheory] [PhaseTheory] [ElemTheory] [IntegrationTheory]
  [GenericTheory] [KIPTheory] [FourierTheory]

theorem Lamp.sound (h : Lamp r 0 ℓ p U) (k : Lamp r 0 ℓ p V)
    (a : Arc z) (w : Waver r B) (l : Low 0 (off p (B 0))) :
    Sound (fun _ => p.wave ℓ U) (fun _ => p.wave ℓ V) z B := by
  have b := h.packet_band k
  rw [mul_zero,add_zero] at b
  refine fixed_sound (p := 0) b.softZ.integrableZ b.support a w.arc
    (fun t ht => by rw [add_zero]; exact (w.high t ht).price) ?_
  intro t ht ξ hn
  have lt : Low 0 (off p (B t)) :=
    stable_low l (by
      rw [← (off_free h.valid).sub]
      exact ⟨r,h.pitch.r_pos,(off_free h.valid).price (w.high t ht).price⟩)
  simpa using h.dia_freq k lt hn

theorem Crossing.sound (c : Crossing r ℓ p q U V (B 0)) (a : Arc z) (w : Waver (2*r) B) :
    Sound (fun _ => p.wave ℓ U) (fun _ => q.wave ℓ V) z B := by
  have b := c.left.packet_band c.right
  rw [mul_zero,add_zero] at b
  refine fixed_sound (p := r) b.softZ.integrableZ b.support a w.arc
    (fun t ht => by rw [← two_mul]; exact (w.high t ht).price) ?_
  intro t ht ξ hn
  have d : Crossing r ℓ p q U V (B t) :=
    ⟨c.left,c.right,c.gap,stable_exact c.exact
      ((w.high t ht).mono (by rarith [c.left.pitch.r_pos]))⟩
  exact d.freq hn

variable [PlaneTheory] [Wave.Mem.PolarTheory]

theorem Lamp.arc (h : Lamp r 0 ℓ p U) (k : Lamp r 0 ℓ p V)
    (w : Waver r Z) (j : Sight α (Z 0)) (a : p.apart α (Z 0)) (L : K) :
    Arc (fun t => afOpt L (p.wave ℓ U) (p.wave ℓ V) (probe α (Z t))) :=
  optic_arc (Z := fun t => probe α (Z t)) (c := fun _ => α)
    (h.sound k w.arc.fst (top_waver (Z := Z) w) (clear_lens j p).off)
    (h.sound k w.arc.fst (horn_waver j.scale w) a)
    (.const _) (fun t _ => ⟨j.pos,probe_smul j.pos.ne' (Z t)⟩) L

theorem Crossing.arc (c : Crossing r ℓ p q U V (horn α (Z 0)))
    (w : Waver (2*r) Z) (j : Sight α (Z 0)) (L : K) :
    Arc (fun t => afOpt L (p.wave ℓ U) (q.wave ℓ V) (probe α (Z t))) := by
  have d : Crossing r ℓ p q U V (top (Z 0).1) :=
    ⟨c.left,c.right,c.gap,exact_top ⟨j.price.fst,j.first⟩⟩
  exact optic_arc (Z := fun t => probe α (Z t)) (c := fun _ => α)
    (d.sound w.arc.fst (top_waver (Z := Z) w))
    (c.sound w.arc.fst (horn_waver j.scale w))
    (.const _) (fun t _ => ⟨j.pos,probe_smul j.pos.ne' (Z t)⟩) L

end

/-! # Shutter on a moving beacon

Two ways to see a stationary star. Use one for each log.
-/

section

open ZoomCalc Wave Wave.Mem Pack
open ZoomCalc.Characteristic
open scoped ComplexConjugate

variable [Zoom]

variable {r n : ℝ} {ℓ : K} {p : K → Beacon} {Z B : K → Zond} {U V : K → Screen}

structure Route (r n : ℝ) (ℓ : K) (p : K → Beacon) (U V : K → Screen)
    (Z : K → Zond) : Prop where
  rig (t : K) : t ∈ delta → Rig r 0 n ℓ (p t) (U t) (V t)
  ket : Arc U
  bra : Arc V
  time : Arc (fun t => (p t).τ)
  clock (t : K) : t ∈ delta → High (10000*n) ((p t).τ - (p 0).τ)
  radius (t : K) : t ∈ delta → (p t).β = (p 0).β
  freq (t : K) : t ∈ delta → (p t).f = (p 0).f
  waver : Waver r Z
  first : ExactPrice 0 (Z 0).1
  second : High r (Z 0).2

def aim (ℓ : K) (p : K → Beacon) (d : K → Sky) (s : Sky) (W : Zond) (t : K) :=
  roll (s+d t) (star0 ℓ (p t) + W)

structure Track (n : ℝ) (ℓ : K) (p : K → Beacon) (B : K → Zond) (d : K → Sky) : Prop where
  clear (t : K) : t ∈ delta → Clear (p t) (B t)
  path : Arc B
  star (s : Sky) (W : Zond) : Arc (aim ℓ p d s W)
  listen (s : Sky) {W : Zond} : Price (-(10000*n)) W →
    ∀ t ∈ delta, Price 0
      (echo (B t) (aim ℓ p d s W t) - echo (B 0) (aim ℓ p d s W 0))

namespace Route

variable (g : Route r n ℓ p U V Z) {t : K}
include g

theorem home : Rig r 0 n ℓ (p 0) (U 0) (V 0) :=
  g.rig _ zero_mem_delta

theorem north (h : t ∈ delta) : North r ℓ (p t) := (g.rig t h).left.north

theorem valid (h : t ∈ delta) : (p t).Valid ℓ := (g.north h).valid

theorem rp : 0 < r := g.home.left.pitch.r_pos

theorem room : 10000*n ≤ r := by rarith [g.home.room,g.home.np]

theorem arc_radius : Arc (fun t => (p t).β) :=
  (Arc.const _).congr (fun t h => (g.radius t h).symm)

theorem move : Post.Move (fun t => (p t).post) (10000*n) where
  arc := ⟨⟨.const _,g.time,g.arc_radius⟩,.const _,
    (Arc.const _).congr (fun t h => (g.freq t h).symm)⟩
  frm _ _ := by simp only [Beacon.post,Beacon.line,sub_self]; exact High.zero
  time := g.clock
  radius t h := by simp only [Beacon.post,Beacon.line,g.radius t h,sub_self]; exact High.zero
  angle _ _ := by simp only [Beacon.post, sub_self]; exact High.zero
  freq t h := by simp only [Beacon.post,g.freq t h,sub_self]; exact High.zero

section

variable [WarpTheory] [IntegrationTheory] [GenericTheory] [RotateTheory] [PhaseTheory]

theorem cloud_arc : Arc (fun t => cloud n ℓ (p t) (U t) (V t)) :=
  arc_cloud g.rig g.ket g.bra g.move

variable [ElemTheory] {d : K → Sky} (b : Track n ℓ p B d) {ξ : Y}
include b

theorem glint_arc (h : Price 0 ξ) (s : Sky) :
    Arc (fun t => integralZ volumeZ
      (glint ℓ (p t) (cloud n ℓ (p t) (U t) (V t))
        (flute (Z t).1 (B t) ξ) (s+d t))) := by
  apply arc_integralZ
  · intro W _
    unfold glint
    by_cases i : Price (-(10000*n)) W
    · apply Arc.mul _ (g.cloud_arc W)
      apply (arc_heat g.waver.arc.fst (b.star s W)).smul
      apply ((Arc.const ξ).bilinear (free_echo.arc b.path (b.star s W)) pairZLinear).phase
      intro t ht
      rw [← map_sub]
      exact (h.pairZ (b.listen s i t ht)).mono (by simp)
    · refine (Arc.const 0).congr (fun t ht => ?_)
      have e := not_ne_iff.mp (mt ((g.rig t ht).cloud_band.support W) i)
      rw [e,mul_zero]
  · intro t ht
    exact mul_integ
      ((lifts_roll (.const _) ((LiftsOn.const _).add .id)).post (lifts_flute ..))
      (g.rig t ht).cloud_band.softZ.integrableZ

variable [LinChangeTheory] [FourierTheory] [KIPTheory]

theorem beat_arc (h : Price 0 ξ) (s : Sky) :
    Arc (fun t => beat ℓ (p t) (p t) (U t) (V t) (flute (Z t).1 (B t) ξ) (s+d t)) := by
  refine ((Arc.const (ℓ^2)).smul ((Arc.const ((flux ℓ)^2)).smul (g.glint_arc b h s))).congr ?_
  intro t ht
  let a := g.rig t ht
  exact (a.beat_glint (flute_mask a.left a.right (b.clear t ht) _ ξ) _).symm

theorem sound : Sound (fun t => (p t).wave ℓ (U t)) (fun t => (p t).wave ℓ (V t))
    (fun t => (Z t).1) B where
  all t ht :=
    (g.rig t ht).left.dia_audible (g.rig t ht).right (b.clear t ht).off _
  arc ξ := by
    by_cases h : Price 0 ξ
    · let f t := beat ℓ (p t) (p t) (U t) (V t) (flute (Z t).1 (B t) ξ)
      have l (t) (ht : t ∈ delta) : Lifts (f t) :=
        (g.rig t ht).left.lifts_beat (g.rig t ht).right (lifts_flute ..)
      have a : Arc (fun t => ∫ᶻ s, f t (s+d t) ∂sky) :=
        arc_integralZ_finite (fun s _ => g.beat_arc b h s)
          (fun t ht => (LiftsOn.id.add (.const _)).post (l t ht))
      have c := Arc.const (ℓ^2)⁻¹
      refine (c.smul (c.smul a)).congr (fun t ht => ?_)
      let j := g.rig t ht
      dsimp only
      rw [sky_translate (l t ht) j.left.twist_beat, heard_eq,
        j.left.reconstruction j.right (lifts_flute ..)]
    · refine (Arc.const 0).congr (fun t ht => Eq.symm ?_)
      by_contra hn
      exact h (by simpa using (g.rig t ht).left.dia_freq (g.rig t ht).right (b.clear t ht).off hn)

end

theorem first_exact (h : t ∈ delta) : ExactPrice 0 (Z t).1 :=
  stable_exact g.first ((g.waver.high t h).fst.mono g.rp.le)

theorem star_fix (h : t ∈ delta) :
    (star0 ℓ (p t)).1 = (star0 ℓ (p 0)).1 := by
  rw [reach_lode,reach_lode,reach,reach,g.freq t h]

theorem base_arc : Arc (fun t => star0 ℓ (p t)) := by
  have a : Arc (fun t => (star0 ℓ (p t)).1) :=
    (Arc.const _).congr (fun t h => (g.star_fix h).symm)
  refine ⟨a,?_⟩
  have b := ((g.time.mul (.const 2⁻¹)).smul a).add
    ((g.arc_radius.mul (.const 2⁻¹)).smul (orth_jay.free.arc a))
  refine b.congr (fun t h => ?_)
  dsimp only
  rw [star_graph (g.valid h),graph_eq,steer,bank,div_eq_mul_inv,div_eq_mul_inv]

theorem price_aim (h : t ∈ delta) (d : K → Sky) (s : Sky) {W : Zond}
    (w : Price (-(10000*n)) W) : Price (-r) (aim ℓ p d s W t) :=
  (orth_roll _).price_iff.mpr ((g.north h).base_price.add (w.mono (neg_le_neg g.room)))

theorem top_track : Track n ℓ p (fun t => top (Z t).1) 0 where
  clear _ h := clear_top (g.first_exact h) _
  path := free_top.arc g.waver.arc.fst
  star s W := (orth_roll (s+0)).free.arc (g.base_arc.add (.const W))
  listen s W w t h := by
    let X := aim ℓ p 0 s W
    have a := free_echo.price ((top_waver g.waver).high t h).price (g.price_aim h 0 s w)
    have e : echo (top (Z 0).1) (X t) = echo (top (Z 0).1) (X 0) := by
      simp only [echo,top,twX_eq,spIP_zero_left,X,aim,roll,Pi.zero_apply,Prod.fst_add,g.star_fix h]
    rw [free_echo.sub_left,e,add_neg_cancel] at a
    exact a

/-! ## Align the dual image -/

def length (p : Beacon) := knorm (p.τ,p.β) / 2

def focus (p : Beacon) := (length p)⁻¹

def slip (p : Beacon) : Sky :=
  (-(bank_angle p.τ p.β).choose,0)

theorem pole (h : t ∈ delta) : ExactPrice 0 ((p t).τ,(p t).β) :=
  let v := g.valid h
  ⟨⟨v.time,v.radius.price⟩,fun i => v.radius.low i.snd⟩

theorem exact_length (h : t ∈ delta) : ExactPrice 0 (length (p t)) :=
  ⟨(((g.pole h).price.knorm).div two.low).mono (by simp),
    low_half (low_knorm_iff.mpr (g.pole h).low)⟩

theorem exact_focus (h : t ∈ delta) : ExactPrice 0 (focus (p t)) := by
  simpa [focus] using (g.exact_length h).inv

theorem focus_pos (h : t ∈ delta) : 0 < focus (p t) :=
  inv_pos.mpr (lt_of_le_of_ne (div_nonneg (knorm_nonneg _) zero_le_two)
    (g.exact_length h).low.ne_zero.symm)

theorem undo (h : t ∈ delta) (x : Sp) :
    focus (p t) • ray (slip (p t)) ((p t).line.graph x) = x := by
  obtain ⟨i,j⟩ := (bank_angle (p t).τ (p t).β).choose_spec
  rw [graph_eq,steer_eq i j, (orth_ray _).free.smul, ← length,focus,
    inv_smul_smul₀ (g.exact_length h).low.ne_zero,axisRay, ← ray_add]
  simp [slip]
  exact ray_zero _

def twirl (p : Beacon) (x : Sp) := focus p • ray (slip p) x

theorem twirl_graph (h : t ∈ delta) (x : Sp) :
    (p t).line.graph (twirl (p t) x) = x := by
  rw [twirl,(graph_free (g.valid h)).smul,graph_eq,steer,bank_ray]
  exact g.undo h x

theorem twirl_change (h : t ∈ delta) {x : Sp} (w : Price (-(10000*n)) x) :
    Price 0 (twirl (p t) x - twirl (p 0) x) := by
  let y := twirl (p 0) x
  have py : Price (-(10000*n)) y :=
    ((g.exact_focus zero_mem_delta).price.smul ((orth_ray _).free.price w)).mono (by simp)
  have d : Price 0 ((p 0).line.graph y - (p t).line.graph y) := by
    have c := (g.clock t h).price.sub_symm
    simp only [graph_eq,steer,bank,g.radius t h,
      add_sub_add_right_eq_sub, ← sub_smul, ← sub_div]
    exact ((c.div two.low).smul py).mono (by simp)
  apply peel_steer (g.pole h).low
  rw [← graph_eq (p t), (graph_free (g.valid h)).sub, g.twirl_graph h]
  rw [g.twirl_graph zero_mem_delta] at d
  exact d

theorem dual_fix (h : t ∈ delta) (s : Sky) (W : Zond) :
    (focus (p t) • aim ℓ p (fun u => slip (p u)) s W t).2 =
      ray s ((star0 ℓ (p 0)).1 + twirl (p t) W.2) := by
  simp only [aim,roll,Prod.smul_snd,Prod.snd_add]
  have d := (orth_ray (slip (p t))).free
  rw [star_graph (g.valid h),ray_add, ← (orth_ray s).free.smul,
      d.add,smul_add,g.undo h,g.star_fix h,twirl]

theorem dual_change (h : t ∈ delta) (s : Sky) {W : Zond}
    (w : Price (-(10000*n)) W) :
    let Y := fun u => focus (p u) • aim ℓ p (fun v => slip (p v)) s W u
    Price 0 ((Y t).2 - (Y 0).2) := by
  dsimp only
  rw [g.dual_fix h, g.dual_fix zero_mem_delta, ← (orth_ray s).free.sub,
    add_sub_add_left_eq_sub]
  exact (orth_ray s).free.price (g.twirl_change h w.snd)

theorem small (h : t ∈ delta) : High r (Z t).2 := by
  rw [← sub_add_cancel (Z t).2 (Z 0).2]
  exact (g.waver.high t h).snd.add g.second

theorem nose_listen (h : t ∈ delta) (s : Sky) {W : Zond}
    (w : Price (-(10000*n)) W) :
    let X := aim ℓ p (fun u => slip (p u)) s W
    Price 0 (echo (focus (p t) • Z t) (X t) - echo (focus (p 0) • Z 0) (X 0)) := by
  intro X
  let Y (u) := focus (p u) • X u
  let A : Zond := ((Z 0).1,0)
  have e (u : K) (hu : u ∈ delta) :
      Price 0 (echo (focus (p u) • Z u) (X u) - echo A (Y u)) := by
    have pu : Price (-r) (Y u) :=
      ((g.exact_focus hu).price.smul (g.price_aim hu _ s w)).mono (by simp)
    have i : Price r (Z u - A) :=
      ⟨(g.waver.high u hu).price.fst,
        by change Price _ (_ - 0); rw [sub_zero]; exact (g.small hu).price⟩
    rw [free_echo.smul_left, ← free_echo.smul_right, ← free_echo.sub_left]
    exact (free_echo.price i pu).mono (by simp)
  refine (e t h).sub_trans (Price.sub_trans ?_ (e 0 zero_mem_delta).sub_symm)
  rw [← free_echo.sub_right, show
      echo A (Y t - Y 0) = echo A (0, (Y t).2 - (Y 0).2) by
      simp only [echo,A,twX_eq,Prod.snd_sub,spIP_zero_left]]
  exact (free_echo.price (show Price 0 A from ⟨g.first.price,.zero⟩)
    (show Price 0 _ from ⟨.zero,g.dual_change h s w⟩)).mono (by simp)

theorem nose_clear (h : t ∈ delta) : Clear (p t) (focus (p t) • Z t) := by
  have i := g.first_exact h
  have j := (g.small h).mono g.rp.le
  have low : Low 0 ((p t).line.graph (Z t).1) := by
    rw [← low_knorm_iff, graph_eq,norm_steer, ← length]
    simpa using (g.exact_length h).low.mul (low_knorm_iff.mpr i.low)
  have l : Low 0 (off (p t) (Z t)) := by
    rw [off,sub_eq_neg_add]
    exact low.neg.add j
  have z : Price 0 (Z t) := ⟨i.price,j.price⟩
  have f := g.exact_focus h
  constructor
  · simpa using f.price.smul z
  · rw [(off_free (g.valid h)).smul]
    simpa using f.low.smul l

theorem slip_eq (h : t ∈ delta) (x : Sp) :
    ray (slip (p t)) x = focus (p t) • steer (p t).τ (-(p t).β) x := by
  obtain ⟨i,j⟩ := (bank_angle (p t).τ (p t).β).choose_spec
  apply (smul_right_injective _ (g.exact_length h).low.ne_zero)
  dsimp only
  rw [focus,smul_inv_smul₀ (g.exact_length h).low.ne_zero,slip,
    ← axisRay,axisRay_eq,neg_div,K.cos_neg,K.sin_neg]
  simp only [length,steer,bank,smul_add,smul_smul,mul_neg,div_mul_eq_mul_div,i,j,neg_div]

variable [ElemTheory]

theorem length_arc : Arc (fun t => length (p t)) := by
  let x := fun t => ((p t).τ,(p t).β)
  have a : Arc x := ⟨g.time,g.arc_radius⟩
  have e (t : K) (h : t ∈ delta) : ExactPrice 0 (pairZ (x t) (x t)) := by
    have f : ExactPrice 0 (knorm (x t)) :=
      ⟨(g.pole h).price.knorm,low_knorm_iff.mpr (g.pole h).low⟩
    rw [← knorm_sq]
    simpa using f.pow 2
  simp only [length,knorm,div_eq_mul_inv]
  exact ((a.bilinear a pairZLinear).sqrt (e 0 zero_mem_delta).low
    (fun t h => (e t h).price.sub (e 0 zero_mem_delta).price)).mul (.const _)

variable [ArcTheory]

theorem focus_arc : Arc (fun t => focus (p t)) :=
  g.length_arc.inv (fun _ h => (g.exact_length h).price) (g.exact_length zero_mem_delta).low

theorem focus_log : Arc (fun t => K.log (focus (p t))) :=
  g.focus_arc.log (g.exact_focus zero_mem_delta).low
    (fun _ h => (g.exact_focus h).price.sub (g.exact_focus zero_mem_delta).price)

theorem arc_slip {x : K → Sp} (a : Arc x) (s : Sky) :
    Arc (fun t => ray (s+slip (p t)) (x t)) := by
  simp only [ray_add]
  apply (orth_ray s).free.arc
  have u := (g.time.mul (.const 2⁻¹)).smul a
  have v := (g.arc_radius.neg.mul (.const 2⁻¹)).smul (orth_jay.free.arc a)
  refine (g.focus_arc.smul (u.add v)).congr (fun t h => ?_)
  simp only [g.slip_eq h,steer,bank,div_eq_mul_inv]

theorem nose_track :
    Track n ℓ p (fun t => focus (p t) • Z t) (fun t => slip (p t)) where
  clear _ := g.nose_clear
  path := g.focus_arc.smul g.waver.arc
  star s W :=
    let a := g.base_arc.add (.const W)
    ⟨g.arc_slip a.fst s,g.arc_slip a.snd s⟩
  listen s _ w _ h := g.nose_listen h s w

end Route

/-! ## Contract -/

theorem start {p : Beacon} {U : Screen}
    (h : Pitch r 0 ℓ) (v : p.Valid ℓ) (u : Soft 0 U) : Lamp r 0 ℓ p U :=
  ⟨h,by rarith [h.r_pos],v,u⟩

variable [WarpTheory] [IntegrationTheory] [GenericTheory] [RotateTheory] [PhaseTheory]
  [ElemTheory] [FourierTheory] [KIPTheory] [LinChangeTheory] [PlaneTheory] [Wave.Mem.PolarTheory]

theorem Rig.close {m N : ℝ} {p : Beacon} {U V : Screen}
    (g : Rig r m n ℓ p U V) (h : 170000*n ≤ N) :
    Shutter r m N ℓ p U V (cloud n ℓ p U V) where
  lifts := g.cloud_band.lifts
  supp W hn := (g.cloud_band.support W hn).mono (by rarith [h,g.np])
  price := g.price_cloud.mono (by rarith [h,g.np])
  norm := g.norm_cloud.mono (by rarith [h,g.np])
  mass := g.mass_cloud.mono (by rarith [h,g.np])
  optics j a _ := g.optics j a _
  position l d := g.position l d
  marginal hm _ _ _ _ e q c w := by
    subst m
    exact (g.marginal (fun _ => e ..) q c w).mono (by rarith [h])

variable [ArcTheory]

theorem Route.optics (g : Route r n ℓ p U V Z) (L : K) :
    Arc (fun t => afOpt L ((p t).wave ℓ (U t)) ((p t).wave ℓ (V t)) (Z t)) :=
  optic_arc (g.sound g.top_track) (g.sound g.nose_track)
    g.focus_log (fun _ h => ⟨g.focus_pos h,rfl⟩) L

omit [Zoom] in
theorem makeShutterTheory : ShutterTheory where
  shutter {_ r m n ℓ p U V} h g i v u w := by
    have room : 10^9*m < r := by rarith [g,i,h.nonneg]
    have j : Rig r m (n/170000) ℓ p U V :=
      ⟨⟨h,room,v,u⟩,⟨h,room,v,w⟩,by rarith [g,h.nonneg],by rarith [i,g,h.nonneg]⟩
    exact ⟨_,j.close (by rarith)⟩
  arc h v u w _ _ _ _ z j a :=
    (start h v u).arc (start h v w) z j a _
  pose {_ r ℓ p U V} h u w a k L Z _ z j _ d := by
    have g : Route r (r/10^10) ℓ p U V Z :=
      ⟨fun t ht => by
         obtain ⟨v,b,c,_⟩ := k t ht
         exact ⟨start h v b, start h v c, by rarith [h.r_pos], by rarith [h.r_pos]⟩,
       u,w,a,
       fun t ht => (k t ht).2.2.2.1.mono (by rarith [h.r_pos]),
       fun t ht => (k t ht).2.2.2.2.1, fun t ht => (k t ht).2.2.2.2.2,
       z, ⟨j.price.fst,j.first⟩, d⟩
    exact g.optics L
  cross {_ r ℓ p q U V} h v v' u w gap α L Z _ z j l := by
    have c : Crossing r ℓ p q U V (horn α (Z 0)) :=
      ⟨start h v u, start h v' w, gap,(free_horn j.scale).price j.price,l⟩
    exact ⟨c.arc z j L,c.optics j L⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Cusp.Blind.makeShutterTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp.Blind
