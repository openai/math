module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.DetectAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Detect.History
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitude

/-!
# Rendering instantaneous inputs for detection

ADS. Start with the instantaneous measurements over K
and choose real models on the block. The raw observation `T` can be
discontinuous; we compare to continuous representatives when applying the
parallel average. We build the detection kit by rendering the observation,
the basis change and scaled generator convergence, with appropriate
bounds and intertwining errors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false

noncomputable section
section
namespace Detect
open scoped Extensions.Matrix

open WGeo ZoomCalc Matrix Years Ultra
open scoped Real Topology
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean
sb_fix_matrix

section RawBounds
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem uniform_op [NormedSpace ℝ E] [NormedSpace ℝ F]
    (L : Hy (E →L[ℝ] F)) {c : Hy ℝ} (hc : Ev (0 ≤ c))
    (h : ∀ x : Hy E, Ev (‖x‖ = 1) → Ev (‖L x‖ ≤ c)) :
    Ev (‖L‖ ≤ c) := by
  have hg : Ev (∀ x, ‖x‖ = 1 → ‖L x‖ ≤ c) :=
    ev_forall.mpr fun x => ev_imp.mpr (h x)
  filter_upwards [hc, hg] with _ hc hg
  exact ContinuousLinearMap.opNorm_le_of_unit_norm hc hg

variable [Request] [Design] [Block]

theorem coin [UIdx] (p : ℝ) : stepR p = d ^ p := stepR_eq p

def Affordable (p : ℝ) (x : Hy E) : Prop := ‖x‖ ≲[thin] stepR p

variable {p q : ℝ} {x : Hy E}

theorem affordable (h : Ev (‖x‖ ≤ d ^ p)) : Affordable p x := by
  apply thin.of_bound (.of_abs_le _)
  filter_upwards [h] with _ h
  rw [abs_norm, coin]
  exact h.trans (le_abs_self _)

theorem affordable_unit (h : Ev (‖x‖ = 1)) : Affordable 0 x :=
  affordable (h.mono fun h => by rw [h, Real.rpow_zero])

theorem Affordable.pay (h : Affordable p x) (le : q < p) : Ev (‖x‖ ≤ d ^ q) := by
  filter_upwards [thin_lt h le] with _ h
  rw [abs_norm, coin] at h; exact h.le

theorem Affordable.map [NormedSpace ℝ E] [NormedSpace ℝ F]
    (h : Affordable p x) (L : E →L[ℝ] F) : Affordable p (L x) := by
  have he : ‖L x‖ ≲ ‖x‖ := by
    refine ⟨‖L‖ + 1, by positivity, .of_forall ?_⟩
    intro
    change |‖L x‖| ≤ _ * |‖x‖|
    rw [abs_norm, abs_norm]
    exact (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (lt_add_one ‖L‖).le (norm_nonneg _))
  exact (thin.of_bound he).trans h

end RawBounds

variable [Dial]

def flat : Dial.V →L[ℝ] Coords := (EuclideanSpace.equiv _ _).toContinuousLinearMap
def unpack : Coords →L[ℝ] Dial.V := (EuclideanSpace.equiv _ _).symm.toContinuousLinearMap

theorem knob_mulVec (A : Engine) (x : Dial.V) :
    knobMatrix A *ᵥ flat x = flat (A x) := by
  have he := congrArg (fun y => flat (A y)) ((EuclideanSpace.basisFun _ _).sum_repr x)
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply] at he
  rw [← he]
  funext i
  rw [mulVec, dotProduct, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def cable (w : Device) : Wire := w.mulVecLin.toContinuousLinearMap.comp flat

variable [Request] [Design] [Block]

abbrev Lamp := Fin Dial.size → K
abbrev Panel := Matrix (Fin Dial.size) (Fin Dial.size) K
abbrev Scan := K → KS2 → Lamp

section Cost
variable {p : ℝ} {x : Hy Dial.V} {l : Lamp}

theorem Affordable.render (h : Affordable p x) :
    ∃ l : Lamp, Reads l (flat x) ∧ Price p l := by
  have hf := h.map flat
  obtain ⟨l, hr⟩ := (Moderate.of_thin hf).exists_norm_value (A := Lamp)
  exact ⟨l, hr, hr.price_norm_iff.mpr hf⟩

theorem dial_cost (hr : Reads l (flat x)) (hp : Price p l) : Affordable p x :=
  (show Affordable p (flat x) from hr.price_norm_iff.mp hp).map unpack

theorem motor {A : Panel} {a : Hy Engine} (ha : Reads A (knobMatrix a))
    (hr : Reads l (flat x)) :
    Reads (A *ᵥ l) (flat (a x)) :=
  (ha.mulVec hr).congr (.of_forall (knob_mulVec a x))

theorem motor_cost {A : Panel} {a : Hy Engine} (ha : Reads A (knobMatrix a))
    (hp : Price (-(c 62 : ℝ)) A) :
    Ev (‖a‖ ≤ slack 63) := by
  refine uniform_op a (by price []) ?_
  intro x hx
  obtain ⟨l, hr, hl⟩ := (affordable_unit hx).render
  exact (dial_cost (motor ha hr) (hp.mulVec hl)).pay (by price [])

theorem cable_cost {W : Panel} {w : Hy Device} (hw : Reads W w)
    (hp : Price (-(c 60 : ℝ)) W) :
    Ev (‖cable w‖ ≤ slack 61) := by
  refine uniform_op (cable w) (by price []) ?_
  intro x hx
  obtain ⟨l, hr, hl⟩ := (affordable_unit hx).render
  have hm : Affordable (-(c 60 : ℝ) + 0) (cable w x) :=
    (hw.mulVec hr).price_norm_iff.mp (hp.mulVec hl)
  exact hm.pay (by price [])

end Cost

def Prints (o : Scan) (T : Hy Globe) : Prop :=
  ∀ ⦃t : K⦄ ⦃s : Hy ℝ⦄, Reads t s → ∀ ⦃n : KS2⦄ ⦃a : Hy S2⦄, Reads n a →
    Reads (o t n) (flat (T s a))

structure Fresh (o : Scan) (T : Hy Globe) : Prop where
  prints : Prints o T
  cont : Ev (∀ t, Continuous (T t))

variable {o : Scan} {T T' : Hy Globe}

theorem Prints.refresh [FilterTheory] (h : Prints o T) : ∃ T', Fresh o T' := by
  have hl : LiftsOn (fun x : K × (Fin 3 → K) => o x.1 (KSph.toSph x.2)) {x | x.2 ≠ 0} := by
    refine ⟨fun x => flat (T x.1 (sph.toSph x.2)), ?_⟩
    intro x hx u hu
    exact h hu.fst (hu.snd.toSph hx)
  obtain ⟨f,hf,hc⟩ := hl.exists_continuous
  refine ⟨fun t n => unpack (f (t, n.val)), ?_, ?_⟩
  · intro t s hs n a ha
    have hn : n.val ≠ 0 := fun h => by
      have := n.property
      rw [h, zero_dotProduct] at this
      exact zero_ne_one this
    have hr := hf (a := (t,n.val)) hn (hs.pair ha.ksph_val)
    change Reads (o t (KSph.toSph n.val)) _ at hr
    rw [KSph.toSph_val_self] at hr
    exact hr
  · filter_upwards [hc] with _ hc t
    exact unpack.continuous.comp (hc.1.comp (continuous_const.prodMk continuous_subtype_val))

omit [Dial] in
theorem reads_belt : Reads beltK belt :=
  (Reads.mon _).congr (.of_forall (coin _))

theorem Fresh.parallel [RenderIntegrationTheory]
    (h : Fresh o T) {t y : K} {t' z : Hy ℝ}
    (ht : Reads t t') (hy : Reads y z) :
    Reads (circle o t (beltK*y)) (flat (ringSong (T t') z)) := by
  let f : Hy (ℝ → Dial.V) := fun φ => T t' (S2.longitude φ (belt*z))
  have hi : Ev (Continuous f) := h.cont.mono fun hc =>
    (hc t').comp (S2.continuous_longitude.comp (continuous_id.prodMk continuous_const))
  have hπ := (Reads.ofNat 2).mul Reads.pi_const
  have hr : Reads (circle o t (beltK*y))
      ((2*π)⁻¹ • ∫ φ in 0..2*π, flat (f φ)) := by
    refine (hπ.inv (mul_pos zero_lt_two K.pi_pos).ne').smul
      (reads_boxZ_k .zero hπ ?_ ?_)
    · intro φ _ φ' hφ
      exact h.prints ht (hφ.longitude (reads_belt.mul hy))
    · exact hi.mono fun hc => (flat.continuous.comp hc).intervalIntegrable _ _
  apply hr.congr
  filter_upwards [hi] with _ hc
  rw [flat.intervalIntegral_comp_comm (hc.intervalIntegrable _ _), ← map_smul]; rfl

section
omit [Dial]

theorem time_value {j : Hy ℕ} (hj : Ev ((j : ℝ) ≤ listenHi)) :
    ∃ t : K, Reads t (2*π*j) := by
  apply Moderate.exists_value
  rw [moderate_iff]
  refine ⟨-(s 800 : ℝ), ?_⟩
  simp only [coin]
  price [hj]

theorem limited_value {z : Hy ℝ} {r : ℝ} (h : Ev (|z| ≤ r)) :
    ∃ y : K, Reads y z ∧ Limited y := by
  have hm : Moderate z := by
    rw [moderate_iff]
    refine ⟨-1, ?_⟩
    simp only [coin]
    price [h]
  obtain ⟨y,hr⟩ := hm.exists_value
  exact ⟨_, hr, Limited.of_bound (hr.abs.le (.real _) h)⟩

end

theorem error {l m : Lamp} {x y : Hy Dial.V}
    (hl : Reads l (flat x)) (hm : Reads m (flat y))
    (hp : Price (c 72) (l - m)) :
    Ev (‖x-y‖ ≤ dust 71) :=
  (dial_cost ((hl.sub hm).congr (.of_forall (map_sub flat x y).symm)) hp).pay
    (by price [])

theorem clear [Book] [RenderIntegrationTheory] {A : Panel} (h : Shows o A)
    (ht : Prints o T) (hf : Fresh o T') (r : ℝ) :
    Ev (Clear T T' r) := by
  have hb : Ev (∀ j : ℕ, (j : ℝ) ≤ listenHi → ∀ ω, ‖T' (2*π*j) ω‖ ≤ slack 61) := by
    refine ev_forall.mpr fun j => ev_imp.mpr fun hj => ev_forall.mpr fun ω => ?_
    obtain ⟨t,hr⟩ := time_value hj
    exact (dial_cost (hf.prints hr (KSph.reads_of ω)) (h.bounded _ _)).pay (by price [])
  have hc : Ev (∀ j : ℕ, (j : ℝ) ≤ listenHi →
      ∀ a b : S2, ‖a.val - b.val‖ ≤ M ^ (0.02 : ℝ) →
        ‖T (2*π*j) a - T' (2*π*j) b‖ ≤ dust 71) := by
    refine ev_forall.mpr fun j => ev_imp.mpr fun hj => ev_forall.mpr fun a =>
      ev_forall.mpr fun b => ev_imp.mpr fun hab => ?_
    obtain ⟨t,hr⟩ := time_value hj
    have ha := KSph.reads_of a
    have hb := KSph.reads_of b
    refine error (ht hr ha) (hf.prints hr hb) (h.close _ _ _ ?_)
    exact (ha.ksph_val.sub hb.ksph_val).price_norm_iff.mpr (affordable (by price [hab]))
  have hs : Ev (∀ j : ℕ, (j : ℝ) ≤ listenHi → ∀ y, |y| ≤ r →
      ‖ringSong (T' (2*π*j)) y - ringSong (T' 0) y‖ ≤ dust 71) := by
    refine ev_forall.mpr fun j => ev_imp.mpr fun hj => ev_forall.mpr fun z =>
      ev_imp.mpr fun hz => ?_
    obtain ⟨t,hr⟩ := time_value hj
    obtain ⟨y,hy,hl⟩ := limited_value hz
    exact error (hf.parallel hr hy) (hf.parallel .zero hy) (h.still t y hl)
  filter_upwards [hf.cont,hb,hc,hs] with _ cont hb hc hs using ⟨cont, hb, hc, hs⟩

theorem link_cost {A W D J : Panel} {B : Device} (hs : Shadows D B)
    (link : W * (beltK • A) = D * W)
    (hj : J * W = 1) (hp : Price (-(c 60 : ℝ)) W) (hp' : Price (-(c 60 : ℝ)) J) :
    Price (-(c 62 : ℝ)) A := by
  have hi : Price (-(1 - a₀)) beltK⁻¹ := by
    rw [beltK, ← mon_neg]
    exact Price.mon _
  have hd : Price 0 D := fun i j => (shadows_matrix_iff.mp hs i j).limited.price
  have ha : A = beltK⁻¹ • (J * (D * W)) := by
    rw [← link, ← Matrix.mul_assoc, hj, Matrix.one_mul,
      inv_smul_smul₀ (show beltK ≠ 0 from (mon_pos _).ne')]
  rw [ha]
  exact (hi.smul (hp'.mul (hd.mul hp))).mono (by price [])

structure Cast (o : Scan) (A W D : Panel) (B : Device) (F : Source) : Prop where
  engine : Price (-(c 62 : ℝ)) A
  paid : Price (-(c 60 : ℝ)) W
  link : W * (beltK • A) = D * W
  limit : Shadows D B
  det : B.det ≠ 0
  cont : Continuous F
  source (y y') : Shadows y y' → Shadows (W *ᵥ circle o 0 (beltK*y)) (F y')
  free (v) : DriftTail v → Free F B v

variable {A W D : Panel} {B : Device} {F : Source}

theorem cast_exists [Book] (h : Shows o A) : ∃ W D B F, Cast o A W D B F := by
  obtain ⟨P,J,C,Q,hPJ,_,hp,hj,hC,hd,hQ,hr⟩ := h.limit
  let D := -((-beltK) • (J * Aᵀ * P))ᵀ
  have hs : Shadows D (-Cᵀ) :=
    (shadows_matrix_iff.mpr fun i j => shadows_matrix_iff.mp hC j i).neg
  have hw : Price (-(c 60 : ℝ)) Pᵀ := fun i j => hp j i
  have hw' : Jᵀ * Pᵀ = 1 := by rw [← transpose_mul, hPJ, transpose_one]
  have he : Pᵀ * (beltK • A) = D * Pᵀ := by
    unfold D
    rw [transpose_smul, neg_smul, neg_neg, transpose_mul, transpose_mul,
      transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
      Matrix.mul_assoc, hw', Matrix.mul_one]
  refine ⟨Pᵀ, D, -Cᵀ, source book.width Q, ?_, hw, he, hs, ?_, source_cont _ _, hQ, ?_⟩
  · exact link_cost hs he hw' hw (fun i j => hj j i)
  · rw [det_neg, det_transpose]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hd
  · intro v
    exact source_free book_good.width_pos book_good.width_inj C Q hr

theorem Cast.wireup (h : Cast o A W D B F)
    {a : Hy Engine} {w d' : Hy Device}
    (ha : Reads A (knobMatrix a)) (hw : Reads W w) (hd : Reads D d')
    (x : Hy Dial.V) (hx : Ev (‖x‖ ≤ slack 65)) :
    Near (𝓝 0) (cable w (belt • a x) - d' *ᵥ cable w x) := by
  obtain ⟨l, hr, _⟩ := (affordable hx).render
  have hm : Reads ((beltK • A) *ᵥ l) (flat (belt • a x)) := by
    rw [smul_mulVec]
    exact (reads_belt.smul (motor ha hr)).congr (.of_forall (map_smul flat _ _).symm)
  have hh := (hw.mulVec hm).sub (hd.mulVec (hw.mulVec hr))
  rw [mulVec_mulVec, mulVec_mulVec l, h.link, sub_self] at hh
  exact Shadows.zero hh

theorem Cast.kit [RenderIntegrationTheory] (h : Cast o A W D B F)
    (hf : Fresh o T') (hc : Ev (Clear T T' 0))
    {a : Hy Engine} (ha : Reads A (knobMatrix a)) (hp : Ev (Positive a)) :
    Kit a (ringSong (T' 0)) (cable (rep W)) (rep D) B F where
  positive := hp
  engine := motor_cost ha h.engine
  wire := cable_cost (.rep W) h.paid
  wireup := h.wireup ha (.rep W) (.rep D)
  limit := h.limit (.rep D)
  cont := hf.cont.mono fun ht => ring_cont (ht 0)
  song := hc.mono fun ht => ht.zero (Real.rpow_nonneg m_pos.le _)
  contF := h.cont
  source hy := by
    obtain ⟨r, _, hr⟩ := hy.bounded
    obtain ⟨y, hy', _⟩ := limited_value (hr.mono fun h => h.le)
    exact h.source y _ (hy'.shadows hy)
      ((Reads.rep W).mulVec (hf.parallel .zero hy'))

end Detect
end

open Detect ZoomCalc

public theorem makeTuneRead [FilterTheory] [RenderIntegrationTheory] : TuneRead where
  build o A a T h ha hm hp hs := by
    have ht : Prints o T := by
      intro t _ hr n _ hn
      exact models_iff.mp hm (hr.pair hn)
    obtain ⟨T', hf⟩ := ht.refresh
    obtain ⟨W,D,B,F,hc⟩ := cast_exists h
    have clean := clear h ht hf
    exact (hc.kit hf (clean 0) ha hp).paint clean hs hc.det hc.free

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.makeTuneRead

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
