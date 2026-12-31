module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamFlow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamPic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BeamOK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cushion
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FarGeo.FifthFarShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.FourthRaysDeliveryAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.FourthEngineJetSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Diagonal symbols on a beam (Beam.1,3)

The slow coefficients in the raw iteration, including charge multipliers
and transported quantities. These have polynomial control everywhere,
a sharper control on charge support, and further bounds at sharper
label caps whenever the ducts satisfy the corresponding tests (`Gentle`).

We also establish the identities for the linear operators *before*
passing to powers: WKB realization for the complete array, and
reduction of the leading part on a harmonic to the delivered transport
operator. Finally the algebraic presentation of the slow-wave and drift
terms as bounded stencils will serve both for contraction estimates
and for scalar generation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section
@[expose] public section

open scoped ER.PolyRel.Tactic Price

open Fifth Fourth ER Filter
open Far (Charge)
open scoped Matrix.Norms.Elementwise

variable [Epoch] {c : ℋ Cell} {x : ℋ (X 4)} {p p' : ℋ Port} {t y : ℝ}
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pullback symbol at a label test. -/
abbrev Focus (_l : Labels c x t y) (p : ℋ Port) (b : ℝ) (f : ℋ (X 4 → E)) :=
  K.g.Sym ⊤ (f ∘ (c.tube p).emb) ((c.tube p).back x)
    (Duct.cap t y) (K.val ^ b)

/-- Coefficient of order b on charge support. -/
structure Diagonal (c : ℋ Cell) (b : ℝ) (g : ℋ (Charge → X 4 → E)) : Prop where
  rough : ∃ d b' : ℝ, ∀ q : ℋ Charge, Mem q → ∀ x : ℋ (X 4), (view c).has x →
    Pin d b' (g q) x
  onSupport (q : ℋ Charge) (x : ℋ (X 4)) (_ : (view c).has x) (_ : On q x) :
    Pin z b (g q) x
  fine : ∃ b' : ℝ, ∀ q : ℋ Charge, ∀ x : ℋ (X 4), On q x →
    ∀ {t y : ℝ} (l : Labels c x t y) (p : ℋ Port), Ev (c.Has p) →
      Focus l p b' (g q)

variable {b d : ℝ}

omit [Epoch] in
theorem move_sym {x' : ℋ (X 4)} {f : ℋ (X 4 → E)} {u : ℋ (Fin 4 → ℝ)} {s : ℋ ℝ}
    (hf : K.g.Sym ⊤ f x u s) (he : Ev (x = x')) :
    K.g.Sym ⊤ f x' u s := by
  refine ⟨fun n hn => ?_, fun w hn hm => (hf.bound w hn hm).congr ?_⟩
  · evt [hf.uc n hn, he] with h he
    rwa [← he]
  · evt [he]; rw [he]

section

variable [BeamOK] {l : Labels c x t y} {f : ℋ (X 4 → E)}

theorem labels_z (hx : (view c).has x) : Labels c x z z :=
  ⟨hx, a_z, le_rfl, le_rfl, fun _ => rfl, fun _ hp =>
    (delivery hp).clear.sound (view_inside hx hp).here⟩

theorem Focus.pin (hf : Focus l p b f) (hp : Ev (c.Has p)) : Pin t b f x :=
  move_sym ((l.sound p hp).world l.hyt hf) (view_inside l.view hp).eq

theorem Focus.of_pin (hp : Ev (c.Has p)) (hf : Pin y b f x) : Focus l p b f := by
  refine (move_sym hf ((view_inside l.view hp).eq.mono Eq.symm)).comp
    (((l.sound p hp).emb_drift l.hyt).fits fun _ => ?_)
  simp only [← kpow_add, add_neg_cancel, Real.rpow_zero]; exact .refl

theorem Focus.switch (hf : Focus l p b f) (hp : Ev (c.Has p)) (hp' : Ev (c.Has p')) :
    Focus l p' b f := by
  by_cases hl : Ev (c.leg = none)
  · obtain rfl := l.iso hl
    exact .of_pin hp' (hf.pin hp)
  · have he : Ev (p = p') := by
      evt [Ev.not_iff.mpr hl, hp, hp'] with hl hp hp'
      exact Option.some.inj ((hp.leg hl).symm.trans (hp'.leg hl))
    refine (move_sym hf (by evt [he]; rw [he])).congr ?_
    evt [he]; rw [he]

theorem Focus.germ {g : ℋ (X 4 → E)} (hf : Focus l p b f)
    (hp : Ev (c.Has p)) (h : Ev (g =ᶠ[nhds x] f)) : Focus l p b g := by
  refine hf.congr ?_
  evt [(l.sound p hp).emb.continuous, (view_inside l.view hp).eq, h] with hc he h
  rw [← he] at h
  exact h.comp_tendsto hc

end

namespace Diagonal

variable {g : ℋ (Charge → X 4 → E)}

theorem gentle [BeamOK] {g : ℋ Scalar} (h : Diagonal c b g) : Gentle c g := by
  obtain ⟨_, u, h₁⟩ := h.rough
  obtain ⟨v, h₂⟩ := h.fine
  refine ⟨u ⊔ v, fun q hq x hx => ⟨Pin.bd ((h₁ q hq x hx).inc le_sup_left), ?_⟩⟩
  intro ho t y l
  obtain ⟨p, hp, _⟩ := hx
  exact ⟨((h₂ q x ho l p hp).pin hp).inc le_sup_right,
    fun p hp => (h₂ q x ho l p hp).mono (kdom le_sup_right)⟩

theorem map (h : Diagonal c b g) (L : E →L[ℝ] F) :
    Diagonal c b (fun q x => L (g q x)) where
  rough := by
    obtain ⟨d, u, hr⟩ := h.rough
    exact ⟨d, u, fun q hq x hx => (hr q hq x hx).clm L⟩
  onSupport q x hx ho := (h.onSupport q x hx ho).clm L
  fine := by
    obtain ⟨u, hf⟩ := h.fine
    exact ⟨u, fun q x ho {t y} l p hp => (hf q x ho l p hp).clm L⟩

theorem const {k : ℋ (Charge → E)} (hk : ∀ q : ℋ Charge, Mem q → K.Bd b (k q)) :
    Diagonal c b (fun q _ => k q) where
  rough := ⟨0, b, fun q hq _ _ => .const (hk q hq).dom⟩
  onSupport q _ _ ho := .const (hk q ho.mem).dom
  fine := ⟨b, fun q _ ho {_t _y} _ _ _ => .const (hk q ho.mem).dom⟩

variable [BeamOK]

/-- A charge-independent coefficient can be tested just on label charts. -/
theorem of_focus {f : ℋ (X 4 → E)}
    (h : ∀ {x : ℋ (X 4)} {t y} (l : Labels c x t y) {p : ℋ Port},
      Ev (c.Has p) → Focus l p b f) :
    Diagonal c b (fun _ => f) := by
  have hr (x : ℋ (X 4)) (hx : (view c).has x) : Pin z b f x := by
    obtain ⟨p, hp, _⟩ := id hx
    exact (h (labels_z hx) hp).pin hp
  exact ⟨⟨z, b, fun _ _ => hr⟩, fun _ x hx _ => hr x hx,
    ⟨b, fun _ _ _ {_ _} l _ hp => h l hp⟩⟩

end Diagonal

variable [BeamOK]

/-! ## Foundation -/

omit [BeamOK] in
theorem focus_g0 (l : Labels c x t y) (hp : Ev (c.Has p)) : Focus l p 0 g0 := by
  simp only [Focus, Real.rpow_zero]
  refine .pi ?_
  intro i
  induction i using Sym2.inductionOn with
  | _ i j =>
    exact (l.sound p hp).metric.clm
      (.comp (.proj j) (.proj i))

theorem Labels.slow (l : Labels c x t y) : 0.81*a ≤ y :=
  (show 0.81*a ≤ a from by have : Ladder := inferInstance; price).trans l.hy

omit [BeamOK] in
theorem Focus.pds {l : Labels c x t y} {f : ℋ (X 4 → E)}
    (h : Focus l p b f) (hp : Ev (c.Has p)) (w : List (Fin 4))
    (hd : b + w.length*t ≤ d) :
    Focus l p d (pds w f) :=
  ((l.sound p hp).pds_pull l.hyt h w).mono (by simp only [← kpow_add]; exact kdom hd)

theorem focus_base (l : Labels c x t y) (hp : Ev (c.Has p)) :
    Focus l p (2*z) (frozenStar.input g0) := by
  have ht := (view_inside l.view hp).here
  have hs := l.sound p hp
  have hg := focus_g0 l hp
  have ha : Focus l p 0 frozenStar.a := by
    simp only [Focus, Real.rpow_zero]; exact (delivery hp).aux_sym ht l.slow l.hyt hs
  have hf : Focus l p 0 frozenStar.f := by
    simp only [Focus, Real.rpow_zero]; exact (delivery hp).f_sym ht l.slow l.hyt hs
  have h₀ : 0 + (0:ℕ)*t ≤ 2*z := by price only [pos_z]
  have h₁ : 0 + (1:ℕ)*t ≤ 2*z := by price only [pos_z, l.ht]
  have h₂ : 0 + (2:ℕ)*t ≤ 2*z := by price only [l.ht]
  refine .pi ?_
  rintro (i | ⟨j, i⟩ | ⟨j, k, i⟩ | h)
  · exact (hg.pds hp [] h₀).clm (.proj i)
  · exact (hg.pds hp [j] h₁).clm (.proj i)
  · exact (hg.pds hp [j, k] h₂).clm (.proj i)
  · cases h with
    | a i => exact (ha.pds hp [] h₀).clm (.proj i)
    | da j i => exact (ha.pds hp [j] h₁).clm (.proj i)
    | f i => exact (hf.pds hp [] h₀).clm (.proj i)
    | lam =>
      refine Gauge.Sym.zero.congr ?_
      have h : Ev (frozenStar.lam = 0) :=
        BeamOK.fir.now.mono (fun h => h.freeze_lam gStar)
      evt [h]
      change frozenStar.lam ∘ _ =ᶠ[_] _
      rw [h]
      rfl

theorem diagonal_base : Diagonal c (2*z) (fun _ => baseInp) :=
  .of_focus fun l _ hp => Gauge.Sym.pi fun i =>
    (focus_base l hp).clm (Complex.ofRealCLM.comp (.proj i))

private theorem shelf (x : ℋ (X 4)) :
    ∃ C, Ev (g0 x ∈ Fill.temporalShelf C) := by
  have := BeamOK.book
  obtain ⟨C, hC⟩ := LowBook.size
  exact ⟨C, (LowBook.temporal.and hC).mono fun h => ⟨h.1 _, h.2 _⟩⟩

theorem diagonal_bgWave : Diagonal c (4*z) (fun _ => bgWave) := by
  have hw := (View.band_zero_iff pos_z.le).mp (wave_band c)
  simp only [view, one_mul] at hw
  obtain ⟨N, hN⟩ := Inp.vreg_eCoeff.sym (E := X 4)
  refine ⟨⟨z, 4*z, fun _ _ => hw⟩, fun _ x hx _ => hw x hx,
    ⟨2*z*N, fun _ x _ {t y} l p hp => ?_⟩⟩
  have e [Cur] : K.val ^ (2*z*N) = (K.val ^ (2*z)) ^ N :=
    Real.rpow_mul_natCast K.pos.le ..
  simp only [Focus, e]
  refine hN ⟨?_, focus_base l hp, ?_, ?_⟩
  · simpa only [Real.rpow_zero] using kdom (show (0:ℝ) ≤ 2*z by price only [pos_z])
  · simpa only [Focus, Real.rpow_zero] using! focus_g0 l hp
  · obtain ⟨C, hC⟩ := shelf ((c.tube p).emb ((c.tube p).back x))
    obtain ⟨_, hg, h⟩ := exists_cv_mem (Fill.shelf_compact C) hC
    exact ⟨_, h, hg.1⟩

theorem foundation_sym {f : Ten ℝ → E}
    (hf : ∀ g, Temporal (unpack g) → CAt ⊤ f g)
    (l : Labels c x t y) (hp : Ev (c.Has p)) :
    Focus l p 0 (fun y => f (g0 y)) := by
  have h := focus_g0 l hp
  simp only [Focus, Real.rpow_zero] at h ⊢
  obtain ⟨C, hC⟩ := shelf ((c.tube p).emb ((c.tube p).back x))
  exact h.smooth (fun _ hy => hf _ hy.1) (.of_compact (Fill.shelf_compact C) hC)

/-- Symmetrized principal matrix used in WKB formulas. -/
def symbol [Cur] (x : X 4) : Mat 4 :=
  WKB.ell 1 (bgWave x).p

theorem symbol_eq : Ev (∀ x, symbol x = (wp (g0 x)).ell) := by
  have := BeamOK.book
  evt [LowBook.temporal] with ht
  intro x
  exact WKB.ell_one _ (ht x).wpOf_good.1

theorem focus_symbol (l : Labels c x t y) (hp : Ev (c.Has p)) :
    Focus l p 0 symbol := by
  have hc (g : Ten ℝ) (ht : Temporal (unpack g)) :
      CAt ⊤ (fun y => (wp y).ell) g :=
    (Wave.WP.cAt_ell _).comp _ (wp_cAt ht)
  exact (foundation_sym hc l hp).germ hp (symbol_eq.mono fun h => Eventually.of_forall h)

theorem diagonal_symbol : Diagonal c 0 (fun _ => symbol) :=
  .of_focus fun l _ hp => focus_symbol l hp

theorem Focus.inv {A : Type} [NormedField A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
    {l : Labels c x t y} {f : ℋ (X 4 → A)} (h : Focus l p b f)
    (hp : Ev (c.Has p)) (hl : K.Lo b (f x)) :
    Focus l p (-b) (fun y => (f y)⁻¹) := by
  have he := hl.congr (x' := f ((c.tube p).emb ((c.tube p).back x))) (by
    evt [(view_inside l.view hp).eq] with e; rw [e])
  refine (Gauge.Sym.inv h he.dom he.ne_zero).mono ?_
  refine Gauge.Dom.refl.congr_right (Ev.all ?_)
  intro; rw [Real.rpow_neg K.pos.le]

theorem diagonal_den : Diagonal c 0 (fun _ => denRecip) := by
  let g (a : Ten ℝ) : Ten ℂ := fun i => a i
  have hs (x : Ten ℝ) (_ : Temporal (unpack x)) :
      CAt ⊤ (fun u => Raw.det (g u) * unpack (Raw.adj (g u)) 0 0) x := by
    let L : Ten ℝ →L[ℝ] Ten ℂ := .pi fun i => Complex.ofRealCLM.comp (.proj i)
    have hg : CAt ⊤ g x := L.contDiff.contDiffAt
    polysmooth
  refine .of_focus fun {x} {t y} l p hp => ?_
  have h : Focus l p 0 (fun u => (baseInp u).den) := foundation_sym hs l hp
  simpa only [neg_zero] using! h.inv hp (baseInp_den x).lo

/-! ## Carrier phase gradient in label tests -/

variable {q : ℋ Charge}

/-- Word-evaluation estimate on any passing labels. Each summand
has the label estimate in its own slot by duct soundness. When
switching to a distinct slot the label scales are isotropic.
Then use the gradient identity (on the view and support). -/
theorem focus_grad (l : Labels c x t y) (hp : Ev (c.Has p)) (hq : On q x) :
    Focus l p 1 (carrier.grad q) := by
  have g : Focus l p 0 (fun y =>
      Far.eval (fun a => (c.tube (c.port a)).cov y) (q.word board c.vertex)) := by
    refine FarGeo.eval_gsym (f := fun a => (c.tube (c.port a)).cov ∘ (c.tube p).emb)
      (FarGeo.word_short hq.mem _) ?_
    intro a ha
    have ha' := slot_has (view_ok l.view)
      ((ha.and ((charge l.view).support hq)).mono fun h => h.2 h.1)
    change Focus l p 0 _
    refine Focus.switch ?_ ha' hp
    simp only [Focus, Real.rpow_zero]
    exact (l.sound _ ha').cov_pull
  have hk : K.Bd 1 K.val := by simpa using (K.pow_mag 1).bd
  refine Focus.germ ?_ hp ((charge l.view).gradient hq)
  simpa only [Real.rpow_zero, mul_one] using! (Gauge.Sym.const hk.dom).smul g

theorem grad_pin (hq : Mem q) (hx : (view c).has x) :
    Pin 0.001 1.01 (carrier.grad q) x :=
  (View.band_zero_bare (by norm_num)).mp
    ((BeamOK.carrier (view c)).grad_global q hq) x hx

theorem diagonal_sharp {d' : ℝ} {g : ℋ (Charge → X 4 → E)}
    (hr : ∀ q : ℋ Charge, Mem q → ∀ x : ℋ (X 4), (view c).has x → Pin d d' (g q) x)
    (hf : ∀ q : ℋ Charge, ∀ x : ℋ (X 4), On q x →
      ∀ {t y : ℝ} (l : Labels c x t y) (p : ℋ Port), Ev (c.Has p) →
        Focus l p b (g q)) :
    Diagonal c b g := by
  refine ⟨⟨d, d', hr⟩, fun q x hx ho => ?_, ⟨b, hf⟩⟩
  obtain ⟨p, hp, _⟩ := id hx
  exact (hf q x ho (labels_z hx) p hp).pin hp

theorem diagonal_grad : Diagonal c 1 carrier.grad :=
  diagonal_sharp (fun _ hq _ hx => grad_pin hq hx)
    (fun _ _ hq {_ _} l _ hp => focus_grad l hp hq)

omit [BeamOK] in
theorem Diagonal.pd {g : ℋ (Charge → X 4 → E)} (h : Diagonal c b g) (i : Fin 4) :
    Diagonal c (b+z) (fun q => pd i (g q)) where
  rough := by
    obtain ⟨d, u, r⟩ := h.rough
    exact ⟨d, u+d, fun q hq x hx => (r q hq x hx).kpd i⟩
  onSupport q x hx ho := (h.onSupport q x hx ho).kpd i
  fine := by
    obtain ⟨u, r⟩ := h.fine
    exact ⟨u+z, fun q x ho {t y} l p hp =>
      (r q x ho l p hp).pds hp [i] (by simpa using l.ht)⟩

/-! ## Mixed principal symbol -/

omit [Epoch] [BeamOK] in
theorem quad_sym {f : ℋ (X 4 → Mat 4)} {g : ℋ (X 4 → X 4)} {C : ℋ (Fin 4 → ℝ)}
    (hf : K.g.Sym ⊤ f x C (K.val ^ (0:ℝ)))
    (hg : K.g.Sym ⊤ g x C (K.val ^ b)) (hd : b+b = d) :
    K.g.Sym ⊤ (fun y => (f y).bil (g y) (g y)) x C (K.val ^ d) := by
  refine Gauge.Sym.sum _ fun i _ => Gauge.Sym.sum _ fun j _ => ?_
  simpa only [← kpow_add, zero_add, hd] using!
    ((hf.clm (.comp (.proj j) (.proj i))).mul (hg.clm (.proj i))).mul (hg.clm (.proj j))

theorem characteristic_pin (hx : (view c).has x) (hq : Mem q) :
    Pin 0.001 2.02 (characteristic q) x := by
  obtain ⟨p, hp, _⟩ := id hx
  have : Ladder := inferInstance
  exact quad_sym (((focus_symbol (labels_z hx) hp).pin hp).incCap (by price))
    (grad_pin hq hx) (by norm_num)

theorem focus_char (l : Labels c x t y) (hp : Ev (c.Has p)) (hq : On q x) :
    Focus l p 2 (characteristic q) :=
  quad_sym (focus_symbol l hp) (focus_grad l hp hq) (by norm_num)

theorem diagonal_char : Diagonal c 2 characteristic :=
  diagonal_sharp (fun _ hq _ hx => characteristic_pin hx hq)
    (fun _ _ hq {_ _} l _ hp => focus_char l hp hq)

variable {v : ℋ Vertex} {w : ℋ Far.Word}

theorem gap_char (hx : (view c).has x) (hq : On (.mixed v w) x) :
    K.Lo 2 (characteristic (.mixed v w) x) := by
  have := BeamOK.book
  have ht : Ev (Temporal (tensor g0 x)) := LowBook.temporal.mono fun h => h x
  obtain ⟨p, hp, _⟩ := id hx
  have f : Focus (labels_z hx) p 0 (fun y => (tensor g0 y).inv 0 0) := by
    simp only [Focus, Real.rpow_zero]
    exact ((labels_z hx).sound p hp).metric_inv.clm (.comp (.proj 0) (.proj 0))
  have hl := (f.pin hp).bd.inv (ht.mono fun h => h.inv_zero_neg.ne)
  refine (((hl.mul ((charge hx).gap hq)).mono (by norm_num)).congr ?_)
  evt [symbol_eq, ht] with he ht
  let ξ := carrier.grad (.mixed v w) x
  change _ = (symbol x).bil ξ ξ
  rw [he]
  change _ = (Wave.wpOf (tensor g0 x)).ell.bil ξ ξ
  rw [ht.ell_wpOf]
  simp only [ξ, Mat.bil, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]

section
omit [Epoch] [BeamOK]

theorem soft_exact (x : ℝ) (h : 2 ≤ ‖x‖) : soft x = x⁻¹ := by
  have h' : (2:ℝ)^2 ≤ x^2 := by simpa [sq_abs] using pow_le_pow_left₀ (by norm_num) h 2
  rw [soft, Real.smoothTransition.one_of_one_le (by linarith only [h']), mul_one]

theorem Pin.clip {f : ℋ (X 4 → ℝ)} (hf : Pin 0.001 2.02 f x) :
    Pin 5 0 (fun y => soft (f y)) x := by
  by_cases h : Ev (‖f x‖ < 1)
  · refine Gauge.Sym.zero.congr ?_
    evt [hf.uc.continuous, h] with hc h
    filter_upwards [hc.norm.eventually (gt_mem_nhds h)] with y hy
    have hq : f y ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hy.le 2
    rw [soft, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hq), mul_zero]
  have hl : K.Lo 0 (f x) :=
    .of_ge (by simpa only [Real.rpow_zero] using (Ev.not_iff.mpr h).mono not_lt.mp)
  have hd : K.Wander 5 0 f x := hf.drift.kpay (by norm_num) (by norm_num)
  have hh : K.Wander 5 0 (fun y => f y * f y) x :=
    (hf.kmul hf).drift.kpay (by norm_num) (by norm_num)
  simp only [Pin, soft, sq, Scale.Wander, Real.rpow_zero] at hh ⊢
  have hc := (hh.sub (.const 1)).smoothTransition
  have hi := ((hd.mono hl.dom).sym .self_norm).inv .refl hl.ne_zero
  refine (hi.mul hc).mono ?_
  simpa only [mul_one, neg_zero, Real.rpow_zero, norm_inv] using hl.inv.norm.dom

end

theorem direct_exact (hx : (view c).has x) (hq : On (.mixed v w) x) :
    Ev (direct (.mixed v w) =ᶠ[nhds x]
      fun y => -↑((characteristic (.mixed v w) y)⁻¹)) := by
  have h : Ev (2 < ‖characteristic (.mixed v w) x‖) := by
    by_contra hn
    exact (show ¬ (2:ℝ) ≤ 0 by norm_num) ((gap_char hx hq).le
      ((K.const_bd (2:ℝ)).mono_left ((Ev.not_iff.mpr hn).mono fun h =>
        (not_lt.mp h).trans (le_abs_self _))))
  evt [(characteristic_pin hx hq.mem).uc.continuous, h] with hc h
  filter_upwards [hc.norm.eventually (lt_mem_nhds h)] with y hy
  simp only [direct, soft_exact _ hy.le]

theorem diagonal_direct : Diagonal c 0 direct := by
  let ng := -Complex.ofRealCLM
  refine diagonal_sharp (d := 5) (d' := 0) ?_ ?_
  · intro q hq x hx
    rcases split_charge q with h | ⟨p, n, h⟩ | ⟨v, w, h⟩
    · exact (Gauge.Sym.const (K.const_bd (1:ℂ)).dom).congr (by evt [h]; rw [h]; rfl)
    · exact Gauge.Sym.zero.congr (by evt [h]; rw [h]; rfl)
    · exact ((characteristic_pin hx (hq.congr h)).clip.map ng).congr (by evt [h]; rw [h]; rfl)
  · intro q x ho t y l p hp
    rcases split_charge q with h | ⟨p', n, h⟩ | ⟨v, w, h⟩
    · exact (Gauge.Sym.const (K.const_bd (1:ℂ)).dom).congr (by evt [h]; rw [h]; rfl)
    · exact Gauge.Sym.zero.congr (by evt [h]; rw [h]; rfl)
    · have hq := ho.congr h
      have hi := (focus_char l hp hq).inv hp (gap_char l.view hq)
      refine Focus.germ (f := fun y => ng ((characteristic (.mixed v w) y)⁻¹))
        ((hi.clm ng).mono (kdom (by norm_num))) hp ?_
      evt [direct_exact l.view hq, h] with he h; rw [h]; exact he

/-! ## Intensity of harmonic transport -/

variable {n : ℋ ℤ}

omit [BeamOK] in
theorem harm_mag (hq : Mem (.harm p n)) :
    K.Mag 1 (Complex.I * (↑(n * K.val) : ℂ)) := by
  have hn : K.Mag 0 (n : ℋ ℝ) :=
    ⟨tone_bd (hq.mono fun h => (mem_charges.mp h).2),
      tone_lo (hq.mono fun h => (mem_charges.mp h).1.2)⟩
  have hk : K.Mag 1 K.val := by simpa using K.pow_mag 1
  simpa only [zero_add] using (K.const_mag Complex.I_ne_zero).mul (mag_complex (hn.mul hk))

theorem intensity_mag (hx : (view c).has x) (hp : Ev (c.Has p)) (hq : Mem (.harm p n)) :
    K.Mag 1 (c.intensity p n x) := by
  simpa only [add_zero] using!
    (harm_mag hq).mul (mag_complex ((delivery hp).bulk_mag (view_inside hx hp).here))

theorem focus_intensity (l : Labels c x t y) (hp : Ev (c.Has p)) (hq : Mem (.harm p n)) :
    Focus l p 1 (c.intensity p n) := by
  have h := l.sound _ hp
  have hs := (delivery hp).bulk_sym (view_inside l.view hp).here l.slow l.hyt h
  refine (((Gauge.Sym.const (harm_mag hq).bd.dom).mul
    (hs.clm Complex.ofRealCLM)).mono ?_).congr ?_
  · simp only [mul_one]; exact .refl
  · evt [h.works] with w
    filter_upwards [w.back] with z hz
    change (c.tube p).back _ = z at hz
    rw [Function.comp_apply, intensity, hz]
    rfl

theorem focus_forced (l : Labels c x t y) (hp : Ev (c.Has p)) (hq : Mem q) :
    Focus l p (-1) (c.forced q) := by
  classical
  rcases split_charge q with h | ⟨p', n, h⟩ | ⟨v, w, h⟩
  · exact Gauge.Sym.zero.congr (by evt [h]; rw [h]; rfl)
  · by_cases hp' : Ev (c.Has p')
    · have hm := hq.congr h
      have hi := (focus_intensity l hp' hm).inv hp' (intensity_mag l.view hp' hm).lo
      refine (hi.switch hp' hp).congr ?_
      evt [h, hp']; rw [h, forced, ite_eq_left hp']
    · exact Gauge.Sym.zero.congr (by
        evt [h, Ev.not_iff.mpr hp'] with h hh
        rw [h, forced, ite_eq_right hh]; rfl)
  · exact Gauge.Sym.zero.congr (by evt [h]; rw [h]; rfl)

theorem diagonal_forced : Diagonal c (-1) c.forced :=
  diagonal_sharp (d := z) (d' := -1)
    (fun _ hq _ hx => by
      obtain ⟨p, hp, _⟩ := id hx
      exact (focus_forced (labels_z hx) hp hq).pin hp)
    (fun _ _ hq {_ _} l _ hp => focus_forced l hp hq.mem)

/-! ## Linear terms and transport -/

section
omit [BeamOK]
variable [Cur] {x : X 4}

theorem L0_eq (u : CTenF) : L0 u = WKB.op 1 bgWave u := by
  funext x
  rw [WKB.op, one_smul]; rfl

variable {u v : CTenF} (hu : CAt 2 u x) (hv : CAt 2 v x)

theorem L0_zero : L0 0 x = 0 :=
  L0_eq 0 ▸ WKB.op_vanish _ _ .rfl

include hu hv in
theorem L0_add : L0 (u + v) x = L0 u x + L0 v x := by
  rw [L0_eq, L0_eq, L0_eq]; exact WKB.op_add _ _ hu hv

include hu hv in
theorem L0_sub : L0 (u - v) x = L0 u x - L0 v x := by
  apply eq_sub_iff_add_eq.mpr
  rw [← L0_add (u := u-v) (hu.sub hv) hv, sub_add_cancel]

include hu in
theorem L0_congr (he : u =ᶠ[nhds x] v) : L0 u x = L0 v x := by
  apply sub_eq_zero.mp
  rw [← L0_sub hu (hu.congr he.symm), L0_eq]
  refine WKB.op_vanish _ _ (he.mono ?_)
  exact fun _ => sub_eq_zero.mpr

theorem L0_sum {ι : Type} {f : ι → CTenF} {s : Finset ι}
    (h : ∀ i ∈ s, CAt 2 (f i) x) :
    L0 (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, L0 (f i) x := by
  rw [← Finset.sum_fn]
  exact map_sum_on (CAt 2 · x) (fun g => L0 g x) ContDiffAt.add contDiffAt_const L0_add h

def emitAt (q : Charge) (u : CTenF) : CTenF :=
  fun y => carrier.wave q y • u y

theorem cis_one (q : Charge) (x : X 4) :
    WKB.carrier (carrier.phase q) 1 x = carrier.wave q x := by
  simp only [WKB.carrier, Complex.ofReal_one, mul_one]; rfl

theorem emit_wave (q : Charge) (u : CTenF) :
    emitAt q u = WKB.wave (carrier.phase q) 1 u := by
  funext y
  rw [WKB.wave, cis_one]; rfl

include hu in
theorem emit_cAt {q : Charge} (h : CAt 2 (carrier.phase q) x) :
    CAt 2 (emitAt q u) x := by
  rw [emit_wave]
  exact WKB.wave_cAt _ 2 h hu

variable {u v : Entry} {q : Charge}

theorem emit_expand (hu : CAt 2 (u q) x) (h : CAt 2 (carrier.phase q) x) :
    L0 (emitAt q (u q)) x = carrier.wave q x •
      (L0 (u q) x + (drift u q x + principalPart u q x)) := by
  rw [L0_eq, L0_eq, emit_wave, WKB.op_wave 1 bgWave h hu one_ne_zero,
    Complex.ofReal_one, mul_one, cis_one, WKB.expand, mul_smul]
  rw [Complex.ofReal_one, mul_one, smul_add Complex.I, smul_inv_smul₀ Complex.I_ne_zero,
    smul_add Complex.I, ← mul_smul Complex.I, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  rw [add_comm _ (WKB.op _ _ _ _), add_comm _ (Complex.I • _)]
  rfl

theorem linear_realize {u : Entry}
    (hu : ∀ q ∈ carrier.charges, CAt 2 (u q) x)
    (hp : ∀ q ∈ carrier.charges, CAt 2 (carrier.phase q) x)
    (hm : .lf ∈ carrier.charges) (hl : carrier.phase .lf = 0) :
    carrier.realize (leading u + trailing u) x = L0 u.wave x + u.low x := by
  rw [show u.low = _ from (Carrier.realize_pure carrier hm hl u.low).symm]
  have hw : ∀ q ∈ carrier.charges, CAt 2 (emitAt q (u.high q)) x := by
    intro q hq
    refine emit_cAt ?_ (hp q hq)
    rw [Entry.high]
    split
    · exact contDiffAt_const
    · exact hu q hq
  change _ = L0 (fun y => ∑ q ∈ carrier.charges, emitAt q (u.high q) y) x + _
  rw [L0_sum hw, Carrier.realize, Carrier.realize, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Entry.high, Pi.add_apply]
  split
  · subst q
    have hh : carrier.pure u.low .lf = u .lf := Carrier.pure_lf ..
    have he : emitAt .lf 0 = 0 := by funext y; simp [emitAt]
    rw [hh, he, L0_zero, leading, trailing, zero_add, add_zero]
  rename_i h
  rw [Carrier.pure_eq_zero _ _ h, emit_expand (hu q hq) (hp q hq), Pi.zero_apply, smul_zero,
    add_zero]
  cases q with
  | lf => contradiction
  | harm => rw [leading, trailing, add_comm _ (slow _ _)]; rfl
  | mixed =>
      rw [leading, trailing, add_comm (principalPart _ _), add_assoc]
      rfl

theorem linear_add (hu : CAt 2 (u q) x) (hv : CAt 2 (v q) x) :
    leading (u+v) q x = leading u q x + leading v q x ∧
    trailing (u+v) q x = trailing u q x + trailing v q x := by
  have hs : slow (u+v) q x = slow u q x + slow v q x := L0_add hu hv
  have hd : drift (u+v) q x = drift u q x + drift v q x := by
    simp only [drift, Pi.add_apply, Pi.smul_apply, WKB.T_add _ _ (hu.lower (by decide))
      (hv.lower (by decide)), smul_add]
  have hp : principalPart (u+v) q x = principalPart u q x + principalPart v q x := smul_add ..
  refine ⟨?_, ?_⟩
  · cases q with
    | lf => rfl
    | harm => simp only [leading, Pi.add_apply, hd, hp]; exact add_add_add_comm ..
    | mixed => exact hp
  · cases q with
    | lf => exact (zero_add _).symm
    | harm => exact hs
    | mixed => simp only [trailing, Pi.add_apply, hs, hd]; exact add_add_add_comm ..

theorem linear_sub (hu : CAt 2 (u q) x) (hv : CAt 2 (v q) x) :
    leading (u-v) q x = leading u q x - leading v q x ∧
    trailing (u-v) q x = trailing u q x - trailing v q x := by
  have h := linear_add (u := u-v) (hu.sub hv) hv
  rw [sub_add_cancel] at h
  exact ⟨eq_sub_iff_add_eq.mpr h.1.symm, eq_sub_iff_add_eq.mpr h.2.symm⟩

end

/-- On a harmonic, the leading operator is exactly clock transport times
the intensity. Uses the delivered WKB identity, not asymptotic
differentiation through the representation. -/
theorem leading_advect {u : ℋ Entry}
    (hx : (view c).has x) (ho : On (.harm p n) x)
    (hu : Ev (CAt 2 (u (.harm p n)) x)) :
    Ev (leading u (.harm p n) x =
      c.intensity p n x • advect (c.tube p) (u (.harm p n)) x) := by
  have hp := ((charge hx).harmonic.mp ho).1
  have hd := view_inside hx hp
  evt [hu, (BeamOK.carrier (view c)).phase _ ho.mem _ hx 2 le_top, (charge hx).phase ho,
    (delivery hp).wkb hd.here .red, hd.eq] with hu hφ he hw hb
  let m : ℝ := n * K.val
  let w (y) := Complex.exp (Complex.I * m * (c.tube p).phase y)
  have he' : carrier.wave (.harm p n) =ᶠ[nhds x] w := by
    filter_upwards [he] with y hy
    simp only [Carrier.wave, Carrier.cis, w, m, hy, Complex.ofReal_mul, mul_assoc]
  let q := Charge.harm p n
  have ha : L0 (emitAt q (u q)) x = L0 (fun y => w y • u q y) x :=
    L0_congr (emit_cAt hu hφ) (he'.mono fun y hy => congrArg (· • u q y) hy)
  rw [emit_expand hu hφ] at ha
  rw [hb] at hw
  have hk : L0 (fun y => w y • u q y) x =
      w x • (L0 (u q) x + c.intensity p n x • advect (c.tube p) (u q) x) :=
    hw (u q) m hu
  rw [hk, he'.eq_of_nhds] at ha
  exact add_left_cancel ((smul_right_injective _ (Complex.exp_ne_zero _)) ha)

/-! ## Slow and drift as bounded stencils

Record algebraically how these two linear operators are built from
partial derivatives and scalar diagonal multiplications. Exact even
before passing to powers or ascertaining regularity. Also record
an estimate of the order (using cap at most 0.051).
-/

section
omit [BeamOK]

inductive Stencil (c : ℋ Cell) : ℝ → ℋ (Entry → Scalar) → Prop
  | jet (w : List (Fin 4)) (i : IdS) {b : ℝ} (hb : w.length * 0.051 ≤ b) :
      Stencil @c b (fun u q x => pds w (u q) x i)
  | zero {b : ℝ} : Stencil @c b (fun _ _ _ => 0)
  | add {b : ℝ} {r s : ℋ (Entry → Scalar)} (hr : Stencil @c b r) (hs : Stencil @c b s) :
      Stencil @c b (fun u q x => r u q x + s u q x)
  | diag {b d e : ℝ} {r : ℋ (Entry → Scalar)} (hr : Stencil @c b r)
      {g : ℋ Scalar} (hg : Diagonal c d g) (he : d + b ≤ e) :
      Stencil @c e (fun u q x => g q x * r u q x)

variable {r s : ℋ (Entry → Scalar)}

theorem Stencil.real {g : ℋ (Charge → X 4 → ℝ)} (hg : Diagonal c d g)
    (hr : Stencil c b r) {e : ℝ} (he : d+b ≤ e) :
    Stencil c e (fun u q x => g q x • r u q x) := by
  simpa only [Complex.ofRealCLM_apply, Complex.real_smul] using
    hr.diag (hg.map Complex.ofRealCLM) he

theorem Stencil.sub (hr : Stencil c b r) (hs : Stencil c b s) :
    Stencil c b (fun u q x => r u q x - s u q x) := by
  have d : Diagonal c 0 (fun _ _ => (-1:ℂ)) := .const fun _ _ => K.const_bd _
  simpa only [sub_eq_add_neg, neg_one_mul] using hr.add (hs.diag d (zero_add _).le)

theorem Stencil.sum {ι : Type} (t : Finset ι) {r : ι → ℋ (Entry → Scalar)}
    (h : ∀ i, Stencil c b (r i)) :
    Stencil c b (fun u q x => ∑ i ∈ t, r i u q x) := by
  simp only [← Finset.sum_apply]
  exact Finset.sum_induction _ _ (fun _ _ => Stencil.add) .zero (fun i _ => h i)

theorem Stencil.pair {g g' : ℋ (Charge → X 4 → ℝ)} {d' e : ℝ}
    (hg : Diagonal c d g) (hg' : Diagonal c d' g')
    (hr : Stencil c b r) (he : d+(d'+b) ≤ e) :
    Stencil c e (fun u q x => (g q x * g' q x) • r u q x) := by
  simp only [mul_smul]
  exact .real hg (.real hg' hr le_rfl) he

theorem Diagonal.twice {g : ℋ (Charge → X 4 → ℝ)} (h : Diagonal c b g) :
    Diagonal c b (fun q x => 2 * g q x) :=
  h.map (ContinuousLinearMap.mul ℝ ℝ 2)

theorem Diagonal.eval {ι : Type} [Fintype ι] {g : ℋ (Charge → X 4 → ι → E)}
    (h : Diagonal c b g) (i : ι) :
    Diagonal c b (fun q x => g q x i) :=
  h.map (.proj i)

private theorem jet_stencil (k : Option (Fin 4)) (j : IdS) :
    Stencil c 0.102 (fun u q x => Wave.jet (u q) (pd 0 (u q)) x k j) := by
  cases k with
  | none => exact .jet [] j (by norm_num)
  | some i =>
    cases i using Fin.cases
    · exact .jet [0] j (by norm_num)
    · simp only [Wave.jet, Fin.cases_succ]; exact .jet [_] j (by norm_num)

end

private theorem low_diag (k : Option (Fin 4)) (i j : IdS) :
    Diagonal c (4*z) (fun _ x => (bgWave x).low k i j) :=
  (((diagonal_bgWave.map (.snd ..)).eval k).eval i).eval j

theorem stencil_slow (k : IdS) : Stencil c 0.11 (fun u => piece (slow u) k) := by
  unfold piece
  simp only [slow, L0, Wave.Coeff.acc, Wave.Coeff.vel, Wave.WP.vel, Wave.Coeff.lower,
    Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  have : Ladder := inferInstance
  have hb : 4*z+0.102 ≤ 0.11 := by price
  have hp := (diagonal_bgWave (c := c)).map (.fst ..)
  refine .sub (.jet [0, 0] k (by norm_num)) (.add (.add ?_ ?_) ?_)
  · exact .sum _ fun i => .sum _ fun j =>
      .real (((hp.map (.fst ..)).eval i).eval j)
        (.jet [i.succ, j.succ] k (by norm_num)) hb
  · exact .sum _ fun i =>
      .real (((hp.map (.snd ..)).eval i).twice)
        (.jet [i.succ, 0] k (by norm_num)) hb
  · exact .sum _ fun i => .sum _ fun j =>
      .real (low_diag i k j) (jet_stencil i j) hb

theorem stencil_drift (k : IdS) : Stencil c 1.1 (fun u => piece (drift u) k) := by
  unfold piece
  simp only [drift, WKB.T, WKB.trans, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
    Finset.sum_apply, smul_eq_mul, Mat.mv, Finset.mul_sum, Finset.sum_smul, ← mul_assoc]
  have : Ladder := inferInstance
  have he := fun i j => ((diagonal_symbol (c := c)).eval i).eval j
  have hg := fun i => (diagonal_grad (c := c)).eval i
  have hd : Diagonal c 0 (fun _ _ => Complex.I) := .const fun _ _ => K.const_bd _
  refine .diag (.sub (.add ?_ ?_) ?_) hd (zero_add 1.1).le
  · exact .sum _ fun i => .sum _ fun j =>
      .pair (he i j).twice (hg j) (.jet [i] k le_rfl) (by norm_num)
  · exact .sum _ fun i => .sum _ fun j =>
      .pair (he i j) ((hg j).pd i) (.jet [] k (b := 0) (by simp)) (by price)
  · exact .sum _ fun i => .sum _ fun j =>
      .pair (hg i) (low_diag i k j) (.jet [] j (b := 0) (by simp)) (by price)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell
