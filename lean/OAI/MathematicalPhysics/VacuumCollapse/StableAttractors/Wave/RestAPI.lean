module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.QSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.RestPoly -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsRem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsPara -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionGenerator -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Mode -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- internal

/-!
# Paralinearization remainder estimates

Results mainly at end of file: `QSym.Nice` API. The rest has enhanced
regularity (see `Gain`); realizes its formal derivative there; has
polynomial growth bounds at all derivative orders. `split`: also
tame estimates, separating out a piece controlled by the environment.
See `Wave.Rest` for details.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

open Torus Set
open scoped ContDiff Accelerate FastAdditive

section ModeAPI
variable {ι : Type} [Fintype ι]

/-- When the para-generator samples within `d`, the acceleration there
only depends on coefficients and wave there. -/
public theorem Mode.acc_local {c : ConeCover 3} (b : ℕ) {d : Set (X 3)} (hc : c.Samples d d)
    {a a' : X 3 → Coeff ι} (ha : Has 5 a) (ha' : Has 5 a') (he : EqOn a a' (cell d))
    {s : ℝ} {y y' : State ι} (hy : (Y ι).Has s y) (hy' : (Y ι).Has s y')
    (hy_eq : y.EqIn y' d) (i : ι) :
    EqIn ((Mode.para c b).acc a y i) ((Mode.para c b).acc a' y' i) d := /-impl-/ by
  -- Make the coefficients into linear equations by constant extension in time.
  exact (LinearEq.local_gen (a := a ∘ X.tail) (b := a' ∘ X.tail) (t := 0) (r := 0)
    (m := Mode.para c b) (by simp) ha ha' he hy hy' hy_eq hc).2 i

/-- The generator acceleration preserves reality. -/
public theorem Mode.bar_acc (m : Mode) (a : X 3 → Coeff ι) (y : State ι) :
    (Acc ι).bar (m.acc a y) = m.acc a ((Y ι).bar y) := /-impl-/ by
  exact congrArg Prod.snd (LinearEq.bar_gen (a := a ∘ X.tail) (t := 0) (m := m) (x := y))

-- begin internal

namespace Rest

/-! Rewrite the generator in slot coordinates. -/

def lift (y : State ι) (s : Slot ι) : D 3 :=
  match s with
  | (.inl k, i) => y.jet k i
  | (.inr (j, k), i) =>
    Fin.cases (dp j (y.2 i)) (fun l => dp j (dp l (y.1 i))) k

theorem fcr_partial {u : X 3 → ι → ℝ} {l : ℝ} (hl : 3 ≤ l) (hu : Has l u)
    (j : Fin 3) (i : ι) :
    fcr (fun x => pd j u x i) = dp j (fcr (fun x => u x i)) := by
  apply fcr_pd_probe hu.per _ j (.proj i)
  simpa using hu.contDiff (k := 1) (by push_cast; linarith only [hl])

theorem fcr_slots {y : State ι} (hy : (Y ι).Has 5 y) (s : Slot ι) :
    fcr (fun x => y.phys.slots x s) = lift ((Y ι).re y) s := by
  obtain ⟨h1, h2⟩ := State.phys_has hy (by norm_num)
  rw [← State.realState_phys hy (by norm_num)]
  rcases s with ⟨k | ⟨j, k⟩, i⟩
  · cases k with
    | none => rfl
    | some j =>
      cases j using Fin.cases
      · rfl
      · exact fcr_partial (by norm_num) h1 _ i
  · cases k using Fin.cases with
    | zero => exact fcr_partial (by norm_num) h2 j i
    | succ l =>
      exact (fcr_partial (by norm_num) (h1.pd (by norm_num) l) j i).trans
        (congrArg (dp j) (fcr_partial (by norm_num) h1 l i))

theorem m_scale (m : Mode) (r : ℝ) (u : X 3 → ℝ) (v : D 3) :
    m.mul (fcr (fun x => r * u x)) v = (r : ℂ) • m.mul (fcr u) v := by
  change m.mul (fcr (r • u)) v = _
  rw [fcr_smul_real, ← Complex.coe_smul]
  cases m
  · exact smul_mulD ..
  · exact para_smul_left ..

theorem m_zero (m : Mode) (v : D 3) :
    m.mul (fcr (fun _ => 0)) v = 0 := by
  simpa using m_scale m 0 (fun _ => 0) v

theorem acc_lift [DecidableEq ι] (m : Mode) (a : X 3 → Coeff ι) (y : State ι) (i : ι) :
    m.acc a y i =
      ∑ s : Slot ι, m.mul (fcr (fun x => Coeff.slope i s (a x))) (lift y s) := by
  rw [Mode.acc, Fintype.sum_prod_type, Fintype.sum_sum_type]
  refine (add_comm _ _).trans (congrArg₂ (· + ·) rfl ?_)
  rw [Fintype.sum_prod_type, add_comm, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- For second-order slots, the slope is diagonal.
  have hg (k : Fin 4) :
      (∑ p, m.mul (fcr (fun x => Coeff.slope i (.inr (j, k), p) (a x))) (lift y (.inr (j, k), p))) =
      m.mul (fcr (fun x => Coeff.slope i (.inr (j, k), i) (a x))) (lift y (.inr (j, k), i)) := by
    refine Fintype.sum_eq_single i fun p hp => ?_
    simp only [Coeff.slope, ite_eq_right hp, m_zero]
  simp_rw [hg]
  rw [Fin.sum_univ_succ (n := 3)]
  simp only [lift, Coeff.slope, ite_true, Fin.cases_zero, Fin.cases_succ, m_scale,
    Complex.ofReal_ofNat]

theorem acc_slots [DecidableEq ι] (m : Mode) (a : X 3 → Coeff ι) {y : State ι}
    (hy : (Y ι).Has 5 y) (i : ι) :
    m.acc a ((Y ι).re y) i =
      ∑ s : Slot ι, m.mul (fcr (fun x => Coeff.slope i s (a x)))
        (fcr (fun x => y.phys.slots x s)) := by
  simp only [acc_lift, fcr_slots hy]

end Rest

-- end internal

/-- Physical-space interpretation of the raw acceleration (on the real part). -/
public theorem Mode.raw_acc {a : X 3 → Coeff ι} (ha : Has 5 a)
    {y : State ι} (hy : (Y ι).Has 5 y) :
    Mode.raw.acc a ((Y ι).re y) = fcrPi (fun x => (a x).rhs (y.phys.slots x)) := /-impl-/ by
  classical
  funext i
  have cc (s) : Continuous (fun x => (Coeff.slope i s (a x) : ℂ)) :=
    Complex.continuous_ofReal.comp ((Coeff.continuous_slope i s).comp ha.cont)
  have cs : Continuous y.phys.slots :=
    (Y.slots (by norm_num) le_rfl ⟨y, hy⟩).has.cont
  have cp (s) : Continuous (fun x => (y.phys.slots x s : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_apply s).comp cs)
  rw [Rest.acc_slots _ _ hy]
  simp only [fcrPi, Coeff.rhs_sum, fcr, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [fc_sum]
  · exact Finset.sum_congr rfl fun s _ =>
      (fc_mul (memLp_μ (cc s) _) (memLp_μ (cp s) _)).symm
  · exact fun s _ => integrable_μ ((cc s).mul (cp s))

end ModeAPI

-- begin internal

section Proof

variable {G : Gauge} {K : Scale}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace GPoly
variable {f : E → F}

theorem smooth_nat (hf : GPoly f) (i : ℕ) : ContDiff ℝ i f :=
  contDiff_infty.mp hf.smooth i

theorem dom (hf : GPoly f) {x : ℋ E} (hx : G.Dom x 1) : G.Dom (f x) 1 := by
  obtain ⟨d, hd⟩ := hf.jet 0
  simp only [norm_iteratedFDeriv_zero] at hd
  have hp : G.Dom ((d+‖x‖)^d) 1 := by
    simpa using ((Gauge.Dom.const (d : ℝ)).add hx.norm).pow d
  exact hp.mono_left (Ev.all ((hd _).trans (le_abs_self _)))

theorem fiber (hf : GPoly f) (m : ℕ) :
    ∃ d : ℕ, ∀ R : ℝ, FiberBd (d := 3) m (fun z => f z.2) R ((d+R)^d) := by
  have hg : GPoly (fun z : X 3 × E => f z.2) := hf.comp GPoly.id.snd
  obtain ⟨d, hd⟩ := hg.jet_up_to m
  refine ⟨d, fun R => ⟨fun _ _ _ => rfl, hg.smooth_nat m, ?_⟩⟩
  rintro i hi ⟨x, y⟩ (hy : ‖y‖ ≤ R)
  -- Shift away the basepoint to use polynomial growth on (0,y).
  rw [show (x, y) = (x, 0) + (0, y) by simp, ← iteratedFDeriv_comp_add_left]
  simp only [Prod.snd_add, zero_add]
  refine (hd i hi (0, y)).trans ?_
  rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  gcongr

/-- Lift GPoly to postcomposition on fields. -/
theorem post [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {s : ℝ} (hf : GPoly f) (hs : (↑(3 : ℕ) : ℝ) / 2 < s) :
    GPoly (Fld.post (d := 3) (s := s) f) := by
  intro K u hu v hv i _
  constructor
  · exact Ev.all ((Fld.cAt_post_top hs (fun _ => hf.smooth.contDiffAt)).of_le
      (by exact_mod_cast (show (i : ℕ∞) ≤ ⊤ from le_top)))
  · obtain ⟨m, hm⟩ := exists_nat_gt (s+i+2)
    obtain ⟨N, C, _, h⟩ := Fld.norm_iteratedFDeriv_postX (E := E) (F := F) 3 s hs m i hm
    obtain ⟨d, hd⟩ := hf.fiber m
    have c z := (K.const_bd (z : ℝ)).modt
    have mv := (hu.transfer hv).norm
    have mu := (c 1).add ((c (embedCost 3 0 s)).mul mv)
    have h₁ := (c C).mul (((c d).add ((c C).mul mu)).pow d)
    apply ((h₁.mul (mu.pow N)).mul ((c 1).add mv)).mono_norm
    let g (z : X 3 × E) := f z.2
    exact Ev.all (h (f := g) v (hd _) (v.norm_apply_le hs))

end GPoly

namespace Rest
variable {r s t : ℝ}

abbrev A := ConeCover 3
abbrev S := (tor 3).Space
abbrev Hi (s : ℝ) := (↑(3 : ℕ) : ℝ) / 2 < s

/-! The paraproduct as a bilinear map. -/

def br (hr : Hi r) (s : ℝ) (c : A) (b : ℕ) : S r →L[ℝ] S s →L[ℝ] S s := by
  have h := (bd_para_sob 3 r s hr).choose_spec.choose_spec.2 c b
  let f (x : S r) (y : S s) : S s := ⟨_, (h x.bd y.bd).has⟩
  let L := LinearMap.mk₂ ℝ f
    (fun x y z => HScale.Space.ext
      (para_add_left _ _ x.property.slow y.property.slow z.property.slow))
    (fun a x y => HScale.Space.ext
      (para_smul_left c b (a : ℂ) x.val y.val))
    (fun x y z => HScale.Space.ext
      (para_add_right _ _ x.property.slow y.property.slow z.property.slow))
    (fun a x y => HScale.Space.ext
      (para_smul_right c b (a : ℂ) x.val y.val))
  exact L.mkContinuous₂ _ fun x y => (h x.bd y.bd).norm_le

theorem norm_br (hr : Hi r) (s : ℝ) : ∃ N : ℕ, ∃ C : ℝ, ∀ c b,
    ‖br hr s c b‖ ≤ |C*(c.cost N * 2^b)^N| := by
  obtain ⟨N, C, _, h⟩ := bd_para_sob 3 r s hr
  refine ⟨N, C, fun c b => ContinuousLinearMap.opNorm_le_bound₂ _ (abs_nonneg _) fun x y =>
    (h c b x.bd y.bd).norm_le.trans ?_⟩
  gcongr
  exact le_abs_self _

def CostD (G : Gauge) (c : ℋ A) (b : ℋ ℕ) : Prop :=
  ∀ i, G.Dom (c.cost i * 2^b) 1

def CostM (K : Scale) (c : ℋ A) (b : ℋ ℕ) : Prop :=
  ∀ i, K.Modt (c.cost i * 2^b)

variable {c : ℋ A} {b : ℋ ℕ}

theorem CostD.br_dom (h : CostD G c b) (hr : Hi r) (s : ℝ) :
    G.Dom (br hr s c b) 1 := by
  obtain ⟨N, C, hb⟩ := norm_br hr s
  have hc : G.Dom ((c.cost N * 2^b)^N) 1 := by
    simpa using (h N).pow N
  exact (hc.const_mul C).mono_left (Ev.all (hb c b))

theorem CostM.br_modt (h : CostM K c b) (hr : Hi r) (s : ℝ) :
    K.Modt (br hr s c b) := by
  obtain ⟨N, C, hb⟩ := norm_br hr s
  exact ((K.const_bd C).modt.mul ((h N).pow N)).mono_left (Ev.all (hb c b))

/-! Smoothness, polynomial estimates and tame estimate for the full
paralinearization remainder with polynomially growing scalar nonlinearity. -/

variable {σ : Type} [Fintype σ]

/-- Cost only low norms at `r`, accept high norms at `s` linearly to output at `t`. -/
structure Levels (r s t : ℝ) : Prop where
  low : 5 ≤ r
  order : r ≤ s
  gain : t ≤ s + 0.8*r - 3

variable (H : Levels r s t) {f : (σ → ℝ) → ℝ} (hf : GPoly f)
include H

theorem Levels.gap : ∃ m : ℕ, (↑(3 : ℕ) : ℝ) / 2 + m < r ∧ t ≤ s + 0.8*m := by
  rcases H with ⟨hl, _, hg⟩
  refine ⟨⌊r-2⌋₊, ?_, ?_⟩
  · push_cast
    linarith [Nat.floor_le (show 0 ≤ r-2 by linarith)]
  · linarith [Nat.lt_floor_add_one (r-2)]

abbrev full (f : (σ → ℝ) → ℝ) (s t : ℝ) (c : A) (b : ℕ) : (σ → S s) → S t :=
  parRemMap c b (fun z => f z.2) t

include hf

theorem val_full (c : A) (b : ℕ) (u : σ → S s) :
    (full f s t c b u).val = parRem c b (fun z => f z.2) (fun i => (u i).val) := by
  obtain ⟨m, hm, ht⟩ := H.gap
  obtain ⟨n, hn⟩ := exists_nat_gt (s+0.8*m+1)
  exact val_parRemMap c b (hm.trans_le H.order) ht hn (fun _ _ _ => rfl)
    ((hf.smooth_nat n).comp contDiff_snd) u

/-- Tame bound for all derivatives: linear in the high norm (`v` = `u` at low level). -/
theorem bound_full (i : ℕ) : ∃ N d : ℕ, ∃ C D : ℝ, ∀ c b (u : σ → S s) (v : σ → S r),
    (∀ j, (u j).val = (v j).val) →
    ‖iteratedFDeriv ℝ i (full f s t c b) u‖ ≤
      C * (d+C*(1+D*‖v‖))^d * (c.cost N * 2^b * (1+D*‖v‖))^N * (1+‖u‖) := by
  obtain ⟨m, hm, ht⟩ := H.gap
  obtain ⟨n, hn⟩ := exists_nat_gt (s+0.8*m+i+4)
  obtain ⟨N, C, _, hc⟩ := norm_iteratedFDeriv_parRemMap (ι := σ) 3 m s (hm.trans_le H.order) n i hn
  obtain ⟨D, hD, hb⟩ := cBdD_of_bd 3 m (by rwa [add_comm])
  obtain ⟨d, hd⟩ := hf.fiber n
  refine ⟨N, d, C, D, fun c b u v he => hc c b u t ht (hd _) (by positivity) fun j => ?_⟩
  rw [he]
  exact hb ((v j).bd.mono (norm_le_pi_norm v j))

omit H
theorem poly_full (H : Levels s s t) (hc : CostM K c b) {u : ℋ (σ → S s)} (hu : K.Modt u) :
    K.PolyAt ⊤ (full f s t c b) u := by
  intro v hv i _
  constructor
  · obtain ⟨m, hm, ht⟩ := H.gap
    obtain ⟨n, hn⟩ := exists_nat_gt (s+0.8*m+i+4)
    exact Ev.all (contDiff_parRemMap c b hm ht hn (fun _ _ _ => rfl)
      ((hf.smooth_nat n).comp contDiff_snd)).contDiffAt
  · obtain ⟨N, d, C, D, h⟩ := bound_full H hf i
    have p z := (K.const_bd (z : ℝ)).modt
    have mv := (hu.transfer hv).norm
    have mu := (p 1).add ((p D).mul mv)
    have h₁ := (p C).mul (((p d).add ((p C).mul mu)).pow d)
    have h₂ := ((hc N).mul mu).pow N
    exact ((h₁.mul h₂).mul ((p 1).add mv)).mono_norm (Ev.all (h c b v v (fun _ => rfl)))

include H
theorem tame_full (hc : CostD G c b) {u : ℋ (σ → S s)} {v : ℋ (σ → S r)} {W : ℋ ℝ}
    (hW : G.Dom (1 : ℋ ℝ) W) (hu : G.Dom u W) (hv : G.Dom v 1)
    (he : Ev (∀ j, (u j).val = (v j).val)) :
    G.Dom (full f s t c b u) W := by
  obtain ⟨N, d, C, D, h⟩ := bound_full H hf 0
  simp only [norm_iteratedFDeriv_zero] at h
  have pd := Gauge.Dom.const (G := G) (d : ℝ)
  have pv := Gauge.Dom.refl.add (hv.norm.const_mul D)
  have h₁ := (pd.add (pv.const_mul C)).pow d
  have h₂ := ((hc N).mul pv).pow N
  simp only [mul_one, one_pow] at h₁ h₂
  have hd := ((h₁.const_mul C).mul h₂).mul (hW.add hu.norm)
  simp only [one_mul] at hd
  exact hd.mono_left (he.mono fun he => (h c b u v he).trans (le_abs_self _))

end Rest

namespace Rest

/-! The total field combines the environment with all state slots.
Choose fixed linear coordinates in the environment so that the field
is indexed by a finite family of keys. A slot derivative along one key
is exactly an entry `slope` in the linearized operator. -/

variable {ι P : Type} [Fintype ι] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P]
variable {h l r s t : ℝ}

abbrev Z (ι P : Type) := P × (Slot ι → ℝ)
variable (P) in abbrev J := Fin (Module.finrank ℝ P)
variable (ι P) in abbrev Key := J P ⊕ Slot ι

def frame : P ≃L[ℝ] (J P → ℝ) := (Module.finBasis ℝ P).equivFun.toContinuousLinearEquiv

def coord (j : J P) : P →L[ℝ] ℝ :=
  ContinuousLinearMap.proj j ∘L frame.toContinuousLinearMap

def encode (k : Key ι P) : Z ι P →L[ℝ] ℝ :=
  match k with
  | .inl j => coord j ∘L .fst ..
  | .inr s => ContinuousLinearMap.proj s ∘L .snd ..

def decode : (Key ι P → ℝ) →L[ℝ] Z ι P :=
  (frame.symm.toContinuousLinearMap ∘L .pi (fun j => .proj (.inl j))).prod
    (.pi (fun s => .proj (.inr s)))

omit [Fintype ι] in
theorem decode_encode (z : Z ι P) : decode (fun k => encode k z) = z :=
  Prod.ext (frame.symm_apply_apply z.1) rfl

-- Defining eKey for abstract σ fixes the same DecidableEq as in vert.

def eKey {σ : Type} (k : σ) : σ → ℝ := by
  classical
  exact Pi.single k 1

theorem vert_eq {σ : Type} [Fintype σ] (k : σ)
    (f : X 3 × (σ → ℝ) → ℝ) (x) :
    vert k f x = fderiv ℝ f x (0, eKey k) := by
  simp only [vert, pd, axis_inr, axis_pi, eKey]

def key (k : Key ι P) : Z ι P := decode (eKey k)

omit [Fintype ι] in
theorem slot_key [DecidableEq ι] (s : Slot ι) :
    key (P := P) (.inr s) = (0, Pi.single s 1) := by
  apply Prod.ext
  · change (frame (P := P)).symm (fun j => eKey (σ := Key ι P) (.inr s) (.inl j)) = 0
    rw [map_eq_zero_iff _ frame.symm.injective]
    funext j
    simp [eKey]
  · funext t
    change eKey (σ := Key ι P) (.inr s) (.inr t) = (Pi.single s 1 : Slot ι → ℝ) t
    simp [eKey, Pi.single_apply]

variable (Q : QSym ι P)

def valSym (i : ι) (v : Key ι P → ℝ) : ℝ :=
  Function.uncurry Q.rhs (decode v) i

def derivSym (i : ι) (k : Key ι P) (z : Z ι P) : ℝ :=
  fderiv ℝ (Function.uncurry Q.rhs) z (key k) i

variable {Q} (hQ : Q.Nice)
include hQ

theorem val_poly (i : ι) : GPoly (valSym Q i) := by
  unfold valSym
  have hc := GPoly.clm (decode (ι := ι) (P := P))
  exact (hQ.poly_rhs.comp hc).apply i

theorem deriv_poly (i : ι) (k : Key ι P) : GPoly (derivSym Q i k) :=
  (hQ.poly_rhs.fderiv.clm_apply (.const _)).apply i

theorem vert_val (i : ι) (k : Key ι P) (x : X 3 × (Key ι P → ℝ)) :
    vert k (fun x => valSym Q i x.2) x = derivSym Q i k (decode x.2) := by
  let A := decode (ι := ι) (P := P) ∘L ContinuousLinearMap.snd ℝ (X 3) _
  have d := (hQ.poly_rhs.smooth.differentiable (by simp) (A x)).hasFDerivAt.comp x A.hasFDerivAt
  let L : (ι → ℝ) →L[ℝ] ℝ := .proj i
  rw [vert_eq]
  exact DFunLike.congr_fun (L.hasFDerivAt.comp x d).fderiv _

theorem deriv_slot [DecidableEq ι] (i : ι) (s : Slot ι) (z : Z ι P) :
    derivSym Q i (.inr s) z = Coeff.slope i s (Q.coeff z.1 z.2) := by
  rcases z with ⟨p, u⟩
  rw [derivSym, slot_key, hQ.diff_rhs, Coeff.rhs_single]

omit hQ

-- Fourier transformation of the full field

def analysis : Fld 3 s (Z ι P) →L[ℝ] (Key ι P → S s) :=
  ContinuousLinearMap.pi fun k => fcrCLM ∘L Fld.map (encode k)

theorem val_analysis (z : Fld 3 s (Z ι P)) (k : Key ι P) :
    (analysis z k).val = fcr (fun x => encode k (z x)) := by
  simp [analysis]

theorem syn_analysis (hs : Hi s) (z : Fld 3 s (Z ι P)) (x : X 3) :
    decode (fun k => synr (analysis z k).val x) = z x := by
  refine (congrArg decode (funext fun k => ?_)).trans (decode_encode _)
  rw [val_analysis]
  have h := (Fld.map (encode k) z).has.synr_fcr hs
  rw [Fld.val_map] at h
  exact congrFun h x

theorem real_fcr (u : X 3 → ℝ) : realD (fcr u) = fcr u := by
  rw [realD, conjD_fcr, ← two_smul ℂ, smul_smul]
  norm_num

/-! Main decomposition. Two terms:

* fast: paralinearization remainder for the total field;
* slow: paraproduct terms where the high frequency is in the environment.
-/

def assemble : (ι → S s) →L[ℝ] (Acc ι).Space s :=
  ((tor 3).piMk s).restrictScalars ℝ

variable (Q) in
def fast (t : ℝ) (c : A) (b : ℕ) (z : Fld 3 s (Z ι P)) : (Acc ι).Space t :=
  assemble fun i => full (valSym Q i) s t c b (analysis z)

def env (j : J P) : Fld 3 h P →L[ℝ] S h :=
  fcrCLM ∘L Fld.map (coord j)

variable (Q) in
def sens (i : ι) (j : J P) (z : Fld 3 r (Z ι P)) : S r :=
  fcrCLM (Fld.post (derivSym Q i (.inl j)) z)

variable (Q) in
def slow (hr : Hi r) (c : A) (b : ℕ) (z : Fld 3 r (Z ι P)) (e : Fld 3 h P) :
    (Acc ι).Space h :=
  assemble fun i => ∑ j, br hr h c b (sens Q i j z) (env j e)

include hQ

theorem val_sens (hr : Hi r) (i : ι) (j : J P) (z : Fld 3 r (Z ι P)) :
    (sens Q i j z).val = fcr (fun x => derivSym Q i (.inl j) (z x)) := by
  have hp : 0 < r := lt_trans (by positivity) hr
  rw [sens, val_fcrCLM, Fld.val_post (z.has.post_top hp
    (fun _ => (deriv_poly hQ i _).smooth.contDiffAt))]
  rfl

omit hQ in
theorem val_asm (u : ι → S s) (i : ι) : (assemble u).val i = (u i).val := rfl

omit hQ in
theorem val_br (hr : Hi r) (c : A) (b : ℕ) (u : S r) (v : S s) :
    (br hr s c b u v).val = para c b u.val v.val := rfl

theorem val_slow (hr : Hi r) (c : A) (b : ℕ)
    (z : Fld 3 r (Z ι P)) (e : Fld 3 h P) (i : ι) :
    (slow Q hr c b z e).val i =
      ∑ j, para c b (fcr (fun x => derivSym Q i (.inl j) (z x)))
        (fcr (fun x => coord j (e x))) := by
  simp only [slow, val_asm, HScale.Space.val_sum, val_br, val_sens hQ hr,
    env, ContinuousLinearMap.comp_apply, val_fcrCLM, Fld.val_map]

omit hQ in
theorem Levels.hi (H : Levels r s t) : Hi r := lt_of_lt_of_le (by norm_num) H.low

theorem val_fast (H : Levels r s t) (c : A) (b : ℕ)
    (z : Fld 3 s (Z ι P)) (i : ι) :
    (fast Q t c b z).val i =
      fcr (fun x => Function.uncurry Q.rhs (z x) i) -
        ∑ k, para c b (fcr (fun x => derivSym Q i k (z x)))
          (fcr (fun x => encode k (z x))) := by
  have hs : Hi s := H.hi.trans_le H.order
  rw [fast, val_asm, val_full H (val_poly hQ i), parRem]
  simp only [compD, vert_val hQ]
  simp only [valSym, syn_analysis hs]
  simp only [val_analysis, real_fcr]

/-- The main identity: rest at the original input = fast + slow.
Here `z` pairs environment with wave jets; `v` is the same at low level. -/
theorem decomp (H : Levels r s t) (c : A) (b : ℕ) (e : Fld 3 h P) {y : State ι}
    (hy : (Y ι).Has 5 y)
    (z : Fld 3 s (Z ι P)) (hz : z.val = fun x => (e x, y.phys.slots x))
    (v : Fld 3 r (Z ι P)) (hv : v.val = z.val) :
    Q.rest c b e.val y =
      (fast Q t c b z).val + (slow Q H.hi c b v e).val := by
  classical
  funext i
  rw [Pi.add_apply, val_slow hQ, val_fast hQ H, Fintype.sum_sum_type]
  simp only [hv, hz, deriv_slot hQ]
  rw [QSym.rest, Pi.sub_apply, acc_slots _ _ hy]
  rw [sub_add_eq_sub_sub_swap]
  exact (sub_add_cancel _ _).symm

theorem sens_poly (hr : Hi r) (i : ι) (j : J P) : GPoly (sens (r := r) Q i j) :=
  (GPoly.clm fcrCLM).comp ((deriv_poly hQ i _).post hr)

variable {c : ℋ A} {b : ℋ ℕ} {W : ℋ ℝ}

theorem fast_poly (H : Levels s s t) (hc : CostM K c b)
    {z : ℋ (Fld 3 s (Z ι P))} (hz : K.Modt z) :
    K.PolyAt ⊤ (fast Q t c b) z := by
  have ha := GPoly.clm analysis K hz
  unfold fast
  refine .clm (.pi fun i => ?_) (K.const_bd (assemble (ι := ι))).modt
  exact ha.thenPost (poly_full (val_poly hQ i) H hc ha.val) le_top

theorem slow_poly (hr : Hi r) (hc : CostM K c b)
    {z : ℋ (Fld 3 r (Z ι P) × Fld 3 h P)} (hz : K.Modt z) :
    K.PolyAt ⊤ (fun x => slow Q hr c b x.1 x.2) z := by
  have hp := GPoly.id K hz
  have ha i j := hp.fst.thenPost (sens_poly hQ hr i j K hz.fst) le_top
  have he j := hp.snd.clm (K.const_bd (env j)).modt
  unfold slow
  refine .clm (.pi fun i => ?_) (K.const_bd (assemble (ι := ι))).modt
  refine .sum _ fun j _ => ?_
  exact ((ha i j).clm (hc.br_modt hr h)).clm_apply (he j)

theorem fast_dom (H : Levels r s t) (hc : CostD G c b)
    {z : ℋ (Fld 3 s (Z ι P))} {v : ℋ (Fld 3 r (Z ι P))}
    (hW : G.Dom (1 : ℋ ℝ) W) (hz : G.Dom z W) (hv : G.Dom v 1)
    (he : Ev (v.val = z.val)) :
    G.Dom (fast Q t c b z) W := by
  have ha : Ev (∀ j, (analysis z j).val = (analysis v j).val) := by
    evt [he]
    simp only [val_analysis, he, implies_true]
  unfold fast
  refine .clm (.pi fun i => ?_) assemble
  exact tame_full H (val_poly hQ i) hc hW (hz.clm analysis) (hv.clm analysis) ha

theorem slow_dom (hr : Hi r) (hc : CostD G c b)
    {z : ℋ (Fld 3 r (Z ι P))} {e : ℋ (Fld 3 h P)} (hz : G.Dom z 1) (he : G.Dom e W) :
    G.Dom (slow Q hr c b z e) W := by
  unfold slow
  refine .clm (.pi fun i => ?_) assemble
  refine .sum _ fun j _ => ?_
  simpa only [one_mul] using ((hc.br_dom hr h).eval ((sens_poly hQ hr i j).dom hz)).eval
    (he.clm (env j))

end Rest

namespace QSym
open Rest

variable {ι P : Type} [Fintype ι] [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {h l s t : ℝ}

/-! Lift a formula in environment and wave slots to an operation
on the original input by gathering all these components (clm)
then postcomposing. Used for actMap and linMap. -/

namespace Level
variable (L : Level h l s)
include L

theorem hi : Hi s := lt_of_lt_of_le (by norm_num) L.low

theorem wave5 : 5 ≤ l := by linarith [L.low, L.wave]

def gather : Input ι P h l →L[ℝ] Fld 3 s (Rest.Z ι P) :=
  Fld.pair ∘L (Fld.lower L.env).prodMap (Y.slots (by linarith [L.wave5]) L.wave)

theorem val_gather (u : Input ι P h l) :
    (L.gather u).val = fun x => (u.1 x, u.2.val.phys.slots x) := rfl

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ F] {f : Rest.Z ι P → F} (hf : GPoly f)
include hf

theorem lifted : GPoly (fun u => Fld.post f (L.gather u)) :=
  (hf.post L.hi).comp (.clm L.gather)

theorem lifted_has {e y} (he : Has h e) (hy : (Y ι).Has l y) :
    Has s (fun x => f (e x, y.phys.slots x)) := by
  let u : Input ι P h l := (⟨e, he⟩, ⟨y, hy⟩)
  exact (L.gather u).has.post_top (by linarith [L.low]) (fun _ => hf.smooth.contDiffAt)

theorem lifted_deriv (u v : Input ι P h l) :
    (fderiv ℝ (fun u => Fld.post f (L.gather u)) u v).val =
      fun x => fderiv ℝ f (L.gather u x) (L.gather v x) := by
  have d := (hf.post L.hi).smooth.differentiable (by simp) (L.gather u)
  have hd := DFunLike.congr_fun (d.hasFDerivAt.comp u L.gather.hasFDerivAt).fderiv v
  exact (congrArg Fld.val hd).trans (funext fun x =>
    Fld.fderiv_post L.hi (fun _ => hf.smooth.contDiffAt) _ _)

end Level

variable [FiniteDimensional ℝ P]
namespace Gain
variable (L : Gain h l s t) {Q : QSym ι P}

include L
theorem levels : Levels s s t := ⟨L.low, le_rfl, by linarith [L.smoothing]⟩

/-- Construction of rest by decomposition; compared below to restMap. -/
def splitMap (Q : QSym ι P) (c : A) (b : ℕ) (u : Input ι P h l) : (Acc ι).Space t :=
  fast Q t c b (L.gather u) + (Acc ι).incl L.high (slow Q L.hi c b (L.gather u) u.1)

theorem val_splitMap (hQ : Q.Nice) (c : A) (b : ℕ) (u : Input ι P h l) :
    (L.splitMap Q c b u).val = Q.rest c b u.1.val u.2.val :=
  (decomp hQ L.levels c b u.1 (u.2.property.lower L.wave5)
    (L.gather u) (L.val_gather _) _ rfl).symm

theorem poly_splitMap (hQ : Q.Nice) {c : ℋ A} {b : ℋ ℕ} (hc : CostM K c b)
    {u : ℋ (Input ι P h l)} (hu : K.Modt u) :
    K.PolyAt ⊤ (L.splitMap Q c b) u := by
  have p := GPoly.clm L.gather K hu
  have a := p.thenPost (fast_poly hQ L.levels hc p.val) le_top
  have p' := p.prodMk (GPoly.id K hu).fst
  have d := p'.thenPost (slow_poly hQ L.hi hc p'.val) le_top
  have down := d.clm (K.const_bd (((Acc ι).incl L.high).restrictScalars ℝ)).modt
  exact a.add down

end Gain

omit [FiniteDimensional ℝ P] in
theorem dom_bundle {W : ℋ ℝ} {e : ℋ (X 3 → P)} (he : Ev (Has h e))
    (he' : G.Dom (hnorm h e) W) : G.Dom (Fld.bundle h e) W :=
  .of_norm (he'.congr (he.mono fun he => by rw [Fld.norm_def, Fld.val_bundle he]))

omit [FiniteDimensional ℝ P] in
theorem dom_gather {W : ℋ ℝ} (hs : 5 ≤ s) {e : ℋ (X 3 → P)} {y : ℋ (State ι)}
    (he : Ev (Has s e)) (hy : Ev ((Y ι).Has (s+2) y))
    (he' : G.Dom (hnorm s e) W) (hy' : G.Dom ((Y ι).norm (s+2) y) W) :
    ∃ z : ℋ (Fld 3 s (Rest.Z ι P)), Ev (z.val = fun x => (e x, y.phys.slots x)) ∧ G.Dom z W := by
  have hp : G.Dom ((Y ι).pack (s+2) y) W :=
    .of_norm (hy'.congr (hy.mono fun hy => congrArg _ hy.pack_val.symm))
  have L : Level s (s+2) s := ⟨hs, le_rfl, by linarith⟩
  refine ⟨_, ?_, ((dom_bundle he he').prodMk hp).clm L.gather⟩
  evt [he, hy]
  simp only [L.val_gather, Fld.val_bundle he, hy.pack_val]

end QSym

end Proof

-- end internal

section
variable {ι P : Type} [Fintype ι]

namespace QSym

/-! ## API

First `ofCoeff`: the linear example where the environment is just
the coefficient tuple. -/

public theorem rhs_ofCoeff (a : Coeff ι) (u : Slot ι → ℝ) : (ofCoeff ι).rhs a u = a.rhs u := rfl

public theorem nice_ofCoeff (ι : Type) [Fintype ι] : (ofCoeff ι).Nice := /-impl-/ by
  refine nice_of_poly GPoly.id.fst.fst (.pi fun i => ?_)
  simp only [ofCoeff, Coeff.lower, smul_eq_mul]
  refine .sum fun k => .sum fun j => ?_
  exact .mul (((GPoly.id.fst.snd.apply k).apply i).apply j) ((GPoly.id.snd.apply k).apply j)

/-- Linearizing this example recovers the input coefficients, not just their action. -/
public theorem coeff_ofCoeff (a : Coeff ι) (u : Slot ι → ℝ) :
    (ofCoeff ι).coeff a u = a := /-impl-/ by
  classical
  refine Prod.ext rfl ?_
  funext k i j
  let s : Slot ι := (.inl k, j)
  have h := (((nice_ofCoeff ι).reg a (Slot.lower u none)).of_le le_top).fderiv_rhs
    (Pi.single s 1)
  let L := (a.linear_rhs.mk' _).toContinuousLinearMap
  change fderiv ℝ L u _ = _ at h
  rw [L.fderiv] at h
  exact (Coeff.rhs_single _ s i).symm.trans ((congrFun h.symm i).trans (a.rhs_single s i))

/-! Reality of the rest (and its formal derivative). -/

public theorem bar_rest (Q : QSym ι P) (c : ConeCover 3) (b : ℕ) (e : X 3 → P) (y : State ι) :
    (Acc ι).bar (Q.rest c b e y) = Q.rest c b e y := /-impl-/ by
  unfold rest
  rw [HScale.bar_sub, bar_fcrPi, Mode.bar_acc, HScale.bar_re]

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

public theorem bar_drest (Q : QSym ι P) (c : ConeCover 3) (b : ℕ)
    (e : X 3 → P) (y : State ι) (δe : X 3 → P) (δy : State ι) :
    (Acc ι).bar (Q.drest c b e y δe δy) = Q.drest c b e y δe δy := /-impl-/ by
  simp only [drest, HScale.bar_sub, bar_fcrPi, Mode.bar_acc, HScale.bar_re]

namespace Nice
variable {Q : QSym ι P} (hQ : Q.Nice)
include hQ

/-- Variation with environment frozen: linearized equation's spatial RHS. -/
public theorem dact_zero (e : X 3 → P) (y δy : State ι) (x : X 3) :
    Q.dact e y 0 δy x = (Q.lin e y x).rhs (δy.phys.slots x) := /-impl-/
  hQ.diff_rhs _ _ _

variable [FiniteDimensional ℝ P]
variable {h l s t : ℝ}

/-! Maps at base regularity.

* `has_`: output regularity for raw operations.
* `val_`: correctness of bundled maps.
* `fderiv_`: formal derivative realizes genuine derivative.
* `poly_`: `PolyAt` (at any scale and moderate input).
-/

public theorem has_act (L : Level h l s) {e y} (he : Has h e) (hy : (Y ι).Has l y) :
    Has s (Q.act e y) := /-impl-/
  L.lifted_has hQ.poly_rhs he hy

public theorem has_lin (L : Level h l s) {e y} (he : Has h e) (hy : (Y ι).Has l y) :
    Has s (Q.lin e y) := /-impl-/
  L.lifted_has hQ.poly_coeff he hy

public theorem val_actMap (L : Level h l s) (u : Input ι P h l) :
    (Q.actMap h l s u).val = Q.act u.1.val u.2.val :=
  Fld.val_bundle (hQ.has_act L u.1.has u.2.property)

public theorem val_linMap (L : Level h l s) (u : Input ι P h l) :
    (Q.linMap h l s u).val = Q.lin u.1.val u.2.val :=
  Fld.val_bundle (hQ.has_lin L u.1.has u.2.property)

public theorem smooth_actMap (L : Level h l s) : ContDiff ℝ ∞ (Q.actMap h l s) := /-impl-/
  (L.lifted hQ.poly_rhs).smooth

public theorem fderiv_actMap (L : Level h l s) (u v : Input ι P h l) :
    (fderiv ℝ (Q.actMap h l s) u v).val =
      Q.dact u.1.val u.2.val v.1.val v.2.val := /-impl-/
  L.lifted_deriv hQ.poly_rhs u v

public theorem poly_actMap (L : Level h l s) (K : Scale)
    {u : ℋ (Input ι P h l)} (hu : K.Modt u) :
    K.PolyAt ⊤ (Q.actMap h l s) u := /-impl-/
  L.lifted hQ.poly_rhs K hu

public theorem smooth_linMap (L : Level h l s) : ContDiff ℝ ∞ (Q.linMap h l s) := /-impl-/
  (L.lifted hQ.poly_coeff).smooth

public theorem fderiv_linMap (L : Level h l s) (u v : Input ι P h l) :
    (fderiv ℝ (Q.linMap h l s) u v).val =
      Q.dlin u.1.val u.2.val v.1.val v.2.val := /-impl-/
  L.lifted_deriv hQ.poly_coeff u v

public theorem poly_linMap (L : Level h l s) (K : Scale)
    {u : ℋ (Input ι P h l)} (hu : K.Modt u) :
    K.PolyAt ⊤ (Q.linMap h l s) u := /-impl-/
  L.lifted hQ.poly_coeff K hu

/-! Enhanced regularity for the rest. -/

section
variable (c : ConeCover 3) (b : ℕ)

/-- Gain for the partial pararemainder, up to the level of the environment. -/
public theorem has_rest (L : Gain h l s t) {e y} (he : Has h e) (hy : (Y ι).Has l y) :
    (Acc ι).Has t (Q.rest c b e y) := /-impl-/ by
  let u : Input ι P h l := (⟨e, he⟩, ⟨y, hy⟩)
  exact (L.val_splitMap hQ c b u) ▸ (L.splitMap Q c b u).property

public theorem val_restMap (L : Gain h l s t) (u : Input ι P h l) :
    (Q.restMap c b h l t u).val = Q.rest c b u.1.val u.2.val :=
  (hQ.has_rest c b L u.1.has u.2.property).pack_val

end

/-- Polynomial bounds even as the stencil varies, if its costs stay moderate. -/
public theorem poly_restMap {c : ℋ (ConeCover 3)} {b : ℋ ℕ}
    (L : Gain h l s t) (K : Scale)
    (hc : ∀ n, K.Modt (c.cost n)) (hb : K.Modt ((2 : ℝ)^b))
    {u : ℋ (Input ι P h l)} (hu : K.Modt u) :
    K.PolyAt ⊤ (Q.restMap c b h l t) u := /-impl-/ by
  refine (L.poly_splitMap hQ (fun i => (hc i).mul hb) hu).congr fun v _ => Ev.all ?_
  exact HScale.Space.ext ((L.val_splitMap hQ c b v).trans (hQ.val_restMap c b L v).symm)

section
open Extensions
variable (c : ConeCover 3) (b : ℕ)

/-- Smoothness at the gained level. -/
public theorem smooth_restMap (L : Gain h l s t) :
    ContDiff ℝ ∞ (Q.restMap c b h l t) := /-impl-/ by
  exact GPoly.smooth fun K _ hu => hQ.poly_restMap L K
    (fun i => (K.const_bd (c.cost i)).modt) (K.const_bd _).modt hu

-- begin internal

omit hQ in
private theorem map_curve {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {r : ℝ → E} {v : E} (h : HasDerivAt r v 0) :
    HasDerivAt (fun t => L (r t)) (L v) 0 :=
  L.hasFDerivAt.comp_hasDerivAt _ h

omit hQ in
private theorem probe (i : ι) (k : Torus.Z 3) {r : ℝ → (Acc ι).Space s} {v}
    (h : HasDerivAt r v 0) :
    HasDerivAt (fun t => (r t).val i k) (v.val i k) 0 :=
  map_curve (((Acc ι).coord s (i, k)).restrictScalars ℝ) h

-- end internal

/-- Formal derivative realizes the actual derivative, at the gained level. -/
public theorem fderiv_restMap (L : Gain h l s t) (u v : Input ι P h l) :
    (fderiv ℝ (Q.restMap c b h l t) u v).val =
      Q.drest c b u.1.val u.2.val v.1.val v.2.val := /-impl-/ by
  let L5 : Level h l 5 := ⟨le_rfl, L.low.trans L.env, L.low.trans L.wave⟩
  obtain ⟨_, _, _, ha⟩ := Mode.clm_para ι l
  obtain ⟨A, _, hA⟩ := ha c b
  let y : Input ι P h l →L[ℝ] (Y ι).Space l := (Y ι).reCLM _ ∘L .snd ..
  have bv a x : (A a (y x)).val = (Mode.para c b).acc a.val ((Y ι).re x.2.val) := hA a (y x)

  -- Differentiate the raw identity on a line, probing a Fourier coordinate.
  -- Three terms at three levels: rest at t, act at 5, acceleration at l-2.
  funext i k
  have dr := probe i k (((hQ.smooth_restMap c b L).differentiable (by simp) u).along_line v)
  have df := probe i k (map_curve fcrPiCLM
    (((hQ.smooth_actMap L5).differentiable (by simp) u).along_line v))
  have dl := ((hQ.smooth_linMap L5).differentiable (by simp) u).along_line v
  have da := probe i k ((map_curve A dl).clm_apply (map_curve y (hasDerivAt_affine u v 0)))

  simp only [hQ.val_restMap _ _ L] at dr
  simp only [val_fcrPiCLM, hQ.val_actMap L5, hQ.fderiv_actMap L5] at df
  simp only [HScale.Space.val_add, bv, hQ.val_linMap L5, hQ.fderiv_linMap L5,
    zero_smul, add_zero] at da
  rw [drest, sub_sub]
  exact dr.unique (df.sub da)

end

open Rest -- internal

-- begin internal

omit hQ in
private theorem shares (G : Gauge) {a b : ℋ ℝ} (ha : Ev (0 ≤ a)) (hb : Ev (0 ≤ b)) :
    G.Dom (1 : ℋ ℝ) (1+a+b) ∧ G.Dom a (1+a+b) ∧ G.Dom b (1+a+b) := by
  refine ⟨.of_le ?_, .of_le ?_, .of_le ?_⟩
  all_goals
    evt [ha, hb]
    rw [Real.norm_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

-- end internal

/-- Spatial tame split with polynomial overhead only on low norms and para costs.
First term is a full paralinearization remainder (so using *all* inputs
to the formula). Second term contains paraproducts hitting only e. -/
public theorem split (G : Gauge) {c : ℋ (ConeCover 3)} {b : ℋ ℕ}
    (hc : ∀ n, G.Dom (c.cost n) 1) (hb : G.Dom ((2 : ℝ)^b) 1)
    {r : ℝ} (hr : 5 ≤ r) (hs : r ≤ s) (hh : s ≤ h) (ht : t ≤ s + 0.8*r - 3)
    {e : ℋ (X 3 → P)} {y : ℋ (State ι)}
    (he : Ev (Has h e)) (hy : Ev ((Y ι).Has (s+2) y))
    (hle : G.Dom (hnorm r e) 1) (hly : G.Dom ((Y ι).norm (r+2) y) 1) :
    ∃ a : ℋ ((Acc ι).Space t), ∃ d : ℋ ((Acc ι).Space h),
      Ev (Q.rest c b e y = a.val + d.val) ∧
      G.Dom a (1 + hnorm s e + (Y ι).norm (s+2) y) ∧ G.Dom d (hnorm h e) := /-impl-/ by
  have H : Levels r s t := ⟨hr, hs, ht⟩
  have hc : CostD G c b := fun i => by simpa only [mul_one] using (hc i).mul hb
  -- Both high norms are allowed linearly in the fast bound.
  obtain ⟨one, we, wy⟩ := shares G (Ev.all (hnorm_nonneg s e)) (Ev.all ((Y ι).norm_nonneg (s+2) y))
  obtain ⟨z, ez, hz⟩ := dom_gather (hr.trans hs) (he.mono fun he => he.lower hh)
    hy we wy
  obtain ⟨v, ev, hv⟩ := dom_gather hr (he.mono fun he => he.lower (hs.trans hh))
    (hy.mono fun hy => hy.lower (by linarith only [hs])) hle hly
  have evz : Ev (v.val = z.val) :=
    (ev.and ez).mono fun h => h.1.trans h.2.symm
  refine ⟨_, _, ?_, fast_dom hQ H hc one hz hv evz,
    slow_dom hQ H.hi hc hv (dom_bundle he .refl)⟩
  evt [he, hy, ez, evz]
  let a := Fld.bundle h e
  have ea : a.val = e := Fld.val_bundle he
  have d := decomp hQ H c b a (hy.lower (by linarith only [hr, hs])) z (by rwa [ea]) v evz
  rwa [ea] at d

end QSym.Nice

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
