module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsSingle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRCover
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport

/-!
# Patching by a cone cover

* Algebra and bounds for localization by smooth weights
  `c.weight i` forming a partition of unity. The weights, number
  of patches and aperture losses are charged to the cover's tab of
  costs (`c.tab`; augmented by a coarse frequency, `c.tabB`).
* Locality of the patched paraproduct for distributions
  (`para_local`): pass localization to test function, exchange
  pairing and sum of paraproduct pieces. Each piece is smooth and
  local in physical space because the stencil (`Stub`) samples
  along its shifts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

@[expose] public section
noncomputable section

/-! ## Cone-cover algebra -/

variable {d : ℕ}

namespace ConeCover

variable (c : ConeCover d) (i : Fin c.N) {u v : D d}

def weightD : D d := fcr (c.weight i)

theorem localize_eq (u : D d) :
    c.localize i u = mulD (c.weightD i) u := rfl

theorem test_weight : Test (fun x => (c.weight i x : ℂ)) :=
  Test.ofReal (c.per i) (c.smooth i)

theorem fast_weightD : Fast (c.weightD i) := (c.test_weight i).fast

theorem syn_weightD : syn (c.weightD i) = fun x => (c.weight i x : ℂ) :=
  (c.test_weight i).syn_fc

theorem sum_weightD : ∑ j, c.weightD j = Pi.single 0 1 := by
  simp only [weightD, fcr]
  rw [← fc_sum _ (fun j _ => (c.test_weight j).integrable), ← fc_const]
  simp_rw [← Complex.ofReal_sum, partition, Complex.ofReal_one]

theorem weight_cb (k : ℕ) : CBd k (c.weight i) (c.cost k ^ (k+1)) :=
  ⟨(c.smooth i).of_le (WithTop.coe_le_coe.mpr le_top),
    fun w hw x => (c.weight_bound k i w hw x).trans
      (pow_le_pow_right₀ (c.one_le_cost _) (Nat.succ_le_succ hw))⟩

theorem weightD_cb (k : ℕ) : CBdD k (c.weightD i) (c.cost k ^ (k+1)) := by
  apply CBdD.of_fc (c.test_weight i).per
  apply ((c.weight_cb i k).clm Complex.ofRealCLM).mono
  apply mul_le_of_le_one_left (c.weight_cb i k).nonneg
  exact Complex.ofRealCLM.opNorm_le_bound zero_le_one (fun _ => by simp)

theorem slow_localize (hu : Slow u) : Slow (c.localize i u) := by
  rw [localize_eq, mulD_comm]
  exact hu.mulD (c.fast_weightD i)

theorem localize_add (hu : Slow u) (hv : Slow v) :
    c.localize i (u + v) = c.localize i u + c.localize i v :=
  mulD_add ((c.fast_weightD i).compat hu) ((c.fast_weightD i).compat hv)

theorem localize_sub (hu : Slow u) (hv : Slow v) :
    c.localize i (u - v) = c.localize i u - c.localize i v :=
  mulD_sub ((c.fast_weightD i).compat hu) ((c.fast_weightD i).compat hv)

theorem localize_smul (z : ℂ) (u : D d) :
    c.localize i (z • u) = z • c.localize i u := mulD_smul ..

theorem conjD_localize (u : D d) :
    conjD (c.localize i u) = c.localize i (conjD u) := by
  simp only [localize_eq, conjD_mulD, weightD, conjD_fcr]

theorem localize_sum {ι : Type*} (s : Finset ι) {v : ι → D d} (hv : ∀ j ∈ s, Slow (v j)) :
    c.localize i (∑ j ∈ s, v j) = ∑ j ∈ s, c.localize i (v j) :=
  mulD_sum s (fun j hj => (c.fast_weightD i).compat (hv j hj))

theorem pair_localize (hu : Slow u) (hv : Fast v) :
    pair (c.localize i u) v = pair u (c.localize i v) := by
  rw [localize_eq, mulD_comm]
  exact pair_mulD (hu.compat₃ (c.fast_weightD i) hv)

theorem sum_localize (hu : Slow u) : ∑ j, c.localize j u = u := by
  simp only [localize_eq]
  rw [← sum_mulD _ (fun j _ => (c.fast_weightD j).compat hu), sum_weightD,
    mulD_comm, mulD_single]
  simp

/-! ## Tab estimates -/

def Fits (t : Tab) : Prop := ∀ k, c.cost k ≤ t k

def tab : Tab := ⟨c.cost, c.one_le_cost, c.cost_mono⟩

def tabB (b : ℕ) : Tab where
  val k := c.cost k * 2^b
  one_le k := one_le_mul_of_one_le_of_one_le (c.one_le_cost k) (one_le_pow₀ one_le_two)
  mono _ _ h := mul_le_mul_of_nonneg_right (c.cost_mono h) (by positivity)

theorem fits_tab : c.Fits c.tab := fun _ => le_rfl

theorem fits_tabB (b : ℕ) : c.Fits (c.tabB b) :=
  fun k => le_mul_of_one_le_right (zero_le_one.trans (c.one_le_cost k))
    (one_le_pow₀ one_le_two)

theorem coarse_tabB (b : ℕ) : 2^b ≤ c.tabB b 0 :=
  le_mul_of_one_le_left (by positivity) (c.one_le_cost 0)

theorem Fits.aperture {c : ConeCover d} {t : Tab} (h : c.Fits t) (j) :
    (c.stub j).r⁻¹ ≤ t 0 := (c.inv_r_le_cost 0 j).trans (h 0)

open Bill

theorem Fits.weightD_cb {c : ConeCover d} {t : Tab} (h : c.Fits t) (k) (j) :
    CBdD k (c.weightD j) (t k ^ (k+1)) :=
  (c.weightD_cb j k).mono (pow_le_pow_left₀ (zero_le_one.trans (c.one_le_cost k)) (h k) _)

theorem Fits.bd_sum {c : ConeCover d} {t : Tab} (h : c.Fits t)
    {g : Fin c.N → D d} {s A : ℝ} (hg : ∀ j, (tor d).Bd s (g j) A) :
    (tor d).Bd s (∑ j, g j) (t 0 * A) := by
  apply (HScale.bd_sum (fun j _ => hg j)).mono
  obtain ⟨j, _⟩ := c.exists_patch 0
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    using mul_le_mul_of_nonneg_right ((c.N_le_cost 0).trans (h 0)) (hg j).nonneg

theorem bd_patch (d : ℕ) (s : ℝ) :
    ∃ C : Bill, ∀ ⦃t : Tab⦄ ⦃c : ConeCover d⦄, c.Fits t →
      ∀ ⦃g : Fin c.N → D d⦄ ⦃A⦄, (∀ j, (tor d).Bd s (g j) A) →
        (tor d).Bd s (∑ j, c.localize j (g j)) (C t * A) := by
  obtain ⟨k, hk⟩ := exists_nat_ge |s|
  obtain ⟨C, hC, H⟩ := op_mulD_cBd d k
  refine ⟨fee 0 * (charge hC * fee k ^ (k+1)), fun t c h g A hg => ?_⟩
  rw [Bill.mul_apply, mul_assoc]
  exact h.bd_sum fun j => (H (h.weightD_cb k j) hk).bd (hg j)

end ConeCover

open Bill

variable {f g u v : D d}

theorem para_sub (c : ConeCover d) (b : ℕ) (hf : Slow f) (hu : Slow u) (hv : Slow v) :
    para c b f u - v =
      ∑ j, c.localize j ((c.stub j).para b f u - v) := by
  simp_rw [fun j => c.localize_sub j ((c.stub j).slow_para b hf hu) hv,
    Finset.sum_sub_distrib, c.sum_localize hv]
  rfl

theorem bd_para_bill (d : ℕ) (s : ℝ) :
    ∃ C : Bill, ∀ ⦃t : Tab⦄ ⦃c : ConeCover d⦄ ⦃b : ℕ⦄, c.Fits t → 2^b ≤ t 0 →
      ∀ ⦃f u A B⦄, CBdD 0 f A → (tor d).Bd s u B →
        (tor d).Bd s (para c b f u) (C t * A * B) := by
  obtain ⟨P, HP⟩ := ConeCover.bd_patch d s
  obtain ⟨C, HC⟩ := Stub.bd_para d s
  refine ⟨P * C, fun t c b hc hb f u A B hf hu => ?_⟩
  rw [Bill.mul_apply, mul_assoc (P.val t), mul_assoc (P.val t)]
  exact HP hc fun i => HC t _ (hc.aperture i) b hb hf hu

/-! ## Locality -/

variable {s t : Set (X d)}

theorem Stub.fast_piece (a : Stub d) (b : ℕ) (hf : Slow f) (hu : Slow u) (n) :
    Fast (a.piece b f u n) :=
  (a.fast_low _ hf).mulD (a.w_fast _ hu)

theorem Stub.w_local (a : Stub d) (n : ℕ) (hu : Slow u) (hv : Slow v)
    (h : EqIn u v t) (x : X d) (hx : ∀ z ∈ a.shifts, x+z ∈ cell t) :
    syn (a.ana n u) x = syn (a.ana n v) x := by
  cases n with
  | zero => rw [w_initial, w_initial, a.low_local _ hu hv h x hx]
  | succ n =>
    rw [w_next, w_next,
      syn_sub (a.fast_low _ hu).summable (a.fast_low _ hu).summable,
      syn_sub (a.fast_low _ hv).summable (a.fast_low _ hv).summable]
    simp only [Pi.sub_apply, fun i => a.low_local i hu hv h x hx]

namespace ConeCover

theorem fast_localize (c : ConeCover d) (i) (hv : Fast v) :
    Fast (c.localize i v) := (c.fast_weightD i).mulD hv

theorem syn_localize (c : ConeCover d) (i) (hv : Summable v) (x : X d) :
    syn (c.localize i v) x = c.weight i x * syn v x := by
  rw [localize_eq, syn_mulD (c.fast_weightD i).summable hv, syn_weightD]
  rfl

private theorem piece_local {c : ConeCover d} (b : ℕ) (hc : c.Samples s t)
    (hf : Slow f) (hg : Slow g) (hu : Slow u) (hv : Slow v)
    (hfg : EqIn f g t) (huv : EqIn u v t) (i) (n) :
    EqIn (c.localize i ((c.stub i).piece b f u n))
      (c.localize i ((c.stub i).piece b g v n)) s := by
  let a := c.stub i
  have h₁ := a.fast_piece b hf hu n
  have h₂ := a.fast_piece b hg hv n
  rw [← eqIn_cell, eqIn_syn_iff (c.fast_localize i h₁).summable
    (c.fast_localize i h₂).summable]
  intro x hx
  rw [syn_localize _ _ h₁.summable, syn_localize _ _ h₂.summable]
  by_cases hw : x ∈ tsupport (c.weight i)
  · have h := hc i x (interior_subset hx) hw
    rw [Stub.piece, Stub.piece, syn_mulD (a.fast_low _ hf).summable (a.w_fast _ hu).summable,
      syn_mulD (a.fast_low _ hg).summable (a.w_fast _ hv).summable, Pi.mul_apply, Pi.mul_apply,
      a.low_local _ hf hg hfg x h, a.w_local _ hu hv huv x h]
  · rw [image_eq_zero_of_notMem_tsupport hw, Complex.ofReal_zero, zero_mul, zero_mul]

theorem para_local {c : ConeCover d} (b : ℕ) (hc : c.Samples s t)
    (hf : Slow f) (hg : Slow g) (hu : Slow u) (hv : Slow v)
    (hfg : EqIn f g t) (huv : EqIn u v t) :
    EqIn (para c b f u) (para c b g v) s := by
  refine EqIn.sum _ ?_ (fun i _ => c.slow_localize i ((c.stub i).slow_para b hf hu))
    (fun i _ => c.slow_localize i ((c.stub i).slow_para b hg hv))
  intro i _ φ hφ hs
  let a := c.stub i
  have hw := c.fast_localize i hφ.fast
  rw [pair_localize _ _ (a.slow_para b hf hu) hφ.fast,
    pair_localize _ _ (a.slow_para b hg hv) hφ.fast,
    a.pair_para b hf hu hw, a.pair_para b hg hv hw]
  refine tsum_congr fun n => ?_
  rw [← pair_localize _ _ (a.fast_piece b hf hu n).slow hφ.fast,
    ← pair_localize _ _ (a.fast_piece b hg hv n).slow hφ.fast]
  exact piece_local b hc hf hg hu hv hfg huv i n φ hφ hs

end ConeCover

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
