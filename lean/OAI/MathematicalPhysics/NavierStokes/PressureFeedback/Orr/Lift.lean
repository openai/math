module

public import OAI.Analysis.AsymptoticField.DifferentiatedBounds
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Wave
public import OAI.Analysis.AsymptoticField.Step


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Orr

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol
variable [Scale]

section
variable {D : Set 𝓒} {F : 𝓒 → 𝓒} {x : 𝓡}

lemma cdat_real (hf : Hol F D) (ho : IsOpen D) (hx : (x : 𝓒) ∈ D) :
    HasRegularDerivAlongAt x 1 (fun t => F t) (cz F x) :=
  ((hf.regAt ho hx).cdat 1).comp (HasRegularDerivAlongAt.id.ofReal.of_eq (map_one _))

lemma cz_real (hf : Hol F D) (ho : IsOpen D) (hx : (x : 𝓒) ∈ D)
    {g : 𝓡 → 𝓡} {g'} (hg : HasDerivAt g g' x)
    (he : ∀ᶠ t : 𝓡 in nhds x, F t = g t) :
    cz F x = (g' : 𝓒) :=
  (cdat_real hf ho hx).hasDerivAt.unique
    ((cOfRealCLM.hasFDerivAt.comp_hasDerivAt x hg).congr_of_eventuallyEq he)
end

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {X₀ : ℕ → Type} [Model X X₀]
variable {S : Sheet X} {A : ℝ}

lemma loanReal {f : X → 𝓡} (hf : LineExtensionBound S f A) :
    LineExtensionBound S (fun x => (f x : 𝓒)) A :=
  hf.linear_of (Algebra.linearMap 𝓡 𝓒).isLinear (fun _ h => by simpa)

/-- Directional continuation. -/
def deck (v : X) (f : X → 𝓡) (x : X) :=
  rarc (fun t => f (x + t • v))

/-- Receipt with a tested global direction. -/
structure Tall (S : Sheet X) (v : X) (f : X → 𝓡) (A : ℝ) : Prop where
  ok : S.OK
  dir : ∀ x ∈ S.dom, v ∈ S.dir x
  loan : LineExtensionBound S f A

namespace Tall
variable {v x : X} {f : X → 𝓡} (h : Tall S v f A) (hx : x ∈ S.dom)
variable {t : 𝓡} {z : 𝓒}

include h hx

lemma ray : Ray S x v := h.ok.ray hx (h.dir x hx)
lemma fare : Fare (fun t => f (x + t • v)) A := h.loan.fare (h.ray hx)
lemma hol : Hol (deck v f x) disk := (h.fare hx).hol
lemma real (ht : t ∈ slit) : deck v f x t = f (x + t • v) := (h.fare hx).rarc_real ht
lemma zero : deck v f x 0 = f x := by simpa using h.real hx zero_mem_slit

lemma norm (hz : z ∈ disk) : ‖deck v f x z‖ ≤ A := (h.fare hx).norm_rarc hz

omit hx in
lemma ni [ModelVectorSpace X X₀] : NearlyInternalOn (fun p => deck v f p.1 p.2) (S.dom ×ˢ disk) := by
  have hf : NearlyInternalOn (fun p : X × 𝓡 => f (p.1 + p.2 • v)) (S.dom ×ˢ slit) :=
    h.loan.ni.comp (by fun_prop) (fun _ hp => (h.ray hp.1).stays _ hp.2)
  have hn := niOn_arc hf (fun _ => h.fare)
  exact hn.fst.ofReal.add ((NearlyInternalOn.const _).mul hn.snd.ofReal)

/-- Shift the basepoint (analytic continuation of a real identity). -/
lemma glue (hz : z ∈ disk) (ht : ‖t‖ < 1) :
    deck v f (x + t • v) z = deck v f x (z + t) := by
  have hx' := (h.ray hx).stays t (slit_of_norm_lt ht)
  have hh : Hol (fun z => deck v f x (z + t)) disk :=
    (h.hol hx).comp ((Hol.id _).add (.const ..) isOpen_disk) isOpen_disk isOpen_disk
      (fun _ hu => disk_add_small hu (by simpa))
  exact (h.hol hx').unique_disk hh (fun y hy => by
    rw [h.real hx' hy, ← map_add, h.real hx (slit_add_small hy ht), add_smul]
    congr 2
    abel) hz

variable [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀]

omit hx in
lemma next : Tall S v (dirDerivWithin univ v f) A :=
  ⟨h.ok, h.dir, h.loan.cd h.ok h.dir⟩

/-- The derivative is itself a continuation. -/
lemma deriv (hz : z ∈ disk) :
    cz (deck v f x) z = deck v (dirDerivWithin univ v f) x z := by
  refine ((h.hol hx).differentiate isOpen_disk).unique_disk (h.next.hol hx) ?_ hz
  intro t ht
  have hv : HasRegularDerivAlongAt t 1 (fun u => x + u • v) v :=
    ((HasRegularDerivAlongAt.const _).add
      (HasRegularDerivAlongAt.id.smul (HasRegularDerivAlongAt.const _))).of_eq (by simp)
  have hr := (((h.loan.reg h.ok).regAt
    (h.ok.open_dom.mem_nhds ((h.ray hx).stays t ht))).cdat v).comp (f := fun u => x + u • v) hv
  rw [h.next.real hx ht]
  exact cz_real (h.hol hx) isOpen_disk (ofReal_mem_disk.mpr ht) hr.hasDerivAt
    (Filter.eventually_of_mem (isOpen_slit.mem_nhds ht) (fun _ => h.real hx))

omit hx

/-! ### Small heights

Strict smallness lets the ordinary (standard-order) Taylor polynomials converge uniformly.
The coefficients come from charged Loans by 'next', so we can charge the tail. -/

lemma tail (hz : ‖z‖ < 1) (m : ℕ) :
    LineExtensionBound S (fun x => deck v f x z - ∑ i ∈ Finset.range m,
      (i.factorial : 𝓡)⁻¹ • (z ^ i * ↑((dirDerivWithin univ v)^[i] f x))) (‖z‖ ^ m * A) := by
  let g i := (dirDerivWithin univ v)^[i] f
  have step i : g (i + 1) = dirDerivWithin univ v (g i) := Function.iterate_succ_apply' ..
  have hg i : Tall S v (g i) A := by
    induction i with
    | zero => exact h
    | succ i ih => rw [step]; exact ih.next
  have hc {i j : ℕ} (hij : i ≤ j) : ‖z‖ ^ j * A ≤ ‖z‖ ^ i * A :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) hz.le hij) h.loan.nonneg
  -- Charge via finite sums of n terms, n chosen for the accuracy.
  refine LineExtensionBound.of_approx fun ε hε => ?_
  obtain ⟨n, -, hn⟩ := exists_power_small (norm_nonneg _) hz A hε
  refine ⟨fun x => ∑ i ∈ Finset.range n,
    ((m + i).factorial : 𝓡)⁻¹ • (z ^ (m + i) * ↑(g (m + i) x)), ?_, fun x hx => ?_⟩
  · refine (LineExtensionBound.sum (mul_nonneg (by positivity) h.loan.nonneg) (fun i _ =>
      ((LineExtensionBound.const _ _).smul
        ((LineExtensionBound.const _ _).mul (loanReal (hg _).loan))).mono ?_)).mono
      (le_add_of_nonneg_right hε.le)
    rw [norm_factorial_inv, one_mul, norm_pow]
    exact hc (Nat.le_add_right ..)
  refine le_trans ?_ ((hc (Nat.le_add_left n m)).trans hn)
  -- Actual error: Taylor to order m+n, along s ↦ z*s.
  have hm : MapsTo (fun s : 𝓡 => z * s) (uIcc 0 1) disk :=
    fun s hs => disk_of_norm_lt (by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (by simpa using dc_norm_step hs)).trans_lt hz)
  let p i (s : 𝓡) := z ^ i * deck v (g i) x (z * s)
  have ni i : NearlyInternalOn (p i) (uIcc 0 1) :=
    (NearlyInternalOn.const _).mul (((hg i).hol hx).reg.ni.comp (by fun_prop) hm)
  have hd i s (hs : s ∈ uIcc (0 : 𝓡) 1) : HasDerivAt (p i) (p (i + 1) s) s := by
    have d := (((hg i).hol hx).cdat isOpen_disk (hm hs) _).comp
      (v := 1) (f := fun s : 𝓡 => z * s)
        ((HasRegularDerivAlongAt.const z).mul HasRegularDerivAlongAt.id.ofReal)
    refine (((HasRegularDerivAlongAt.const (z ^ i)).mul d).of_eq ?_).hasDerivAt
    rw [(hg i).deriv hx (hm hs), map_one]
    dsimp only [p]
    rw [step, pow_succ]
    ring
  have t := ni_taylor_le p ni (fun i s hs => (hd i s hs).hasDerivWithinAt)
    (n := m + n) (A := ‖z‖ ^ (m + n) * A) (fun s hs => by
      dsimp only [p]
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left ((hg _).norm hx (hm hs)) (by positivity))
  dsimp only
  rw [sub_sub]
  simpa only [p, map_one, mul_one, pow_zero, one_mul, map_zero, mul_zero, one_pow, one_div,
    (hg _).zero hx, norm_one, Finset.sum_range_add] using! t

lemma fee (hz : ‖z‖ < 1) : LineExtensionBound S (fun x => deck v f x z) A := by
  simpa using h.tail hz 0

lemma delta (hz : ‖z‖ < 1) :
    LineExtensionBound S (fun x => deck v f x z - f x) (‖z‖ * A) := by
  simpa using h.tail hz 1

lemma delta2 (hz : ‖z‖ < 1) :
    LineExtensionBound S (fun x => (deck v f x z - f x) - z * dirDerivWithin univ v f x)
      (‖z‖ ^ 2 * A) := by
  simpa [sub_sub, Finset.sum_range_succ] using h.tail hz 2

end Tall

/-! ### Scalar lift to a strip -/

/-- Height up to all standard fractions of `w`, not including the rim. -/
def strip (w : 𝓡) (D : Set 𝓡) : Set 𝓒 :=
  {z | cre z ∈ D ∧ cim z / w ∈ slit}

lemma open_strip (w) {D} (ho : IsOpen D) : IsOpen (strip w D) :=
  (ho.preimage cre.continuous).inter (isOpen_slit.preimage (cim.continuous.div_const _))

/-- Continuation from a real basepoint vertically below/above. -/
def reach (w : 𝓡) (f : 𝓡 → 𝓡) (z : 𝓒) :=
  deck w f (cre z) (cI * ((cim z / w : 𝓡) : 𝓒))

namespace Tall
variable {T : Sheet 𝓡} {w : 𝓡} {f : 𝓡 → 𝓡}
variable (h : Tall T w f A) (hw : w ≠ 0) {z : 𝓒}

lemma side (hz : z ∈ strip w T.dom) :
    cI * ((cim z / w : 𝓡) : 𝓒) ∈ disk :=
  mul_comm cI _ ▸ disk_mul (ofReal_mem_disk.mpr hz.2) (le_of_eq cabs_cI)

include h

lemma bound (hz : z ∈ strip w T.dom) : ‖reach w f z‖ ≤ A :=
  h.norm hz.1 (side hz)

lemma ground {x} (hx : x ∈ T.dom) : reach w f x = f x := by
  simp [reach, h.zero hx]

lemma reach_ni : NearlyInternalOn (reach w f) (strip w T.dom) := by
  have d : NearlyInternalOn (fun z => cim z / w) (strip w T.dom) := by
    simp only [div_eq_mul_inv]
    exact NearlyInternalOn.id.cim.mul (.const _)
  unfold reach
  exact h.ni.comp (f := fun z => (cre z, cI * ((cim z / w : 𝓡) : 𝓒)))
    (NearlyInternalOn.id.cre.prod ((NearlyInternalOn.const cI).mul
    d.ofReal)) (fun _ hz => ⟨hz.1, side hz⟩)

include hw

/-- Use `glue` to differentiate in a local chart
(with *fixed* real basepoint). -/
lemma reach_dirDerivWithin (hz : z ∈ strip w T.dom) (u) :
    HasRegularDerivAlongAt z u (reach w f) (reach w (dirDerivWithin univ w f) z * (u / w)) := by
  let p (y : 𝓒) := (y - cre z) / w
  have eq (y) : p y =
      cI * ((cim y / w : 𝓡) : 𝓒) + (((cre y - cre z) / w : 𝓡) : 𝓒) := by
    unfold p
    conv_lhs => rw [← cre_add_cim y]
    rw [map_div₀, map_div₀, map_sub]
    ring
  have eq' : p z = cI * ((cim z / w : 𝓡) : 𝓒) := by
    rw [eq z, sub_self, zero_div, map_zero, add_zero]
  have near : Filter.EventuallyEq (nhds z) (reach w f) (fun y => deck w f (cre z) (p y)) := by
    have d : Continuous (fun y => ‖(cre y - cre z) / w‖) :=
      ((cre.continuous.sub continuous_const).div_const _).norm
    have he := (d.continuousAt (x := z)).eventually (gt_mem_nhds (a := 1) (by simp))
    filter_upwards [(open_strip w h.ok.open_dom).mem_nhds hz, he] with y hy dy
    rw [eq y, ← h.glue hz.1 (side hy) dy, smul_eq_mul, div_mul_cancel₀ _ hw,
      add_sub_cancel, reach]
  have hz' := eq'.symm ▸ side hz
  have dp : HasRegularDerivAlongAt z u p (u / w) :=
    ((HasRegularDerivAlongAt.id.sub (.const _)).div_const _).of_eq (by rw [sub_zero])
  have d := ((h.hol hz.1).cdat isOpen_disk hz' (u / w)).comp (f := p) dp
  rw [h.deriv hz.1 hz', eq'] at d
  exact ⟨d.reg.congr near, (cds_congr_nhds near [u]).trans d.eqn⟩

/-- To get full regularity we must also check near-internality
through all orders. Use `reach_ni` on the iterated derivative data. -/
private lemma reach_reg : RegularOn (reach w f) (strip w T.dom) := by
  let D := strip w T.dom
  have ho : IsOpen D := open_strip w h.ok.open_dom
  have aux (vs : List 𝓒) :
      ∃ g c, Tall T w g A ∧
        EqOn (cds D vs (reach w f)) (fun z => reach w g z * c) D := by
    induction vs with
    | nil => exact ⟨f, 1, h, fun _ _ => (mul_one _).symm⟩
    | cons u vs ih =>
      obtain ⟨g, c, hg, e⟩ := ih
      refine ⟨_, u / w * c, hg.next, fun z hz => (cds_congr e hz [u]).trans ?_⟩
      rw [cds_of_mem_nhds (ho.mem_nhds hz)]
      exact (((hg.reach_dirDerivWithin hw hz u).mul (.const c)).of_eq
        (by rw [mul_zero, add_zero, mul_assoc])).eqn
  refine (regularOn_iff_cds ho.uniqueDiffOn).mpr (fun vs => ?_)
  obtain ⟨g, c, hg, e⟩ := aux vs
  refine ⟨(hg.reach_ni.mul (.const c)).congr e, DifferentiableOn.congr ?_ e⟩
  intro z hz
  exact (((hg.reach_dirDerivWithin hw hz 1).mul (.const c)).reg.cdr.diff).mono (subset_univ _)

lemma reach_hol : Hol (reach w f) (strip w T.dom) := by
  refine ⟨h.reach_reg hw, fun z hz => ?_⟩
  rw [(h.reach_dirDerivWithin hw hz cI).eqn, (h.reach_dirDerivWithin hw hz 1).eqn]
  ring

omit hw in
lemma reach_zero (hz : z ∈ strip w T.dom)
    (he : ∀ t ∈ slit, f (cre z + t * w) = 0) : reach w f z = 0 :=
  (h.hol hz.1).unique_disk (.const 0 _)
    (fun t ht => by rw [h.real hz.1 ht, smul_eq_mul, he t ht, map_zero]) (side hz)

end Tall

end

/-! ### Time bands and cutoffs -/

variable {F : 𝓒 → 𝓒} {A : ℝ}

variable {a b w : 𝓡}

lemma band_ok (hw : 0 < w) : (band w).OK :=
  plate_ok (continuous_abs.continuousAt (ge_mem_nhds (by simpa))) (by intros; trivial)

lemma bandTall (hw : 0 < w) {f : 𝓡 → 𝓡} (hf : LineExtensionBound (band w) f A) :
    Tall (band w) w f A :=
  ⟨band_ok hw, fun _ _ => (abs_of_pos hw).le, hf⟩

lemma bandSub (hab : a ≤ b) : (band a).Sub (band b) :=
  ⟨subset_rfl, fun _ _ h => le_trans h hab⟩

/-- Turn a bound throughout a slab into critical-width Loan. -/
lemma loanSlab (hw : 0 < w) (hf : Hol F (slab w w))
    (hb : ∀ z ∈ slab w w, ‖F z‖ ≤ A) :
    LineExtensionBound (band w) (fun x : 𝓡 => cre (F x)) A := by
  have mem (x : 𝓡) : (x : 𝓒) ∈ slab w w :=
    abs_lt.mp (by simpa)
  refine LineExtensionBound.mk' ((norm_nonneg _).trans (hb _ (mem 0)))
    (hf.reg.ni.comp NearlyInternalOn.id.ofReal (fun _ _ => mem _)).cre (fun x v hr => ?_)
  have hv : |v| ≤ w := hr.dir.elim id (fun e => by rw [e, abs_zero]; exact hw.le)
  have hm : MapsTo (fun z : 𝓒 => x + z * v) disk (slab w w) := by
    intro z hz
    refine abs_lt.mp ?_
    simp only [map_add, cim_ofReal, cim_mul, cre_ofReal, mul_zero, zero_add, abs_mul]
    exact (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left hw ((abs_cim_le_cabs z).trans_lt
        ((le_abs_self _).trans_lt (abs_lt_of_slit hz))))
  have ho : IsOpen (slab w w) := isOpen_Ioo.preimage cim.continuous
  have hol := hf.comp ((Hol.const ..).add ((Hol.id _).mul (.const ..) isOpen_disk)
    isOpen_disk) ho isOpen_disk hm
  exact (fareRe hol (fun _ hz => hb _ (hm hz))).congr (fun _ _ => by simp [smul_eq_mul])

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {Y₀ : ℕ → Type} [Model Y Y₀] [FiniteDimensional 𝓡 Y] [ModelVectorSpace Y Y₀]
variable {f : 𝓡 → Y}

lemma loanBand (hw : 0 < w) {R : ℝ} (hr : ‖w‖ < R)
    (hf : Regular f) (hj : ∀ x, JetBound {v | ‖v‖ ≤ R} f x A) :
    LineExtensionBound (band w) f A := by
  refine lineExtensionBound_plate_of_cjet (band_ok hw)
    (fun v hv => ?_) (hj 0).nonneg hf (fun x _ => hj x)
  have h : ‖v‖ ≤ ‖w‖ := by simpa only [norm_abs_eq_norm] using norm_mono (abs_nonneg v) hv
  obtain ⟨c, hc, hc'⟩ := exists_dilator (h.trans_lt hr)
  exact ⟨c, hc, show ‖c • v‖ ≤ R by rw [norm_smul]; exact hc'.le⟩

lemma loanDot (hw : 0 < w) (hf : LineExtensionBound (band w) f A) :
    LineExtensionBound (band w) (dirDerivWithin univ 1 f) (A / ‖w‖) := by
  rw [div_eq_mul_inv]
  refine hf.dirDerivWithin_price (band_ok hw) (inv_nonneg.mpr (norm_nonneg _))
    (fun c h _ _ => show |c • 1| ≤ w from (col_abs_lt hw.le ?_).le)
  rw [smul_eq_mul, mul_one]
  rwa [← div_eq_mul_inv, div_lt_one (norm_pos_iff.mpr hw.ne')] at h

/-- Cutoff one through the inner interval. -/
def visor (a b r x : 𝓡) :=
  cramp (a - r) r x * (1 - cramp b r x)

lemma visor_one {r x} (hr : 0 < r) (hx : x ∈ Icc a b) : visor a b r x = 1 := by
  rw [visor, cramp.right hr (by rw [sub_add_cancel]; exact hx.1), cramp.left hr hx.2,
    sub_zero, mul_one]

lemma visor_zero {r x} (hr : 0 < r) (hx : x ∉ Ioo (a - r) (b + r)) : visor a b r x = 0 := by
  rcases le_or_gt x (a - r) with h | h
  · rw [visor, cramp.left hr h, zero_mul]
  · have h' : b + r ≤ x := le_of_not_gt fun h' => hx ⟨h, h'⟩
    rw [visor, cramp.right hr h', sub_self, mul_zero]

lemma visor_regular (a b r) : Regular (visor a b r) :=
  (cramp.reg _ _).mul ((RegularOn.const _).sub (cramp.reg _ _))

lemma visor_jet (r x) : JetBound {v | ‖v‖ ≤ ‖r‖} (visor a b r) x 1 :=
  ((cramp.jetNorm le_rfl).mul ((JetBound.const 1).sub (cramp.jetNorm le_rfl))).mono (by simp)

/-! ### Right up to the critical height -/

namespace Saw
variable {u : 𝓡}

lemma brim_norm (hu : 0 ≤ u) (he : brim w u) : ‖u‖ ≤ ‖w‖ := by
  refine (norm_mono hu (he 2 one_lt_two).le).trans ?_
  rw [norm_mul, norm_fixed (by norm_num), one_mul]

lemma brim_self (hw : 0 < w) : brim w w :=
  fun _ hr => lt_mul_of_one_lt_left hw (by simpa using fixed_lt.mpr hr)

lemma fraction (hw : 0 < w) (h : brim w u)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {y : 𝓡} (hy : |y| ≤ fixed r * u) :
    y / w ∈ slit := by
  obtain ⟨s, hs, hs'⟩ := exists_between hr.2
  have hr' : 0 < fixed r := fixed_zero.symm.trans_lt (fixed_lt.mpr hr.1)
  refine ⟨s, hs', ?_⟩
  rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
  refine hy.trans ((mul_le_mul_of_nonneg_left
    (h _ ((one_lt_div hr.1).mpr hs)).le hr'.le).trans ?_)
  rw [← mul_assoc, fixed_div, mul_div_cancel₀ _ hr'.ne']

end Saw
end PressureFeedback.Orr

end

end OAI.MathematicalPhysics.NavierStokes
