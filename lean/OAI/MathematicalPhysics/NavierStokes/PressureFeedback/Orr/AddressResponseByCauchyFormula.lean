module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Batch
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Pane


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Orr

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol
variable [Scale]

/-- Arbitrary linear readout of two column coordinates and trace. -/
structure Tap where
  α : 𝓡
  β : 𝓡
  γ : 𝓡

def Tap.act (t : Tap) : Triad →L[𝓡] 𝓡 where
  toFun z := t.α * z.1.1 + t.β * z.1.2 + t.γ * z.2
  map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' := by
    intros
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]; ring

lemma Tap.act_apply (t : Tap) (z : Triad) :
    t.act z = t.α * z.1.1 + t.β * z.1.2 + t.γ * z.2 := rfl

lemma tap_ext {x y} (e : ∀ t : Tap, t.act x = t.act y) : x = y := by
  ext
  · simpa [Tap.act_apply] using e ⟨1, 0, 0⟩
  · simpa [Tap.act_apply] using e ⟨0, 1, 0⟩
  · simpa [Tap.act_apply] using e ⟨0, 0, 1⟩

/-- At fixed time and label. Lag `s` is elapsed clock time since an
anchor; `d` is the displacement η−η(anchor). -/
structure Pool where
  D : 𝓡
  s : 𝓡
  d : 𝓡
  r : 𝓡

def Seat.pool (u : Seat) (a t : 𝓡) : Pool :=
  ⟨(u.shape t).D, u.time t - u.time a,
   (u.shape t).η - (u.shape a).η, (u.shape t).r⟩

namespace Pool
variable (p : Pool)

/-- Normalization for residue formulas. -/
def gain := cpi * p.D / 2

/-- Center: clock rate `σ/k`, σ a sign. -/
def center (σ k : 𝓡) := p.s + σ * k * p.d
def ht (k : 𝓡) := k * p.r
def pole (σ k : 𝓡) := zz (p.center σ k) (p.ht k)

/-- Response kernel in address coordinates. -/
def sound (t : Tap) (σ k x : 𝓡) :=
  let h := p.ht k
  let y := x - p.center σ k
  let q := y ^ 2 + h ^ 2
  p.D * h * ((t.γ * q + h * (t.α * h - t.β * σ * y)) / q ^ 2)

/-- Real-axis slope integral. -/
def ping (t : Tap) (σ k R : 𝓡) (f : 𝓡 → 𝓡) :=
  intervalIntegral 0 R fun x => f x * p.sound t σ k x

def glareNum (T : Tap) (σ : 𝓡) (y h : 𝓒) :=
  T.γ * (y ^ 2 + h ^ 2) + h * (T.α * h - (T.β : 𝓒) * σ * y)

/-- Rational factor of the kernel. -/
def glare (T : Tap) (σ : 𝓡) (y h : 𝓒) :=
  glareNum T σ y h / (y ^ 2 + h ^ 2) ^ 2

/-- Meromorphic continuation. -/
def shine (t : Tap) (σ k : 𝓡) (w : 𝓒) :=
  (p.D : 𝓒) * p.ht k * glare t σ (w - p.center σ k) (p.ht k)

lemma shine_real (t : Tap) (σ k x : 𝓡) : p.shine t σ k x = (p.sound t σ k x : 𝓒) := by
  simp only [shine, glare, glareNum, sound, map_mul, map_add, map_sub, map_pow, map_div₀]

end Pool

private lemma sign_sq {L σ k : 𝓡} (hl : |L| * k = 1) (he : L * k = σ) : σ ^ 2 = 1 := by
  rw [← he, mul_pow, ← sq_abs L, ← mul_pow, hl, one_pow]

lemma Seat.peak_shift {L σ k : 𝓡} (hl : |L| * k = 1) (he : L * k = σ)
    (s : Seat) (a t : 𝓡) :
    s.peak L t - s.peak L a = L * (s.pool a t).center σ k := by
  have e : L * (σ * k) = 1 := by
    rw [mul_left_comm, he, ← sq, sign_sq hl he]
  dsimp [Seat.peak, Pool.center, Seat.pool]
  linear_combination - ((s.shape t).η - (s.shape a).η) * e

namespace Pool
variable {p : Pool}

/-! ## Matching to the kernel -/
variable {u : Seat} {a t : 𝓡}

private lemma read_nozzle (p : Pool) {σ : 𝓡} (hs : σ ^ 2 = 1) (k x : 𝓡) (T : Tap) :
    T.act ((p.D * p.ht k) • nozzle (p.center σ k - x) (σ * p.ht k))
      = p.sound T σ k x := by
  rw [← neg_sub x]
  simp only [Tap.act_apply, nozzle, neg_sq, mul_pow, hs, one_mul, sound,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_mul_inv, inv_pow]
  generalize (x - p.center σ k) ^ 2 + p.ht k ^ 2 = q
  ring

/-- The sum is the integral. Here f is a density in
address coordinates, still with respect to slope; the amplitude
of `sound` thus incorporates a slope Jacobian. -/
lemma response
    {D : Set 𝓡} {m : Mesh} {c : Beats} {licenses} {P}
    (hr : Resolves D u m c licenses P) {i σ k : 𝓡}
    (hi : i ∈ c.keys) (hl : |c.rate i| * k = 1) (he : c.rate i * k = σ)
    (ht : t ∈ D) (hD : (u.shape t).D ≠ 0) (hn : (u.shape t).r ≠ 0)
    {R} (hR : 0 ≤ R)
    (hlic : ∀ p, u.Address a (c.rate i) p ∈ Icc 0 R → p ∈ licenses i)
    {W A : ℝ} (hw : P⁻¹ ^ 8 ≤ W * ‖c.rate i‖)
    {f : 𝓡 → 𝓡} (hf : Glide W f A)
    (hc : ∀ x ∉ Icc 0 R, f x = 0) (T : Tap) :
    T.act (u.batch m (c.rate i) (fun p => f (u.Address a (c.rate i) p)) t) =
      (u.pool a t).ping T σ k R f := by
  have nz := left_ne_zero_of_mul (hl.trans_ne one_ne_zero)
  have nz' := abs_ne_zero.mp nz
  unfold Seat.Address
  rw [Mesh.batch (hr.ready hi)
      (fun p hp => le_trans (by trop [hr.one_lt]) (hr.pole i hi p hp t ht))
      hn hR hlic nz' hw hf hc, ← intervalIntegral_clm]
  · let p := u.pool a t
    have ht' : p.ht k = k * (u.shape t).r := rfl
    have eh : (u.shape t).r / c.rate i = σ * p.ht k := by
      rw [div_eq_iff nz', ht', mul_assoc, mul_right_comm k, mul_comm k, he, ← mul_assoc, ← sq,
        sign_sq hl he, one_mul]
    have eq : (u.shape t).Q / |c.rate i| = p.D * p.ht k := by
      rw [div_eq_iff nz, ht', mul_assoc, mul_right_comm k, mul_comm k, hl, one_mul]
      exact (mul_div_cancel₀ _ hD).symm
    refine intervalIntegral_congr fun x _ => ?_
    rw [Seat.peak_shift hl he, mul_div_cancel_left₀ _ nz', eq, eh, smul_comm _ (f x),
      T.act.map_smul]
    exact congrArg (f x * ·) (p.read_nozzle (sign_sq hl he) k x T)
  · exact (NearlyInternalOn.const _).smul <| (hf.ni.mono (subset_univ _)).smul <|
      ni_nozzle (by fun_prop) (.const _) (fun _ _ => div_ne_zero hn nz')

/-! ## Upper residue -/

lemma hol_glareNum {U : Set 𝓒} (ho : IsOpen U) {Y H : 𝓒 → 𝓒}
    (hy : Hol Y U) (hh : Hol H U) (T : Tap) (σ) :
    Hol (fun z => glareNum T σ (Y z) (H z)) U :=
  ((Hol.const ..).mul ((hy.pow ho 2).add (hh.pow ho 2) ho) ho).add
    (hh.mul (((Hol.const ..).mul hh ho).sub ((Hol.const ..).mul hy ho) ho) ho) ho

/-- Holomorphic factor after multiplying by (w-pole)^2. -/
private def cover (p : Pool) (T : Tap) (σ k : 𝓡) (w : 𝓒) :=
  let h : 𝓒 := p.ht k
  let y := w - p.center σ k
  p.D * h * (glareNum T σ y h / (y + cI * h) ^ 2)

lemma factor (y h : 𝓒) : y ^ 2 + h ^ 2 = (y - cI * h) * (y + cI * h) := by
  linear_combination h ^ 2 * cI_mul_cI

private lemma shine_eq (T : Tap) (σ k : 𝓡) (p : Pool) (w) :
    p.shine T σ k w = p.cover T σ k w / (w - p.pole σ k) ^ 2 := by
  dsimp only [shine, glare, cover, pole, zz]
  rw [factor, mul_pow, sub_add_eq_sub_sub, mul_div_assoc, div_div, mul_comm (_ ^ 2)]

/-- Explicit residue (times 2πi) at the upper pole. -/
def res (p : Pool) (T : Tap) (σ k : 𝓡) (F : 𝓒 → 𝓒) : 𝓒 :=
  p.gain * ((2 * (T.γ : 𝓒) + T.α) * F (p.pole σ k) -
    p.ht k * (cI * T.α + (T.β : 𝓒) * σ) * cz F (p.pole σ k))

variable {σ k : 𝓡} {D : Set 𝓒} {F : 𝓒 → 𝓒}

private lemma cz_mul {f : 𝓒 → 𝓒} {z a b d : 𝓒} (h : HasRegularDerivAlongAt z 1 f d) (e : a * d = b) :
    a * dirDerivWithin univ 1 f z = b := by rw [h.eqn, e]

/-- For the upper pole we need precisely the first derivative of
`F • cover` there. One symbolic calculation with i² = -1. -/
private lemma cz_res (hh : 0 < p.ht k) (ho : IsOpen D)
    (hf : Hol F D) (hz : p.pole σ k ∈ D) (T : Tap) :
    Rect.tau * cz (fun w => F w * p.cover T σ k w) (p.pole σ k)
      = p.res T σ k F := by
  have hn : (p.ht k : 𝓒) ≠ 0 := by rw [map_ne_zero]; exact hh.ne'
  have hi : cI ≠ 0 := left_ne_zero_of_mul (cI_mul_cI.trans_ne (by simp))
  have e : p.pole σ k - p.center σ k = cI * p.ht k := add_sub_cancel_left _ _
  dsimp only [Rect.tau, res, gain, cz, cover, glareNum]
  apply cz_mul
  · have der := (hf.cdat ho hz 1).of_eq (mul_one _)
    jets [der]
    rw [e, ← two_mul]
    exact pow_ne_zero _ (mul_ne_zero two_ne_zero (mul_ne_zero hi hn))
  · simp only [cz, e, ← two_mul (cI * _), map_div₀, map_mul, map_ofNat]
    field_simp
    grind only [cI_mul_cI]

private lemma hol_cover (ho : IsOpen D) (hb : ∀ w ∈ D, -(p.ht k) < cim w)
    (σ : 𝓡) (T : Tap) :
    Hol (p.cover T σ k) D := by
  have hy := (Hol.id D).sub (.const (p.center σ k) _) ho
  have hl := hy.add (.const (cI * p.ht k) _) ho
  refine (Hol.const ..).mul ((hol_glareNum ho hy (.const ..) T σ).divide (hl.pow ho 2) ho ?_) ho
  intro w hw
  refine pow_ne_zero _ (fun e => ?_)
  have h := congrArg cim e
  simp [cim_mul] at h
  linarith [hb w hw]

/-- Density continued holomorphically through height H. -/
structure Roof (D : Set 𝓒) (R H : 𝓡) (F : 𝓒 → 𝓒) : Prop where
  opens : IsOpen D
  convex : Convex 𝓡 D
  on_strip : ∀ x y, y ∈ Icc 0 H → zz x y ∈ D
  hol : Hol F D
  compact : ∀ x ∉ Icc 0 R, ∀ y ∈ Icc 0 H, F (zz x y) = 0

/-- Address response along the raised contour. -/
def roof (p : Pool) (T : Tap) (σ k R H : 𝓡) (F : 𝓒 → 𝓒) :=
  intervalIntegral 0 R fun x => F (zz x H) * p.shine T σ k (zz x H)

/-- Rise above the pole. -/
theorem residue {R H} (hf : Roof D R H F) (hh : 0 < p.ht k) (hu : p.ht k < H) (σ) (T : Tap)
    {f : 𝓡 → 𝓡} (he : ∀ x, f x = cre (F x)) :
    p.ping T σ k R f = cre (p.roof T σ k R H F + p.res T σ k F) := by
  -- Use an extended range to include the pole even when F may
  -- vanish there.
  obtain ⟨a, ha⟩ := exists_lt (min 0 (p.center σ k))
  obtain ⟨b, hb⟩ := exists_gt (max R (p.center σ k))
  obtain ⟨ha, hax⟩ := lt_min_iff.mp ha
  obtain ⟨hb, hbx⟩ := max_lt_iff.mp hb
  let r : Rect := ⟨a, b, 0, H⟩
  let D' := D ∩ {w | -(p.ht k) < cim w}
  have ho : IsOpen D' := hf.opens.inter (Pane.open_sky _)
  have hc : Convex 𝓡 D' := hf.convex.inter (Pane.convex_sky _)
  have hy : 0 ≤ H := (hh.trans hu).le
  have sub x y (h : y ∈ Icc 0 H) : zz x y ∈ D' :=
    ⟨hf.on_strip x y h, by rw [mem_ofPred_eq, cim_zz]; exact (neg_neg_of_pos hh).trans_le h.1⟩
  have lies : r.Lies D' :=
    fun x _ y h => sub x y (uIcc_of_le hy ▸ h)
  have hz : r.Inside (p.pole σ k) :=
    ⟨by simpa only [pole, cre_zz] using (show p.center σ k ∈ Ioo a b from ⟨hax, hbx⟩),
     by simpa only [pole, cim_zz] using (show p.ht k ∈ Ioo 0 H from ⟨hh, hu⟩)⟩
  have cf := hf.hol.mono (show D' ⊆ D from inter_subset_left)
  have cp := cf.mul (hol_cover ho (fun _ hw => hw.2) σ T) ho
  let G w := F w * p.shine T σ k w
  have eq (w) : G w = F w * p.cover T σ k w / (w - p.pole σ k) ^ 2 := by
    unfold G; rw [shine_eq, mul_div_assoc]
  have loop : r.loop G = p.res T σ k F := by
    rw [funext eq, Rect.double ho hc lies hz cp, cz_res hh ho cf (lies.mem hz)]
  -- Reduce the loop to two integrals on [0,R].
  have row_ni y (h : y ∈ Icc 0 H) (hne : y ≠ p.ht k) : NearlyInternal (fun x => G (zz x y)) := by
    simp only [eq]
    have ni : NearlyInternal (fun x => zz x y) := by unfold zz; fun_prop
    have num := cp.reg.ni.comp ni (fun _ _ => sub _ _ h)
    exact num.div ((ni.sub (.const _)).pow _) (fun x _ =>
      pow_ne_zero _ (sub_ne_zero.mpr fun e => hne (by simpa [pole] using congrArg cim e)))
  have side x (hx : x ∉ Icc 0 R) y (h : y ∈ Icc 0 H) : G (zz x y) = 0 :=
    by simp [G, hf.compact x hx y h]
  have off y (hy' : y ∈ uIcc 0 H) : G (zz a y) = 0 ∧ G (zz b y) = 0 := by
    rw [uIcc_of_le hy] at hy'
    exact ⟨side a (fun h => ha.not_ge h.1) y hy', side b (fun h => hb.not_ge h.2) y hy'⟩
  have row y (h : y ∈ Icc 0 H) (hne : y ≠ p.ht k) :
      r.row G y = p.roof T σ k R y F :=
    intervalIntegral_on_support ha.le hb.le (row_ni y h hne) (fun _ hx => side _ hx y h)
  have h0 := left_mem_Icc.mpr hy
  rw [Rect.loop_eq off, row 0 h0 hh.ne, row _ (right_mem_Icc.mpr hy) hu.ne'] at loop
  rw [← loop, add_sub_cancel, roof]
  rw [← intervalIntegral_clm ((row_ni 0 h0 hh.ne).mono (subset_univ _))]
  exact intervalIntegral_congr fun x _ => by simp [G, shine_real, cre_mul, he]

end Pool

/-! ## Helpers for slow extrapolation -/

namespace Pool

lemma hol_glare {U : Set 𝓒} (ho : IsOpen U) {Y H : 𝓒 → 𝓒}
    (hy : Hol Y U) (hh : Hol H U) (hn : ∀ z ∈ U, Y z ^ 2 + H z ^ 2 ≠ 0)
    (T : Tap) (σ) :
    Hol (fun z => glare T σ (Y z) (H z)) U := by
  have hd := (hy.pow ho 2).add (hh.pow ho 2) ho
  exact (hol_glareNum ho hy hh T σ).divide
    (hd.pow ho 2) ho (fun z hz => pow_ne_zero _ (hn z hz))

lemma reg_glare {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {X₀ : ℕ → Type} [Model X X₀] {U : Set X} {Y H : X → 𝓒}
    (hy : RegularOn Y U) (hh : RegularOn H U) (hn : ∀ z ∈ U, Y z ^ 2 + H z ^ 2 ≠ 0)
    (T : Tap) (σ) :
    RegularOn (fun z => glare T σ (Y z) (H z)) U := by
  unfold glare glareNum
  apply RegularOn.div
  · fun_prop
  · fun_prop
  · exact fun z hz => pow_ne_zero _ (hn z hz)

variable {p : Pool} {k : 𝓡} {f g : 𝓡 → 𝓡}

lemma sound_ni (hh : p.ht k ≠ 0) (T) (σ) :
    NearlyInternal (p.sound T σ k) := by
  unfold sound
  refine (NearlyInternalOn.const _).mul (NearlyInternalOn.div ?_ ?_ ?_)
  · fun_prop
  · fun_prop
  · intro x _
    positivity

/-- Unweighted response of q f + σ l g. -/
def code (p : Pool) (T : Tap) (σ l R : 𝓡) (f g : 𝓡 → 𝓡) (q) :=
  q * p.ping T σ (q / l) R f + σ * l * p.ping T σ (q / l) R g

lemma debit (hf : NearlyInternal f) (hg : NearlyInternal g) {q l} (hh : p.ht (q / l) ≠ 0)
    (T) (σ R w) :
    p.ping T σ (q / l) R (fun x => w * (q * f x + σ * l * g x)) = w * p.code T σ l R f g q := by
  have s := sound_ni hh T σ
  have sf := (hf.mul s).mono (subset_univ (uIcc 0 R))
  have sg := (hg.mul s).mono (subset_univ (uIcc 0 R))
  have u := (NearlyInternalOn.const q).mul sf
  have v := (NearlyInternalOn.const (σ * l)).mul sg
  rw [code, ping, ping, ping, ← intervalIntegral_const_mul
    sf, ← intervalIntegral_const_mul sg, ← intervalIntegral_add u v,
    ← intervalIntegral_const_mul (u.add v)]
  exact intervalIntegral_congr fun _ _ => by rw [mul_assoc, add_mul, mul_assoc q, mul_assoc (σ * l)]

end Pool
end PressureFeedback.Orr

end

end OAI.MathematicalPhysics.NavierStokes
