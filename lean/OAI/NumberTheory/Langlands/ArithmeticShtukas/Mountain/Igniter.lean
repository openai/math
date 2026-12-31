module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Motion
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Quickstart
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.EngineRun

/-!
# Ignition and its capture along a displaying functor

The numeric part of preparing backwards descent in a sleeve. A small
aperture frees a quantitative estimate of bounded depth for a nearby
weight and arrow (prepared on a larger berth if necessary).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open CategoryTheory LatticeModifications.Sweep Detect.Signal

variable {C D : TriCat.{0}}

/-- The pressing promises needed of a preparatory bow. -/
structure Toast (P : Price C) (a : Bow C) (f : C → ℝ) (δ c : ℝ) (k : ℕ) : Prop where
  quick : ∃ g, Quick P a δ c k g ∧ ∀ x, |f x - g x| ≤ δ * P.mass x
  loss : Loss P a.T δ
  passive : P.Sends P a.A 0
  move (x) : ‖P.Z (a.T.obj x) - P.Z x‖ ≤ δ * P.mass x

variable {P : Price C} {Q : Price D} {a : Bow C} {b : Bow D}
    {F : C ⥤ D} {f : D → ℝ} {δ c : ℝ} {k : ℕ}

namespace BareBeacon.Tracks

lemma quietA (w : Tracks F a b) (x : C) :
    Nonempty (F.obj (a.A.obj x) ≅ b.A.obj (F.obj x)) := by
  obtain ⟨i, _, _⟩ := w (𝟙 x)
  exact ⟨i⟩

lemma quietT (w : Tracks F a b) (x : C) :
    Nonempty (F.obj (a.T.obj x) ≅ b.T.obj (F.obj x)) := by
  obtain ⟨_, i, _⟩ := w (𝟙 x)
  exact ⟨i⟩

lemma quick (w : Tracks F a b) (d : P.Display Q F) (h : Quick Q b δ c k f) :
    Quick P a δ c k (f ∘ F.obj) where
  charge _ _ _ ext := by
    obtain ⟨_, _, t⟩ := ext
    exact h.charge ⟨_, _, d.exact t⟩
  unit x := (h.unit _).trans_eq (d.mass x)
  drift x := by
    obtain ⟨i⟩ := w.quietT x
    rw [Function.comp_apply, h.charge.iso i, ← d.mass]
    exact h.drift _
  signal j hj hk p x e := by
    change |f _| ≤ c * ρ P a j p x + 0 * _
    rw [← w.display d, ← d.mass]
    exact h.signal j hj hk ⟨d.ge_iff.mpr e.1, d.low e.2⟩

private lemma pullSends {T : C ⥤ C} {U : D ⥤ D}
    (e : ∀ x, Nonempty (F.obj (T.obj x) ≅ U.obj (F.obj x)))
    (d : P.Display Q F) (h : Q.Sends Q U δ) : P.Sends P T δ where
  ge _ x s := by
    obtain ⟨i⟩ := e x
    exact d.ge_iff.mp fun _ r => Q.high_iso (h.ge (d.ge_iff.mpr s) r) i.symm
  low _ x s := by
    obtain ⟨i⟩ := e x
    exact d.low_iff.mp (Q.low_iso (h.low (d.low s)) i.symm)

lemma toast (w : Tracks F a b) (d : P.Display Q F) (h : Toast Q b f δ c k) :
    Toast P a (f ∘ F.obj) δ c k where
  quick := by
    obtain ⟨g, l, p⟩ := h.quick
    exact ⟨_, w.quick d l, fun x => (p _).trans_eq (by rw [d.mass])⟩
  passive := pullSends w.quietA d h.passive
  loss := ⟨pullSends w.quietT d h.loss.phase, fun x => by
    obtain ⟨i⟩ := w.quietT x
    rw [← d.mass, Q.mass_iso i, ← d.mass]
    exact h.loss.mass _⟩
  move x := by
    obtain ⟨i⟩ := w.quietT x
    rw [← d.charge, Q.Z_iso i, ← d.charge, ← d.mass]
    exact h.move _

end BareBeacon.Tracks

lemma Toast.mono (h : Toast Q b f δ c k) {δ' : ℝ} (le : δ ≤ δ') :
    Toast Q b f δ' c k := by
  have m (x) := mul_le_mul_of_nonneg_right le (Q.mass_nonneg x)
  refine ⟨?_, ⟨h.loss.phase.mono le, fun x => (h.loss.mass x).trans ?_⟩,
    h.passive, fun x => (h.move x).trans (m x)⟩
  · obtain ⟨g,l,p⟩ := h.quick
    exact ⟨g, ⟨l.charge, l.unit, fun x => (l.drift x).trans (m x), l.signal⟩,
      fun x => (p x).trans (m x)⟩
  · simpa [add_mul] using m x

open UpperHalfPlane (I)

open Filter Topology

variable {M : Type} {X Y : Dial} {u : Parcel M X Y}
    {G : Detect.Signal.Grid} {bx by' : ℚ} {L : Filter (Task M)}
    {x : X.C.Obj → ℝ} {y : Y.C.Obj → ℝ}

/-- Toast all required T bows eventually in the filter: the appellation
    promises the engine through the aperture and realized T. -/
lemma Scintillates.toast
    (h : Scintillates u G bx by' L x y)
    (tends : Tendsto (fun τ => τ.a) L (𝓝 0))
    (ux : Adjacent X 1 x 0) (charge : IsCharge (C := X.C.triCat) x)
    (fee : cost G.s ≤ c) (ready : G.ready (heights X))
    {m : Meter} (exponent : m.g ≤ G.g)
    (hδ : 0 < δ) (k : ℕ) :
    ∀ᶠ τ in L, ∀ op ∈ (u τ).T (τ.label + bx * τ.a), ∀ s,
      Engine X (cashBow τ.mask op) m (u τ).rate τ.a
        (((τ.label + bx * τ.a : ℚ) : ℝ) - τ.label) s →
      ∀ K (d : Scalary (heights X) K (u τ).rate),
        Toast (X.price I) (dress (cashBow τ.mask op) K d.exact) x δ c k := by
  let v := min δ 1
  have hv : 0 < v := lt_min hδ one_pos
  have a : Tendsto (fun τ : Task M => (τ.a:ℝ)) L (𝓝 0) := by
    have ct : Continuous (fun x : ℚ => (x:ℝ)) := by fun_prop
    simpa [Function.comp_def] using (ct.tendsto 0).comp tends
  have w : Tendsto (fun τ : Task M => thresholdCost m τ.a
      (((τ.label + bx * τ.a : ℚ) : ℝ) - τ.label)) L (𝓝 0) := by
    simpa [thresholdCost] using
      (a.add (a.const_mul (bx:ℝ)).abs).const_mul m.R
  filter_upwards [h (v/8) (by positivity),
    w.eventually (ge_mem_nhds (pow_pos hv G.g)),
    (w.mul_const ((256*(k:ℝ))^G.g)).eventually (ge_mem_nhds
      (show (0:ℝ) * (256*k)^G.g < 1 by simp))]
    with τ i tiny long op mem s eng K d
  have bit := eng.socket d exponent
  have step := i.quick ux charge (by positivity) (show _ ≤ v by linarith)
    fee ready mem eng exponent (le_trans tiny
      (pow_le_one₀ hv.le (min_le_right _ _))) long d
  apply Toast.mono (δ := v) _ (min_le_left _ _)
  have fit : thresholdCost m τ.a
      (((τ.label + bx * τ.a : ℚ) : ℝ) - τ.label) ≤ v ^ G.g * 1 := by
    rwa [mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨g,l,p⟩ := step
    exact ⟨g,p,l.symm⟩
  · simpa using bit.loss 1 v le_rfl hv (min_le_right _ _) fit
  · simpa using bit.src 1 le_rfl
  · intro x
    simpa using (eng.drift d exponent le_rfl hv (min_le_right _ _) fit x).charge

/-- Return to native reading scale. Only needs unit at the current berth
    (not upstairs). -/
lemma Toast.awake {r : ℝ} (r1 : 1 ≤ r) (h : Toast Q b f δ c k)
    (peak : ∀ x, |r * f x| ≤ Q.mass x) (e : 0 ≤ δ) :
    Toast Q b (r • f) (2*r*δ) (r*c) k := by
  have rp : 0 ≤ r := zero_le_one.trans r1
  have p : 0 ≤ r * δ := by positivity
  have po : 0 < 1 + r * δ := by positivity
  let s := r / (1 + r*δ)
  have sn : 0 ≤ s := by unfold s; positivity
  have sr : s ≤ r := by
    apply (div_le_iff₀ po).mpr
    nlinarith
  have dg : δ ≤ 2*r*δ := by nlinarith
  obtain ⟨g,j,close⟩ := h.quick
  have unit (x) : |s * g x| ≤ Q.mass x := by
    rw [abs_mul, abs_of_nonneg sn, div_mul_eq_mul_div]
    apply (div_le_iff₀ po).mpr
    calc
      _ ≤ r * (|f x| + |f x - g x|) := by
        gcongr
        simpa using abs_sub (f x) (f x - g x)
      _ ≤ _ := by
        have := peak x
        rw [abs_mul, abs_of_nonneg rp] at this
        nlinarith [close x, mul_le_mul_of_nonneg_left (close x) rp]
  refine ⟨⟨s • g, ⟨?_, unit, ?_, ?_⟩, ?_⟩, (h.mono dg).loss, h.passive, (h.mono dg).move⟩
  · intro _ _ _ ext
    simp [j.charge ext, mul_add]
  · intro x
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg sn]
    exact (mul_le_mul (sr.trans (show r ≤ 2 * r by linarith)) (j.drift x)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · intro n pn kn _ x stripe
    have before := j.signal n pn kn stripe
    simp only [zero_mul, add_zero] at before ⊢
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg sn]
    exact (mul_le_mul sr before (abs_nonneg _) rp).trans_eq (mul_assoc ..).symm
  · intro x
    change |r * _ - s * _| ≤ _
    have e' : s * (1+r*δ) = r := div_mul_cancel₀ _ po.ne'
    rw [show r * f x - s * g x =
      r * (f x - g x) + (r*δ) * (s * g x) by linear_combination -g x * e']
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul (r * δ), abs_of_nonneg rp, abs_of_nonneg p]
    exact (add_le_add (mul_le_mul_of_nonneg_left (close x) rp)
      (mul_le_mul_of_nonneg_left (unit x) p)).trans_eq (by ring)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
