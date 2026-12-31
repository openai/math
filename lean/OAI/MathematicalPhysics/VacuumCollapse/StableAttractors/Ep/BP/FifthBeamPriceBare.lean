module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BP.FifthBeamPriceWitness
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamMore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamRowLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamRun
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Bd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds

/-!
# Bare operations (Beam.5)

The `Mask`s here can have one or several distinguished slots A
and can have additional, passive slots (in the relay variation).
These passive inputs may be completely polychromatic. Only the
distinguished slots are rescaled/clipped, each supporting a single
harmonic. Price witness analysis for the designated readout gives
complex homogeneity in those slots on the small disk, since every
contributing list has *exactly one* occurrence in each of them.

We extend this bare operation to profiles of arbitrary moderate
size using representatives normalized by `Cell.shrink`, i.e.,
using the small solver disk as a gauge. `Good.modt_hom` shows
independence, modulo negligible, of normalization. Equivalently
we can use a fixed power of K to normalize all slots simultaneously
(`Good.cast`), and indeed any family of inputs with a common price.
This easily gives bounds, plot laws and agreement up to a given time,
and we also recover additivity: the slot map is its own derivative
by homogeneity.

See `RowAPI`, `ResponseAPI` for concluding the laws.
For price propagation later we also relate solve on masked
inputs directly to bare operations (`report` lemmas).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BP

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Fifth.Like -- ≈ₖ: equality modulo negligible

open Fifth
variable [Epoch]

open scoped Price
open Cell Scale Far

/-! ## Loading a monochrome mask -/

abbrev p (c : ℋ Cell) := 20 + duration c
abbrev Inputs := Addr → Profile

def Mask.feed (M : Mask) (u : Feed) (v : Inputs) : Feed :=
  fun i => if i ∈ M.A then pulse (M.tone i) (v i) else u i

/-- Admissible background (for the passive inputs). -/
structure Bg (c : ℋ Cell) (M : ℋ Mask) (e : ℝ) (u : ℋ Feed) : Prop where
  pass : Fed M.P e (p c) u
  off : Ev (∀ i ∈ c.inputs, i ∉ M.A → i ∉ M.P → u i = 0)

def Ready (M : ℋ Mask) (e b : ℝ) (v : ℋ Inputs) : Prop :=
  ∀ i : ℋ Addr, Ev (i ∈ M.A) → K.Rapid (e-a) b (v i)

variable {c : ℋ Cell} {M : ℋ Mask} {e b b' : ℝ} {u u' : ℋ Feed} {v v' : ℋ Inputs}
    {m : PlotKind} {i : ℋ Addr} {L : ℋ (Entry →ₗ[ℂ] Val)} {f : ℋ LF}

namespace Bg

lemma zero : Bg c M e 0 := ⟨.zero, by evt []; intros; rfl⟩

lemma shift (h : Bg c M e u) (ep : ℋ ℤ) : Bg (c.shift ep) M e u :=
  ⟨by unfold p; rw [duration_shift]; exact h.pass, h.off⟩

lemma flip (h : Bg c M e u) : Bg c M.flip e (fun i => (u i).flip) := by
  refine ⟨fun i hi => (h.pass i hi).flip, ?_⟩
  evt [h.off]
  intro i hi ha hp
  rw [h.off i hi ha hp, HTrace.flip_zero]

omit [Epoch] in
lemma feed_on (ha : Ev (i ∈ M.A)) :
    Ev (pulse (M.tone i) (v i) = M.feed u v i) := by evt [ha]; simp [Mask.feed, ha]

omit [Epoch] in
lemma feed_off (ha : Ev (i ∉ M.A)) :
    Ev (u i = M.feed u v i) := by evt [ha]; simp [Mask.feed, ha]

lemma feed_zero (h : Bg c M e u) (hi : Ev (i ∈ c.inputs)) (ha : Ev (i ∉ M.A))
    (hp : ¬ Ev (i ∈ M.P)) :
    Ev (0 = M.feed u v i) := by
  evt [h.off, hi, ha, Ev.not_iff.mpr hp] with ho hi ha hp
  simp [Mask.feed, ha, ho i hi ha hp]

lemma disk (h : Bg c M e u) (hm : Good c M) (hv : Ready M e (p c) v) :
    disk c e (M.feed u v) := by
  intro i hi
  by_cases ha : Ev (i ∈ M.A)
  · exact (safe_pulse (hm.tone i ha) (hv i ha)).congr (feed_on ha)
  rw [← Ev.not_iff] at ha
  by_cases hp : Ev (i ∈ M.P)
  · exact (h.pass i hp).congr (feed_off ha)
  · exact Safe.zero.congr (h.feed_zero hi ha hp)

lemma cong (h : Bg c M e u) (h' : Bg c M e u') (hu : FedEq M.P u u')
    (hv : ∀ i : ℋ Addr, Ev (i ∈ M.A) → K.Similar (v i) (v' i)) :
    FedEq c.inputs (M.feed u v) (M.feed u' v') := by
  intro i hi
  by_cases ha : Ev (i ∈ M.A)
  · exact ((hv i ha).pulse _).congr (feed_on ha) (feed_on ha)
  rw [← Ev.not_iff] at ha
  by_cases hp : Ev (i ∈ M.P)
  · exact (hu i hp).congr (feed_off ha) (feed_off ha)
  · exact TrSimilar.refl.congr (h.feed_zero hi ha hp) (h'.feed_zero hi ha hp)

lemma plot {u : ℋ (ℝ → Feed)} {v : ℋ (ℝ → Inputs)}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → Bg c M e (u t))
    (pu : FedPlots M.P m u)
    (pv : ∀ i : ℋ Addr, Ev (i ∈ M.A) → K.Plots m (fun t => v t i)) :
    FedPlots c.inputs m (fun t => M.feed (u t) (v t)) := by
  intro i hi
  by_cases ha : Ev (i ∈ M.A)
  · exact ((pv i ha).pulse _).congr fun _ _ => feed_on ha
  rw [← Ev.not_iff] at ha
  by_cases hp : Ev (i ∈ M.P)
  · exact (pu i hp).congr fun _ _ => feed_off ha
  · exact TrPlots.zero.congr fun t ht => (h t ht).feed_zero hi ha hp

lemma fit (h : Bg c M e u) : Fit c.inputs M (fun _ => M.feed u v) := by
  intro w hw onw
  obtain ⟨_, hv⟩ := onw
  by_contra hw'
  refine hv (Vanish.zero.congr ?_)
  evt [h.off, hw, Ev.not_iff.mpr hw'] with ho hw hw'
  unfold Mask.feed
  split
  · rename_i ha
    rw [pulse, ite_eq_right fun he => hw' (Or.inl ⟨ha, he⟩)]
  · rename_i ha
    rw [ho _ hw ha (fun he => hw' (Or.inr he))]; rfl

end Bg

/-! ## Two normalizations: shrink to disk and uniform K-power -/

def sc [Cur] (c : Cell) (v : Inputs) (i : Addr) := c.shrink (v i)

lemma shrink_star [Cur] (c : Cell) (v : Profile) :
    c.shrink (star v) = c.shrink v := by simp [shrink]

lemma shrink_good [BeamOK] (hc : Ev c.Ok) {v : ℋ Profile} (hv : K.Rapid (e-a) b v) :
    K.Modt (c.shrink v) ∧ K.Modt (c.shrink v)⁻¹ ∧ Ev (c.shrink v ≠ 0) ∧
      K.Rapid (e-a) (p c) (c.shrink v • v) := by
  let r : ℋ ℝ := Real.exp (-mark (c.outEp - c.ep)) * K.val ^ (-20 : ℝ)
  have hr : K.Mag (-(p c)) r := by
    rw [show -(p c) = -duration c + -20 by unfold p; ring]
    refine ((duration_epoch hc).inv.mul (K.pow_mag _)).congr ?_
    evt []; simp only [r, mark_sub, Real.exp_neg]
  obtain ⟨s, _, _, hd, hv'⟩ := Bd.breadth hv.pays
  have hs : K.Mag (-(p c)-s) (c.shrink v) := hr.div hd
  have hv' : K.Rapid (e-a) (-s) v := hv.renew (by simpa [Pays] using hv')
  exact ⟨hs.bd.modt, hs.inv.bd.modt, hs.lo.ne_zero, (hv'.smul hs.bd).mono le_rfl (by price)⟩

omit [Epoch] in
lemma uniform {E : Type*} [Norm E] {s : ℋ (Finset Addr)} {z : ℋ (Addr → E)}
    (hz : ∀ i : ℋ Addr, Ev (i ∈ s) → K.Modt (z i)) :
    ∃ r : ℝ, ∀ i : ℋ Addr, Ev (i ∈ s) → K.Bd r (z i) := by
  obtain ⟨r, hr⟩ := Modt.uniform (Sat.ev _) hz
  exact ⟨r, fun i hi => Bd.of_le (hr i hi)⟩

def Mask.factor [Cur] (M : Mask) (r : ℝ) : ℝ :=
  ∏ _ ∈ M.A, K.val ^ r

lemma Good.mag (h : Good c M) (r : ℝ) :
    K.Mag (size M.A * r) (M.factor r) := by
  obtain ⟨k, _, hk⟩ := Ev.exists_mem_const (Set.finite_Iic (4 : ℕ)) h.few
  rw [size_eq hk, mul_comm]
  refine ((K.pow_mag r).pow k).congr ?_
  evt [hk]; rw [Mask.factor, Finset.prod_const, hk]

def zoom [Cur] (c : Cell) (v : Inputs) : Inputs := fun i => sc c v i • v i

def Mask.prod [Cur] (M : Mask) (c : Cell) (v : Inputs) : ℝ := ∏ i ∈ M.A, sc c v i

omit [Epoch] in
lemma modt_real {r : ℋ ℝ} (hr : K.Modt r) : K.Modt (r : ℋ ℂ) :=
  let ⟨_, hb⟩ := hr; (real_bd hb).modt

namespace Ready

lemma const {y : ℋ Profile} (hy : K.Rapid (e-a) b y) :
    Ready M e b (fun _ => y) := fun _ _ => hy

lemma mono (h : Ready M e b v) (hb : b' ≤ b) : Ready M e b' v :=
  fun i hi => (h i hi).mono le_rfl hb

lemma cast (h : Ready M e b v) : Ready M e (p c) (K.val ^ (b-p c) • v) :=
  fun i hi => ((h i hi).smul (K.pow_mag _).bd).mono le_rfl (by price)

variable [BeamOK]

lemma zoom' (h : Ready M e b v) (hm : Good c M) : Ready M e (p c) (zoom c v) :=
  fun i hi => (shrink_good hm.ok (h i hi)).2.2.2

lemma shrink_ne (h : Ready M e b v) (hm : Good c M) :
    Ev (∀ i ∈ M.A, sc c v i ≠ 0) :=
  Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => (shrink_good hm.ok (h i hi)).2.2.1

lemma prod_ne (h : Ready M e b v) (hm : Good c M) : Ev (M.prod c v ≠ 0) := by
  evt [h.shrink_ne hm] with hn
  exact Finset.prod_ne_zero_iff.mpr hn

lemma inv_modt (h : Ready M e b v) (hm : Good c M) : K.Modt (M.prod c v)⁻¹ := by
  let z : ℋ (Addr → ℝ) := fun i => (sc c v i)⁻¹
  obtain ⟨_, hr⟩ := uniform (z := z) fun i hi => (shrink_good hm.ok (h i hi)).2.1
  exact (few_prod hm.few hr).modt.congr (Ev.all (Finset.prod_inv_distrib _))

end Ready

/-! ## Extending bare operations -/

section
variable [Cur]

/-- Readout (of raw solution) on the mask. -/
def Mask.test (M : Mask) (c : Cell) (f : LF) (L : Entry →ₗ[ℂ] Val) (u : Feed) (v : Inputs) :=
  L (c.raw f (M.feed u v))

/-- Extension by homogeneity using shrink. -/
def Mask.bare (M : Mask) (c : Cell) (f : LF) (L : Entry →ₗ[ℂ] Val) (u : Feed) (v : Inputs) :=
  (M.prod c v)⁻¹ • M.test c f L u (zoom c v)
end

namespace Good
variable [BeamOK] {z : ℋ (Addr → ℂ)}

section Point
variable (h : Good c M) (hf : BeamLF e f) (hl : Obs c (M.goal c) @L) (hu : Bg c M e u)
include h hf hl hu

lemma small_hom (hv : Ready M e (p c) v) (hz : ∀ i : ℋ Addr, Ev (i ∈ M.A) → K.Bd 0 (z i))
    (he : Ev (∀ i ∈ M.A, v' i = z i • v i)) :
    M.test c f L u v' ≈ₖ (∏ i ∈ M.A, z i) • M.test c f L u v := by
  refine Like.trans (Like.of_eq ?_) (h.scale (hl.raw h.ok hf)
    (fun _ => hu.disk h hv) hu.fit hz)
  evt [he]
  unfold Mask.test
  congr 2
  funext i n
  unfold Paint Mask.ink Mask.feed
  by_cases hi : i ∈ M.A
  · simp [hi, he i hi, pulse]
  · simp [hi]

lemma modt_hom (hv : Ready M e (p c) v) (hv' : Ready M e (p c) v')
    (hz : ∀ i : ℋ Addr, Ev (i ∈ M.A) → K.Modt (z i))
    (he : Ev (∀ i ∈ M.A, v' i = z i • v i)) :
    M.test c f L u v' ≈ₖ (∏ i ∈ M.A, z i) • M.test c f L u v := by
  obtain ⟨b, hb⟩ := uniform hz
  -- For large multipliers, compare through a further common shrinking
  -- by K^r so everything is in the regime of `small_hom`.
  let r := min (-b) 0
  let v₀ : ℋ Inputs := coin r • v'
  have H₁ := h.small_hom hf hl hu hv' (z := fun _ => coin r) (v' := v₀)
    (fun _ _ => (coin_bd _).mono (min_le_right _ _)) (by evt []; intros; rfl)
  have H₂ := h.small_hom hf hl hu hv (z := fun i => coin r * z i) (v' := v₀)
    (fun i hi => ((coin_bd r).mul (hb i hi)).mono (by unfold r; price))
    (by evt [he]; intro i hi; simp [v₀, he i hi, mul_smul])
  simp only [Finset.prod_mul_distrib, mul_smul] at H₂
  have H := H₁.symm.trans H₂
  simp only [coin, ← Complex.ofReal_prod, Complex.coe_smul] at H
  have hm := h.mag r
  refine (Like.of_eq ?_).trans ((H.smul hm.inv.bd.modt).trans (Like.of_eq ?_))
  · evt [hm.lo.ne_zero] with hn
    exact (inv_smul_smul₀ hn _).symm
  · evt [hm.lo.ne_zero] with hn
    exact inv_smul_smul₀ hn _

/-- Change of normalization (shrink to any disk inputs on active slots). -/
lemma unscale (hv : Ready M e b v) (hv' : Ready M e (p c) v')
    (hz : ∀ i : ℋ Addr, Ev (i ∈ M.A) → K.Modt (z i))
    (he : Ev (∀ i ∈ M.A, v' i = z i • v i)) :
    M.test c f L u v' ≈ₖ (∏ i ∈ M.A, z i) • M.bare c f L u v := by
  let y : ℋ (Addr → ℂ) := fun i => z i * (((sc c v i)⁻¹ : ℝ) : ℂ)
  have H := h.modt_hom hf hl hu (hv.zoom' h) hv' (z := y)
    (fun i hi => (hz i hi).mul (modt_real (shrink_good h.ok (hv i hi)).2.1))
    (by
      evt [he, hv.shrink_ne h] with he hn
      intro i hi
      unfold y
      rw [he i hi, mul_smul, zoom, Complex.coe_smul, inv_smul_smul₀ (hn i hi)])
  simp only [y, Finset.prod_mul_distrib, ← Complex.ofReal_prod, Finset.prod_inv_distrib,
    mul_smul, Complex.coe_smul] at H
  exact H

lemma small (hv : Ready M e (p c) v) :
    M.test c f L u v ≈ₖ M.bare c f L u v := by
  simpa using h.unscale hf hl hu hv hv (z := fun _ => 1)
    (fun _ _ => (K.const_bd _).modt) (by evt []; simp)

/-- In particular, cast to power normalization. -/
lemma cast (hv : Ready M e b v) :
    M.bare c f L u v ≈ₖ
      (M.factor (b-p c))⁻¹ • M.test c f L u (K.val ^ (b-p c) • v) := by
  have H := h.unscale hf hl hu hv hv.cast (z := fun _ => coin (b-p c))
    (fun _ _ => (coin_bd _).modt)
    (by evt []; intros; rw [coin, Complex.coe_smul]; rfl)
  simp only [coin, ← Complex.ofReal_prod, Complex.coe_smul] at H
  have hm := h.mag (b-p c)
  refine (Like.of_eq ?_).trans (H.symm.smul hm.inv.bd.modt)
  evt [hm.lo.ne_zero] with hn
  exact (inv_smul_smul₀ hn _).symm

lemma bound (hv : Ready M e b v) :
    K.Bd (-(size M.A * (b-p c) + 15)) (M.bare c f L u v) :=
  (h.cast hf hl hu hv).bd (((h.mag _).inv.bd.smul
    (hl.raw_bd h.ok hf (hu.disk h hv.cast))).mono (by price))

lemma smul (hv : Ready M e b v)
    (hz : ∀ i : ℋ Addr, Ev (i ∈ M.A) → K.Modt (z i))
    (he : Ev (∀ i ∈ M.A, v' i = z i • v i)) :
    M.bare c f L u v' ≈ₖ (∏ i ∈ M.A, z i) • M.bare c f L u v := by
  obtain ⟨r, hr⟩ := uniform hz
  have hv' : Ready M e (b-r) v' := fun i hi =>
    ((hv i hi).smul (hr i hi)).congr (by evt [he, hi]; exact (he _ hi).symm)
  have H := h.unscale hf hl hu hv (hv'.zoom' h) (z := fun i => sc c v' i * z i)
    (fun i hi => (modt_real (shrink_good h.ok (hv' i hi)).1).mul (hz i hi))
    (by evt [he]; intro i hi; rw [zoom, he _ hi, mul_smul, Complex.coe_smul])
  simp only [Finset.prod_mul_distrib, ← Complex.ofReal_prod, mul_smul, Complex.coe_smul] at H
  refine (H.smul (hv'.inv_modt h)).trans (Like.of_eq ?_)
  evt [hv'.prod_ne h] with hn
  exact inv_smul_smul₀ hn _

end Point

lemma plot (h : Good c M) (hl : Obs c (M.goal c) @L)
    {f : ℋ (ℝ → LF)} {u : ℋ (ℝ → Feed)} {v : ℋ (ℝ → Inputs)}
    (hf : ∀ t : ℋ ℝ, K.PlotDom m t → BeamLF e (f t))
    (hu : ∀ t : ℋ ℝ, K.PlotDom m t → Bg c M e (u t))
    (hv : ∀ t : ℋ ℝ, K.PlotDom m t → Ready M e b (v t))
    (pf : (view c).Plot m f)
    (pu : FedPlots M.P m u)
    (pv : ∀ i : ℋ Addr, Ev (i ∈ M.A) → K.Plots m (fun t => v t i)) :
    K.Plot m (fun t => M.bare c (f t) L (u t) (v t)) := by
  have H := hl.plot h.ok (raw_plots h.ok hf
    (fun t ht => (hu t ht).disk h (hv t ht).cast) pf
    (Bg.plot (v := fun t => K.val ^ (b-p c) • v t) hu pu
      (fun i hi => (pv i hi).smul (.const (K.pow_mag _).bd.modt))))
  exact (Plot.smul (.const (h.mag _).inv.bd.modt) H).congr_negl
    fun t ht => (h.cast (hf t ht) hl (hu t ht) (hv t ht)).symm

lemma sync (h : Good c M) {τ : RefTime} {f' : ℋ LF} {L' : ℋ (Entry →ₗ[ℂ] Val)}
    (hl : Obs c (M.goal c) @L)
    (hl' : Obs (c.shift τ.epochs) (M.goal (c.shift τ.epochs)) @L')
    (rel : ∀ z z' : ℋ Entry, EntrySync (view c) τ z z' → L z ≈ₖ L' z')
    (hf : BeamLF e f) (hf' : BeamLF e f') (hu : Bg c M e u) (hu' : Bg c M e u')
    (hv : Ready M e b v) (hv' : Ready M e b' v')
    (he : τ.Agrees (view c) f f') (huu : FedEq M.P u u')
    (hvv : τ.has (mark c.ep) → ∀ i : ℋ Addr, Ev (i ∈ M.A) → K.Similar (v i) (v' i)) :
    M.bare c f L u v ≈ₖ M.bare (c.shift τ.epochs) f' L' u' v' := by
  replace hv := hv.mono (min_le_left b b')
  replace hv' := hv'.mono (min_le_right b b')
  have H := (h.shift _).cast hf' hl' (hu'.shift _) hv'
  unfold p at H
  rw [duration_shift] at H
  refine (h.cast hf hl hu hv).trans (Like.trans ?_ H.symm)
  have H' := raw_sync h.ok hf hf' (hu.disk h hv.cast) (hu'.disk h hv'.cast) he
    fun ht => hu.cong hu' huu fun i hi => by
      simp only [Pi.smul_apply]
      exact (hvv ht i hi).smul (K.pow_mag (min b b'-p c)).bd.modt
  exact (rel _ _ H').smul (h.mag _).inv.bd.modt

end Good

def reflect (u : Feed) : Feed := fun i => (u i).flip

namespace Mask

omit [Epoch] in
lemma feed_flip (M : Mask) (u : Feed) (v : Inputs) :
    M.flip.feed (reflect u) (star v) = reflect (M.feed u v) := by
  funext i n
  by_cases hi : i ∈ M.A
  · by_cases hn : n = -M.tone i <;>
      simp [feed, reflect, hi, flip, HTrace.flip, pulse, neg_eq_iff_eq_neg, hn]
  · simp [feed, reflect, hi, flip]

lemma sc_star [Cur] (c : Cell) (v : Inputs) :
    sc c (star v) = sc c v := by funext i; exact shrink_star _ _

lemma zoom_star [Cur] (c : Cell) (v : Inputs) :
    zoom c (star v) = star (zoom c v) := by
  funext i
  simp only [zoom, sc_star, Pi.star_apply, star_smul, star_trivial]

end Mask

variable [BeamOK]

lemma Good.star_rel (h : Good c M) {L' : ℋ (Entry →ₗ[ℂ] Val)}
    (hl : Obs c (M.flip.goal c) @L') (rel : Ev (∀ z : Entry, L' z.flip = star (L z)))
    (hf : BeamLF e f) (hu : Bg c M e u) (hv : Ready M e b v) :
    M.flip.bare c f L' (reflect u) (star v) ≈ₖ star (M.bare c f L u v) := by
  have H := hl.cong h.ok (raw_flip h.ok hf (hu.disk h (hv.zoom' h)))
  simp only [Mask.bare, Mask.prod, Mask.sc_star, Mask.test, Mask.zoom_star, Mask.feed_flip]
  refine (H.smul (hv.inv_modt h)).trans (Like.of_eq ?_)
  evt [rel]; rw [star_smul, rel]; rfl

/-! ## Additivity on an active slot -/

omit [Epoch] [BeamOK] in
lemma via_polar {d : ℝ} {T : ℋ (Profile → Val)}
    (ha : K.ArcMap (K.Rapid d b) T)
    (hs : ∀ x : ℋ Profile, K.Rapid d b x → ∀ t : ℋ ℝ, K.Bd 0 t → T (t • x) ≈ₖ t • T x)
    {x y : ℋ Profile} (hx : K.Rapid d b x) (hy : K.Rapid d b y) :
    T (x+y) ≈ₖ T x + T y := by
  have hd : K.IsDisk (K.Rapid d b (E := X 3) (F := Val)) :=
    ⟨.zero, fun hu hv => hu.add hv, fun ht hu => hu.smul_zero ht⟩
  have hp (x : ℋ Profile) (hx : K.Rapid d b x) : K.polarD x T 0 ≈ₖ T x := by
    simpa [polarD, pcoeff_arc_smul] using like_pcoeff (m := .arc)
      (f := fun t => T (t • x)) (g := fun t => t • T x) (hs x hx) 1
  exact (hp _ (hx.add hy)).symm.trans (Like.trans (ha.polarD_add hd hx hy .zero)
    ((hp _ hx).add (hp _ hy)))

lemma Good.add_slot (h : Good c M) (hf : BeamLF e f) (hl : Obs c (M.goal c) @L) (hu : Bg c M e u)
    (hi : Ev (i ∈ M.A)) (hv : Ready M e b v)
    {F : ℋ (Profile → Inputs)}
    (he : Ev (∀ x, ∀ j ∈ M.A, F x j = if j = i then x else v j))
    {x y : ℋ Profile} (hx : K.Rapid (e-a) b x) (hy : K.Rapid (e-a) b y) :
    M.bare c f L u (F (x+y)) ≈ₖ M.bare c f L u (F x) + M.bare c f L u (F y) := by
  -- Need analyticity on lines and homogeneity (`via_polar`);
  -- check on varying just the given active slot, applying `plot` and `smul`.
  have hF (x : ℋ Profile) (hx : K.Rapid (e-a) b x) : Ready M e b (F x) := by
    intro j hj
    by_cases hji : Ev (j = i)
    · exact hx.congr (by evt [he, hj, hji]; rw [he _ _ hj, ite_eq_left hji])
    · rw [← Ev.not_iff] at hji
      exact (hv j hj).congr (by evt [he, hj, hji]; rw [he _ _ hj, ite_eq_right hji])
  refine via_polar (T := fun w => M.bare c f L u (F w)) ?_ ?_ hx hy
  · intro x y hx hy
    refine h.plot hl (fun _ _ => hf) (fun _ _ => hu) (fun _ ht => hF _ (hx.add (hy.smul_zero ht)))
      (fixed hf c) (fun j hj => .const (hu.pass j hj).pays) ?_
    intro j hj
    by_cases hji : Ev (j = i)
    · exact ((Plots.const hx.pays).add ((Plots.const hy.pays).smul (K.plot_id _))).congr
        fun _ _ => by evt [he, hj, hji]; rw [he _ _ hj, ite_eq_left hji]
    · rw [← Ev.not_iff] at hji
      exact (Plots.const (hv j hj).pays).congr fun _ _ => by
        evt [he, hj, hji]; rw [he _ _ hj, ite_eq_right hji]
  · intro x hx t ht
    refine Like.trans (h.smul hf hl hu (hF x hx) (z := fun j => if j = i then t else 1) ?_ ?_)
      (Like.of_eq ?_)
    · intro j _
      by_cases hji : Ev (j = i)
      · exact (real_bd ht).modt.congr (by evt [hji]; rw [ite_eq_left hji])
      · exact (K.const_bd _).modt.congr (by evt [Ev.not_iff.mpr hji] with hji; rw [ite_eq_right hji])
    · evt [he]; intro j hj
      rw [he _ _ hj, he _ _ hj]
      split <;> simp
    · evt [hi]; simp [hi]

section
variable {x y : ℋ Profile}

lemma Good.add_one (h : Good c M) (hf : BeamLF e f) (hl : Obs c (M.goal c) @L) (hu : Bg c M e u)
    (hi : Ev (M.A = {i})) (hx : K.Rapid (e-a) b x) (hy : K.Rapid (e-a) b' y) :
    M.bare c f L u (fun _ => x+y) ≈ₖ
      M.bare c f L u (fun _ => x) + M.bare c f L u (fun _ => y) :=
  h.add_slot hf hl hu (i := i) (by evt [hi]; simp [hi])
    (v := 0) (fun _ _ => Rapid.zero) (F := fun x _ => x) (by evt [hi]; simp [hi])
    (hx.mono le_rfl (min_le_left b b')) (hy.mono le_rfl (min_le_right _ _))

lemma Good.smul_one (h : Good c M) (hf : BeamLF e f) (hl : Obs c (M.goal c) @L) (hu : Bg c M e u)
    (hi : Ev (M.A = {i})) (hx : K.Rapid (e-a) b x) {z : ℋ ℂ} (hz : K.Modt z) :
    M.bare c f L u (fun _ => z • x) ≈ₖ z • M.bare c f L u (fun _ => x) :=
  (h.smul hf hl hu (v := fun _ => x) (fun _ _ => hx) (z := fun _ => z)
    (fun _ _ => hz) (by evt []; intros; rfl)).trans (Like.of_eq (by evt [hi]; simp [hi]))

end

/-! ## Application at cuts -/

def Mask.send [Cur] (M : Mask) (c : Cell) (f : LF) (u : Feed) (v : Inputs) : Profile :=
  (M.prod c v)⁻¹ • c.give (c.raw f (M.feed u (zoom c v))) M.out M.m

section
omit [BeamOK]

lemma cut_apply [Cur] (c : Cell) (i : Addr) (n : ℤ) (x : X 3) (z : Entry) :
    cut c i n x z = c.give z i n x := rfl

lemma send_apply [Cur] (c : Cell) (M : Mask) (f : LF) (u : Feed) (v : Inputs) (x : X 3) :
    M.send c f u v x = M.bare c f (cut c M.out M.m x) u v := by
  rw [Mask.bare, Mask.test, cut_apply, Mask.send, Pi.smul_apply]

omit [Epoch] in
lemma similar_of {v w : ℋ Profile} (h : ∀ x : ℋ (X 3), v x ≈ₖ w x) : K.Similar v w := h

end

namespace Good

lemma send_small (h : Good c M) (hf : BeamLF e f) (hu : Bg c M e u) (hv : Ready M e (p c) v) :
    K.Similar (c.give (c.raw f (M.feed u v)) M.out M.m) (M.send c f u v) := by
  refine similar_of fun x => ?_
  simp only [send_apply]
  simpa only [Mask.test, cut_apply] using h.small hf (h.cut x) hu hv

lemma send_rapid (h : Good c M) (hf : BeamLF e f) (hu : Bg c M e u) (hv : Ready M e b v) :
    K.Rapid (e-a) (size M.A * (b-p c) + 15) (M.send c f u v) := by
  have sol := raw_solution h.ok hf (hu.disk h (hv.zoom' h))
  obtain ⟨r, hr⟩ := hv.inv_modt h
  have h₀ : K.Rapid (e-a) (20-5-r) (M.send c f u v) :=
    ((sol.ends.finish _ h.slot).rapid M.m).smul hr
  apply h₀.renew
  intro x; simp only [send_apply]
  exact h.bound hf (h.cut x) hu hv

lemma send_star (h : Good c M) (hf : BeamLF e f) (hu : Bg c M e u) (hv : Ready M e b v) :
    K.Similar (M.flip.send c f (reflect u) (star v)) (star (M.send c f u v)) := by
  refine similar_of fun x => ?_
  simp only [Pi.star_apply, send_apply]
  refine h.star_rel (L := BP.cut c M.out M.m x) (h.flip.cut x) ?_ hf hu hv
  evt [give_flip c] with hf
  intro z
  rw [cut_apply, cut_apply]
  change c.give z.flip M.out (-M.m) x = star (c.give z M.out M.m x)
  rw [hf, HTrace.flip, neg_neg]
  rfl

lemma send_sync (h : Good c M) {τ : RefTime} {f' : ℋ LF}
    (hf : BeamLF e f) (hf' : BeamLF e f') (hu : Bg c M e u) (hu' : Bg c M e u')
    (hv : Ready M e b v) (hv' : Ready M e b' v')
    (ht : τ.has (mark c.outEp))
    (he : τ.Agrees (view c) f f') (huu : FedEq M.P u u')
    (hvv : ∀ i : ℋ Addr, Ev (i ∈ M.A) → K.Similar (v i) (v' i)) :
    K.Similar (M.send c f u v) (M.send (c.shift τ.epochs) f' u' v') := by
  refine similar_of fun x => ?_
  simp only [send_apply]
  refine h.sync (h.cut x) ((h.shift _).cut x) ?_ hf hf' hu hu' hv hv' he huu (fun _ => hvv)
  intro z z' hz
  simp only [cut_apply]
  exact give_sync h.ok hz ht _ h.slot M.m x

lemma send_plot (h : Good c M)
    {f : ℋ (ℝ → LF)} {u : ℋ (ℝ → Feed)} {v : ℋ (ℝ → Inputs)}
    (hf : ∀ t : ℋ ℝ, K.PlotDom m t → BeamLF e (f t))
    (hu : ∀ t : ℋ ℝ, K.PlotDom m t → Bg c M e (u t))
    (hv : ∀ t : ℋ ℝ, K.PlotDom m t → Ready M e b (v t))
    (pf : (view c).Plot m f) (pu : FedPlots M.P m u)
    (pv : ∀ i : ℋ Addr, Ev (i ∈ M.A) → K.Plots m (fun t => v t i)) :
    K.Plots m (fun t => M.send c (f t) (u t) (v t)) := by
  intro x; simp only [send_apply]
  exact h.plot (h.cut x) hf hu hv pf pu pv

lemma linear (h : Good c M) (hi : Ev (M.A = {i})) (hf : BeamLF e f) (hu : Bg c M e u) :
    ProfileLinear (e-a) (fun v => M.send c f u (fun _ => v)) where
  add hv hw := similar_of fun x => by
    simp only [Pi.add_apply, send_apply]
    exact h.add_one hf (h.cut x) hu hi hv hw
  smul hv _ hz := similar_of fun x => by
    simp only [Pi.smul_apply, send_apply]
    exact h.smul_one hf (h.cut x) hu hi hv hz

end Good

/-! ## Interpreting row, relay and pass operations -/

variable {g : ℋ Gate} {r : ℋ Row} {n : ℋ ℤ}

omit [BeamOK] in
lemma p_gate (g : ℋ Gate) (ep : ℋ ℤ) : p (gate g ep) = 20 := by
  rw [p, duration_none (Ev.all rfl), add_zero]

lemma row_size (hg : OnBoard g) (hr : Ev (g.HasRow r)) :
    size r.inputs = rowSize r ∧ 3 ≤ rowSize r ∧ rowSize r ≤ 4 := by
  have hw : Ev (r.WF g.ins g.outs) := by evt [at_gate hg, hr] with h hr; exact h.row hr
  refine ⟨stdPart_congr (by evt [hw]; rw [hw.card_inputs]), ?_⟩
  have he : Ev ((r.n : ℝ) = 3 ∨ (r.n : ℝ) = 4) := by evt [hw]; exact_mod_cast hw.arity
  rcases Ev.or_iff.mp he with h|h <;> rw [rowSize, stdPart_congr h, stdPart_const] <;> norm_num

section
omit [BeamOK]

lemma row_send [Cur] (f : LF) (g : Gate) (ep : ℤ) (r : Row) (n : ℤ) (v : Inputs) :
    rowOp f g ep r n v = (Mask.row r n).send (gate g ep) f 0 v := rfl

omit [Epoch] in
lemma shift_gate (g : Gate) (ep k : ℤ) :
    (gate g ep).shift k = gate g (ep+k) := rfl

lemma gate_out [Cur] (g : Gate) (ep : ℤ) : (gate g ep).outEp = ep := outEp_none rfl

omit [Epoch]

lemma row_flip (r : Row) (n : ℤ) : (Mask.row r n).flip = Mask.row r (-n) := by
  simp [Mask.flip, Mask.row, tone_neg]

lemma reflect_zero : reflect 0 = 0 := by funext i; exact HTrace.flip_zero
end

section
omit [BeamOK]

omit [Epoch] in
lemma relay_feed (g : Gate) (r : Row) (i : Addr) (n : ℤ) (u : Feed) (y : Profile) :
    (Mask.relay g r i n).feed u (fun _ => y) = r.signal i n u y := by
  funext j
  by_cases hi : j = i <;> simp [Mask.feed, Mask.relay, Row.signal, hi]

omit [Epoch] in
lemma relay_flip (g : Gate) (r : Row) (i : Addr) (n : ℤ) :
    (Mask.relay g r i n).flip = Mask.relay g r i (-n) := by
  simp [Mask.flip, Mask.relay, tone_neg]

lemma relay_send [Cur] (f : LF) (g : Gate) (ep : ℤ) (r : Row) (i : Addr) (n : ℤ) (u : Feed) :
    relayOp f g ep r i n u =
      fun v => (Mask.relay g r i n).send (gate g ep) f u (fun _ => v) := by
  funext v
  rw [Mask.send]
  unfold zoom sc
  rw [relay_feed]
  simp [Mask.prod, Mask.relay, sc, relayOp]

omit [Epoch] in
lemma size_one (i : ℋ Addr) : size {i} = 1 := by
  simpa using size_eq (s := {i}) (n := 1) (by evt []; simp)

end

lemma relay_bg (hg : OnBoard g)
    (ep : ℋ ℤ) (hu : Fed (g.ins.erase i) e 20 u) :
    Bg (gate g ep) (.relay g r i n) e u := by
  refine ⟨by rw [p_gate]; exact hu, ?_⟩
  evt [at_gate hg] with h
  intro j hj hna hnp
  apply (hnp _).elim
  rw [h.inputs] at hj
  exact Finset.mem_erase.mpr ⟨by simpa [Mask.relay] using hna, hj⟩

section
omit [BeamOK]

omit [Epoch] in
lemma one_feed (i : Addr) (n : ℤ) (v : Profile) :
    (Mask.one i n).feed 0 (fun _ => v) = pingFeed i n v := by
  funext j
  simp [Mask.feed, Mask.one, pingFeed, eq_comm]

omit [Epoch] in
lemma one_flip (i : Addr) (n : ℤ) : (Mask.one i n).flip = Mask.one i (-n) := rfl

lemma pass_send [Cur] (c : Cell) (f : LF) (i : Addr) (n : ℤ) :
    c.pass f i n = fun v => (Mask.one i n).send c f 0 (fun _ => v) := by
  funext v
  rw [Mask.send]
  unfold zoom sc
  rw [one_feed]
  simp [Mask.prod, Mask.one, sc, pass]

end

/-! ## The response inside a cell -/

omit [BeamOK] in
lemma ping_disk (h : Good c (.one i n)) {v : ℋ Profile} (hv : K.Rapid (e-a) (p c) v) :
    disk c e (pingFeed i n v) := by
  simpa only [one_feed] using Bg.zero.disk h (.const hv)

lemma cap_ping (h : Good c (.one i n)) (hf : BeamLF e f)
    {v : ℋ Profile} (hv : K.Rapid (e-a) (p c) v) :
    (view c).Cap e (c.raw f (pingFeed i n v) (.harm (c.port i) n)) :=
  ((raw_solution h.ok hf (ping_disk h hv)).bounds.env.band _ h.charge).cap

lemma cap_response (h : Good c (.one i n)) (hf : BeamLF e f)
    {v : ℋ Profile} (hv : K.Rapid (e-a) b v) :
    (view c).Cap e (c.response f i n v) := by
  obtain ⟨_, hs, _, hs'⟩ := shrink_good h.ok hv
  exact (cap_ping h hf hs').const_smul hs

omit [BeamOK] in
lemma response_apply [Cur] (c : Cell) (f : LF) (i : Addr) (n : ℤ) (v : Profile) (x : X 4) :
    c.response f i n v x =
      (Mask.one i n).bare c f (field ((Mask.one i n).charge c) x) 0 (fun _ => v) := by
  rw [Mask.bare, Mask.test]
  unfold zoom sc
  rw [one_feed, Mask.prod]
  simp only [Mask.one, Finset.prod_singleton]
  rfl

lemma null_sub (h : BeamCap e) {f g : ℋ CTenF} (hf : (view c).Cap e f) (hg : (view c).Cap e g)
    (he : ∀ x : ℋ (X 4), (view c).has x → f x ≈ₖ g x) :
    (view c).Null (f - g) :=
  null_of h (hf.sub hg) he

section

/-! ## Reading masked terms -/

section
omit [Epoch] [BeamOK]

private lemma keep_spots (M : Mask) (x : Pair) (d : Bool) (j : Addr) (n : ℤ) :
    keep x M.spots d j n = if (j ∈ M.A ∧ n = M.tone j) ∨ j ∈ M.P then x d j n else 0 := by
  simp [keep_apply, Set.indicator_apply, Mask.spots, Mask.passive]

lemma keep_one (i : Addr) (n : ℤ) (x : Pair) (d : Bool) :
    keep x (Mask.one i n).spots d = pingFeed i n (x d i n) := by
  funext j m
  simp only [keep_spots, pingFeed, Mask.one, Finset.mem_singleton]
  by_cases hj : j = i
  · subst j
    by_cases hm : m = n <;> simp [pulse, hm]
  · simp [hj, Ne.symm hj]

lemma keep_row (r : Row) (n : ℤ) (x : Pair) (d : Bool) :
    keep x (Mask.row r n).spots d = r.load n (r.read n (x d)) := by
  funext j m
  simp only [keep_spots, Row.load, Mask.row]
  by_cases hj : j ∈ r.inputs <;> by_cases hm : m = r.tone n j <;> simp [Row.read, pulse, hj, hm]

lemma keep_relay (g : Gate) (r : Row) (i : Addr) (n : ℤ) (x : Pair) (d : Bool)
    {j : Addr} (hj : j ∈ g.ins) :
    keep x (Mask.relay g r i n).spots d j = r.signal i n (x d) (r.read n (x d) i) j := by
  funext m
  simp only [keep_spots, Row.signal, Mask.relay, Finset.mem_singleton, Finset.mem_erase, hj]
  by_cases he : j = i
  · subst j
    by_cases hm : m = r.tone n i <;> simp [pulse, hm, Row.read]
  · simp [he]

end

def report [Cur] (c : Cell) (f : LF) (i : Addr) (n : ℤ) (x : Pair) :=
  c.give (c.solve f (x true) (x false) .act) i n

variable {x : ℋ Pair} {ep : ℋ ℤ}

lemma Good.report (h : Good c M) (hf : BeamLF e f) (hx : Disk c e x)
    (hu : Bg c M e u) (hv : Ready M e (p c) v)
    (he : FedEq M.P (x true) (x false))
    (hkeep : FedEq c.inputs (keep x M.spots true) (M.feed u v)) :
    K.Similar (report c f M.out M.m (keep x M.spots)) (M.send c f u v) :=
  ((give_eq h.ok (h.clipped hf hx he (hu.disk h hv) hkeep) _ h.slot).similar M.m).trans
    (h.send_small hf hu hv)

lemma report_one (h : Good c (.one i n)) (hf : BeamLF e f) (hx : Disk c e x) :
    K.Similar (report c f i n (keep x (Mask.one i n).spots)) (c.pass f i n (x true i n)) := by
  have hi : Ev (i ∈ c.inputs) := h.inputs (Ev.all (Finset.mem_singleton_self _))
  simp only [pass_send]
  refine h.report hf hx .zero (.const ((hx true i hi).rapid n)) ?_ (.of_eq ?_)
  · intro _ he
    simp [Mask.one] at he
  · evt []; rw [keep_one, one_feed]

lemma report_row (h : Good (gate g ep) (.row r n)) (hf : BeamLF e f) (hx : Disk (gate g ep) e x) :
    K.Similar (report (gate g ep) f r.out n (keep x (Mask.row r n).spots))
      (rowOp f g ep r n (r.read n (x true))) := by
  simp only [row_send]
  refine h.report hf hx .zero (fun j hj => (hx true j (h.inputs hj)).rapid _) ?_ (.of_eq ?_)
  · intro _ he
    simp [Mask.row] at he
  · evt []; rw [keep_row]; rfl

lemma report_relay (hg : OnBoard g) (h : Good (gate g ep) (.relay g r i n)) (hf : BeamLF e f)
    (hx : Disk (gate g ep) e x) (he : FedEq (g.ins.erase i) (x true) (x false)) :
    K.Similar (report (gate g ep) f r.out n (keep x (Mask.relay g r i n).spots))
      (relayOp f g ep r i n (x true) (r.read n (x true) i)) := by
  have hs : Ev (g.ins.erase i ⊆ (gate g ep).inputs) := by
    evt [at_gate hg] with h'
    rw [h'.inputs]
    exact Finset.erase_subset _ _
  have hu : Fed (g.ins.erase i) e 20 (x true) := (Fed.subset (hx true) hs).mono le_rfl
    (p_gate g ep).ge
  have hi : Ev (i ∈ (gate g ep).inputs) := h.inputs (Ev.all (Finset.mem_singleton_self _))
  simp only [relay_send]
  refine h.report hf hx (relay_bg hg ep hu) (.const ((hx true i hi).rapid _)) he ?_
  intro j hj
  refine TrSimilar.of_eq ?_
  evt [at_gate hg, hj] with h' hj
  rw [h'.inputs] at hj
  rw [relay_feed, keep_relay _ _ _ _ _ _ hj]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BP
