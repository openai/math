module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Shell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Prize.RSiloPrize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Reading the optical output at a cut

The Hamiltonian supplied alongside a vacuum calculation, or in the
course of peeling a note, determines a graph. This is the effective
analogue of the metric's `OpticK.root`. We give the criterion `Frame`
for this reading, with:

* analyticity on momentum band (and lifting);
* precise conversion between graph errors and on-shell errors;
* rendering.

All with the orientation pinned by a slow metric `g` (`Healthy`).
Notably, if two calculations have metrics agreeing up to some modest
price, we can compare their readings at *any* price.

See ADS bchirp 83–94: comparison
of graphs at successive frequency scales. Instead of explicitly solving
also for the elliptic multiplier between defining functions we only need
a shell-panel test — transversality and evaluation. (This is about
testing accuracy on the physical graph during restoration. Not about
*constructing* the prescription to be compared in the first place,
which can still involve actual elliptic multipliers.) In particular
if there is a canonical map directly relating two Hamiltonians and
staying in the chosen (positive-energy branch) collar, their graphs
are related: the image of an on-shell point is on-shell,
hence on-graph by transversality. This works similarly up to any given
error price, and so as in ADS uses full compositions, not just first
variations.

Uses `Plate.top` and the shell implicit solution theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Plate Ultra

namespace Prize

abbrev BedFn (R : Type) := (Fin 4 → R) → Matrix (Fin 4) (Fin 4) R

variable [Zoom]

def N (g : BedFn K) : Fn K := fun z => OpticK.root (g z.1) z.2
def NR (g : BedFn ℝ) : Fn ℝ := fun z => OpticK.rootR (g z.1) z.2

/-- Criterion. No homogeneity needed here: all energy variables in
`H` are physical. Residual *value* price on the full band suffices for
transversality, even matching the error price with no loss. -/
structure Frame (w r : ℝ) (g : BedFn K) (H : FullFn K) : Prop where
  width_pos : 0 < w
  pay : 100 * w ≤ r
  healthy (x) : Healthy (g x)
  body : UniformZ w g
  hol (z) : z ∈ fullBand → Hol H (disc w z)
  lifts : LiftsOn H fullBand
  price (z) : z ∈ fullBand → Price r (H z - quadForm (g z.1) z.2)

/-- Criterion with one extra variable (the spectator). -/
structure Film (w r : ℝ) (g : K → BedFn K) (H : K → FullFn K) : Prop where
  width_pos : 0 < w
  pay : 100 * w ≤ r
  healthy (v x) : Healthy (g v x)
  body : UniformZ w (Function.uncurry g)
  hol (z : K × Full K) : z.2 ∈ fullBand → Hol (Function.uncurry H) (disc w z)
  lifts : LiftsOn (Function.uncurry H) {z | z.2 ∈ fullBand}
  price (v z) : z ∈ fullBand → Price r (H v z - quadForm (g v z.1) z.2)

variable {w r : ℝ} {g : BedFn K} {H : FullFn K}

theorem Frame.film (h : Frame w r g H) : Film w r (fun _ => g) (fun _ => H) where
  width_pos := h.width_pos
  pay := h.pay
  healthy _ := h.healthy
  body := {
    lifts := h.body.lifts.comp (.snd .id) (fun _ _ => trivial)
    hol := fun z => (h.body.hol z.2).comp (.snd .id) (fun _ hz => hz.snd) }
  hol _ hz := (h.hol _ hz).comp (.snd .id) (fun _ hy => hy.snd)
  lifts := h.lifts.comp (.snd .id) (fun _ hz => hz)
  price _ := h.price

theorem Film.frame {g : K → BedFn K} {H : K → FullFn K}
    (h : Film w r g H) (v : K) : Frame w r (g v) (H v) where
  width_pos := h.width_pos
  pay := h.pay
  healthy := h.healthy v
  body := {
    lifts := h.body.lifts.comp (.pair (.const v) .id) (fun _ _ => trivial)
    hol := fun z => (h.body.hol (v,z)).comp (.pair (.const v) .id) fun _ hz => by
      rw [disc_prod]; exact ⟨mem_disc_self, hz⟩ }
  hol z hz := (h.hol (v,z) hz).comp (.pair (.const v) .id) fun _ hy => by
    rw [disc_prod]; exact ⟨mem_disc_self, hy⟩
  lifts := h.lifts.comp (.pair (.const v) .id) (fun _ hz => hz)
  price := h.price v

section
variable [Silo.Warden.LowTheory]

theorem models_N (h : ∀ x, Healthy (g x)) {g' : Hy (BedFn ℝ)} (hg : Models g g') :
    Models (N g) (NR g') :=
  fun _ _ _ hz => (h _).reads_root (hg trivial hz.fst) hz.snd

theorem joint_N {g : K → BedFn K} (hw : 0 ≤ w)
    (h : ∀ v x, Healthy (g v x)) (hg : UniformZ w (Function.uncurry g)) :
    Joint w (fun v => N (g v)) where
  nonneg := hw
  conic := fun _ _ _ _ hr => (h _ _).root_smul hr.le _
  hol := by
    intro z hz γ ha hd
    refine Arc.opticRoot ((hg.hol (z.1,z.2.1)) (ha.fst.pair ha.snd.fst) ?_)
      ha.snd.snd (fun _ _ => h _ _) ?_
    · intro t ht
      rw [disc_prod]
      exact ⟨(hd ht).fst,(hd ht).snd.fst⟩
    · exact fun _ ht => disc_subset_band hz hw (hd ht).snd
  lifts :=
    ⟨fun z => NR (fun x => hg.lifts.model (z.1, x)) z.2, fun _ _ _ hz =>
      (h _ _).reads_root (hg.lifts.models trivial (hz.fst.pair hz.snd.fst)) hz.snd.snd⟩
  paid := fun _ _ hz => ((h _ _).root_exact hz).price.mono (neg_nonpos.mpr hw)

theorem Film.joint_N {g : K → BedFn K} {H : K → FullFn K} (h : Film w r g H) :
    Joint w (fun v => N (g v)) :=
  Prize.joint_N h.width_pos.le h.healthy h.body

theorem Frame.exact_N (h : Frame w r g H) {z} (hz : z ∈ band) :
    ExactPrice 0 (N g z) :=
  (h.healthy _).root_exact hz

theorem Frame.high_N (h : Frame w r g H)
    {w' r' : ℝ} {g' : BedFn K} {H' : FullFn K}
    (h' : Frame w' r' g' H') {z} (hz : z ∈ band)
    (hg : High 0 (g' z.1 - g z.1)) :
    High 0 (N g' z - N g z) :=
  let ⟨p, hp, hb⟩ := hg
  ⟨p, hp, (h.healthy _).root_lip (h'.healthy _) hz hb⟩

end

theorem Frame.reserve (h : Frame w r g H) : 0 < r :=
  (mul_pos (by norm_num) h.width_pos).trans_le h.pay

theorem Frame.price_H (h : Frame w r g H)
    {z} (hz : z ∈ fullBand) : Price 0 (H z) := by
  have : Price 0 (quadForm (g z.1) z.2) := by
    unfold quadForm; zprice [(h.healthy z.1).inv_price, show ExactPrice 0 z.2 from hz]
  zprice [this, h.price z hz, h.reserve]

end Prize

/-!
## Transversality

By arc Schwarz, the energy slope stays close to the bare one.
This also works away from the bare graph. Thus comparisons between
two effective graphs will not require a price controlled by either
graph's analytic width on the difference of the bare metrics. A key
use case will be that these metrics differ by the addition of a small
wave packet.
-/
open Prize
class Silo.Foyer.FrameTheory : Prop where
  slope [Zoom] {w r : ℝ} {g : BedFn K} {H : FullFn K}
    (h : Frame w r g H) {z} (hz : z ∈ band) {t : K} (ht : Price 0 t) :
    Price w (dτ H (hang z t) - 2 * (Matrix.mulVec (g z.1)⁻¹ (ktx t z.2)) 0)

namespace Prize

variable [Zoom] [ArcTheory]

open scoped Matrix

omit [ArcTheory] in
private theorem quad_shift {n : ℕ} {A : KMat (n+1) (n+1)} (ha : A.IsSymm)
    (τ : K) (p : KV n) (t : K) :
    ktx (τ+t) p ⬝ᵥ (A *ᵥ ktx (τ+t) p) =
      ktx τ p ⬝ᵥ (A *ᵥ ktx τ p) + (2 * (A *ᵥ ktx τ p) 0) * t + (A 0 0) * t^2 := by
  have dot (v : KV (n+1)) : ktx t 0 ⬝ᵥ v = t * v 0 := by
    simpa only [ktx_ksp, zero_dotProduct, add_zero] using ktx_dotProduct t (v 0) 0 (ksp v)
  have h : ktx (τ+t) p = ktx τ p + ktx t 0 := by rw [← ktx_add, add_zero]
  have h0 : (A *ᵥ ktx t 0) 0 = t * A 0 0 := (dotProduct_comm (A 0) _).trans (dot _)
  rw [h, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      Matrix.dotProduct_mulVec _ _ (ktx t 0),
      ← Matrix.mulVec_transpose, ha.eq, dotProduct_comm (A *ᵥ _), dot, dot, h0]
  ring

open Plate

omit [ArcTheory] in
private theorem hang_add (z : Pt K) (τ t : K) :
    hang z (τ+t) = hang z τ + t • ((0, Pi.single 0 1) : Full K) := by
  have e : Pi.single 0 1 = ktx 1 (0 : KV 3) := by
    funext i
    cases i using Fin.cases <;> simp
  refine Prod.ext (by simp [hang]) ?_
  change ktx _ _ = ktx _ _ + t • (Pi.single 0 (1 : K))
  rw [e, ← ktx_smul, ← ktx_add, mul_one, smul_zero, add_zero]

omit [ArcTheory] in
theorem hang_band {z : Pt K} {τ : K} (hz : z ∈ band) (hτ : Price 0 τ) :
    hang z τ ∈ fullBand :=
  ⟨hτ.ktx ((mem_band.mp hz).price),
    fun h => (mem_band.mp hz).low (high_ktx.mp h).2⟩

variable {w r : ℝ} {g : BedFn K} {H : FullFn K}

private theorem affine_slope {f : K → K} (hh : Hol f (disc w 0))
    {d} (hd : HasDifZ f 0 1 d) {c} (b : K)
    (hp : ∀ t ∈ disc w 0, Price (2*w) (f t - b - c*t)) : Price w (d-c) := by
  have h := ((hh.sub (.const b)).sub ((Hol.const c).mul .id)).price_difZ_disc
    hp mem_disc_self (by zprice [] : Price 0 (1 : K))
  rw [((hd.sub (.const b)).sub ((HasDifZ.const c).mul .id)).difZ] at h
  simp only [mul_one, mul_zero, zero_add, add_zero, sub_zero, two_mul, add_sub_cancel_right] at h
  exact h

private theorem Frame.slope_est (h : Frame w r g H) {z} (hz : z ∈ band)
    {τ : K} (hτ : Price 0 τ) :
    Price w (dτ H (hang z τ) - 2*((g z.1)⁻¹ *ᵥ ktx τ z.2) 0) := by
  let p := z.2
  let A := g z.1
  have ha : Healthy A := h.healthy _
  have hh := h.hol _ (hang_band hz hτ)
  refine affine_slope (f := fun t => H (hang z (τ+t))) ?_ ?_ (quadForm A (ktx τ p)) ?_
  · intro u hu hd
    refine hh ((Arc.const z.1).pair (((Arc.const τ).add hu).ktx (Arc.const z.2))) ?_
    intro t ht
    rw [disc_prod]
    refine ⟨mem_disc_self, mem_disc.mpr ?_⟩
    change High w (ktx _ _ - ktx τ _)
    rw [← ktx_sub, sub_self, add_sub_cancel_left]
    exact (by zprice [hd ht] : High w (u t)).ktx .zero
  · have : HolAt H (hang z τ) := ⟨w, hh⟩
    simp only [hang_add]
    exact hasDifZ_line_iff.mpr (this.hasDifZ _)
  intro t ht
  let c := 2*(A⁻¹ *ᵥ ktx τ p) 0
  have e : quadForm A (ktx (τ+t) p) =
      quadForm A (ktx τ p) + c*t + A⁻¹ 0 0 * t^2 :=
    quad_shift ha.symm.inv τ p t
  have he := h.price _ (hang_band hz (hτ.add (by zprice [h.width_pos, ht] : Price 0 t)))
  change Price r (_ - quadForm A (ktx (τ+t) p)) at he
  rw [e, ← sub_sub, ← sub_sub] at he
  have ha₀ : Price 0 (A⁻¹ 0 0) := ha.inv_price 0 0
  change Price (2*w) (_ - c*t)
  zprice [h.width_pos, h.pay, ht, he, ha₀]

end Prize

theorem frameTheory [ArcTheory] : Silo.Foyer.FrameTheory where
  slope h := h.slope_est

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.frameTheory

namespace Prize

open scoped Matrix

variable [Zoom]

/-! ## The readings and their properties -/

/-- Read the effective Hamiltonian as an energy graph. -/
def read (g : BedFn K) (H : FullFn K) := Plate.top (N g) H
def load (scale : ℝ) (g : BedFn ℝ) (H : FullFn ℝ) := Plate.topR scale (NR g) H

def issue (g : BedFn K) (E : KV 4 → Matrix (Fin 4) (Fin 4) KC)
    (H : Full K → KC) : Prize K KC :=
  ⟨E, read g (fun z => (H z).re)⟩

def issueR (scale : ℝ) (g : BedFn ℝ) (E : V 4 → Matrix (Fin 4) (Fin 4) ℂ)
    (H : Full ℝ → ℂ) : Prize ℝ ℂ :=
  ⟨E, load scale g (fun z => (H z).re)⟩

variable [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory]
  {w r : ℝ} {g : BedFn K} {H : FullFn K} {z : Pt K}

omit [Silo.Foyer.FrameTheory] in
theorem Frame.at_N (h : Frame w r g H) (hz : z ∈ band) :
    Price r (H (Plate.shell (N g) z)) := by
  have he := h.price _ (hang_band hz (h.exact_N hz).price.neg)
  change Price r (_ - quadForm (g z.1) (ktx (-N g z) z.2)) at he
  rw [show quadForm _ (ktx (-N g z) z.2) = 0 from (h.healthy _).root_quad z.2, sub_zero] at he
  exact he

theorem Frame.transverse (h : Frame w r g H) (hz : z ∈ band) :
    Transverse (N g) H z := by
  intro t ht
  have h₀ := (h.exact_N hz).price.neg
  have h₁ : Price 0 t := by zprice [ht, h₀]
  let A := (g z.1)⁻¹
  let v := ktx t z.2
  let v₀ := ktx (-N g z) z.2
  obtain ⟨p, hp, hb⟩ : High 0 (v - v₀) := by
    dsimp only [v, v₀]; rw [← ktx_sub, sub_self, sub_neg_eq_add]
    exact ht.ktx .zero
  have ha : Price 0 A := (h.healthy _).inv_price
  have he : Price p ((A *ᵥ v) 0 - (A *ᵥ v₀) 0) :=
    (show Price p ((A *ᵥ v) - (A *ᵥ v₀)) from by
      rw [← Matrix.mulVec_sub]; zprice [ha, hb]) 0
  dsimp only [A, v, v₀] at he
  replace he := (Price.mul (by zprice [] : Price 0 (2 : K)) he)
  rw [mul_sub] at he
  change High 0 (_ - dτ H (hang z (-N g z)))
  rw [zero_add] at he
  exact ((Silo.Foyer.FrameTheory.slope h hz h₁).high h.width_pos).sub_trans <|
    (he.high hp).sub_trans ((Silo.Foyer.FrameTheory.slope h hz h₀).high h.width_pos).sub_symm

omit [Silo.Foyer.FrameTheory] [Silo.Warden.LowTheory] in
private theorem exact_twice {a b : K} (hb : ExactPrice 0 b) (he : High 0 (a - 2*b)) :
    ExactPrice 0 a := by zprice [hb, he]

omit [Silo.Foyer.FrameTheory] [Silo.Warden.LowTheory] in
private theorem of_joint {f : Fn K} (h : Joint w (fun _ => f)) :
    (∀ z ∈ band, Hol f (disc w z)) ∧ LiftsOn f band :=
  ⟨fun z hz => (h.hol (0,z) hz).comp (.pair (.const 0) .id) fun _ hy => by
     rw [disc_prod]; exact ⟨mem_disc_self, hy⟩,
   h.lifts.comp (.pair (.const 0) .id) (fun _ hy => hy)⟩

theorem Frame.shell (h : Frame w r g H) : Shell w (N g) H where
  pos := h.width_pos
  hol_N := (of_joint h.film.joint_N).1
  lifts_N := (of_joint h.film.joint_N).2
  paid_N _ hz := (h.exact_N hz).price
  hol := h.hol
  lifts := h.lifts
  price _ hz := (h.price_H hz).mono (neg_nonpos.mpr h.width_pos.le)
  residual _ hz := (h.at_N hz).mono (by linarith [h.pay, h.width_pos])
  slope z hz := by
    have e : ExactPrice 0 (((g z.1)⁻¹ *ᵥ ktx (-N g z) z.2) 0) :=
      (h.healthy _).root_transverse_exact hz
    exact exact_twice e ((Silo.Foyer.FrameTheory.slope h hz (h.exact_N hz).price.neg).high h.width_pos)

theorem Film.shellGroup {g : K → BedFn K} {H : K → FullFn K} (h : Film w r g H) :
    ShellGroup w (fun v => N (g v)) H where
  at_v v := (h.frame v).shell
  hol_N := h.joint_N.hol
  lifts_N := h.joint_N.lifts
  hol := h.hol
  lifts := h.lifts

variable [ShellTheory]

theorem Film.joint {g : K → BedFn K} {H : K → FullFn K} (h : Film w r g H)
    (hc : ∀ v, Central (H v)) :
    Joint (10*w) (fun v => read (g v) (H v)) :=
  h.shellGroup.joint hc

theorem Frame.zero (h : Frame w r g H) (hz : z ∈ band) :
    H (Plate.shell (read g H) z) = 0 :=
  h.shell.laws.zero hz

/-- Energy error is priced iff Hamiltonian error is, on the whole
future branch — no collar narrowness hypotheses. -/
theorem Frame.price_iff (h : Frame w r g H) (hz : z ∈ band) {τ p}
    (ht : High 0 (τ + N g z)) :
    Price p (τ + read g H z) ↔ Price p (H (hang z τ)) :=
  h.shell.laws.transverse_iff hz (h.transverse hz) ht

theorem Frame.price_read (h : Frame w r g H) (hz : z ∈ band) :
    Price r (read g H z - N g z) := by
  rw [← neg_add_eq_sub]
  exact (h.price_iff hz (by rw [neg_add_cancel]; exact .zero)).mpr (h.at_N hz)

theorem Frame.high_read (h : Frame w r g H) (hz : z ∈ band) :
    High 0 (read g H z - N g z) :=
  (h.price_read hz).high h.reserve

theorem Frame.exact_read (h : Frame w r g H) (hz : z ∈ band) :
    ExactPrice 0 (read g H z) := by
  zprice [h.high_read hz, h.exact_N hz]

theorem Frame.band_read (h : Frame w r g H) (hz : z ∈ band) :
    Plate.shell (read g H) z ∈ fullBand :=
  hang_band hz (h.exact_read hz).price.neg

theorem Frame.compare (h : Frame w r g H)
    {w' r' : ℝ} {g' : BedFn K} {H' : FullFn K}
    (h' : Frame w' r' g' H') (hz : z ∈ band) (hg : High 0 (g' z.1 - g z.1)) {p}
    (hp : Price p (H' (Plate.shell (read g H) z))) :
    Price p (read g' H' z - read g H z) := by
  rw [← neg_add_eq_sub]
  refine (h'.price_iff hz ?_).mpr hp
  rw [neg_add_eq_sub]
  exact (h.high_N h' hz hg).sub_trans (h.high_read hz).sub_symm

theorem Frame.renders (h : Frame w r g H)
    {g' : Hy (BedFn ℝ)} {H' : Hy (FullFn ℝ)} {s : Hy ℝ} {d : ℝ} {σ : K}
    (hg : Models g g') (hH : ModelsOn H H' fullBand)
    (hs : Reads σ s) (hp : ExactPrice d σ) (hd : w ≤ d) :
    ModelsOn (read g H) (load s g' H') band :=
  h.shell.laws.renders (fun _ _ _ hz => models_N h.healthy hg trivial hz) hH hs hp hd

theorem Frame.issue_link {E : KV 4 → Matrix (Fin 4) (Fin 4) KC} {H : Full K → KC}
    (h : Frame w r g (fun z => (H z).re))
    {g' : Hy (BedFn ℝ)} {E' : Hy (V 4 → Matrix (Fin 4) (Fin 4) ℂ)}
    {H' : Hy (Full ℝ → ℂ)} {s : Hy ℝ} {d : ℝ} {σ : K}
    (hg : Models g g') (hE : Models E E') (hH : ModelsOn H H' fullBand)
    (hs : Reads σ s) (hp : ExactPrice d σ) (hd : w ≤ d) :
    (issue g E H).Link (issueR s g' E' H') :=
  ⟨hE, h.renders (H' := fun z => (H' z).re) hg (fun _ hz _ hr => (hH hz hr).re) hs hp hd⟩

end Prize

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
