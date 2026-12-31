module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.LeakagePlus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.RB.Radiation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Corner

/-!
# Leakage

Longitudinal low-pass control for the Helmholtz solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.RB

set_option autoImplicit false

noncomputable section

section
open scoped Ultra.Grow

open Set Filter Asymptotics MeasureTheory Ultra
open scoped ContDiff Topology
open scoped FastInstances FastInstances.Normed
open scoped Real
open Complex (I)

/-! ## Large radii -/

/-- An infinite radius `r`. In estimates `L` is always its square root. -/
structure Large (r L : Hy ℝ) : Prop where
  big : 1 ≺ L
  pos : Ev (L > 0)
  sq : Ev (L^2 = r)

variable {r L : Hy ℝ}

lemma large (hr : 1 ≺ r) (hp : Ev (0 < r)) : Large r √r := by
  have h : Ev ((√r)^2 = r) := hp.mono fun p => Real.sq_sqrt p.le
  exact ⟨by ugrow [hr, h], hp.mono fun p => Real.sqrt_pos_of_pos p, h⟩

namespace Large
variable (h : Large r L)
include h

lemma huge : 1 ≺ r := by ugrow [h.big, h.sq]
lemma same : L ≐[Bgt L] 1 := by ugrow [spend L, h.big]
lemma cost : r ≐[Bgt L] 1 := by ugrow [h.same, h.sq]
lemma positive : Ev (r > 0) := by ugrow [h.sq, h.pos]
lemma top : Near atTop r :=
  tendsto_atTop.2 fun s => show Ev (s ≤ r) by ugrow [h.huge, h.positive]

lemma shrinks : Near (𝓝[≠] 0) L⁻¹ :=
  tendsto_nhdsWithin_iff.mpr ⟨near_zero.mpr (by ugrow [h.big]),
    show Ev (L⁻¹ ≠ 0) by ugrow [h.big]⟩

end Large

/-! ## Laurent estimates

Use signed faces `b = ±1/L` for a two-sided log jet. This lets us use power-log
uniqueness (`LogJet`). Localized rapid decay will then be uniform around a
limiting direction `x`.
-/

/-- Signed log-face data near unit directions. -/
structure Slice (f : V₃ → ℂ) (n m : ℕ) (g : ℝ × V₃ → ℝ → ℂ) : Prop where
  cd (x : V₃) : rad x = 1 → ∀ s, ContDiffAt ℝ ∞ (fun p => g p s) (0, x)
  poly (x : V₃) : rad x = 1 → ∀ᶠ p in 𝓝 (0, x), P1 m (g p) ∧
    (p.1 ≠ 0 →
      (p.1^2)^n • f ((p.1^2)⁻¹ • p.2) = g p (Real.log p.1))

lemma pw_cost (h : Large r L) {m i : ℕ} (hi : i ≤ m) :
    ‖P1.pw m i (Real.log L⁻¹)‖ ≲[.base] L := by
  have t := (Weak.id.mul (P1.pw_poly hi).weak_log).tendsto
  have b := small (Near.map h.shrinks t)
  simp only [norm_mul] at b
  ugrow [b, h.pos]

lemma slice {f : V₃ → ℂ} (hf : Laurent f) : ∃ n m g, Slice f n m g := by
  obtain ⟨n, m, p₀, hp, g, hg⟩ := hf.far
  have h (x : V₃) (hx : rad x = 1) := hg 0 le_rfl hp x (by rw [hx]; norm_num)
    (by rw [hx]; norm_num)
  refine ⟨n, m, fun p s => g ((p.1^2, p.2), 2*s), fun x hx s => ?_, fun x hx => ?_⟩
  · apply ContDiffAt.comp (g := g) _ _ (by fun_prop)
    simpa using (h x hx).2.1 (2*s)
  · have t : Tendsto (fun p : ℝ × V₃ => rad p.2) (𝓝 (0, x)) (𝓝 1) :=
      hx ▸ continuous_rad.continuousAt.comp continuous_snd.continuousAt
    filter_upwards [t.eventually (Ioo_mem_nhds (show (1 : ℝ)/2 < 1 by norm_num)
      (show (1 : ℝ) < 2 by norm_num)), ((continuous_fst.pow 2).tendsto (0, x)).eventually
        (gt_mem_nhds (by simpa using hp))] with p h₁ h₂
    have hy := hg (p.1^2) (sq_nonneg _) h₂ _ h₁.1 h₁.2
    refine ⟨?_, fun ne => by simpa [Real.log_pow] using hy.2.2 (sq_pos_of_ne_zero ne)⟩
    simpa using hy.1.comp (P1.id.const_smul 2)

namespace Slice

variable {f : V₃ → ℂ} {n m : ℕ} {g : ℝ × V₃ → ℝ → ℂ}
variable (hf : Slice f n m g)

include hf

variable {x : V₃} {w : Hy V₃} {b : Hy ℝ}

lemma jet (h : Large r L) (hb : b ≲ L⁻¹) (hx : rad x = 1) (hw : Near (𝓝 x) w) :
    AllJetAt .base L (fun q => g q (Real.log L⁻¹)) (b, w) := by
  have hb₀ : Near (𝓝 0) b := near_zero.mpr (by ugrow [hb, h.big])
  have hn : Near (𝓝 (0, x)) (b, w) := Tendsto.prodMk_nhds hb₀ hw
  have hi (i) (hi : i ∈ Finset.range (m+1)) :
      AllJetAt .base L (fun q => P1.pw m i (Real.log L⁻¹) • g q i) (b, w) := by
    have h₀ := pw_cost h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    simpa only [mul_one] using
      (AllJetAt.const h₀).smul (AllJetAt.of_near (hf.cd x hx i) hn)
  refine (AllJetAt.sum hi).congr ?_
  exact (hn.eventually (hf.poly x hx).eventually_nhds).mono fun _ hz =>
    hz.mono fun _ hz => hz.1.interp _

lemma germ (h : Large r L) (hx : rad x = 1) (hw : Near (𝓝 x) w) :
    Ev ((fun y => f (r • y)) =ᶠ[𝓝 w] fun y => r^n • g (L⁻¹, y) (Real.log L⁻¹)) := by
  have hn : Near (𝓝 (0, x)) (L⁻¹, w) := Tendsto.prodMk_nhds
    (tendsto_nhdsWithin_iff.mp h.shrinks).1 hw
  filter_upwards [hn.eventually (hf.poly x hx).eventually_nhds, h.pos, h.sq]
    with i he hp hs
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he] with y hy
  have a := hy.2 (inv_ne_zero hp.ne')
  dsimp only [id_eq] at a
  rw [← a, inv_pow, inv_pow, inv_inv, ← hs, smul_inv_smul₀ (by positivity)]

lemma zoom (h : Large r L) (hx : rad x = 1) (hw : Near (𝓝 x) w) :
    AllJetAt .base (r^n*L) (fun y => f (r • y)) w := by
  have hi : AllJetAt .base 1 (fun y => (L⁻¹, y)) w :=
    .prodMk (.const (by ugrow [h.big])) (.id (by ugrow [small hw]))
  exact ((AllJetAt.const (show ‖(r : ℝ)^n‖ ≲[.base] r^n by ugrow [])).smul
    (hi.comp_left (hf.jet h .rfl hx hw))).congr (hf.germ h hx hw)

def face (n : ℕ) (f : V₃ → ℂ) (x : V₃) (b : ℝ) :=
  (b^2)^n • f ((b^2)⁻¹ • x)

lemma face_log (hx : rad x = 1) :
    LogJet (face n f x) (fun b => g (b, x)) := by
  have e := (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (hf.poly x hx)
  refine ⟨?_, ⟨m, e.mono fun _ h => h.1⟩, fun s =>
    (hf.cd x hx s).comp (f := fun b => (b, x)) 0 (by fun_prop)⟩
  filter_upwards [self_mem_nhdsWithin, e.filter_mono nhdsWithin_le_nhds] with b hb he using he.2 hb

open Columns

variable {δ : ℝ}

lemma off_coeff (hz : RapidOff δ f) (hx : rad x = 1)
    (hoff : |x 2| < 1-δ) (L : ℝ) (k : ℕ) :
    iteratedDeriv k (fun b => g (b, x) L) 0 = 0 := by
  have z : Flat (face n f x) := by
    intro i
    apply big.mpr
    intro b hb
    obtain ⟨hb₀, hne⟩ := tendsto_nhdsWithin_iff.mp hb
    have hsq : Near (𝓝[>] 0) (b^2) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hb₀.pow 2, hne.mono fun _ => sq_pos_of_ne_zero⟩
    have bnd := big.mp (hz x hx hoff i) _ hsq
    simp only [face, norm_smul]
    simp only [sq, mul_pow] at bnd
    have s : b ≲[.base] 1 := by ugrow [small hb₀]
    simp only [sq, mul_pow]
    ugrow [bpow s i, bpow s n, bnd]
  have h := (hf.face_log hx).flat_iff.mp z k L
  exact (smul_eq_zero.mp h).resolve_left (by positivity)

/-- Uniformization of `RapidOff` via Taylor at varying direction `w`. -/
lemma off (hz : RapidOff δ f) (hx : rad x = 1)
    (hoff : |x 2| < 1-δ) (h : Large r L) (hw : Near (𝓝 x) w)
    (unit : Ev (rad w = 1)) : ‖f (r • w)‖ ≺[Bgt L] 1 := by
  let u : Hy (ℝ → ℂ) := fun b => g (b, w) (Real.log L⁻¹)
  have t (b : Hy ℝ) (hb : b ≲ L⁻¹) : AllJetAt .base L u b := by
    have i : AllJetAt .base 1 (fun a => (a, w)) b :=
      .prodMk (.id (by ugrow [hb, h.big])) (.const (by ugrow [small hw]))
    exact i.comp_left (hf.jet h hb hx hw)
  have e : ‖u L⁻¹‖ ≺[Bgt L] 1 := by
    refine negligible_decay h.big fun n => ?_
    have p : Ev (‖u L⁻¹ - jpol (n+1) u L⁻¹‖ = ‖u L⁻¹‖) := by
      filter_upwards [unit,
        (Near.map hw ((continuous_apply _).abs.tendsto x)).eventually (gt_mem_nhds hoff)]
        with i hu he
      simp [u, jpol, hf.off_coeff hz hu he]
    have a := taylor_bound t (n+1)
    simp only [pow_succ, inv_pow] at a
    ugrow [p, a, h.big]
  have s : Ev (‖f (r • w)‖ = ‖(r : ℝ)^n‖ * ‖u L⁻¹‖) :=
    (hf.germ h hx hw).mono fun he => by rw [he.eq_of_nhds, norm_smul]
  ugrow [s, e, bpow h.cost.1 n]

end Slice

/-! ## Zoom at infinity -/

/-- Zoom data shared between the two constituents. The point under test
is `r • d`; `x` denotes the standard limiting direction. -/
structure Zoom (r L : Hy ℝ) (d : Hy V₃) (x : V₃) : Prop extends Large r L where
  unit : Ev (rad d = 1)
  unit₀ : rad x = 1
  near : Near (𝓝 x) d

variable {d : Hy V₃} {x : V₃} {k : ℤ} {u : V₃ → ℂ} {A : Hy ℝ}

lemma moderate (hc : ContDiff ℝ ∞ u)
    (hj : ∀ (r L : Hy ℝ) (d : Hy V₃) x, Zoom r L d x →
      AllJetAt (Bgt L) 1 (fun y => u (r • y)) d) : Moderate u := by
  apply Moderate.mk' hc
  intro y hy
  let r : Hy ℝ := rad y
  let L : Hy ℝ := √r
  let d : Hy V₃ := dir y
  have a : r ≐ ‖y‖ := rad_cmp y
  have hn : Ev (‖y‖ ≠ 0) := by ugrow [hy]
  have hd : Ev (rad d = 1) := hn.mono fun h => rad_dir (norm_ne_zero_iff.mp h)
  have h : Large r L := large (by ugrow [a, hy]) (by
    ugrow [a, hy, show Ev (0 ≤ r) from .of_forall (rad_nonneg _)])
  have b : AllJetAt (Bgt L) 1 (fun z => (r : ℝ)⁻¹ • z) y :=
    ((AllJetAt.const (show ‖(r : ℝ)⁻¹‖ ≲[Bgt L] 1 by ugrow [h.huge])).smul
      (.id (by ugrow [a, h.cost]))).mono (by ugrow [])
  obtain ⟨x, hx, hnear⟩ := ang_near _ hd
  have j : AllJetAt (Bgt L) 1 u y :=
    (b.comp_left (hj r L d x ⟨h, hd, hx, hnear⟩)).congr
      (h.positive.mono fun hp => .of_forall fun _ => by simp only [smul_inv_smul₀ hp.ne'])
  intro n
  exact ⟨(j n).cd, (j n).bound.mono (bgt_le (by ugrow [a, h.sq, spend ‖y‖]))⟩

/-- Instantaneous longitudinal frequency for modulation by `exp(ika|x|)`. -/
def freq (k : ℤ) (a : ℝ) (d : V₃) := k * (1+a*d 2) / (2*π)

def point (d : V₃) (h t : ℝ) := d + (t*h) • vertical

def denom (d : V₃) (h t : ℝ) := rad (point d h t) + 1 + d 2 * (t*h)

def shift (d : V₃) (h t : ℝ) := t^2 * (1-(d 2)^2) / denom d h t

lemma rad_line (d : V₃) (hd : rad d = 1) {L t : ℝ} (hL : L ≠ 0)
    (hne : denom d L⁻¹ t ≠ 0) :
    L^2 * rad (point d L⁻¹ t) = L^2 + d 2 * t * L + shift d L⁻¹ t := by
  have h : rad (point d L⁻¹ t)^2 = 1 + 2 * d 2 * (t * L⁻¹) + (t*L⁻¹)^2 := by
    rw [rad_sq]
    simp only [point, vertical, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_single, single_dotProduct, ← rad_sq, hd,
      Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
    ring
  rw [← sub_eq_iff_eq_add', shift, eq_div_iff hne]
  unfold denom
  field_simp at h ⊢
  linear_combination h

lemma scaled_point (d : V₃) {L : ℝ} (hL : L ≠ 0) (t : ℝ) :
    L^2 • point d L⁻¹ t = L^2 • d + (t*L) • vertical := by
  rw [point, smul_add, smul_smul]
  congr 2
  field_simp

lemma profile_eq (k : ℤ) {u g : V₃ → ℂ} {L a : ℝ} {d : V₃}
    (hL : L ≠ 0) (hd : rad d = 1) (t : ℝ) (hne : denom d L⁻¹ t ≠ 0)
    (hu : u (L^2 • point d L⁻¹ t) =
      oscK k (a * (L^2 * rad (point d L⁻¹ t))) * g (point d L⁻¹ t)) :
    profile L (freq k a d) (ray k u (L^2 • d)) t =
      oscK k (a * L^2) * oscK k (a * shift d L⁻¹ t) * g (point d L⁻¹ t) := by
  rw [profile, ray, ← scaled_point _ hL, hu, rad_line d hd hL hne]
  simp only [← mul_assoc, ch, freq, oscK, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring

namespace Zoom

variable (z : Zoom r L d x)

include z

lemma ne : x ≠ 0 := by
  have e := z.unit₀
  rintro rfl
  simp at e

lemma tuple {t : Hy ℝ} {s : ℝ} (ht : Near (𝓝 s) t) :
    Near (𝓝 (x, 0, s)) (d, L⁻¹, t) :=
  Tendsto.prodMk_nhds z.near ((tendsto_nhdsWithin_iff.mp z.shrinks).1.prodMk_nhds ht)

lemma center {t : Hy ℝ} (ht : t ≲ 1) : Near (𝓝 x) (point d L⁻¹ t) := by
  obtain ⟨s, h⟩ := finite_near (show ‖t‖ ≲ 1 by ugrow [ht])
  have c : Continuous (fun q : V₃ × ℝ × ℝ => point q.1 q.2.1 q.2.2) := by
    unfold point; fun_prop
  simpa [point] using Near.map (z.tuple h) (c.tendsto _)

lemma tail (hu : Moderate u) (k : ℤ) : Tail L (ray k u (r • d)) :=
  hu.tail k z.big (by vgrow [z.cost, small z.near])

/-- If in our cone we have a single spherical phase with slow amplitude `g`
in zoomed coordinates, we get low-pass applicability at its longitudinal
frequency. -/
lemma slow (hu : Moderate u) (k : ℤ) (a : ℝ) (g : Hy (V₃ → ℂ))
    (w : A ≐[Bgt L] 1)
    (hg : ∀ y : Hy V₃, Near (𝓝 x) y →
      AllJetAt .base A g y ∧
      Ev ((fun p => u (r • p)) =ᶠ[𝓝 y] fun p => oscK k (a * (r*rad p)) * g p)) :
    Slow L (freq k a d) A (ray k u (r • d)) := by
  refine ⟨z.tail hu k, w, fun t ht => ?_⟩
  obtain ⟨s, h⟩ := finite_near (show ‖t‖ ≲ 1 by ugrow [ht])
  have b : AllJetAt .base 1 (fun q => (d, L⁻¹, q)) t :=
    .prodMk (.const (by ugrow [small z.near])) (.prodMk (.const (by ugrow [z.big]))
      (.id (by ugrow [ht])))
  have cp : ContDiffAt ℝ ∞ (fun q : V₃ × ℝ × ℝ => point q.1 q.2.1 q.2.2) (x, 0, s) := by
    unfold point; fun_prop
  have cd : ContDiffAt ℝ ∞ (fun q : V₃ × ℝ × ℝ => denom q.1 q.2.1 q.2.2) (x, 0, s) := by
    unfold denom
    exact (((contDiffAt_rad (by simpa [point] using z.ne)).comp _ cp).add
      contDiffAt_const).add (by fun_prop)
  have nd : denom x 0 s ≠ 0 := by simp [denom, point, z.unit₀]
  have cs : ContDiffAt ℝ ∞ (fun q : V₃ × ℝ × ℝ => a*shift q.1 q.2.1 q.2.2) (x, 0, s) :=
    contDiffAt_const.mul (ContDiffAt.div (by fun_prop) cd nd)
  obtain ⟨j, e⟩ := hg _ (z.center ht)
  have js := (b.comp_left (.of_near cs (z.tuple h))).comp_left (jet_osc k _ _)
  have jg := (b.comp_left (.of_near cp (z.tuple h))).comp_left j
  have j0 : ‖oscK k (a*L^2)‖ ≲[.base] 1 := by simp; ugrow []
  refine ((((AllJetAt.const j0).mul js).mul jg).mono (by ugrow [])).congr ?_
  filter_upwards [(z.tuple h).eventually (cd.continuousAt.eventually_ne nd).eventually_nhds,
    z.sq, z.unit, z.pos, e] with i hd he hu hp e
  have c : Continuous (point d L⁻¹) := by unfold point; fun_prop
  rw [← he] at e ⊢
  filter_upwards [(tendsto_const_nhds.prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually hd, (c.tendsto _).eventually e]
    with v hv hv' using profile_eq k hp.ne' hu v hv hv'

lemma length {y : Hy V₃} (hy : Near (𝓝 x) y) :
    Near (𝓝 x) (dir y) ∧ Near (𝓝 1) (rad y) ∧ Ev (rad (dir y) = 1) := by
  refine ⟨?_, z.unit₀ ▸ Near.map hy (continuous_rad.tendsto x),
    (hy.eventually (eventually_ne_nhds z.ne)).mono fun _ => rad_dir⟩
  simpa [dir, z.unit₀] using Near.map hy (contDiffAt_dir (k := ∞) z.ne).continuousAt

end Zoom

lemma AllJet.budget {f : Hy (V₃ → ℂ)} {A : Hy ℝ} {b : Budget}
    (j : AllJetAt .base A f d) (h : A ≲[b] 1) :
    AllJetAt b 1 f d :=
  fun n => ⟨(j n).cd, by ugrow [h, (j n).bound]⟩

lemma Large.pow (h : Large r L) (n : ℕ) : r^n*L ≐[Bgt L] 1 := by
  induction n with
  | zero => simpa using h.same
  | succ n ih => simp only [pow_succ]; ugrow [ih, h.cost]

/-! ## Outgoing constituent -/

structure Out (k : ℤ) (l : V₃ → ℂ) (B : ℝ × V₃ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ l
  cd : ContDiff ℝ ∞ B
  rep : ∀ r : ℝ, 0 < r → ∀ d, rad d = 1 →
    l (r • d) = r⁻¹ • (oscK (-k) r * B (r⁻¹, d))

variable {l : V₃ → ℂ} {B : ℝ × V₃ → ℂ} {δ ε : ℝ} {m : ℝ → ℂ}

namespace Out

def amp (B : ℝ × V₃ → ℂ) (r : ℝ) (y : V₃) :=
  r⁻¹ • ((rad y)⁻¹ • B (r⁻¹*(rad y)⁻¹, dir y))

variable (hl : Out k l B)
include hl

lemma zoom (z : Zoom r L d x) (y : Hy V₃) (hy : Near (𝓝 x) y) :
    AllJetAt .base r⁻¹ (amp B r) y ∧
    Ev ((fun p => l (r • p)) =ᶠ[𝓝 y] fun p => oscK k (-1*(r*rad p)) * amp B r p) := by
  constructor
  · have h : AllJetAt .base 1 (fun v => (r⁻¹, v)) y :=
      .prodMk (.const (by ugrow [z.huge])) (.id (by ugrow [small hy]))
    have hn : Near (𝓝 ((0 : ℝ), x)) (r⁻¹, y) :=
      Tendsto.prodMk_nhds (near_zero.mpr (by ugrow [z.huge])) hy
    have cr : ContDiffAt ℝ ∞ (fun p : ℝ × V₃ => (rad p.2)⁻¹) (0, x) :=
      ((contDiffAt_rad z.ne).comp (0, x) contDiffAt_snd).inv
        (show rad x ≠ 0 from z.unit₀ ▸ one_ne_zero)
    have c : ContDiffAt ℝ ∞ (fun p : ℝ × V₃ =>
        (rad p.2)⁻¹ • B (p.1*(rad p.2)⁻¹, dir p.2)) (0, x) :=
      cr.smul (hl.cd.contDiffAt.comp _ ((contDiffAt_fst.mul cr).prodMk
        ((contDiffAt_dir z.ne).comp (0, x) contDiffAt_snd)))
    exact ((AllJetAt.const (show ‖(r : ℝ)⁻¹‖ ≲[.base] r⁻¹ by ugrow [])).smul
      (h.comp_left (.of_near c hn))).mono (by ugrow [])
  · filter_upwards [z.positive, hy.eventually (eventually_ne_nhds z.ne)] with i hp hne
    filter_upwards [eventually_ne_nhds hne] with p pne
    have eq := hl.rep _ (mul_pos hp ((norm_pos_iff.mpr pne).trans_le (norm_le_rad _)))
      _ (rad_dir pne)
    rw [mul_smul, rad_smul_dir, mul_inv] at eq
    simp only [eq, oscK, amp, Complex.real_smul]
    push_cast
    ring_nf

lemma mod : Moderate l := by
  refine moderate hl.smooth (fun r L d x z => ?_)
  obtain ⟨h, e⟩ := hl.zoom z _ z.near
  have j : AllJetAt (Bgt L) 1 (fun y => -1 * (r * rad y)) d := by
    simpa only [one_mul] using
      (AllJetAt.const (show ‖(-1 : ℝ)‖ ≲[Bgt L] 1 by ugrow [])).mul
      ((AllJetAt.const (show ‖r‖ ≲[Bgt L] 1 by ugrow [z.cost])).mul
      (.of_near (contDiffAt_rad z.ne) z.near))
  exact (((j.comp_left (jet_osc k _ _)).mul (AllJet.budget h (by ugrow [z.cost]))).mono
    (by ugrow [])).congr e

lemma slow (z : Zoom r L d x) : Slow L (freq k (-1) d) r⁻¹ (ray k l (r • d)) :=
  z.slow hl.mod k _ _ (by ugrow [z.cost]) (hl.zoom z)

omit hl in
lemma ray_zero (k : ℤ) (u : V₃ → ℂ) (x : V₃) : ray k u x 0 = u x := by simp [ray]

/-- Leading radiation of the high-passed outgoing constituent. -/
def radn (k : ℤ) (B : ℝ × V₃ → ℂ) (m : ℝ → ℂ) (d : V₃) :=
  (1 - m (freq k (-1) d)) * B (0, d)

omit hl in
lemma cf (k : ℤ) (a : ℝ) : Continuous (freq k a) := by unfold freq; fun_prop

lemma cont (hm : LowPass δ m) : Continuous (radn k B m) :=
  (continuous_const.sub (hm.smooth.continuous.comp (cf ..))).mul
    (hl.cd.continuous.comp (continuous_const.prodMk continuous_id'))

lemma radn_error (hm : LowPass δ m) (z : Zoom r L d x) :
    ‖high k m l (r • d) - oscK (-k) r * radn k B m d / r‖ ≺ (r : ℝ)⁻¹ := by
  have hr : Near (𝓝 0) r⁻¹ := near_zero.mpr (by ugrow [z.huge])
  let c : Hy ℂ := 1-m (freq k (-1) d)
  let b : Hy ℂ := c * (B (r⁻¹, d) - B (0, d))
  have nb : Near (𝓝 0) b := by
    have ct : Continuous (fun p : ℝ × V₃ =>
        (1 - m (freq k (-1) p.2)) * (B p - B (0, p.2))) :=
      (continuous_const.sub (hm.smooth.continuous.comp ((cf ..).comp continuous_snd))).mul
        (hl.cd.continuous.sub (hl.cd.continuous.comp
          (continuous_const.prodMk continuous_snd)))
    simpa only [sub_self, mul_zero] using Near.map (Tendsto.prodMk_nhds hr z.near) (ct.tendsto _)

  let q : Hy ℂ := low k m l (r • d) - m (freq k (-1) d) * l (r • d)
  have hq : ‖q‖ ≲ r⁻¹/L := by simpa only [ray_zero] using! (hl.slow z).leading hm
  have e : Ev (‖high k m l (r • d) - oscK (-k) r * radn k B m d / r‖ ≤
      ‖b‖/|r| + ‖q‖) := by
    filter_upwards [z.unit, z.positive] with i hd hp
    rw [show high k m l (r • d) - oscK (-k) r * radn k B m d / r =
        oscK (-k) r * b / r - q by
      unfold q high radn b c
      rw [hl.rep r hp d hd, Complex.real_smul, Complex.ofReal_inv]
      ring]
    simpa using norm_sub_le (oscK (-k) r * b / r) q
  ugrow [z.big, z.huge, hq, near_zero.mp nb, e]

end Out

/-! ## Provisional field -/

/-- Equivalent expression for the phase at large radius. -/
structure Blend (φ ψ : V₃ → ℝ) (R w : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  cd : ContDiff ℝ ∞ ψ
  far : ∀ d, rad d = 1 → ∀ r ≥ R, φ (r • d) = ψ d * r
  pos : 0 < w
  neg : ∀ d, rad d = 1 → 1-w < d 2 → ψ d = -1
  plus : ∀ d, rad d = 1 → d 2 < -1+w → ψ d = 1

variable {φ ψ : V₃ → ℝ} {f : V₃ → ℂ} {R w : ℝ}

lemma blend (h : BlendPhase φ) : ∃ ψ R w, Blend φ ψ R w := by
  obtain ⟨R, hR, a, w, hw, s⟩ := h.far
  refine ⟨fun d => φ (R • d) / R, R, w, h.smooth,
    (h.smooth.comp (contDiff_id.const_smul R)).div_const R,
    fun d hd r hr => ?_, hw, fun d hd e => ?_, fun d hd e => ?_⟩
  · rw [a d hd r hr]; ring
  · rw [(s d hd).1 e, neg_div, div_self hR.ne']
  · rw [(s d hd).2 e, div_self hR.ne']

lemma Blend.germ (h : Blend φ ψ R w) (z : Zoom r L d x) {y : Hy V₃} (hy : Near (𝓝 x) y) :
    Ev ((fun p => φ (r • p)) =ᶠ[𝓝 y] fun p => ψ (dir p) * (r*rad p)) := by
  obtain ⟨_, hr, _⟩ := z.length hy
  have gt : Ev (R < r*rad y) :=
    (Tendsto.atTop_mul_pos zero_lt_one z.top hr).eventually (eventually_gt_atTop R)
  filter_upwards [gt, hy.eventually (eventually_ne_nhds z.ne)] with i hr hne
  filter_upwards [eventually_ne_nhds hne, ((continuous_rad.const_mul r).tendsto y).eventually
    (lt_mem_nhds hr)] with p hp hq
  simpa only [mul_smul, rad_smul_dir] using h.far _ (rad_dir hp) _ hq.le

lemma Blend.mod (h : Blend φ ψ R w) (hf : Laurent f) (k : ℤ) :
    Moderate (ph φ k f) := by
  apply moderate
  · have co : ContDiff ℝ ∞ (oscK k) := (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
    exact (co.comp h.smooth).mul hf.smooth
  intro r L d x z
  obtain ⟨n, m, g, hg⟩ := slice hf
  have jr : AllJetAt (Bgt L) 1 (fun p => r * rad p) d :=
    ((AllJetAt.const (show ‖r‖ ≲[Bgt L] 1 by ugrow [z.cost])).mul
      (.of_near (contDiffAt_rad z.ne) z.near)).mono (by ugrow [])
  have jd : AllJetAt (Bgt L) 1 (fun p => ψ (dir p)) d :=
    .of_near (h.cd.contDiffAt.comp x (contDiffAt_dir z.ne)) z.near
  have jp : AllJetAt (Bgt L) 1 (fun p => φ (r • p)) d :=
    ((jd.mul jr).mono (by ugrow [])).congr (h.germ z z.near)
  exact ((jp.comp_left (jet_osc k _ _)).mul
    (AllJet.budget (hg.zoom z.toLarge z.unit₀ z.near) (z.pow n).1)).mono (by ugrow [])

lemma off_ray (hf : Laurent f) (hz : RapidOff δ f) (z : Zoom r L d x)
    (hoff : |x 2| < 1-δ) (φ : V₃ → ℝ) (k : ℤ) (s : Hy ℝ) (hs : s ≲ L) :
    ‖ray k (ph φ k f) (r • d) s‖ ≺[Bgt L] 1 := by
  obtain ⟨n, m, g, hg⟩ := slice hf
  let y : Hy V₃ := point d L⁻¹ (s/L)
  obtain ⟨hnear, hrad, hunit⟩ := z.length (z.center (t := s/L) (by ugrow [hs, z.big]))
  change Near (𝓝 1) (rad y) at hrad
  have one : rad y ≐ 1 := by
    have h : Ev (1/2 ≤ rad y) := hrad.eventually (le_mem_nhds (by norm_num))
    ugrow [h, small hrad]
  let a : Hy ℝ := r * rad y
  have ha : a ≐ r := by unfold a; ugrow [one]
  have h : Large a √a := large (by ugrow [ha, z.huge])
    (z.positive.and (hrad.eventually (lt_mem_nhds zero_lt_one)) |>.mono fun hp =>
      mul_pos hp.1 hp.2)
  have c : L ≲[Bgt √a] 1 := by ugrow [z.sq, h.cost, ha]
  have e : Ev (‖ray k (ph φ k f) (r • d) s‖ = ‖f (a • dir y)‖) := by
    filter_upwards [z.pos, z.sq] with i hp he
    simp [ray, ph, a, mul_smul, rad_smul_dir, y, ← he, scaled_point _ hp.ne',
      div_mul_cancel₀ _ hp.ne']
  ugrow [e, bgt_le c, hg.off hz z.unit₀ hoff h hnear hunit]

lemma Blend.cap (hp : Blend φ ψ R w) (hf : Laurent f) (z : Zoom r L d x)
    (hm : LowPass ε m) (a : ℝ) (hψ : k ≠ 0 → ∀ᶠ y in 𝓝 x, ψ (dir y) = a)
    (hb : |freq k a x| ≤ ε) :
    ‖high k m (ph φ k f) (r • d)‖ ≺[Bgt L] 1 := by
  obtain ⟨n, m', g, hg⟩ := slice hf
  let u := ph φ k f
  have sh : Slow L (freq k a d) (r^n*L) (ray k u (r • d)) := by
    apply z.slow (hp.mod hf k) k a (fun p => f (r • p)) (z.pow n)
    intro y hy
    refine ⟨hg.zoom z.toLarge z.unit₀ hy, ?_⟩
    rcases eq_or_ne k 0 with rfl|hk
    · exact .of_forall (.of_forall fun _ => by simp [ph, oscK])
    filter_upwards [hp.germ z hy, hy.eventually (hψ hk).eventually_nhds] with i h e
    filter_upwards [h, e] with p h e
    unfold ph
    rw [h, e]
  have hme : Ev (m =ᶠ[𝓝 (freq k a d)] fun _ => 1) :=
    (Near.map z.near ((Out.cf k a).tendsto x)).eventually
      (low_one hm hb).eventually_nhds
  have h := sh.negligible hm hme
  simpa only [high, low, Out.ray_zero, one_mul, norm_sub_rev] using h

def speed (k : ℤ) := |(k : ℝ)|/(2*π)

lemma speed_nonneg (k : ℤ) : 0 ≤ speed k := by unfold speed; positivity

lemma abs_freq (k : ℤ) (a : ℝ) (x : V₃) :
    |freq k a x| = speed k * |1 + a*x 2| := by
  rw [freq, speed, abs_div, abs_mul, abs_of_pos (show 0 < 2*π by positivity)]
  ring

/-- High-pass negligibility of the provisional constituent. -/
lemma high_negl (hp : Blend φ ψ R w) (hf : Laurent f)
    (hz : k ≠ 0 → RapidOff δ f) (z : Zoom r L d x) (hm : LowPass ε m)
    (hw : δ < w) (hfq : speed k * δ ≤ ε) :
    ‖high k m (ph φ k f) (r • d)‖ ≺[Bgt L] 1 := by
  rcases eq_or_ne k 0 with rfl|hk
  · exact hp.cap hf z hm 0 (by simp) (by simpa [abs_freq, speed] using hfq)
  rcases lt_or_ge |x 2| (1-δ) with ho|ho
  · have h := off_ray hf (hz hk) z ho φ k
    have a := (z.tail (hp.mod hf k) k).negligible hm h
    have b := h 0 (by ugrow [])
    simp only [Out.ray_zero] at b
    unfold high low
    vgrow [a, b]
  have hx : |x 2| ≤ 1 :=
    (norm_le_pi_norm x 2).trans ((norm_le_rad x).trans z.unit₀.le)
  have t : Tendsto (fun y => dir y 2) (𝓝 x) (𝓝 (x 2)) := by
    have s : Tendsto dir (𝓝 x) (𝓝 x) := by
      simpa [ContinuousAt, dir, z.unit₀] using (contDiffAt_dir (k := ∞) z.ne).continuousAt
    exact ((continuous_apply _).tendsto _).comp s
  have a (a : ℝ) (h : 1+a*x 2 = 1-|x 2|) : |freq k a x| ≤ ε := by
    rw [abs_freq, h, abs_of_nonneg (sub_nonneg.mpr hx)]
    exact (mul_le_mul_of_nonneg_left (by linarith only [ho])
      (speed_nonneg k)).trans hfq
  have strict : 1-w < |x 2| := (sub_lt_sub_left hw _).trans_le ho
  rcases le_total 0 (x 2) with h|h
  · apply hp.cap hf z hm (-1) _ (a _ (by simp [abs_of_nonneg h, sub_eq_add_neg]))
    intro _
    filter_upwards [eventually_ne_nhds z.ne,
      t.eventually (lt_mem_nhds (by rwa [abs_of_nonneg h] at strict))] with y hy using
        hp.neg _ (rad_dir hy)
  · apply hp.cap hf z hm 1 _ (a _ (by simp [abs_of_nonpos h]))
    rw [abs_of_nonpos h] at strict
    intro _
    filter_upwards [eventually_ne_nhds z.ne,
      t.eventually (gt_mem_nhds (show x 2 < -1+w by linarith only [strict]))] with y hy using
        hp.plus _ (rad_dir hy)

/-! ## Conclusion -/

lemma right (hx : rad x = 1)
    (h : ∀ r L : Hy ℝ, Zoom r L x x → ‖l ((r : ℝ) • x)‖ ≺[Bgt L] 1) :
    RightFlat (fun p => l (p⁻¹ • x)) := by
  refine fun n => big.mpr (fun p hp => ?_)
  obtain ⟨h₀, hn⟩ := tendsto_nhdsWithin_iff.mp hp
  have pos : Ev (0 < p) := hn
  have hr : Large p⁻¹ √p⁻¹ := large (by ugrow [near_zero.mp h₀, pos]) (by ugrow [pos])
  have b := bpow hr.cost.1 n
  simp only [inv_pow] at b
  have ne : Ev (p^n ≠ 0) := pos.mono fun t => pow_ne_zero _ t.ne'
  ugrow [ne, b, h _ _ ⟨hr, .of_forall hx, hx, tendsto_const_nhds⟩]

lemma widths (k : ℤ) (he : 0 < ε) (hw : 0 < w) :
    ∃ q, 0 < q ∧ q ≤ ε ∧ (k ≠ 0 → q ≤ speed k * ε) ∧
      ∃ δ, 0 < δ ∧ δ ≤ q ∧ δ < w ∧ speed k * δ ≤ q := by
  obtain ⟨q, hq, h, e⟩ : ∃ q, 0 < q ∧ q ≤ ε ∧ (k ≠ 0 → q ≤ speed k * ε) := by
    rcases eq_or_ne k 0 with rfl|hk
    · exact ⟨_, he, le_rfl, by simp⟩
    have hp : 0 < speed k := by unfold speed; positivity
    exact ⟨min ε (speed k * ε), by positivity, min_le_left .., fun _ => min_le_right ..⟩
  refine ⟨q, hq, h, e, ?_⟩
  have t : Tendsto (fun r => speed k * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] 0) (𝓝 (0 : ℝ)) from
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul (speed k)
  apply Eventually.exists (f := 𝓝[>] 0)
  filter_upwards [Ioo_mem_nhdsGT hq, Ioo_mem_nhdsGT hw, t.eventually (ge_mem_nhds hq)]
    with δ h₁ h₂ h₃ using ⟨h₁.1, h₁.2.le, h₂.2, h₃⟩

public theorem leakage_plus : LeakagePlus := by
  refine ⟨?_⟩
  intro k φ hφ
  obtain ⟨ψ, R, w, hp⟩ := blend hφ
  obtain ⟨a, ha, ha', hak, c, hc, hca, hcw, hsc⟩ := widths k zero_lt_one hp.pos
  refine ⟨c, ⟨hc, hca.trans ha'⟩, ?_⟩
  intro ε he he' f l hf hz hl hb
  let q := a*ε
  have hq : 0 < q := mul_pos ha he
  have hε : q ≤ ε := mul_le_of_le_one_left he.le ha'
  have hkq (hk : k ≠ 0) : q ≤ speed k * ε :=
    mul_le_mul_of_nonneg_right (by simpa using hak hk) he.le
  have hδq : c*ε ≤ q := mul_le_mul_of_nonneg_right hca he.le
  have hw : c*ε < w := (mul_le_of_le_one_right hc.le he').trans_lt hcw
  have hfq : speed k * (c*ε) ≤ q := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsc he.le
  obtain ⟨B, hd, hfar⟩ := hl.far
  have h : Out k l B := ⟨hl.smooth, hd, hfar⟩
  have j := hp.mod hf k
  have both := j.add h.mod
  have band : ModeBand q k (ph φ k f + l) := by
    refine both.band_of_fixed hq.le (fun m hm =>
      both.fixed (hb.mono hδq) hm (h.cont hm).continuousOn ?_)
    intro r d hr hp' hu
    obtain ⟨x, hx, hn⟩ := ang_near _ hu
    have z : Zoom r √r d x := ⟨large hr hp', hu, hx, hn⟩
    simp only [j.high_add h.mod k hm, add_sub_assoc]
    vgrow [high_negl hp hf hz z hm hw hfq, z.cost, h.radn_error hm z]
  refine ⟨band.mono hε, fun hk x hx he => right hx ?_⟩
  have sep : q < |freq k (-1) x| := by
    have hk' : 0 < speed k := by unfold speed; positivity
    rw [abs_freq]
    refine (hkq hk).trans_lt (mul_lt_mul_of_pos_left ?_ hk')
    exact lt_of_lt_of_le (by linarith only [he]) (le_abs_self _)
  obtain ⟨b, hqb, hb⟩ := exists_between sep
  obtain ⟨m, hm, hs⟩ := low_exists hq.le hqb
  have zero : m =ᶠ[𝓝 (freq k (-1) x)] fun _ => 0 :=
    (((continuous_abs.tendsto _).eventually (lt_mem_nhds hb))).mono fun y hy =>
      by_contra fun h => hy.asymm (hs y h)
  have eq (y : V₃) : l y = low k m l y - high k m (ph φ k f) y := by
    have e : high k m (ph φ k f + l) y = 0 := sub_eq_zero.mpr (fixed_of_band band hm y).symm
    rw [j.high_add h.mod k hm] at e
    unfold high at *
    linear_combination e
  intro r L z
  have tail : ‖low k m l (r • x)‖ ≺[Bgt L] 1 := by
    simpa [low] using (h.slow z).negligible hm (.of_forall zero)
  conv_lhs => ext; rw [eq]
  vgrow [tail, high_negl hp hf hz z hm hw hfq]

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Polar.RB.leakage_plus

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.RB
