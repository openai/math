module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet.Tube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant

/-!
# Generating the vanishing ideal

Three generators cut out the radial set simply in a neighborhood;
add a fourth generator supported away, handling the rest of the
cosphere. Work on the normalized phase space (and a spatial cell)
then extend by homogeneity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Geometry Micro Set Filter Function
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Collar

structure Fan where
  a : Axis
  d : ℝ

namespace Fan

variable (u : Fan)

structure Spoke extends Width u.a u.d

/-- Marking on the spatial torus. -/
def mark :=
  coat u.a u.d fun z => (1 - z.2) • u.a.h.p z.1.1 z.1.2

/-- Time/phase copy of the collar width variable. -/
def gap (t : ℝ) (z : Ph) := b u.a u.d t z.1

def B (t : ℝ) (z : Ph) := angle z.2 - u.mark t z.1

/-- Nonnegative, zero just on the normalized radial set modulo deck shifts. -/
def error (t : ℝ) (z : Ph) :=
  u.gap t z ^ 2 + u.B t z ⬝ᵥ u.B t z

structure Aperture (δ : ℝ) extends Spoke u where
  posδ : 0 < δ
  span : 4 * δ ≤ (mid u.d / 2) ^ 2
  safe {z} : z ∈ u.a.bridges → ∀ t ∈ Icc 0 u.a.P,
    4 * δ < u.error t (ray u.a.p u.a.P z t)

def paint (δ t : ℝ) (z : Ph) := cut δ (u.error t z)

def A (δ : ℝ) (i : Fin 4) (t : ℝ) (z : Ph) : ℝ :=
  rad z.2 * Fin.cases (u.paint δ t z) (fun j => (1 - u.paint δ t z) * u.B t z j) i

/-- Fundamental representative. -/
def core (z : Ph) : Ph := (PDE.reduce z.1, angle z.2)

lemma core_as (z : Ph) (hz : z.2 ≠ 0) :
    ∃ i, core z = dilPhase (rad z.2)⁻¹ (deckPhase i z) := by
  obtain ⟨n,e⟩ := PDE.exists_reduce z.1
  exact ⟨n, Prod.ext e ((eq_inv_smul_iff₀ (rad_pos_iff.mpr hz).ne').mpr (rad_smul_angle z.2))⟩

lemma core_deck (z : Ph) (i) : core (deckPhase i z) = core z :=
  Prod.ext (PDE.reduce_add_latt z.1 i) rfl

lemma core_dil (z : Ph) {r} (hr : 0 < r) : core (dilPhase r z) = core z :=
  Prod.ext rfl (angle_smul hr _)

namespace Spoke
open SmoothBranching.Extensions
variable {u} (h : u.Spoke)
include h

lemma marking : Smooth 120000 u.mark :=
  h.coat_smooth le_rfl (fun t x r hx =>
    (contDiffAt_const.sub contDiffAt_snd).smul (((h.reg t hx).comp ((t,x),r) contDiffAt_fst).snd))

lemma cd_B (t : ℝ) {z : Ph} (hz : z.2 ≠ 0) :
    ContDiffAt ℝ W (uncurry u.B) (t,z) :=
  (thenCd (x := (t,z)) (k := W) contDiffAt_snd.snd (contDiffAt_angle hz)).sub
    (thenCd (x := (t,z)) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
      h.marking.cd.contDiffAt)

lemma cd_gap (t z) : ContDiffAt ℝ W (uncurry u.gap) (t,z) :=
  without_expected_type thenCd (x := (t,z)) (contDiffAt_fst.prodMk contDiffAt_snd.fst) h.smooth.contDiffAt

lemma cd_error (t) {z : Ph} (hz : z.2 ≠ 0) :
    ContDiffAt ℝ W (uncurry u.error) (t,z) :=
  ((h.cd_gap t z).pow 2).add ((h.cd_B t hz).dotProduct (h.cd_B t hz))

lemma cd_paint (δ t) {z : Ph} (hz : z.2 ≠ 0) :
    ContDiffAt ℝ W (uncurry (u.paint δ)) (t,z) :=
  without_expected_type thenCd (h.cd_error t hz) (cd_cut (k := 120000) (d := δ)).contDiffAt

lemma cover {s t} {x y : Ph} (et : s = t ∨ s = t + u.a.P)
    (e : core x = core y) :
    u.gap s x = u.gap t y ∧ u.B s x = u.B t y ∧
      u.error s x = u.error t y := by
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  have bg : b u.a u.d s x.1 = b u.a u.d t y.1 := by
    rcases et with rfl | rfl <;> simp only [b,e₁,gap_period h.toGood _]
  have mb : u.B s x = u.B t y := by
    simp only [B,mark,coat,bg,θ,e₁,e₂]
    rcases et with rfl | rfl
    · rfl
    simp only [(state h.toGood _ _).2.1]
  exact ⟨bg,mb,by rw [error,error,mb]; unfold gap; rw [bg]⟩

lemma scale_A {s t} {x y : Ph} {r}
    (et : s = t ∨ s = t + u.a.P) (e : core x = core y) (er : rad x.2 = r*rad y.2)
    (δ i) : u.A δ i s x = r * u.A δ i t y := by
  obtain ⟨_,hb,hg⟩ := h.cover et e
  simp only [A,paint,hb,hg,er,mul_assoc]

lemma period_A (δ i) : Periodic (u.A δ i) u.a.P :=
  fun _ => funext fun _ => (h.scale_A (.inr rfl) rfl (one_mul _).symm δ i).trans (one_mul _)

lemma path (δ i) : HPath univ 120000 1 (u.A δ i) where
  cd {t} _ {z} hz := by
    have cr := thenCd (x := (t,z)) (k := W) contDiffAt_snd.snd (contDiffAt_rad hz)
    have cp := h.cd_paint δ t hz
    cases i using Fin.cases with
    | zero => exact cr.mul cp
    | succ j =>
      exact cr.mul (((contDiffAt_const (c := (1:ℝ))).sub cp).mul
        (contDiffAt_pi.mp (h.cd_B t hz) j))
  dil {_} _ {_} _ {_} hr := by
    rw [Real.rpow_one]
    exact h.scale_A (.inl rfl) (core_dil _ hr) ((rad_smul _ _).trans (by rw [abs_of_pos hr])) δ i
  deck {_} _ {_} _ n := by
    exact (h.scale_A (.inl rfl) (core_deck _ n) (one_mul _).symm δ i).trans (one_mul _)

lemma coat {t z} (hz : |u.gap t z| ≤ mid u.d / 2) :
    u.mark t z.1 = (1 - u.gap t z) • u.a.h.p t (θ z.1) :=
  (congrArg (· • _) (band_on (half_pos h.mp) hz)).trans (one_smul _ _)

lemma peel {t z} (hz : |u.gap t z| ≤ mid u.d) :
    u.a.loc t (θ z.1) (u.gap t z) = (core z).1 := by
  unfold gap
  rw [(h.taper hz).2.2]
  exact loc_gap h.toGood _ _

lemma stamp (t) {x} (hx : rad x = 1) :
    core (u.a.h.phase t x) = u.a.h.phase t x ∧
    θ (u.a.h.phase t x).1 = x ∧ u.gap t (u.a.h.phase t x) = 0 := by
  have h0 : |(0:ℝ)| ≤ mid u.d := by simpa using h.mp.le
  have hi := (h.near_loc t hx h0).1
  have kv := h.loc t hx h0
  rw [loc0] at hi kv
  exact ⟨Prod.ext (PDE.reduce_eq hi) (angle_eq (h.pole.valid.unit t x)), kv⟩

lemma b_zero (t) {x} (hx : rad x = 1) :
    u.B t (u.a.h.phase t x) = 0 := by
  obtain ⟨_,hx',he⟩ := h.stamp t hx
  rw [B,h.coat (by simpa [he] using (half_pos h.mp).le),hx',he,
    Sheet.phase_snd,angle_eq (h.pole.valid.unit t x)]
  simp

lemma zero : u.a.Zero u.error := by
  intro t x hx
  simp [error,(h.stamp t hx).2.2,h.b_zero t hx]

lemma vanishes {δ} (hp : 0 < δ) (i) : u.a.Zero (u.A δ i) := by
  intro t x hx
  cases i using Fin.cases <;>
    simp [A,paint,h.zero t x hx,cut_lo hp hp.le,h.b_zero t hx]

omit h in
lemma gap_le (t z) : u.gap t z ^ 2 ≤ u.error t z := by
  rw [error,← rad_sq]; exact le_add_of_nonneg_right (sq_nonneg _)

lemma anchor {t z} (hz : u.error t z ≤ 0) :
    core z = u.a.h.phase t (θ z.1) := by
  have hg : u.gap t z = 0 := sq_eq_zero_iff.mp
    (((gap_le t z).trans hz).antisymm (sq_nonneg _))
  have hh : |u.gap t z| ≤ mid u.d / 2 := by simpa [hg] using (half_pos h.mp).le
  rw [error,hg,zero_pow (by decide),zero_add] at hz
  have hb := dotProduct_self_eq_zero.mp (hz.antisymm (by rw [← rad_sq]; positivity))
  rw [B,sub_eq_zero,h.coat hh,hg,sub_zero,one_smul] at hb
  have hx := h.peel (hh.trans (half_le_self h.mp.le))
  rw [hg,loc0] at hx
  exact Prod.ext hx.symm hb

lemma ray_core (s t) {z : Ph} (hz : z.2 ≠ 0) :
    core (ray u.a.p s (core z) t) = core (ray u.a.p s z t) := by
  obtain ⟨i,e⟩ := core_as z hz
  have hr := inv_pos.mpr (rad_pos_iff.mpr hz)
  rw [e, h.ham.ray_dil trivial (show (deckPhase i z).2 ≠ 0 from hz) trivial hr,
    core_dil _ hr,h.ham.ray_deck trivial hz trivial, core_deck]

lemma freq {z} (hz : z ∈ u.a.bridges) : z.2 ≠ 0 :=
  rad_pos_iff.mp ((h.bridge hz).2.1.symm ▸ zero_lt_one)

lemma clear [Sheet.RayAPI] {z} (hz : z ∈ u.a.bridges) (t) :
    0 < u.error t (ray u.a.p u.a.P z t) := by
  obtain ⟨h₁,h₂,_,hh⟩ := h.bridge hz
  have hn := h.freq hz
  have ce : core z = z :=
    Prod.ext (PDE.reduce_eq ((norm_le_rad _).trans_lt (h₁.trans (by norm_num)))) (angle_eq h₂)
  by_contra! hf
  have hc := h.ray_core t u.a.P (h.ham.ray_ne (mem_univ u.a.P) hn (mem_univ t))
  rw [h.anchor hf,h.ham.ray_back trivial hn trivial,ce] at hc
  let x := θ (ray u.a.p u.a.P z t).1
  let y := u.a.h.step u.a.g t x u.a.P
  have hy : rad y = 1 := u.a.h.rad_step ..
  apply hh y hy
  have he := (h.stamp u.a.P hy).1
  have hp : u.a.h.phase u.a.P y = u.a.h.phase 0 y := by
    simpa using h.pole.periodic.phase_period 0 y
  rw [hp] at he
  rw [← he,← hp]
  change z = core (u.a.h.phase _ (u.a.h.step _ _ _ _))
  rw [Flow.lift h.toGood, core_dil _ (h.pole.valid.raw.m_pos ..)]
  exact hc.symm

lemma aperture [Sheet.RayAPI] : ∃ δ, u.Aperture δ := by
  let K := u.a.bridges ×ˢ Icc 0 u.a.P
  have hc : ContinuousOn (fun p => u.error p.2 (ray u.a.p u.a.P p.1 p.2)) K := by
    rintro ⟨z,t⟩ hz
    have hn := h.freq hz.1
    have hr := thenCd ((contDiffAt_const (x := (z,t)) (c := u.a.P)).prodMk contDiffAt_id)
      (h.ham.cd_ray trivial hn trivial)
    have hh := thenCd (contDiffAt_snd.prodMk hr) (h.cd_error t (h.ham.ray_ne trivial hn trivial))
    exact hh.continuousAt.continuousWithinAt
  obtain ⟨m,hm,hl⟩ := (h.finite.isCompact.prod isCompact_Icc).exists_forall_le' hc
    (fun p hp => h.clear hp.1 p.2)
  let r := (mid u.d / 2)^2
  have hr : 0 < r := pow_pos (half_pos h.mp) _
  refine ⟨min m r / 8,h,by positivity, ?_, ?_⟩
  · change _ ≤ r; linarith [min_le_right m r]
  · intro z hz t ht
    refine lt_of_lt_of_le ?_ (hl (z,t) ⟨hz,ht⟩)
    linarith [min_le_left m r]

end Spoke

def β (j : Fin 3) (t : ℝ) (z : Ph) :=
  (2 - u.gap t z)⁻¹ * (2 * angle z.2 j - u.B t z j)

def barb (j : Fin 3) (t : ℝ) (z : Ph) : Ph :=
  ((u.β j t z / u.a.h.facing t (θ z.1)) • θ z.1,
    Pi.single j 1 - u.β j t z • u.a.h.p t (θ z.1))

def base (t : ℝ) (z : Ph) := u.a.h.phase t (θ z.1)

namespace Aperture
variable {u} {δ : ℝ} (h : u.Aperture δ)
include h

section
variable {t z} (he : u.error t z ≤ 4*δ)
include he

lemma gap : |u.gap t z| ≤ mid u.d / 2 :=
  (sq_le_sq.mp ((Spoke.gap_le _ _).trans (he.trans h.span))).trans
    (abs_of_pos (half_pos h.mp)).le

lemma denom : 2 - u.gap t z ≠ 0 := by
  have hh := le_of_abs_le (h.gap he)
  unfold mid at hh
  nlinarith [h.small_d,h.pos]

lemma cd_barb (hz : z.2 ≠ 0) (j) :
    ContDiffAt ℝ W (uncurry (u.barb j)) (t,z) ∧
    ContDiffAt ℝ W (uncurry u.base) (t,z) ∧
    ContDiffAt ℝ W (fun p => core p.2) (t,z) := by
  obtain ⟨hr,ha⟩ := h.nearCd ((h.gap he).trans (half_le_self h.mp.le))
  have ca := thenCd (x := (t,z)) contDiffAt_snd.fst ha
  have cf := thenCd (contDiffAt_fst.prodMk ca) (face h.toGood t (unitθ z.1))
  have cp := thenCd (contDiffAt_fst.prodMk ca) (h.reg.phase t (unitθ z.1))
  have cw := thenCd (x := (t,z)) (k := W) contDiffAt_snd.snd (contDiffAt_angle hz)
  have cc := (thenCd (x := (t,z)) contDiffAt_snd.fst hr).prodMk cw
  have cb : ContDiffAt ℝ W (uncurry (u.β j)) (t,z) :=
    (((contDiffAt_const (c := (2:ℝ))).sub (h.cd_gap t z)).inv (h.denom he)).mul
      (((contDiffAt_const (c := (2:ℝ))).mul (contDiffAt_pi.mp cw j)).sub
        (contDiffAt_pi.mp (h.cd_B t hz) j))
  have h1 := (cb.div cf (h.facing t _ (unitθ z.1)).ne').smul ca
  exact ⟨h1.prodMk ((contDiffAt_const (c := Pi.single j 1)).sub (cb.smul cp.snd)),cp,cc⟩

lemma dot : ∑ j, u.B t z j * u.β j t z = u.gap t z := by
  simp only [β]
  rw [show (fun j => u.B t z j * (_ * _)) =
    fun j => (2-u.gap t z)⁻¹ * (u.B t z j * (angle z.2 + u.mark t z.1) j) from ?_]
  · rw [← Finset.mul_sum, inv_mul_eq_iff_eq_mul₀ (h.denom he), ← dotProduct,
      B, sub_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (u.mark t z.1) (angle z.2),
      h.coat (h.gap he), smul_dotProduct, dotProduct_smul,
      rad_eq_one.mp (rad_angle _),dotProduct_smul,rad_eq_one.mp (h.pole.valid.unit _ _)]
    simp only [smul_eq_mul]; ring
  · ext; simp only [B,Pi.add_apply,Pi.sub_apply]; ring

lemma carve : ∑ j, u.B t z j • u.barb j t z = core z - u.base t z := by
  rw [base]
  apply Prod.ext
  · simp only [Prod.fst_sum,barb,Prod.smul_fst,smul_smul,← mul_div_assoc,
      ← Finset.sum_smul,← Finset.sum_div,h.dot he,Prod.fst_sub]
    rw [← h.peel ((h.gap he).trans (half_le_self h.mp.le)),← loc0,
      Axis.loc,Axis.loc,zero_div,add_zero,angle_eq (unitθ z.1),add_smul]
    abel
  · have e : ∑ j, u.B t z j • (Pi.single j 1 : V 3) = u.B t z := by
      ext; simp [Pi.single_apply]
    simp only [Prod.snd_sum,barb,Prod.smul_snd,smul_sub,Finset.sum_sub_distrib,
      e,smul_smul,← Finset.sum_smul,h.dot he,Prod.snd_sub,core,Sheet.phase_snd]
    rw [B,h.coat (h.gap he),sub_smul,one_smul]
    abel

end

end Aperture

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Chord (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (ℝ × Ph) × (ℝ × Ph) → (ℝ × Ph) →L[ℝ] E

/-- Local quotient in the tail directions. -/
def tail (δ : ℝ) (S : Chord E) (j : Fin 3) (t : ℝ) (z : Ph) :=
  (1 - u.paint (2*δ) t z) • S ((t,core z),(t,u.base t z)) (0, u.barb j t z)

def q (δ m : ℝ) (S : Chord E) (f : ℝ → Ph → E) : Fin 4 → ℝ → Ph → E :=
  Fin.cases (fun t z => (rad z.2)⁻¹ • f t z)
    (fun j t z => rad z.2 ^ (m-1) • u.tail δ S j t z)

namespace Aperture

variable {u} {δ : ℝ} (h : u.Aperture δ)
include h

lemma tail_far {t z} (he : 4*δ ≤ u.error t z) (S : Chord E) (j) :
    u.tail δ S j t z = 0 := by
  rw [tail,paint,cut_hi (mul_pos (by norm_num) h.posδ) (by linarith),sub_self,zero_smul]

lemma tail_same {x y} (e : core x = core y) (S : Chord E) (j t) :
    u.tail δ S j t x = u.tail δ S j t y := by
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  obtain ⟨h₁,h₂,h₃⟩ := h.cover (.inl (Eq.refl t)) e
  simp only [tail,paint,base,barb,θ,β,e,e₁,e₂,h₁,h₂,h₃]

variable {S : Chord E} {k : ℕ} {m : ℝ} {f : ℝ → Ph → E}

lemma tail_cd {z : Ph} (hz : z.2 ≠ 0) (hk : k ≤ 120000)
    (hs : ContDiff ℝ k S) (j t) :
    ContDiffAt ℝ k (uncurry (u.tail δ S j)) (t,z) := by
  by_cases he : u.error t z ≤ 4*δ
  · obtain ⟨h₁,h₂,h₃⟩ := h.cd_barb he hz j
    have le : (k : ℕ∞ω) ≤ W := by unfold W; exact_mod_cast hk
    have ci := thenCd (((contDiffAt_fst.prodMk h₃).prodMk
      (contDiffAt_fst.prodMk h₂)).of_le le) hs.contDiffAt
    have cj := ci.clm_apply (((contDiffAt_const (c := (0:ℝ))).prodMk h₁).of_le le)
    exact ((((contDiffAt_const (c := (1:ℝ))).sub
      (h.cd_paint (2*δ) t hz)).of_le le).smul cj)
  · have he' : 4*δ < uncurry u.error (t,z) := not_le.mp he
    apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
    filter_upwards [(h.cd_error t hz).continuousAt.eventually (le_mem_nhds he')] with y hy
    exact h.tail_far hy S j

lemma path_q (hk : k ≤ 120000) (hs : ContDiff ℝ k S)
    (hf : HPath univ (k+1) m f) (i) :
    HPath univ k (m-1) (u.q δ m S f i) := by
  cases i using Fin.cases with
  | zero =>
    have hc := (HClass.freqRad (-1)).path.smul (hf.of_le (Nat.le_succ _))
    have e (z : Ph) : freqRad (-1) z = (rad z.2)⁻¹ := by
      rw [freqRad, Real.rpow_neg (rad_nonneg _), Real.rpow_one]
    simp only [e,show -1+m = m-1 by ring] at hc
    exact hc
  | succ j =>
    have ht : HPath univ k 0 (u.tail δ S j) :=
      ⟨fun {_} _ {_} hz => h.tail_cd hz hk hs _ _, fun {_} _ {_} _ {_} hr => by
        rw [Real.rpow_zero,one_smul]; exact h.tail_same (core_dil _ hr) S _ _,
        fun {_} _ {_} _ i => h.tail_same (core_deck _ i) S _ _⟩
    have hc := (HClass.freqRad (m-1)).path.smul ht
    rw [add_zero] at hc
    exact hc

variable (hf : HPath univ (k+1) m f)
include hf

omit h in
lemma from_core (t) {z : Ph} (hz : z.2 ≠ 0) :
    rad z.2 ^ m • f t (core z) = f t z := by
  have hr := rad_pos_iff.mpr hz
  obtain ⟨i,e⟩ := core_as z hz
  rw [e,hf.dil trivial (show (deckPhase i z).2 ≠ 0 from hz) (inv_pos.mpr hr),
    hf.deck trivial hz, Real.inv_rpow hr.le,smul_inv_smul₀ (Real.rpow_pos_of_pos hr _).ne']

lemma reclaim (t) {z : Ph} (hz : z.2 ≠ 0)
    (hs : f t (core z) =
      S ((t,core z),(t,u.base t z)) (0, core z - u.base t z)) :
    f t z = ∑ i, u.A δ i t z • u.q δ m S f i t z := by
  have hr := rad_pos_iff.mpr hz
  have e₀ : u.A δ 0 t z • u.q δ m S f 0 t z = u.paint δ t z • f t z := by
    change (_ * u.paint _ _ _) • (_⁻¹ • _) = _
    rw [smul_smul,mul_right_comm,mul_inv_cancel₀ hr.ne',one_mul]
  have e₁ (j : Fin 3) :
      u.A δ j.succ t z • u.q δ m S f j.succ t z =
      (1-u.paint δ t z) • rad z.2 ^ m • u.B t z j • u.tail δ S j t z := by
    simp only [A,q,Fin.cases_succ,smul_smul,Real.rpow_sub hr,Real.rpow_one]
    congr 1
    field_simp
  rw [Fin.sum_univ_succ,e₀]
  simp only [e₁, ← Finset.smul_sum]
  by_cases he : 2*δ ≤ u.error t z
  · rw [paint,cut_hi h.posδ he]
    simp
  have hp : u.paint (2*δ) t z = 0 :=
    cut_lo (mul_pos (by norm_num) h.posδ) (le_of_not_ge he)
  have hc := h.carve (t := t) (z := z) (by linarith [h.posδ])
  have hc' : ∑ j, u.B t z j • ((0:ℝ), u.barb j t z) = (0, core z - u.base t z) :=
    Prod.ext (by simp [Prod.fst_sum]) (by simpa [Prod.snd_sum] using hc)
  simp only [tail,hp,sub_zero,one_smul,← map_smul,← map_sum,hc',← hs,
    from_core hf t hz,sub_smul]
  abel

lemma gone (hd : u.a.Double f) (t) {x} (hx : rad x = 1)
    (hs : S ((t,u.a.h.phase t x),(t,u.a.h.phase t x)) =
      fderiv ℝ (uncurry f) (t,u.a.h.phase t x)) (i) :
    u.q δ m S f i t (u.a.h.phase t x) = 0 := by
  have hf' := (hf.cd (mem_univ t) (Flow.freq h.toGood t x)).differentiableAt (by simp)
  have hh : fderiv ℝ (f t) (u.a.h.phase t x) = _ :=
    (hf'.hasFDerivAt.comp (u.a.h.phase t x)
      ((hasFDerivAt_const t _).prodMk (hasFDerivAt_id _))).fderiv
  rw [hd.2 t x hx] at hh
  have hz (v) : fderiv ℝ (uncurry f) (t,u.a.h.phase t x) (0,v) = 0 :=
    DFunLike.congr_fun hh.symm v
  obtain ⟨hc,ha,_⟩ := h.stamp t hx
  cases i using Fin.cases <;>
    simp only [q,Fin.cases_zero,Fin.cases_succ,hd.1 t x hx,tail,hc,base,ha,hs,hz,smul_zero]

lemma divide [FiniteDimensional ℝ E] (hk : k ≤ 105000) (h0 : u.a.Zero f) :
    ∃ g : Fin 4 → ℝ → Ph → E, (∀ i, HPath univ k (m-1) (g i)) ∧
      (∀ t (z : Ph), z.2 ≠ 0 → f t z = ∑ i, u.A δ i t z • g i t z) ∧
      (u.a.Double f → ∀ i, u.a.Zero (g i)) ∧
      (∀ t z, g 0 t z = (rad z.2)⁻¹ • f t z) ∧
      (∀ (j : Fin 3) t z, 4*δ ≤ u.error t z → g j.succ t z = 0) := by
  let K := {p : ℝ × Ph | rad p.2.2 = 1}
  let U := {p : ℝ × Ph | p.2.2 ≠ 0}
  have hK : IsClosed K := isClosed_eq (continuous_rad.comp continuous_snd.snd) continuous_const
  have hU : IsOpen U := isOpen_ne_fun continuous_snd.snd continuous_const
  have hkU : K ⊆ U := fun p hp => rad_pos_iff.mp (zero_lt_one.trans_eq
    (show rad p.2.2 = 1 from hp).symm)
  have hc : ContDiffOn ℝ ↑(k+1) (uncurry f) U := fun _ hp =>
    (hf.cd trivial hp).contDiffWithinAt
  obtain ⟨S,hS,hb,hd⟩ := PDE.exists_secant_on (n := k) hK hU hkU hc
  refine ⟨u.q δ m S f, h.path_q (hk.trans (by decide)) hS hf, ?_, ?_, fun _ _ => rfl, ?_⟩
  · intro t z hz
    refine h.reclaim hf t hz ?_
    have he := hb (t,core z) (rad_angle _) (t,u.base t z) (h.pole.valid.unit ..)
    simpa [Prod.mk_sub_mk,base,h0 t _ (unitθ z.1)] using he
  · intro ha i t x hx
    exact h.gone hf ha t hx (hd _ (h.pole.valid.unit ..)) i
  · intro j t z hz
    simp [q,h.tail_far hz]
end Aperture

/-! ## The coupling -/

def source (δ : ℝ) (i) (t : ℝ) (z : Ph) :=
  hTime (u.A δ i) t z + hamApply (u.a.p t) (u.A δ i t) z

structure Mesh (δ : ℝ) (C : ℝ → Ph → Matrix (Fin 4) (Fin 4) ℂ) extends Aperture u δ where
  coupling : HPath univ 105000 0 C
  advect (t) (z : Ph) (hz : z.2 ≠ 0) (i) :
    (u.source δ i t z : ℂ) = ∑ j, C t z i j * u.A δ j t z
  far {t z} : 4*δ ≤ u.error t z → ∀ i (j : Fin 3), C t z i j.succ = 0
  head (t z i) : C t z i 0 = (((rad z.2)⁻¹ * u.source δ i t z : ℝ) : ℂ)

namespace Aperture
variable {u} {δ : ℝ} (h : u.Aperture δ)
include h

lemma path_source (i) : HPath univ (105000+1) 1 (u.source δ i) := by
  have ha := (h.path δ i).of_le (by decide : 105000+1+1 ≤ _)
  have hb := (h.ham.path.of_le (by decide : 105000+1+1 ≤ _)).hamApply ha
  rw [add_sub_cancel_right] at hb
  exact (ha.hTime uniqueDiffOn_univ).add hb

lemma ray (s) {z : Ph} (hz : z.2 ≠ 0) (i t) :
    HasDerivAt (fun t => u.A δ i t (Micro.ray u.a.p s z t))
      (u.source δ i t (Micro.ray u.a.p s z t)) t :=
  h.ham.ray_advect trivial hz trivial
    (((h.path δ i).cd trivial (h.ham.ray_ne trivial hz trivial)).differentiableAt (by decide))

lemma ride [Sheet.RayAPI]
    {k} {f : ℝ → Ph → ℝ} (hf : HPath univ k 1 f) (hz : u.a.Zero f)
    (s x t) : f t (Micro.ray u.a.p s (u.a.h.phase s x) t) = 0 := by
  have hn := h.ham.ray_ne (mem_univ s) (Flow.freq h.toGood s x) (mem_univ t)
  have hm := h.pole.valid.raw.m_pos s x t
  have he := hz t _ (u.a.h.rad_step u.a.g s x t)
  rw [Flow.lift h.toGood,hf.dil trivial hn hm, Real.rpow_one] at he
  exact (mul_eq_zero.mp he).resolve_left hm.ne'

lemma source_zero [Sheet.RayAPI] (i) : u.a.Zero (u.source δ i) := by
  intro s x _
  have hr := h.ray s (Flow.freq h.toGood s x) i s
  simp only [h.ride (h.path δ i) (h.vanishes h.posδ i),ray_self] at hr
  exact hr.unique (hasDerivAt_const _ _)

lemma mesh [Sheet.RayAPI] : ∃ C, u.Mesh δ C := by
  choose g hp he _ hh hf using fun i =>
    h.divide (h.path_source i) le_rfl (h.source_zero i)
  rw [sub_self] at hp
  let C t z := Matrix.of fun i j => (g i j t z : ℂ)
  refine ⟨C,h,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro t ht z hz
    exact contDiffAt_cmatrix.mpr fun i j =>
      without_expected_type thenCd ((hp i j).cd ht hz)
        Complex.ofRealCLM.contDiff.contDiffAt
  · intro t ht z hz r hr
    rw [Real.rpow_zero,one_smul]
    ext i j
    simp [C,(hp i j).dil ht hz hr]
  · intro t ht z hz n
    ext i j
    simp [C,(hp i j).deck ht hz]
  · intro t z hz i
    rw [he i t z hz, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_comm, Complex.ofReal_mul]; rfl
  · intro t z hz i j
    simp [C,hf i j t z hz]
  · intro t z i
    simp [C,hh]

end Aperture

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ
abbrev Row := Fin 4 → ℂ

def flag (δ t : ℝ) (z : Ph) : Row := fun i => u.A δ i t z

def step (C : ℝ → Ph → Mat) (z : Ph) : Mat :=
  rayAmp u.a.p C u.a.P z 0

namespace Mesh
variable {u} {δ : ℝ} {C : ℝ → Ph → Mat} (h : u.Mesh δ C)
include h

lemma cont (s) {z : Ph} (hz : z.2 ≠ 0) :
    Continuous (fun t => C t (ray u.a.p s z t)) :=
  continuous_iff_continuousAt.mpr fun t =>
    without_expected_type
    (h.coupling.cd (mem_univ t)
      (h.ham.ray_ne (mem_univ s) hz (mem_univ t))).continuousAt.tendsto.comp
      (tendsto_id.prodMk_nhds (h.ham.ray_deriv trivial hz trivial).continuousAt.tendsto)

lemma wave {z : Ph} (hz : z.2 ≠ 0) :
    u.step C z *ᵥ u.flag δ u.a.P z = u.flag δ 0 (ray u.a.p u.a.P z 0) := by
  let r := ray u.a.p u.a.P z
  have hd (t) : HasDerivAt (fun t => u.flag δ t (r t))
      (C t (r t) *ᵥ u.flag δ t (r t)) t :=
    hasDerivAt_pi.mpr fun i =>
      ((h.ray u.a.P hz i t).ofReal_comp).congr_deriv
        (h.advect t _ (h.ham.ray_ne trivial hz trivial) i)
  have he := ampAlong_mulVec isPreconnected_univ
    (h.cont u.a.P hz).continuousOn (fun t _ => (hd t).hasDerivWithinAt)
    (mem_univ u.a.P) (mem_univ 0)
  simp only [r,ray_self] at he
  exact he

lemma idle {z : Ph} (hz : z.2 ≠ 0) (j)
    (hj : ∀ t ∈ Icc 0 u.a.P, ∀ i, C t (ray u.a.p u.a.P z t) i j = 0) :
    u.step C z *ᵥ Pi.single j 1 = Pi.single j 1 := by
  have hp := h.pole.periodic.pos.le
  refine ampAlong_mulVec isPreconnected_Icc (h.cont u.a.P hz).continuousOn
    (g := fun _ => Pi.single j 1) ?_ (right_mem_Icc.mpr hp) (left_mem_Icc.mpr hp)
  intro t ht
  exact (hasDerivWithinAt_const _ _ _).congr_deriv
    (by ext i; simp [hj t ht])

lemma vane [Sheet.RayAPI] (x) :
    u.step C (u.a.h.phase u.a.P x) *ᵥ Pi.single 0 1 = Pi.single 0 1 :=
  h.idle (Flow.freq h.toGood u.a.P x) 0 (fun t _ i => by
    rw [h.head,h.ride (h.path_source i) (h.source_zero i)]
    simp)

lemma far_step {z} (hz : z ∈ u.a.bridges) :
    u.step C z = 1 := by
  have hn := h.freq hz
  have hp := h.pole.periodic.pos.le
  obtain ⟨_,hr,hb,_⟩ := h.bridge hz
  have hl := h.ham.ray_back (mem_univ 0) hn (mem_univ u.a.P)
  rw [hb] at hl
  have hw := h.wave hn
  rw [hl] at hw
  have hu := h.safe hz u.a.P (right_mem_Icc.mpr hp)
  have hv := h.safe hz 0 (left_mem_Icc.mpr hp)
  rw [ray_self] at hu
  rw [hl] at hv
  have e {t} (he : 4*δ < u.error t z) : u.flag δ t z = Pi.single 0 1 := by
    have hh : u.paint δ t z = 1 := cut_hi h.posδ (by linarith [h.posδ])
    ext i
    cases i using Fin.cases <;> simp [flag,A,hh,hr]
  rw [e hu,e hv] at hw
  ext i j
  have hh : u.step C z *ᵥ Pi.single j 1 = Pi.single j 1 := by
    cases j using Fin.cases with
    | zero => exact hw
    | succ j => exact h.idle hn _ (fun t ht i => h.far (h.safe hz t ht).le i j)
  simpa [Pi.single_apply,Matrix.one_apply] using congrFun hh i

end Mesh

/-! ## The normal cocycle

At a pole, power transport in the tail slots is read off by differentiating the
generator identity. At the output the derivative can be computed using the
normal cocycle and the frequency radius. We don't require the coupling
itself to be periodic.
-/

abbrev State := ℝ × V 3

/-- Coefficient of the radial defect in normal coordinates. -/
def lip (t : ℝ) (x : V 3) :=
  u.a.h.facing t x • u.a.h.p t x

def inject (v : V 3) : Row :=
  Fin.cases 0 (fun i => v i)

def shell (t : ℝ) (x : V 3) : State →L[ℝ] Row :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => inject (v.2 + v.1 • u.lip t x)
      map_add' := by
        intro v w; ext i
        cases i using Fin.cases <;> simp [inject,add_smul]; abel
      map_smul' := by
        intro r v; ext i
        cases i using Fin.cases <;> simp [inject,mul_assoc] }

lemma inject_hd {f : ℝ → V 3} {v t} (hf : HasDerivAt f v t) :
    HasDerivAt (fun t => inject (f t)) (inject v) t := by
  apply hasDerivAt_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact hasDerivAt_const _ 0
  | succ i => exact (hasDerivAt_pi.mp hf i).ofReal_comp

namespace Mesh

variable {u} {δ : ℝ} {C : ℝ → Ph → Mat} (h : u.Mesh δ C)
include h

lemma skin (t) {x} (hx : rad x = 1) :
    ∀ᶠ z in 𝓝 (u.a.h.phase t x), rad z.2 = 1 →
      u.flag δ t z = u.shell t (angle z.1) (u.a.h.defect t z) := by
  have ce := (h.cd_error t (Flow.freq h.toGood t x)).continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds tendsto_id)
  change Tendsto (u.error t) _ (𝓝 (u.error t _)) at ce
  rw [h.zero t x hx] at ce
  have hi := (h.near_loc t hx (by simpa using h.mp.le : |(0:ℝ)| ≤ mid u.d)).1
  rw [loc0] at hi
  filter_upwards [ce.eventually (ge_mem_nhds h.posδ),
    continuous_fst.norm.continuousAt.eventually (gt_mem_nhds hi)] with z he hz hw
  have hp : u.paint δ t z = 0 := cut_lo h.posδ he
  have hg := h.gap (he.trans (by linarith [h.posδ]))
  have eq : u.gap t z = u.a.h.facing t (angle z.1) * (u.a.h.defect t z).1 := by
    rw [gap,h.center hz.le (hg.trans (half_le_self h.mp.le)),Collar.gap]
    rfl
  have eb : u.B t z = (u.a.h.defect t z).2 + (u.a.h.defect t z).1 • u.lip t (angle z.1) := by
    rw [B,h.coat hg, θ,PDE.reduce_eq hz,angle_eq hw,eq,mul_comm,
      sub_smul,one_smul,← smul_smul,sub_sub_eq_add_sub, ← sub_add_eq_add_sub]
    rfl
  change _ = inject _
  ext i
  cases i using Fin.cases <;> simp [inject,flag,A,hw,hp,eb]

lemma flag_hd {t x} (hx : rad x = 1) {z : ℝ → Ph} (hz : DifferentiableAt ℝ z 0)
    (eq : z 0 = u.a.h.phase t x) (unit : ∀ᶠ r in 𝓝 0, rad (z r).2 = 1)
    {v} (hd : HasDerivAt (fun r => u.a.h.defect t (z r)) v 0) :
    HasDerivAt (fun r => u.flag δ t (z r)) (u.shell t x v) 0 := by
  have hn : (z 0).1 ≠ 0 := by rw [eq]; exact h.pole.valid.phase_ne t x
  have ca := thenCd (x := z 0) (k := W) contDiffAt_fst (contDiffAt_angle hn)
  have cp := (face h.toGood t (rad_angle (z 0).1)).smul
    (h.reg t (rad_angle (z 0).1)).snd
  have cl := thenCd ((contDiffAt_const (c := t)).prodMk ca) cp
  have dl : DifferentiableAt ℝ (fun r => u.lip t (angle (z r).1)) 0 :=
    without_expected_type (cl.differentiableAt (by decide)).comp _ hz
  obtain ⟨h₁,h₂⟩ := Flow.halves hd
  have hh := h₂.add (h₁.smul dl.hasDerivAt)
  rw [eq,h.pole.valid.angle_phase,angle_eq hx,h.pole.valid.defect_phase,
    Prod.fst_zero,zero_smul,zero_add] at hh
  refine (inject_hd hh).congr_of_eventuallyEq ?_
  have hs := h.skin t hx
  nth_rw 1 [← eq] at hs
  filter_upwards [hz.continuousAt.eventually hs, unit] with r hr hu
  exact hr hu

lemma full_hd {t x} (hx : rad x = 1) {y : ℝ → Ph} (hy : DifferentiableAt ℝ y 0)
    (hn : (y 0).2 ≠ 0)
    (eq : Bichar.normed (y 0) = u.a.h.phase t x)
    {v} (hd : HasDerivAt (fun r => u.a.h.defect t (Bichar.normed (y r))) v 0) :
    HasDerivAt (fun r => u.flag δ t (y r))
      (rad (y 0).2 • u.shell t x v) 0 := by
  have hz := ((Bichar.cd_normed hn).differentiableAt (by decide : (1:ℕ∞ω) ≠ 0)).comp _ hy
  have he : ∀ᶠ r in 𝓝 0, (y r).2 ≠ 0 := hy.continuousAt.snd.eventually_ne hn
  have hh := h.flag_hd hx hz eq (he.mono fun _ hr => Bichar.rad_normed hr) hd
  have hr := ((contDiffAt_rad hn).differentiableAt (by decide : (1:ℕ∞ω) ≠ 0)).comp (f := fun r => (y r).2) 0 hy.snd
  have hq := hr.hasDerivAt.smul hh
  have h0 : u.flag δ t (Bichar.normed (y 0)) = 0 := by
    ext i; simp [eq,flag,h.vanishes h.posδ i t x hx]
  simp only [comp_apply,h0,smul_zero,add_zero] at hq
  refine hq.congr_of_eventuallyEq ?_
  filter_upwards [he] with r hr
  have hu : (Bichar.normed (y r)).2 ≠ 0 :=
    rad_pos_iff.mp ((Bichar.rad_normed hr).symm ▸ zero_lt_one)
  ext i
  have hp := (h.path δ i).dil (mem_univ t) hu (rad_pos_iff.mpr hr)
  rw [Real.rpow_one,show dilPhase _ _ = y r from Bichar.rescale_normed _] at hp
  simp [flag,hp]

end Mesh

def field (x : V 3) (t : ℝ) (w : State) :=
  ray u.a.p 0 (Sheet.toPhase x w) t

def center (x : V 3) := u.a.h.state (0,x)

def weight (x : V 3) (t : ℝ) := (u.a.h.m u.a.g 0 x t)⁻¹

namespace Mesh

variable {u} {δ : ℝ} {C : ℝ → Ph → Mat} (h : u.Mesh δ C)
include h

lemma field_cd {x} (hx : rad x = 1) (t) :
    ContDiffAt ℝ W (u.field x t) (u.center x) := by
  have hi := thenCd (x := u.center x) (k := W)
    ((contDiffAt_const (c := x)).prodMk contDiffAt_id) (Sheet.cd_toPhase hx _)
  exact without_expected_type thenCd
    ((contDiffAt_const (c := (0:ℝ))).prodMk (hi.prodMk (contDiffAt_const (c := t))))
    (h.ham.cd_ray trivial (show (Sheet.toPhase x (u.center x)).2 ≠ 0
      from Flow.freq h.toGood 0 x) trivial)

lemma field_ne (x t) : (u.field x t (u.center x)).2 ≠ 0 :=
  h.ham.ray_ne trivial (Flow.freq h.toGood 0 x) trivial

lemma field_rad (x t) : rad (u.field x t (u.center x)).2 = u.weight x t := by
  rw [weight,Flow.m h.toGood, inv_inv]
  rfl

lemma field_center (x t) :
    Bichar.normed (u.field x t (u.center x)) =
      u.a.h.phase t (u.a.h.step u.a.g 0 x t) := by
  rw [Flow.lift h.toGood,Flow.m h.toGood]
  rfl

lemma field_defect {x} (hx : rad x = 1) (t) :
    HasFDerivAt (fun w => u.a.h.defect t (Bichar.normed (u.field x t w)))
      (u.a.h.normal u.a.g 0 x t) (u.center x) := by
  have hp : (Bichar.normed (u.field x t (u.center x))).1 ≠ 0 := by
    rw [h.field_center]; exact h.pole.valid.phase_ne _ _
  have hd := thenCd ((contDiffAt_const (c := t)).prodMk
    (thenCd (h.field_cd hx t) (Bichar.cd_normed (h.field_ne x t)))) (h.reg.cd_defect t hp)
  have hi := thenCd (x := u.center x) (k := W)
    ((contDiffAt_const (c := x)).prodMk contDiffAt_id) (Sheet.cd_toPhase hx _)
  have he : (fun w => u.a.h.defect t (Bichar.normed (u.field x t w))) =ᶠ[𝓝 (u.center x)]
      (fun w => u.a.h.defect t (Bichar.pRay u.a.g 0 (Sheet.toPhase x w) t)) :=
    (hi.continuousAt.eventually (h.agree 0 x t hx)).mono fun _ he =>
      congrArg (u.a.h.defect t ∘ Bichar.normed) he
  change HasFDerivAt _ (fderiv ℝ _ (u.center x)) _
  rw [← he.fderiv_eq]
  exact (hd.differentiableAt (by decide)).hasFDerivAt

lemma normal_self {x} (hx : rad x = 1) (v : State) :
    u.a.h.normal u.a.g 0 x 0 v =
      (v.1, v.2 - (u.a.h.p 0 x ⬝ᵥ v.2) • u.a.h.p 0 x) := by
  have he : (fun w => u.a.h.defect 0 (Bichar.normed (u.field x 0 w)))
      =ᶠ[𝓝 (u.center x)] fun w => (w.1, angle w.2) - u.center x := by
    filter_upwards [continuous_fst.continuousAt.eventually
      (lt_mem_nhds (show 0 < (u.center x).1 from h.pole.valid.pos 0 x)),
      continuous_snd.continuousAt.eventually_ne
      (show (u.center x).2 ≠ 0 from Flow.freq h.toGood 0 x)] with w hp hn
    rw [field,ray_self,Sheet.defect,Sheet.toState,Bichar.normed_fst,Bichar.normed_snd,
      Sheet.toPhase,angle_eq hx]
    simp only [angle_eq_dir hn,rad_smul,abs_of_pos hp,hx,mul_one,angle_smul hp,angle_eq hx]
    rfl
  have hn : (u.center x).2 ≠ 0 := Flow.freq h.toGood 0 x
  have hr : rad (u.center x).2 = 1 := h.pole.valid.unit ..
  have ha := ((contDiffAt_angle hn).differentiableAt (by decide : (1:ℕ∞ω) ≠ 0)).hasFDerivAt
  have e := ((h.field_defect hx 0).congr_of_eventuallyEq he.symm).unique
    ((hasFDerivAt_fst.prodMk (ha.comp _ hasFDerivAt_snd)).sub_const _)
  rw [e]
  change (_, fderiv ℝ angle (u.center x).2 v.2) = _
  rw [fderiv_angle hn,angle_eq hr,hr,inv_one,one_smul]
  rfl

lemma hd {x} (hx : rad x = 1) (t) {w : ℝ → State} {v}
    (hw : HasDerivAt w v 0) (eq : u.center x = w 0) :
    HasDerivAt (fun r => u.flag δ t (u.field x t (w r)))
      (u.weight x t • u.shell t (u.a.h.step u.a.g 0 x t)
        (u.a.h.normal u.a.g 0 x t v)) 0 := by
  have cd := h.field_cd hx t
  rw [eq] at cd
  rw [← h.field_rad, eq]
  exact h.full_hd (y := fun r => u.field x t (w r)) (u.a.h.rad_step ..)
    ((cd.differentiableAt (by decide)).comp _ hw.differentiableAt)
    (eq ▸ h.field_ne x t) (eq ▸ h.field_center x t)
    ((h.field_defect hx t).comp_hasDerivAt_of_eq 0 hw eq)

end Mesh

def T (n : ℕ) := -(n • u.a.P)

structure Post (x : V 3) : Prop where
  unit : rad x = 1
  hit (n) : u.a.h.step u.a.g 0 x (u.T n) = x

def returnMap (x : V 3) (n : ℕ) (v : State) :=
  u.weight x (u.T n) • u.shell 0 x (u.a.h.normal u.a.g 0 x (u.T n) v)

lemma echo {E : Type} {f : ℝ → E} (hf : Periodic f u.a.P) (n : ℕ) : f (u.T n) = f 0 := by
  simpa [T] using (hf.nsmul n).neg 0

namespace Mesh
open Micro.Extensions
variable {u} {δ : ℝ} {C : ℝ → Ph → Mat} (h : u.Mesh δ C)
include h

lemma flag_period : Periodic (u.flag δ) u.a.P :=
  fun t => funext fun z => funext fun i => by
    simp only [flag,h.period_A δ i t]

lemma shell_period : Periodic u.shell u.a.P :=
  fun t => funext fun x => ContinuousLinearMap.ext fun v => by
    change inject _ = inject _
    simp only [lip,(state h.toGood t x).2.2,(state h.toGood t x).2.1]

lemma phase_per : Periodic u.a.h.phase u.a.P :=
  fun t => funext (h.pole.periodic.phase_period t)

lemma cycle (n) {z : Ph} (hz : z.2 ≠ 0) :
    ray u.a.p u.a.P z 0 = ray u.a.p (u.T n) z (u.T (n+1)) := by
  have he : u.a.P + u.T (n+1) = u.T n := by rw [T,T,succ_nsmul]; abel
  have hp : Periodic u.a.p (u.T (n+1)) := (h.period.nsmul _).neg
  let r t := ray u.a.p (u.T n) z (t + u.T (n+1))
  have hd (t) : HasDerivAt r (hamVF (u.a.p t) (r t)) t := by
    have hr := h.ham.ray_deriv (mem_univ (u.T n)) hz (mem_univ (t+u.T (n+1)))
    rw [hp t] at hr
    exact hr.comp_add_const _
  have hh := h.ham.ray_eq isPreconnected_univ Subset.rfl
    (fun t _ => (hd t).hasDerivWithinAt) (mem_univ u.a.P) hz
    (by simp [r,he]) (mem_univ 0)
  simpa [r] using hh

lemma chain (x n) :
    ∀ᶠ w in 𝓝 (u.center x), u.step C (u.field x (u.T n) w) *ᵥ
      u.flag δ 0 (u.field x (u.T n) w) = u.flag δ 0 (u.field x (u.T (n+1)) w) := by
  filter_upwards [continuous_snd.continuousAt.eventually_ne
    (show (u.center x).2 ≠ 0 from Flow.freq h.toGood 0 x)] with w hw
  have hn : (Sheet.toPhase x w).2 ≠ 0 := hw
  have hl := h.ham.ray_ne (mem_univ 0) hn (mem_univ (u.T n))
  have eq := h.wave hl
  rw [show u.flag δ u.a.P = _ by simpa using h.flag_period 0, h.cycle n hl,
    h.ham.ray_ray trivial hn trivial trivial] at eq
  exact eq

lemma low : Hamilton univ 105000 u.a.p :=
  h.ham.of_le (by decide) (by decide)

lemma diff {z : Ph} (hz : z.2 ≠ 0) : DifferentiableAt ℝ (u.step C) z := by
  have ha := h.low.cd_amp h.coupling (mem_univ u.a.P) hz (mem_univ 0)
  have hh := thenCd (x := z) ((contDiffAt_const (c := u.a.P)).prodMk
    (contDiffAt_id.prodMk (contDiffAt_const (c := (0:ℝ))))) ha
  exact hh.differentiableAt (by decide)

variable {x} (hx : u.Post x)
include hx

lemma base_step (n) :
    u.step C (u.a.h.phase 0 x) = u.step C (u.field x (u.T n) (u.center x)) := by
  have eq := h.field_center x (u.T n)
  rw [hx.hit,u.echo h.phase_per] at eq
  have hn := h.field_ne x (u.T n)
  rw [← eq]
  exact h.low.amp_dil h.coupling trivial hn trivial (inv_pos.mpr (rad_pos_iff.mpr hn))

lemma returns [Sheet.RayAPI] (n v) :
    u.step C (u.a.h.phase 0 x) *ᵥ u.returnMap x n v = u.returnMap x (n+1) v := by
  let w (t : ℝ) := u.center x + t • v
  have eq : u.center x = w 0 := by simp [w]
  have hw : HasDerivAt w v 0 := by
    simpa only [one_smul] using!
      (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (u.center x))
  have hd (m) : HasDerivAt (fun r => u.flag δ 0 (u.field x (u.T m) (w r)))
      (u.returnMap x m v) 0 := by
    have hh := h.hd hx.unit (u.T m) hw eq
    rw [hx.hit,u.echo h.shell_period,u.echo h.flag_period] at hh
    exact hh
  have cd := (h.diff (h.field_ne x (u.T n))).comp (f := u.field x (u.T n)) _
    ((h.field_cd hx.unit _).differentiableAt (by decide))
  have hd' := (cd.hasFDerivAt.comp_hasDerivAt_of_eq _ hw eq).cmat_vec (hd n)
  have hz : u.flag δ 0 (u.field x (u.T n) (u.center x)) = 0 := by
    rw [← u.echo h.flag_period n]
    ext i
    have hh := h.ride (h.path δ i) (h.vanishes h.posδ i) 0 x (u.T n)
    exact (congrArg Complex.ofReal hh).trans Complex.ofReal_zero
  simp only [comp_apply,← eq,hz,Matrix.mulVec_zero,zero_add] at hd'
  rw [h.base_step hx n]
  have hc : Tendsto w (𝓝 0) (𝓝 (u.center x)) := eq.symm ▸ hw.continuousAt
  exact hd'.unique ((hd (n+1)).congr_of_eventuallyEq (hc.eventually (h.chain x n)))

lemma power [Sheet.RayAPI] (j : Fin 3) : ∃ v, ∀ n : ℕ,
    u.step C (u.a.h.phase 0 x) ^ n *ᵥ Pi.single j.succ 1 = u.returnMap x n v := by
  let e : V 3 := Pi.single j 1
  let v : State := ((u.a.h.p 0 x ⬝ᵥ e) / u.a.h.facing 0 x,e)
  refine ⟨v, fun n => ?_⟩
  induction n with
  | zero =>
    rw [pow_zero,Matrix.one_mulVec, returnMap,T,zero_smul,neg_zero,
      h.normal_self hx.unit, weight,h.pole.valid.raw.m_self, inv_one,one_smul]
    change _ = inject (_ - _ + v.1 • u.lip 0 x)
    rw [lip,smul_smul,show v.1 * u.a.h.facing 0 x = u.a.h.p 0 x ⬝ᵥ v.2 from
      div_mul_cancel₀ _ (h.facing _ _ hx.unit).ne',sub_add_cancel]
    ext i
    cases i using Fin.cases <;> simp [inject,v,e,Pi.single_apply]
    split <;> simp
  | succ n ih => rw [pow_succ',← Matrix.mulVec_mulVec,ih,h.returns hx]

end Mesh

def rate := 2 * Frame.common u.a.a * u.a.κ

def shade (n : ℕ) := Real.exp (u.rate * u.T n)

namespace Mesh

variable {u} {δ : ℝ} {C : ℝ → Ph → Mat} (h : u.Mesh δ C)
include h

lemma pos_rate : 0 < u.rate :=
  mul_pos (mul_pos (by norm_num) (Frame.common_pos _)) h.pole.numbers.valid.κ_pos

lemma long : Tendsto u.T atTop atBot := by
  exact tendsto_neg_atTop_atBot.comp (show Tendsto (fun n : ℕ => n • u.a.P) atTop atTop by
    simp only [nsmul_eq_mul]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const h.pole.periodic.pos)

lemma shade_lim : Tendsto u.shade atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (h.long.const_mul_atBot h.pos_rate)

variable [Sheet.RayAPI] [Sheet.PoleAPI] [Sheet.QuotientAPI]

lemma weighted : Sheet.Decay (-1)
    ((fun s x t => ‖u.a.h.normal u.a.g s x t‖) *
      ((u.a.h.m u.a.g)⁻¹ * Sheet.exponential u.rate)) := by
  have ht := (h.pole.valid.raw.tame_inv_m h.pole.periodic).mul
    (Sheet.tame_exponential u.rate)
  apply Sheet.decay_normal h.pole.valid h.pole.periodic (by simp)
    ht.toFactor ht.short
  · intro ε hp
    refine ⟨-(Real.log ε / u.rate), fun s x t _ he => ?_⟩
    have hh := h.pole.valid.raw.m_pos s x t
    simp only [Pi.mul_apply,Pi.inv_apply,mul_inv_cancel_left₀ hh.ne',Sheet.exponential]
    rw [← Real.le_log_iff_exp_le hp,mul_comm,← le_div_iff₀ h.pos_rate]
    linarith
  · intro ε hp
    obtain ⟨T,hT⟩ := h.pole.laws.decay_a ε hp
    refine ⟨T,fun s x t hx he => le_trans (le_of_eq ?_) (hT s x t hx he)⟩
    have hh := h.pole.valid.raw.m_pos s x t
    simp only [Pi.mul_apply,Pi.inv_apply,rate]
    field_simp

lemma fade {x} (hx : rad x = 1) (v) :
    Tendsto (fun n => u.shade n • u.returnMap x n v) atTop (𝓝 0) := by
  let f (n : ℕ) := (u.shade n * u.weight x (u.T n)) • u.a.h.normal u.a.g 0 x (u.T n)
  have ht : Tendsto f atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hp
    obtain ⟨r,hr⟩ := h.weighted _ (half_pos hp)
    filter_upwards [h.long.eventually (eventually_le_atBot (-r))] with n hn
    have hh := hr 0 x (u.T n) hx (by linarith)
    simp only [Pi.mul_apply,Pi.inv_apply,Sheet.exponential,sub_zero] at hh
    have hw := inv_pos.mpr (h.pole.valid.raw.m_pos 0 x (u.T n))
    rw [dist_zero_right,show f n = _ • _ from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (show 0 < u.shade n * u.weight x _ from mul_pos (Real.exp_pos _) hw),mul_comm,mul_comm (u.shade n)]
    exact hh.trans_lt (half_lt_self hp)
  have hl := (u.shell 0 x).continuous.continuousAt.tendsto.comp
    (((continuous_id.clm_apply (continuous_const (y := v))).tendsto _).comp ht)
  simpa only [zero_apply,map_zero,comp_def,id_eq,f,
    smul_apply,map_smul,returnMap,smul_smul] using hl

lemma finish {x} (hx : u.Post x) :
    Tendsto (fun n => u.shade n • u.step C (u.a.h.phase 0 x) ^ n) atTop (𝓝 0) := by
  let M := u.step C (u.a.h.phase 0 x)
  have hc (j) : Tendsto (fun n => u.shade n • (M ^ n *ᵥ Pi.single j 1)) atTop (𝓝 0) := by
    cases j using Fin.cases with
    | zero =>
      have hm : M *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
        unfold M
        rw [show u.a.h.phase 0 = u.a.h.phase u.a.P by simpa using (h.phase_per 0).symm]
        exact h.vane x
      have he (n : ℕ) : M ^ n *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
        induction n with
        | zero => rw [pow_zero, Matrix.one_mulVec]
        | succ n ih => rw [pow_succ',← Matrix.mulVec_mulVec,ih,hm]
      simpa only [he,zero_smul] using h.shade_lim.smul_const (Pi.single 0 1 : Row)
    | succ j =>
      obtain ⟨v,hv⟩ := h.power hx j
      simpa only [M,hv] using h.fade hx.unit v
  change Tendsto (fun n i j => u.shade n • (M^n) i j) atTop (𝓝 0)
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have hh := tendsto_pi_nhds.mp (hc j) i
  simp only [Matrix.mulVec_single_one] at hh
  exact hh

omit h [Sheet.RayAPI] [Sheet.PoleAPI] [Sheet.QuotientAPI] in
lemma post {q} (hq : u.a.h.Orbit u.a.g q) (hp : Periodic q u.a.P) :
    u.Post (q 0) :=
  ⟨hq.rad 0, fun n => (hq.step 0 _).trans (u.echo hp n)⟩

lemma fixed {z} (hz : z ∈ u.a.fixed) :
    Tendsto (fun n => u.shade n • u.step C z ^ n) atTop (𝓝 0) := by
  rcases hz with (rfl | hs) | hb
  · exact h.finish (post h.pole.ns.sourcePole.orbit h.pole.laws.periodic_src)
  · rw [show z = u.a.south from hs]
    exact h.finish (post h.pole.ns.sinkPole.orbit h.pole.laws.periodic_sink)
  · simpa only [h.far_step hb,one_pow,zero_smul] using h.shade_lim.smul_const (1:Mat)

lemma generators : Generators.Good ⟨u.A δ, C⟩ u.a where
  path i := (h.path δ i).of_le (by decide)
  period := h.period_A δ
  zero := h.vanishes h.posδ
  coupling := h.coupling
  advect := h.advect
  divide hk hf hz := by
    obtain ⟨g,hg,he,hd,_⟩ := h.divide hf hk hz
    exact ⟨g,hg,he,hd⟩
  growth z hz := by
    obtain ⟨K,hK⟩ := (h.fixed hz).norm.bddAbove_range
    refine ⟨K, fun n => ?_⟩
    rw [← div_le_iff₀ (Real.exp_pos _),div_eq_mul_inv,mul_comm,← Real.exp_neg]
    refine le_trans ?_ (hK (mem_range_self n))
    change _ ≤ ‖u.shade n • u.step C z ^ n‖
    rw [shade,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hk := h.pole.numbers.valid.κ_pos
    have hp := h.pole.periodic.pos
    rw [Real.exp_le_exp,T,mul_neg,nsmul_eq_mul,← mul_assoc,rate]
    gcongr
    linarith [h.common]

end Mesh
end Fan

theorem generatorAPI [Sheet.RayAPI] [Sheet.PoleAPI] [Sheet.QuotientAPI] : GeneratorAPI where
  generators {a} ha := by
    obtain ⟨d,hd⟩ := width ha
    let u : Fan := ⟨a,d⟩
    have hs : u.Spoke := ⟨hd⟩
    obtain ⟨δ,hδ⟩ := hs.aperture
    obtain ⟨_,h⟩ := hδ.mesh
    exact ⟨_,h.generators⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Packet.generatorAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet
