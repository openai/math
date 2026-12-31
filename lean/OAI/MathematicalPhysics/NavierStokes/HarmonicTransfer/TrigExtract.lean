module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrigonometricField.Trig
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RestoringAngularDependence
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldDisc
public import OAI.Analysis.AsymptoticField.Integral
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldIntegral
import OAI.Analysis.AsymptoticField.Periodic
import OAI.Analysis.AsymptoticField.Param
import Mathlib.Topology.UniformSpace.Equicontinuity

/-!
# Reconstruct packets from trigonometric fields

See also `HarmonicTransfer.RestoringAngularDependence`. Restrict attention to angular labels, one
label per angular mode. Orthogonality lets us reflect coefficient
bounds and disc properties. Trigonometric fields can be represented
using just these labels: on a product tile over an angular axis
(full domain in the angle), a trig field is exactly the evaluation
of a unique angular packet. See `TrigonometricField.Trig.represents`.

Finally, under changing tile (same domain) a field retains trigonometricity
if the domain is invariant under all shifts in the mode direction.
See `TrigonometricField.AllShifts.lift_trig`. This lets us recover trigonometricity
of the echo even after upgrading its jet bounds.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

def Label.ofAngle : ℤ →+ Label where
  toFun k := ((0, k), 0)
  map_zero' := rfl
  map_add' := by intros; simp

@[simp] lemma Label.m_ofAngle (k) : m (ofAngle k) = k := rfl
@[simp] lemma Label.tl_ofAngle (k) : tl (ofAngle k) = 0 := rfl

variable [Scale] {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {a : Tile X} {b : Tile 𝓡}

namespace TrigonometricField

/-- Fourier coefficient as scalar integral. -/
def ac (k : ℤ) (f : 𝓡 → 𝓒) : 𝓒 :=
  intervalIntegral 0 1 (fun t => wave (-k * (2 * cpi * t)) * f (2 * cpi * t))

/-! ## Mode projections as fields -/

abbrev AllShifts (a : Tile X) (v : X) := ∀ x ∈ a.dom, ∀ t : 𝓡, x + t • v ∈ a.dom

namespace AllShifts

variable {v : X} (h : AllShifts a v)

private def kernel (h : AllShifts a v) (k : ℤ) : Convolution a where
  hi := 1
  shift t := (2 * cpi * t) • v
  weight t := wave (-k * (2 * cpi * t))
  mem _ _ hx := h _ hx _
  ni_shift := by
    let := a.model
    fun_prop
  ni_weight := by fun_prop
  le_on _ _ := (norm_wave _).le

private def part (h : AllShifts a v) (k) := (h.kernel k).run

private theorem part_apply (k f) {x} (hx : x ∈ a.dom) :
    h.part k f x = ac k (fun t => f (x + t • v)) :=
  (h.kernel k).run_apply f hx

private theorem norm_part_le (k f) : ‖h.part k f‖ ≤ ‖f‖ := by
  simpa [part, kernel] using (h.kernel k).norm_run_le f

end AllShifts

private lemma shifts (hb : b.dom = univ) : AllShifts b 1 := by simp [AllShifts, hb]

/-- Angular Fourier coefficient. -/
@[no_expose] def acL (hb : b.dom = univ) (k : ℤ) : TrigonometricField b →L[𝓡] 𝓒 :=
  ((evL 0).comp ((shifts hb).part k)).restrictScalars 𝓡

lemma acL_apply (hb : b.dom = univ) (k : ℤ) (f : TrigonometricField b) : acL hb k f = ac k f := by
  change (shifts hb).part k f 0 = _
  rw [AllShifts.part_apply _ _ _ (hb ▸ mem_univ 0)]
  simp

lemma norm_ac_le (hb : b.dom = univ) (k : ℤ) (f : TrigonometricField b) : ‖ac k f‖ ≤ ‖f‖ := by
  rw [← acL_apply hb]
  exact (norm_apply_le _ 0).trans ((shifts hb).norm_part_le k f)

/-! ## Orthogonality -/

lemma ac_wave (k l : ℤ) (z : 𝓒) :
    ac k (fun t => wave (l * t) * z) = if k = l then z else 0 := by
  have hm : (k : 𝓡) - l ∈ cInt := sub_mem (intCast_mem _ _) (intCast_mem _ _)
  have e := (pcf_shift_freq 1 (fun _ => z) l k).trans (pcf_const one_ne_zero z hm)
  have q (r t : 𝓡) : cchar 1 r t = wave (r * (2 * cpi * t)) := by
    rw [cchar, div_one, mul_comm _ r, mul_assoc]
  simpa only [ac, pcf, q, inv_one, one_smul, sub_eq_zero, Int.cast_inj] using e

end TrigonometricField

namespace Packet

/-- Only angular labels (no time labels or shift indices). -/
def Angular (p : Packet a) : Prop :=
  ∀ l, l ≠ Label.ofAngle (Label.m l) → p l = 0

variable {p q : Packet a}

lemma isClosed_angular : IsClosed {p : Packet a | Angular p} := by
  simp_rw [Angular, ofPred_forall]
  exact isClosed_iInter fun l => isClosed_iInter fun _ =>
    isClosed_eq (Pack.proj 𝓒 l).continuous continuous_const

lemma Angular.add (h : Angular p) (g : Angular q) : Angular (p + q) :=
  fun l hl => by rw [Pack.add_apply, h l hl, g l hl, zero_add]

lemma Angular.sub (h : Angular p) (g : Angular q) : Angular (p - q) :=
  fun l hl => by rw [Pack.sub_apply, h l hl, g l hl, sub_self]

lemma Angular.single (k : ℤ) (f : TrigonometricField a) :
    Angular (Pack.single (Label.ofAngle k) f) :=
  fun _ hl => Pack.single_of_ne (by rintro rfl; exact hl rfl) _

lemma Angular.mul (hp : Angular p) (hq : Angular q) : Angular (p * q) := by
  intro l hl
  apply Pack.mul_apply_eq_zero
  rintro j k rfl
  by_cases h : j = Label.ofAngle (Label.m j)
  · have hk : k ≠ Label.ofAngle (Label.m k) := fun e =>
      hl ((congrArg₂ (· + ·) h e).trans (by rw [map_add, map_add]))
    rw [hq k hk, mul_zero]
  rw [hp j h, zero_mul]

lemma Angular.star (hp : Angular p) : Angular (star p) := by
  intro l hl
  have h : -l ≠ Label.ofAngle (Label.m (-l)) := by rwa [map_neg, map_neg, Ne, neg_inj]
  rw [Pack.star_apply, hp (-l) h, star_zero]

lemma Angular.pd (hp : Angular p) (v : X) : Angular (pd v p) := by
  intro l hl; rw [pd_apply, hp l hl, map_zero]

lemma Angular.da (hp : Angular p) : Angular (da p) := by
  intro l hl; rw [da_apply, hp l hl, smul_zero]

lemma Angular.smul (hp : Angular p) (z : 𝓒) : Angular (z • p) := by
  intro l hl; rw [Pack.smul_apply, hp l hl, smul_zero]

private lemma angle_eval (p : Packet a) {x} (hx : x ∈ a.dom) :
    ⇑(TrigonometricField.lslice x (restore p)) = fun t => eval x t p :=
  funext fun t => (TrigonometricField.lslice_apply (y := t)
    (restore p) hx trivial).trans (restore_apply' p hx t)

lemma Angular.coeff (hp : Angular p) (k : ℤ) {x} (hx : x ∈ a.dom) :
    p (Label.ofAngle k) x = TrigonometricField.ac k (fun t => eval x t p) := by
  let L := (TrigonometricField.lslice x).comp (restore (b := a))
  have hL q : ⇑(L q) = fun t => eval x t q :=
    angle_eval q hx
  rw [← hL, ← TrigonometricField.acL_apply Tile.dom_angular]
  let A := TrigonometricField.acL Tile.dom_angular k
  have e l : A (L (Pack.single l (p l))) = if k = Label.m l then p l x else 0 := by
    rw [TrigonometricField.acL_apply, hL]
    simp_rw [eval_single]
    exact TrigonometricField.ac_wave ..
  rw [← (A.hasSum (L.hasSum p.hasSum)).tsum_eq,
      tsum_eq_single (Label.ofAngle k), e, Label.m_ofAngle, ite_eq_left rfl]
  intro l hl
  rw [e]
  split
  · subst k; rw [hp l hl]; rfl
  rfl

/-- Pointwise bound, in particular giving local uniqueness of the angular representation. -/
lemma Angular.bound (hp : Angular p) {x} (hx : x ∈ a.dom) {B : ℝ}
    (h : ∀ t, ‖eval x t p‖ ≤ B) (l : Label) : ‖p l x‖ ≤ B := by
  by_cases hl : l = Label.ofAngle (Label.m l)
  · rw [hl, hp.coeff _ hx, ← angle_eval p hx]
    refine (TrigonometricField.norm_ac_le Tile.dom_angular _ _).trans
      (TrigonometricField.norm_le fun t _ => ?_)
    rw [angle_eval p hx]
    exact h t
  · rw [hp l hl, TrigonometricField.zero_apply, norm_zero]
    exact (norm_nonneg _).trans (h 0)

lemma Angular.eval_inj (hp : Angular p) (hq : Angular q) {x} (hx : x ∈ a.dom)
    (h : ∀ t, eval x t p = eval x t q) (l : Label) : p l x = q l x := by
  have H := (hp.sub hq).bound hx (B := 0)
    (fun t => by rw [map_sub, h, sub_self, norm_zero]) l
  rwa [Pack.sub_apply, TrigonometricField.sub_apply, norm_le_zero_iff, sub_eq_zero] at H

/-- Represent a field by an angular packet, even if its tile has smaller cap. -/
structure Represents (p : Packet a) (f : TrigonometricField (a.prod b)) : Prop where
  angular : Angular p
  eval_eq : ∀ x ∈ a.dom, ∀ t, eval x t p = f (x, t)

namespace Represents

variable {f g : TrigonometricField (a.prod b)}

lemma norm_le (h : Represents p f) : ‖p‖ ≤ ‖f‖ :=
  Packet.norm_le fun l _ hx => h.angular.bound hx
    (fun _ => by rw [h.eval_eq _ hx]; exact f.norm_apply_le _) l

lemma add (h : Represents p f) (h' : Represents q g) : Represents (p + q) (f + g) :=
  ⟨h.angular.add h'.angular, fun _ hx _ => by rw [map_add, h.eval_eq _ hx, h'.eval_eq _ hx]; rfl⟩

lemma sub (h : Represents p f) (h' : Represents q g) : Represents (p - q) (f - g) :=
  ⟨h.angular.sub h'.angular, fun _ hx _ => by rw [map_sub, h.eval_eq _ hx, h'.eval_eq _ hx]; rfl⟩

lemma mul (h : Represents p f) (h' : Represents q g) : Represents (p * q) (f * g) :=
  ⟨h.angular.mul h'.angular, fun _ hx _ => by rw [map_mul, h.eval_eq _ hx, h'.eval_eq _ hx]; rfl⟩

lemma star (h : Represents p f) : Represents (star p) (star f) :=
  ⟨h.angular.star, fun _ hx _ => by rw [eval_star, h.eval_eq _ hx]; rfl⟩

lemma dist_le (h : Represents p f) (h' : Represents q g) : dist p q ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm]; exact (h.sub h').norm_le

lemma unique (h : Represents p f) (h' : Represents q f) : p = q :=
  dist_le_zero.mp ((h.dist_le h').trans_eq (dist_self _))

-- Closed range: limits of representable fields are representable,
-- since their packets form a Cauchy sequence.
lemma isClosed_exists : IsClosed {f : TrigonometricField (a.prod b) | ∃ p, Represents p f} := by
  apply IsSeqClosed.isClosed
  intro fs f hs ht
  change ∀ n, ∃ p, Represents p (fs n) at hs
  choose ps h using hs
  have hc : CauchySeq ps := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq ε hε
    exact ⟨N, fun _ h₁ _ h₂ => ((h _).dist_le (h _)).trans_lt (hN _ h₁ _ h₂)⟩
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨p, isClosed_angular.mem_of_tendsto hp (.of_forall fun n => (h n).angular),
    fun _ hx _ => tendsto_nhds_unique_of_eventuallyEq
      (((continuous_eval _ _).tendsto _).comp hp)
      (((TrigonometricField.continuous_apply _).tendsto _).comp ht)
        (.of_forall fun n => (h n).eval_eq _ hx _)⟩

lemma coeff (h : Represents p f) (k : ℤ) {x} (hx : x ∈ a.dom) :
    p (Label.ofAngle k) x = TrigonometricField.ac k (fun t => f (x, t)) := by
  rw [h.angular.coeff _ hx]
  exact congrArg _ (funext (h.eval_eq x hx))

/-- Extract spatial jets from a signal known for every angle. -/
theorem jet (hf : Represents p f) (hb : b.dom = univ) {x} (hx : x ∈ a.dom) {D A}
    (h : ∀ t, JetBound D (fun y => f (y, t)) x A) (l) : JetBound D (p l) x A := by
  by_cases hl : l = Label.ofAngle (Label.m l)
  · let := a.model
    let := a.finite
    let k := Label.m l
    have g : RegularOn (fun z : X × 𝓡 => 2 * cpi * z.2) (a.dom ×ˢ uIcc 0 1) :=
      (RegularOn.const _).mul RegularOn.id.snd
    have j := JetBound.ci (f := fun y t => wave (-k * (2 * cpi * t)) * f (y, 2 * cpi * t)) (A := A)
      (((RegularOn.const _).mul g).wave.mul (f.reg.comp (RegularOn.id.fst.prod g)
        (fun _ hz => ⟨hz.1, hb ▸ mem_univ _⟩)))
      a.isOpen hx (fun _ _ => ((JetBound.const _).mul (h _)).mono (by simp))
    rw [sub_zero, norm_one, one_mul] at j
    rw [hl]
    exact j.congr (eventually_of_mem (a.isOpen.mem_nhds hx) (fun _ => hf.coeff k))
  · rw [hf.angular l hl]
    exact (JetBound.const 0).mono (by rw [norm_zero]; exact (h 0).nonneg)

lemma disc (hb : b.dom = univ)
    {p : 𝓡 → Packet a} {f : 𝓡 → TrigonometricField (a.prod b)}
    (hf : Disc f) (h : ∀ z, ‖z‖ < 1 → Represents (p z) (f z)) : Disc p := by
  apply Pack.disc_iff.mpr; intro l
  by_cases hl : l = Label.ofAngle (Label.m l)
  · rw [hl]
    apply TrigonometricField.disc_iff.mpr; intro x hx
    refine ((hf.map ((TrigonometricField.lslice x).restrictScalars 𝓡)).map
      (TrigonometricField.acL hb (Label.m l))).congr ?_
    intro z hz
    rw [(h z hz).coeff _ hx]
    rw [TrigonometricField.acL_apply]
    exact congrArg _ (funext fun t => TrigonometricField.lslice_apply
      (y := t) _ hx (by rw [hb]; trivial))
  · exact (Disc.const 0).congr fun z hz => ((h z hz).angular _ hl).symm

lemma pd' (h : Represents p f) (hb : b.dom = univ) (v : X × 𝓡) :
    Represents (pd v.1 p + (v.2 : 𝓒) • da p) (TrigonometricField.pd v f) := by
  refine ⟨(h.angular.pd _).add (h.angular.da.smul _), fun x hx t => ?_⟩
  have ht : (x, t) ∈ (a.prod Tile.angular).dom := ⟨hx, trivial⟩
  have ht' : (x, t) ∈ (a.prod b).dom := ⟨hx, hb ▸ mem_univ t⟩
  rw [← restore_apply' _ hx, ← pd_restore]
  refine TrigonometricField.pd_congr ht ht' ?_ _
  filter_upwards [(a.prod Tile.angular).isOpen.mem_nhds ht] with y hy
  rw [restore_apply _ hy, h.eval_eq _ hy.1]

lemma pd (h : Represents p f) (hb : b.dom = univ) (v : X) :
    Represents (pd v p) (TrigonometricField.pd (v, 0) f) := by
  simpa only [map_zero, zero_smul, add_zero] using h.pd' hb (v, 0)

lemma da (h : Represents p f) (hb : b.dom = univ) :
    Represents (da p) (TrigonometricField.pd (0, 1) f) := by
  simpa only [map_one, one_smul, pd_zero_dir, zero_add] using h.pd' hb (0, 1)

end Represents

end Packet

open Packet

namespace TrigonometricField

open Classical in
/-- Extract angular packet from a field. -/
def extractAngular (f : TrigonometricField (a.prod b)) : Packet a :=
  if h : ∃ p, Represents p f then h.choose else 0

theorem Trig.represents (hb : b.dom = univ) {f : TrigonometricField (a.prod b)}
    (h : Trig (0, 1) f) : Represents (extractAngular f) f := by
  suffices e : ∃ p, Represents p f by rw [extractAngular, dite_eq_left e]; exact e.choose_spec
  refine h.induction (p := fun f => ∃ p, Represents p f) ?_ ?_ Represents.isClosed_exists
  · intro f k h
    have h0 : 0 ∈ b.dom := hb ▸ mem_univ _
    refine ⟨Pack.single (Label.ofAngle k)
      (TrigonometricField.slice 0 f), .single _ _, fun x hx t => ?_⟩
    rw [eval_single, TrigonometricField.slice_apply _ h0 hx, Label.m_ofAngle]
    have e : (x, (0 : 𝓡)) + t • (0, 1) = (x, t) := Prod.ext (by simp) (by simp)
    simpa only [e] using (h (x, 0) ⟨hx, h0⟩ t (by rw [e]; exact ⟨hx, hb ▸ mem_univ _⟩)).symm
  · rintro _ _ ⟨_, h⟩ ⟨_, g⟩; exact ⟨_, h.add g⟩

/-!
## Trig pullback through weakening

For fields on tiles of the same shape with different rates.
-/

namespace AllShifts

variable {v : X} (h : AllShifts a v)

include h

private theorem pure {f l} (m : Mode v f l) (k) : h.part k f = if k = l then f else 0 :=
  ext fun x hx => by
    rw [h.part_apply _ _ hx, show (fun t => f (x + t • v)) = _ from funext fun t =>
      m x hx t (h _ hx _), ac_wave]
    split <;> rfl

private theorem mode {f} (hf : Trig v f) (k) : Mode v (h.part k f) k := by
  refine hf.induction (p := fun g => Mode v (h.part k g) k) ?_ ?_ ?_
  · intro g l m
    rw [h.pure m]
    split
    · exact ‹k = l› ▸ m
    · exact .zero
  · intro g g' m m'
    rw [map_add]
    exact m.add m'
  · simp only [Mode, ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_eq
        ((continuous_apply _).comp (h.part k).continuous)
        (continuous_const.mul ((continuous_apply _).comp (h.part k).continuous))

private theorem equicont :
    Equicontinuous (fun (s : Finset ℤ) f => ∑ k ∈ s, h.part k f) := by
  refine fun f => Metric.equicontinuousAt_iff.mpr fun ε he => ⟨ε, he, fun g d s => ?_⟩
  refine lt_of_le_of_lt ?_ d
  rw [dist_comm, dist_eq_norm, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg dist_nonneg (fun k _ => ?_)
  rw [← map_sub, dist_eq_norm]
  exact h.norm_part_le k _

-- Fourier sum reconstruction. True by inspection on a mode; for
-- sums/limits use contractivity of all partial sums in ultrametric norm.
private theorem reconstruct {f} (hf : Trig v f) : HasSum (fun k => h.part k f) f := by
  refine hf.induction (p := fun g => HasSum (fun k => h.part k g) g) ?_ ?_
    (h.equicont.isClosed_setOfPred_tendsto continuous_id')
  · intro g l m
    simp_rw [h.pure m]
    exact hasSum_ite_eq l g
  · intro g g' m m'
    simp_rw [map_add]
    exact m.add m'

/-- Recover Trig on the stronger tile when it holds on the weaker.
(No rate comparison is needed; only agreement of the fields.) -/
theorem lift_trig {b : Tile X} (hab : a.dom = b.dom)
    {f : TrigonometricField a} {g : TrigonometricField b}
    (e : ∀ x ∈ a.dom, f x = g x) (hg : Trig v g) : Trig v f := by
  have t : AllShifts b v := by unfold AllShifts; rw [← hab]; exact h
  have parts k x (hx : x ∈ a.dom) : h.part k f x = t.part k g x := by
    rw [h.part_apply _ _ hx, t.part_apply _ _ (hab ▸ hx)]
    exact congrArg (ac k) (funext fun _ => e _ (h _ hx _))
  have mo k : Mode v (h.part k f) k := by
    intro x hx r hr
    rw [parts _ _ hx, parts _ _ hr]
    exact t.mode hg k _ (hab ▸ hx) _ (hab ▸ hr)
  have s : HasSum (fun k => h.part k f) f := by
    refine Metric.tendsto_nhds.mpr fun ε he =>
      (Metric.tendsto_nhds.mp (t.reconstruct hg) ε he).mono (fun I d => ?_)
    refine lt_of_le_of_lt ?_ d
    rw [dist_eq_norm, dist_eq_norm]
    refine norm_le fun x hx => ?_
    simpa only [sub_apply, sum_apply, parts _ x hx, e x hx] using
      norm_apply_le ((∑ k ∈ I, t.part k g) - g) x
  rw [← s.tsum_eq]
  exact .tsum fun k => (mo k).trig

end AllShifts
end TrigonometricField

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
