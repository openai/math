module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Guard
public import OAI.NumberTheory.Langlands.BlochKato.Weigh
import OAI.NumberTheory.Langlands.BlochKato.SW.Ledger
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Broadcast meters

Thermal chart costs read off the cables directly. This computes arbitrary
measurements at the near thermal sites (via script logs) from values on
the cable temperatures scaled in each target geometry. Used for capacity,
error vs zero, and error via swaps.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal Probability.Langlands.Cov _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open EN Lab Assay
open scoped RealInnerProductSpace

section
variable {X : Geo finiteKit} {A : Lab finiteKit} {ι : Type} [Fintype ι]
  {L : ι → Lab finiteKit}

private lemma lon_parts (p : Parts A L) (s) :
    lon ((Tone.ofParts p s).state X) = ∑ i, s i * rate X (L i) := by
  rw [Tone.state_eq_flat]
  have key (c : ℝ) := Tone.flat_dist_sq X p s (fun _ => c)
  simp only [Tone.flat_const, dist_anchor_sq] at key
  have sub := congrArg₂ (· - ·) (key (-1)) (key 1)
  rw [← Finset.sum_sub_distrib] at sub
  have h : ∀ i, (s i - -1) ^ 2 * rate X (L i) - (s i - 1) ^ 2 * rate X (L i) =
      4 * (s i * rate X (L i)) := fun _ => by ring
  simp only [h, ← Finset.mul_sum] at sub
  linarith only [sub]

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} [Fintype T]
  {r : Roll K} {k : ℕ} {E : Engine (B.C.surface r k)} [NeZero n]

omit [NeZero n] in
lemma Head.tone_smul (u : Head B T k) (d) {c : ℝ} (hc : 0 ≤ c) :
    c • u.tone d = u.tone (c • d) := by
  rw [tone,tone,Tone.smul_ofParts _ _ hc]
  congr 1
  funext i
  cases i
  · exact mul_zero _
  · rfl

private lemma Speaker.state {X : Geo finiteKit} (v : UnitSpeed B X k)
    (u : Head B T k) (d) (h : ∀ s, 0 ≤ d s) :
    lon ((u.tone d).state X) = ∑ c : Cable T, d c.1 * block n ∧
      dist ((u.tone d).state X) 0 ≤ lon ((u.tone d).state X) := by
  rw [Head.tone,lon_parts,Fintype.sum_option]
  simp only [Head.temps,v.speaker,Option.elim_none,Option.elim_some,zero_mul,zero_add,true_and]
  have b : 1 ≤ block n :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast NeZero.pos n) (by exact_mod_cast NeZero.pos n)
  let g (c : Cable T) := d c.1 * block n
  have hg (c) : 0 ≤ g c := mul_nonneg (h _) (block_pos n).le
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun c _ => hg c)
  rw [Tone.state_eq_flat, ← anchor_zero X (Tape B T k), ← Tone.flat_const X u.parts,
    Tone.flat_dist_sq, Fintype.sum_option]
  simp only [Head.temps,sub_zero,v.speaker,Option.elim_none,Option.elim_some,ne_eq, OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_mul,zero_add]
  change _ ≤ (∑ c, g c)^2
  rw [sq,Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [sq,mul_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_right (h _) b).trans
    (Finset.single_le_sum (fun i _ => hg i) (Finset.mem_univ c))) (hg c)

namespace Broadcast

variable {d : Drum T} {A : Show B E T} (m : Broadcast H d A)
  (h : H.Sound) (e : E.CoreLaw) (v : UnitSpeed B E.X k)
  {D : A.plan.Log} (l : D.Good)

include m h e l

omit [NeZero n] in
lemma measure (j) (Φ : ∀ G, State G (Tape B T k) → ℝ) (hz : ∀ G, Φ G 0 = 0) :
    ∃ f : (a : Patch) → a.X B.C k → ℝ,
      (∀ a z, Test.Cost E.X Φ (H.sound a z) (f a z)) ∧
      (D.near E j).weigh (D.heat E j) Φ =
        H.total fun a z => a.fee j (a.y z) * f a z := by
  obtain ⟨f,g,hf,hg,-,-,eq⟩ := l.weigh e j Φ (fun _ _ => hz _) H.primes (by
    intro i p hp
    rw [m.notated.axis_plan,h.rest hp]; exact fun _ => rfl)
  rw [m.notated.rel_plan] at hf
  simp only [m.notated.axis_plan] at hg
  let w : (a : Patch) → a.X B.C k → ℝ
    | .rel => f
    | .axis i p => if i = j then g () p else
        fun z => Φ E.X ((H.sound (.axis i p) z).state E.X)
  refine ⟨w,?_,?_⟩
  · rintro (_|⟨i,p⟩) z
    · exact hf z
    · unfold w
      by_cases e : i = j
      · subst i
        simpa using hg () p z
      · exact ⟨E.X,1,rfl,one_pos, by simp [e]⟩
  · rw [eq, H.total_axis]
    congr 1
    refine (Lottery.unit_avg _).trans ?_
    simp [w]

include v

private lemma capacity_error (j) :
    (D.near E j).error (D.heat E j) 0 ≤ (D.near E j).capacity (D.heat E j) := by
  obtain ⟨f,hf,eq⟩ := m.measure h e l j (fun _ x => dist x 0 - lon x) (by simp)
  rw [← sub_nonpos, Test.error,Test.capacity,← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  refine eq.trans_le (Finset.sum_nonpos fun a _ => integral_nonpos fun z =>
    mul_nonpos_of_nonneg_of_nonpos (Patch.fee_nonneg ..) ?_)
  obtain ⟨G,c,rg,hc,p⟩ := hf a z
  rw [p,Hall.sound,Head.tone_smul _ _ (inv_nonneg.mpr hc.le)]
  have vg : UnitSpeed B G k := (congrFun rg _).trans v
  refine mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr
    (Speaker.state vg _ _ (fun s => mul_nonneg (inv_nonneg.mpr hc.le) (h.temps ..))).2)

variable {f} (fit : d.Fits H r f)
include fit

private lemma near (j) :
    (D.near E j).capacity (D.heat E j) = d.weight n j := by
  obtain ⟨g,hg,eq⟩ := m.measure h e l j (fun _ x => lon x) (by simp)
  let W : Wave B := ⟨Unit,⟨pure ()⟩,fun _ => k, fun _ => 0⟩
  let t (c : Cable T) : W.Air ℝ := fun a _ z => (H.seat c.1).depth a z
  have cost (a) (z : Patch.X B.C k a) : g a z = block n * ∑ c, t c a () z := by
    obtain ⟨G,c,rg,hc,p⟩ := hg a z
    have vg : UnitSpeed B G k := (congrFun rg _).trans v
    rw [p,Hall.sound,Head.tone_smul _ _ (inv_nonneg.mpr hc.le)]
    dsimp only
    rw [(Speaker.state vg _ (c⁻¹ • H.temps a z) (fun s => mul_nonneg (inv_nonneg.mpr hc.le) (h.temps a z s))).1,
      Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change c * (c⁻¹ * t b a () z * block n) = _
    rw [← mul_assoc,mul_inv_cancel_left₀ hc.ne',mul_comm]
  refine eq.trans ?_
  trans block n * H.total (fun a z => ∑ c, along j (t c) a () z)
  · rw [← H.total_mul]
    refine congrArg _ (funext fun a => funext fun z => ?_)
    simp only [cost,along,← Finset.mul_sum,mul_left_comm]
  · rw [H.total_sum]
    · exact congrArg _ (Finset.sum_congr rfl fun c _ => fit.mom k c.1 j)
    · exact fun c _ a => (((h.seat c.1).tight W).along j).integrable a ()

lemma error (j) : (D.near E j).error (D.heat E j) 0 ≤ d.weight n j :=
  (m.capacity_error h e v l j).trans_eq (m.near h e v l fit j)

lemma capacity (j) :
    (D.test E j).capacity (D.refs E j) = SW.charge A j + d.weight n j := by
  unfold Plan.Log.refs Plan.Log.test
  rw [Test.capacity_concat, m.near h e v l fit j]
  rfl

end Broadcast

end OAI.NumberTheory.Langlands.BlochKato.SW
