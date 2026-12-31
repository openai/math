module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Tilt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.BlendBasic
import OAI.NumberTheory.Langlands.Tensor.WidthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Pi

/-!
# Record guards

A coarse envelope for a play: wall plus mark. Extra cost (guard vs
wall) controlled by interpolating wall records to the mark ordinate,
then pricing only the horizontal motion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Comparison

open PF Meters Filter
open scoped RealInnerProductSpace ENNReal Topology
open Real (exp log)


variable {N X : Type} [Finite X]

section
variable {B : Samples N} [Nontrivial N] [VerticalSystem] (M : PF.Market B) [M.Law]


lemma compatible_record (R : ℝ) (a : Apt N) (v : Plane)
    {Y : Type} [Finite Y] (f : X → Y) :
    let r (t : ℝ) := B.record (a.site (t • v)) f
    M.Compatible R r r := by
  simpa [Samples.record, Pi.zero_def] using M.compatible_score R a v f 0


end

namespace Job
variable (r : Job) (g : Show) (s : ℕ)

def spanFee (X : Type) := |r.M + g.e*r.T| * log (Nat.card X)

variable (B : Samples N) (a : Apt N)

lemma compatible_guard [Nontrivial N] [VerticalSystem] (M : PF.Market B) [M.Law] :
    M.Compatible g.R (r.guard g s B a X) (r.guard g s B a X) := by
  have he (t) : r.wallPack g s B a X t =
      ∏ v ∈ r.sites g s, B.record (a.site (t • v)) id := by
    funext p i
    rw [wallPack, ← wall_sites, State.val_iSup_prod, Finset.prod_apply,
      Finset.prod_apply, ← Finset.prod_attach (r.sites g s)]
    rfl
  unfold guard
  simp only [he]
  exact (PF.Market.Compatible.prod _ (fun _ _ => compatible_record ..)).mul
    (compatible_record ..)

private def axis (t : ℝ) : Plane := ⟨0, -(t*g.d s)⟩

private lemma axis_le [Nontrivial N] {p : ℕ} [Fact p.Prime] (c : LocalScene p N) (t) :
    c.D.record (a.site (axis g s t)) id ≤ r.wall g s c a X t := by
  have he : g.d s / g.D s ∈ Set.Icc 0 1 :=
    ⟨(div_pos (g.d_pos _) (g.D_pos _)).le, (div_le_one (g.D_pos _)).mpr (g.d_lt _).le⟩
  have bary : axis g s t = (Weight.pair _ he).bary
      (fun b => if b then ⟨0, -(t*g.D s)⟩ else 0) := by
    rw [Weight.pair_bary]
    apply Complex.ext <;> simp [axis]
    have := g.D_pos s
    field_simp
  apply (c.D.record_interpolate _ c.bookLaw a _ bary).trans
  refine iSup_le fun b => ?_
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Apt.site_zero]
    exact le_sup_of_le_left le_sup_left
  · have h : a.site ⟨0, -(t*g.D s)⟩ = (0, -(t*g.D s)) := by simp [Apt.site]
    simp only [↓reduceIte, h]
    exact le_sup_of_le_right le_sup_left

lemma guard_cost [Nontrivial N] [Nonempty X] {t} (ht : 0 < t) :
    r.guard g s B a X t ≤ B.shift (r.wallPack g s B a X t) (t*r.spanFee g X : ℝ) := by
  classical
  intro p i
  let c := B.loc p i
  let w := r.wall g s c a X t
  let m := t • r.v g s
  let z := axis g s t
  have bound : (c.D.record (a.site m) (id : X → X)).val ≤
      (c.D.record (a.site z) id).val.shift (t*r.spanFee g X : ℝ) := by
    have hm : m - z = ↑(t * (r.M + g.e*r.T)) := by
      apply Complex.ext <;> simp [m,z,v,axis]
    have hd : dist m z = t * |r.M + g.e*r.T| := by
      rw [dist_eq_norm, hm, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos ht]
    rw [spanFee, ← mul_assoc, ← hd, ← Tensor.meanWidth_pair,
      ← c.bookLaw.width_apt a]
    apply le_trans _ (c.D.records_cost (by simp) id)
    exact State.val_mono (c.D.record_mem (by simp) id)
  apply (mul_le_mul_right bound w.val).trans
  rw [Probe.mul_shift, ← State.val_sup, sup_eq_left.mpr (axis_le ..)]
  exact le_rfl

lemma play_le_guard [Nontrivial N] [VerticalSystem] [ProfileAPI]
    {f : Plane → ℝ} (hf : ∀ q, f q ≤ ⟪r.v g s, q⟫⁺)
    {p : Nat.Primes} {i : B.sample p} {w : Measurements.Reading p X} (hw : w.Valid)
    {t} (ht : 0 < t) :
    (r.play g s (B.loc p i) a w f t).val ≤ r.guard g s B a X t p i := by
  let c := B.loc p i
  let m := t • r.v g s
  let u := r.wall g s c a X t ⊔ c.D.record (a.site m) id
  suffices r.play g s c a w f t ≤ u by
    apply (State.val_mono this).trans
    rw [show u.val = _ from State.val_sup _ _]
    exact le_rfl
  apply sup_le le_sup_left
  have hb : c.Held u (0,0) id := c.held_iff.mpr
    (le_sup_of_le_left (le_sup_of_le_left le_sup_left))
  have hm : c.Held u (a.atTime 0 m) id := by
    rw [show a.atTime 0 m = a.site m by simp [Apt.atTime,Apt.site]]
    exact c.held_iff.mpr le_sup_right
  rw [c.test_def]
  refine iInf₂_le u (fun hx => ⟨hb, fun q _ => ?_⟩)
  let : Nonempty X := hx
  apply le_trans _ ((c.spectrum u).profile_site hb hm hw q)
  rw [depth_ofReal_le, real_inner_smul_left]
  simpa [posPart, mul_max_of_nonneg _ _ ht.le] using mul_le_mul_of_nonneg_left (hf q) ht.le
end Job

end Comparison

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
