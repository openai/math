module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Fan.Cord
public import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.ArithmeticGeometry.Langlands.Script.Generic.SeedGrow
import OAI.NumberTheory.Langlands.ED.Width.WidthCone
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Loss

/-!
# Recovering ordinary fibers by interpolation
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED ED.Torsion ED.Code

variable [Division] [TorsionData] {d : Type} [Fintype d]
open Filter
open scoped Ac Scalar
variable {W : Width d}
variable {R : Type} [CommRing R] [Algebra K0 R]

variable [TorsionLaws]

private theorem push_one [DecidableEq d] (x : Seat d R) : x.push 1 = x := by
  have read : (x.push 1).read = x.read := by
    ext W f
    simp [Seat.push_read]
  generalize x.push (1:Matrix d d P) = y at *
  cases x; cases y; cases read; rfl

variable [Division.Laws] [Phases] [PhaseLaws] [UnaryLaws] [InfiniteLaws]

private theorem push_zero (x : Seat d R) (t f) :
    (((x.push (0 : Matrix d d P)).translate t).read W f) = (f t) • (1:R) := by
  have z : W.pull (0 : Matrix d d P) = 0 := by apply Width.ext; simp [Width.pull_val]
  simp only [Seat.translate_read, Seat.push_read, z]
  rw [← x.one, ← map_smul]
  congr 1
  funext; simp [shift_apply, hol]

private theorem cost {K : Type} [Fintype K] {f : K → Param d → K0}
    (s : Seed W) (F : Fan W f s.f) (q : Puncture F.cloud)
    {C : Ac.{0}} [Abel C] [Measured C] [Scalar C]
    {X Y : C} (r : Rep R Y) (x : Seat d R) (a : K → Mor X Y) (t : Param d) :
    (len C).rk (∑ k, f k t • a k) ≤
      ∑ i : q.s, (len C).rk (∑ k, a k ≫ₐ r ((x.translate i).read W (f k))) := by
  classical
  let m (i : q.s) := ∑ k, a k ≫ₐ r ((x.translate i).read W (f k))
  let z := ∑ k, f k t • a k
  obtain ⟨u,h⟩ := F.cord_knot r a x 1 (-1) t
  let v j := ↑u * ((x.push (1 - -1)).translate (-t)).read W (s.f j)
  simp only [push_one, add_neg_cancel, push_zero, map_smul, map_one,
    Scalar.seq_smul] at h
  have e (j) : ∃ b : q.s → Mor Y Y, z ≫ₐ r (v j) = ∑ i, m i ≫ₐ b i := by
    choose w hw using F.cord_single r x a
    simp only [show (1 : Mor Y Y) = aid Y from rfl, Mor.seq_aid] at h
    unfold z v
    rw [← h j, plug_interp _ _ _ (F.based_cord ..) q]
    simp only [hw, Mor.seq_assoc]
    exact ⟨_, rfl⟩
  choose b hb using e
  obtain ⟨c,hc⟩ := r.join (show Unimod v from (s.unimod _).scale u)
  change (len C).rk z ≤ ∑ i, (len C).rk (m i)
  rw [← hc z]
  simp only [hb, Mor.sum_seq, Mor.seq_assoc]
  rw [Finset.sum_comm]
  simp only [← Mor.seq_sum]
  exact (rk_sum_le ..).trans (Finset.sum_le_sum fun _ _ => (len C).rk_seq_le_left ..)

/-- Translation-specialization recovery rate. Uniform in the category and read action
for a fixed finite-dimensional coefficient space. -/
def Recovers (W : Width d) (V : Submodule K0 (Param d → K0)) (κ : ℝ) : Prop :=
  ∀ {l : Ultrafilter (Param d)} (_ : Uni l)
    {R : Type} [CommRing R] [Algebra K0 R]
    {C : Ac.{0}} [Abel C] [Measured C] [Scalar C]
    {X Y : C} (r : Rep R Y) (x : Seat d R)
    {p : Param d → Mor X Y} (_ : Based V p) (c : Param d),
    ∀ᶠ t in (l : Filter _),
      κ * (len C).rk (p c) ≤ (len C).rk (plug r (x.translate t) W p)

theorem recovery (hw : W.Nonneg) (V : Submodule K0 (Param d → K0))
    [Module.Finite K0 V] (hv : V ≤ gamma W) :
    ∃ κ > 0, Recovers W V κ := by
  obtain ⟨b,_⟩ := Puncture.select (V := V) (fun _ => True)
    (fun _ _ h => funext fun t => h t trivial)
  let f k := (b.L k).val
  obtain ⟨s⟩ := seed_exists W hw
  obtain ⟨F⟩ := exists_fan hw (f := f) (fun k => hv (b.L k).property) s.mem
  let n : ℝ := Module.finrank K0 F.cloud
  have hn : 0 < n + 1 := by unfold n; positivity
  let κ := 1 / (n+1)
  refine ⟨κ, one_div_pos.mpr hn, ?_⟩
  intro l uni R _ _ C _ _ _ X Y r x p hp c
  rw [← Ultrafilter.frequently_iff_eventually]
  intro bad
  let m := κ * (len C).rk (p c)
  let badAt (t) := (len C).rk (plug r (x.translate t) W p) ≤ m
  have hm : 0 < m :=
    let ⟨_,h⟩ := bad.exists
    lt_of_le_of_lt ((len C).rk_nonneg _) (lt_of_not_ge h)
  obtain ⟨q,hq⟩ := Puncture.select (V := F.cloud) badAt (fun g hg h =>
    uni _ (hw.add hw) g (F.cloud_le hg) (bad.mono fun t ht => h _ (lt_of_not_ge ht).le))
  have hi := cost s F q r x (fun k => p k.val) c
  change (len C).rk (∑ k, (b.L k).val c • p k.val) ≤ _ at hi
  rw [hp.interpolate] at hi
  have : (len C).rk (p c) < (n + 1) * m := calc
    _ ≤ ∑ _ : q.s, m := hi.trans (Finset.sum_le_sum fun i _ => by
      have hi := hq _ i.property
      unfold badAt at hi
      rw [plug_interp _ _ _ hp b] at hi
      exact hi)
    _ = n * m := by simp [n, q.card]
    _ < _ := mul_lt_mul_of_pos_right (lt_add_one n) hm
  unfold m κ at this
  rw [one_div, mul_inv_cancel_left₀ hn.ne'] at this
  exact lt_irrefl _ this

end OAI.ArithmeticGeometry.Langlands.Script.Generic
