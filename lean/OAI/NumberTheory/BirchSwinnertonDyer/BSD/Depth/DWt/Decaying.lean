module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DepthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Grading
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Decaying sequences of propagators

Exponential decay in weight with parameter enlarged logarithmically implies
summability. For a single sequence, or a family with uniform weight bounds.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter BSD.Bound
open scoped Topology

namespace BSD.Depth.DWt

variable {C : Type*} [Category* C] [Preadditive C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [IsTopCat C]
    {R : Type} [AddCommMonoid R] [SemilatticeSup R] {c : ℝ}

private lemma m_floor (hc : 0 < c) {ι : Type*} {p : ι → ℝ} {n : ι → ℕ}
    (h : Moderate p (fun i => ⌊c*n i⌋₊)) :
    Moderate p (fun i => n i) := by
  refine (((h.add (Moderate.const p 1)).mul (Moderate.const _ c⁻¹))).of_le' fun i => ?_
  rw [abs_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hc, mul_comm]
  exact (Nat.lt_floor_add_one _).le

section Family

universe w

variable {S : WSys.{w} C R} [S.Law]
    {I : Type w} {X Y : I → DSeq C} {u : I → ℝ} {l : I → Label} {r : I → R}
    {w : I → ℝ} {f : ∀ i, ℕ → Mat (X i) (Y i)}

lemma series_nat (hc : 0 < c)
    (h : DWt S (fun p : I × ℕ => |u p.1| + ell p.2)
      (fun p => l p.1) (fun p => r p.1) (fun p => w p.1 - c*p.2)
      (fun p => f p.1 p.2)) :
    (∀ i, Summable (f i)) ∧ DWt S u l r w (fun i => ∑' n, f i n) := by
  have h₀ := (h.reindex fun i => (i,0)).mono ((Poly.refl u).abs.add (Poly.const u (ell (0:ℕ))))
  let p (x : Σ _ : I, ℕ) := |u x.1| + ell ⌊c*x.2⌋₊
  have hm : Moderate p (fun x => x.2) := m_floor hc (by unfold p; growth_bound)
  have hp : Poly p (fun x => u x.1) := by unfold p; growth_bound
  let G := (Grading.nat u).regrade (fun _ n => ⌊c*n⌋₊) hm
  apply series h₀.source h₀.target h₀.regular G.deg G.finite G.moderate
  apply ((h.reindex (fun x : Σ _ : I, ℕ => (x.1,x.2))).mono (hp.abs.add hm.ell)).of_le
  intro x
  exact sub_le_sub_left (Nat.floor_le (by positivity)) _

lemma series_tail_nat (hc : 0 < c)
    (h : DWt S (fun p : I × ℕ => |u p.1| + ell p.2)
      (fun p => l p.1) (fun p => r p.1) (fun p => w p.1 - c*p.2)
      (fun p => f p.1 p.2)) :
    DWt S (fun p : I × ℕ => |u p.1| + ell p.2)
      (fun p => l p.1) (fun p => r p.1) (fun p => w p.1 - c*p.2)
      (fun p => ∑' n, f p.1 (n+p.2)) := by
  refine (series_nat (f := fun (p : I × ℕ) n => f p.1 (n+p.2)) hc ?_).2
  apply ((h.reindex fun x : (I × ℕ) × ℕ => (x.1.1,x.2+x.1.2)).mono ?_).of_le
  · intro x; rw [Nat.cast_add]; exact le_of_eq (by ring)
  · dsimp; push_cast; growth_bound

end Family

section Single

variable {S : WSys.{0} C R} [S.Law] {X Y : DSeq C}
    {l : ℕ → Label} {r : R} {f : ℕ → Mat X Y}

omit [IsTopCat C] in
/-- Here the depth label may vary, but the coefficient label is fixed. -/
lemma summable_of_decay (hc : 0 < c)
    (h : DWt S (fun n : ℕ => ell n) l (fun _ => r) (fun n => -(c*n)) f) :
    Summable f := by
  apply Mat.summable_iff.mpr
  intro y x
  have h' : S.Good (fun n : ℕ => ell n) (fun _ => r) (fun n => -(c*n))
      (fun n => f n y x) := by
    apply (h.entry (fun _ => y) (fun _ => x) (.const ..) (.const ..)).of_le
    exact fun _ => add_le_of_nonpos_right (Label.phi_nonpos ..)
  let u (_ : Unit) : ℝ := 0
  let p (x : Σ _ : Unit, ℕ) := |u x.1| + ell ⌊c*x.2⌋₊
  have hm : Moderate p (fun x => x.2) := m_floor hc (by unfold p; growth_bound)
  let G := (Grading.nat u).regrade (fun _ n => ⌊c*n⌋₊) hm
  refine (WSys.Good.series (S := S) (u := u) (r := fun _ => r) (w := fun _ => 0)
    (F := fun _ n => f n y x) G.deg G.finite G.moderate ?_).1 ()
  apply ((h'.reindex (fun x : Σ _ : Unit, ℕ => x.2)).mono hm.ell).of_le
  intro x
  rw [zero_sub]
  exact neg_le_neg (Nat.floor_le (by positivity))

lemma tendsto_zero (hc : 0 < c)
    (h : DWt S (fun n : ℕ => ell n) l (fun _ => r) (fun n => -(c*n)) f) :
    Tendsto f atTop (𝓝 0) :=
  (h.summable_of_decay hc).tendsto_atTop_zero

lemma zero_of_decay {g : Mat X Y} (hc : 0 < c)
    (h : DWt S (fun n : ℕ => ell n) l (fun _ => r) (fun n => -(c*n)) (fun _ => g)) :
    g = 0 :=
  tendsto_nhds_unique tendsto_const_nhds (h.tendsto_zero hc)

end Single

end BSD.Depth.DWt

end OAI.NumberTheory.BirchSwinnertonDyer
