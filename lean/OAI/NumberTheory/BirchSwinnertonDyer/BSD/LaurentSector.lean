module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.CoordsTame

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
namespace BSD

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]





namespace Depth.Label

/-- Forward propagation envelope, inverse to `s`. -/
def front (l : Label) (x : ℝ) : ℝ :=
  min (Real.exp l.a * x) (Real.exp l.b * x)

variable (l : Label)

lemma front_le {x y : ℝ} : l.front x ≤ y ↔ x ≤ l.s y := by
  rw [front,s,min_le_iff,le_max_iff]
  simp only [Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _)]

lemma s_shift (y : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    l.s (y+d) ≤ l.s y + Real.exp (-l.a) * d := by
  rw [s,s,mul_add,mul_add]
  exact max_le (add_le_add (le_max_left ..) le_rfl)
    (add_le_add (le_max_right ..) (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg l.ab)) hd))

@[simp] lemma front_single (a K x : ℝ) (h) :
    (single a K h).front x = Real.exp a * x := min_self _

@[simp] lemma front_basic (x : ℝ) : basic.front x = x := by simp [basic]

end Depth.Label

namespace P4.Wide.Band

namespace Hom
variable {X Y : Band C} {f : X ⟶ Y} {l : Label} {d : ℝ}

/-- Band propagation in a slope sector with additive loss.
Independent of the `K` in the label. -/
def Sector (f : X ⟶ Y) (l : Label) (d : ℝ) : Prop :=
  ∀ x : ℝ, f.Allows x (l.front x - d)

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
lemma Fits.sector [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {X Y : Band C} {f : X ⟶ Y} {l : Label} {d : ℝ}
    {t : Toll} (e : f.Fits t)
    (h : ∀ x, t x ≤ max (Real.exp l.a * x) (Real.exp l.b * x) + d) :
    f.Sector l d :=
  fun x => e.allows (by simpa only [Label.front,Toll.edge,mul_neg, ← neg_inf,
    neg_add,neg_neg,sub_eq_add_neg] using neg_le_neg (h (-x)))

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
lemma Fits.sector_one [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {X Y : Band C} {f : X ⟶ Y}
    (e : f.Fits 1) : f.Sector .basic 0 :=
  fun x => e.allows (by simp)

lemma Sector.loss (g : f.Sector l d) {c : X.Coords} {c' : Y.Coords} {y x}
    (h : f.laurent c c' y x ≠ 0) :
    (x:ℝ) - l.s y ≤ Real.exp (-l.a) * (|d| + 1) := by
  have hx := f.laurent_bound c c' (g x) h
  have : l.front x ≤ y + (|d| + 1 : ℝ) := by linarith [le_abs_self d]
  linarith [l.front_le.mp this, l.s_shift y (d:=|d|+1) (by positivity)]

end Hom

variable {I : Type} {u : I → ℝ} {l : I → Label} {d : I → ℝ}
    {X Y : I → Band C} {f : ∀ i, X i ⟶ Y i}

lemma proper_sector (c : ∀ i, (X i).Coords) (c' : ∀ i, (Y i).Coords)
    (r : Regular u l) (md : Moderate u d) (e : ∀ i, (f i).Sector (l i) (d i)) :
    Proper u (fun i => (f i).laurent (c i) (c' i)) := by
  intro J w p a k mk
  have A := (r.a.comp p).mono a
  have B := (r.b.comp p).mono a
  have D := (md.comp p).mono a
  apply Proper.combine
  · exact ⟨_,(((A.exp.mul mk).min (B.exp.mul mk)).sub D).floor,fun j =>
      ((e _ _).mono le_rfl (Int.floor_le _)).laurent ..⟩
  · have m : Moderate w (fun j => (l (p j)).s ((k j:ℝ) + d (p j)) + 1) :=
      ((A.neg.exp.mul (mk.add D)).max (B.neg.exp.mul (mk.add D))).add (.const ..)
    refine ⟨_,m.ceil,fun j => ((e _ _).mono le_rfl ?_).laurent ..⟩
    rw [le_sub_iff_add_le]
    apply le_of_lt
    rw [← not_le, Label.front_le, not_le]
    exact (lt_add_one _).trans_le (Int.le_ceil _)

lemma MapTame.sector {T : TameSys C} [T.Law] (hf : MapTame T u f)
    {c : ∀ i, (X i).Coords} {c' : ∀ i, (Y i).Coords}
    (hc : Coords.Tame T u c) (hc' : Coords.Tame T u c')
    (r : Regular u l) (md : Moderate u d) (e : ∀ i, (f i).Sector (l i) (d i)) :
    DSeq.Tame T u (fun i => (f i).laurent (c i) (c' i)) :=
  hf.laurent_of_proper hc hc' (proper_sector c c' r md e)

end P4.Wide.Band
end BSD

namespace BSD.P4.Wide.Band

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C] {T : TameSys C} [T.Law]

lemma MapTame.sector_rwt {I : Type} {u : I → ℝ} {l : I → Label} {d : I → ℝ}
    {X Y : I → Band C} {f : ∀ i, X i ⟶ Y i}
    (hf : MapTame T u f)
    {c : ∀ i, (X i).Coords} {c' : ∀ i, (Y i).Coords}
    (hc : Coords.Tame T u c) (hc' : Coords.Tame T u c')
    (r : Regular u l) (md : Moderate u d) (e : ∀ i, (f i).Sector (l i) (d i))
    {p} (hp : Poly u p) (k : ∀ i, Real.exp (-(l i).a) * (|d i| + 1) ≤ (l i).K * p i) :
    RWt T .L u l (fun i => ((f i).laurent (c i) (c' i)).mat) :=
  (hf.sector hc hc' r md e).rwt hp fun i _ _ g => ((e i).loss g).trans (k i)

lemma MapTame.sector_bound {X Y : Band C} {f : X ⟶ Y}
    (hf : MapTame T (fun _ : Unit => 0) (fun _ => f))
    {c : X.Coords} {c' : Y.Coords}
    (hc : Coords.Tame T (fun _ : Unit => 0) (fun _ => c))
    (hc' : Coords.Tame T (fun _ : Unit => 0) (fun _ => c'))
    {l d} (e : f.Sector l d) :
    RBound T .L l (f.laurent c c').mat :=
  hf.sector_rwt hc hc' (.const ..) (.const _ d) (fun _ => e)
    (.const _ ((Real.exp (-l.a) * (|d| + 1))/l.K)) (fun _ => by rw [mul_div_cancel₀ _ l.pos.ne'])

end BSD.P4.Wide.Band

end OAI.NumberTheory.BirchSwinnertonDyer
