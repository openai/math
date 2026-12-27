module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MBasic

/-!
# Betti pullback, ghosts, classes

Main names:

* `f.pull` on total rational Betti, contravariant.
* `f.Ghost` vanishing pull.
* `x.eval` value of a class on 1.
* Degree and complexity bounds.
* Normalization on the multiplicative group.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M

open Inside Function
open CategoryTheory

variable {X Y Z : Obj} {S T : QP ℚ} {a b : ℤ}

/-- Pull linear family. -/
def pullL (X Y : Obj) : M X Y →ₗ[ℚ] (Y.BQ →ₗ[ℚ] X.BQ) :=
  model.pull.toRatLinearMap

/-- Contravariant action on total Betti cohomology. -/
def pull (f : M X Y) : Y.BQ →ₗ[ℚ] X.BQ := model.pull f

@[simp] lemma pullL_apply (f : M X Y) : pullL X Y f = f.pull := rfl

@[simp] lemma pull_zero :
    (0 : M X Y).pull = 0 :=
  map_zero (pullL X Y)

@[simp] lemma pull_add (f f' : M X Y) :
    (f+f').pull = f.pull + f'.pull :=
  map_add (pullL X Y) f f'

@[simp] lemma pull_neg (f : M X Y) :
    (-f).pull = -(f.pull) :=
  map_neg (pullL X Y) f

@[simp] lemma pull_sub (f f' : M X Y) :
    (f-f').pull = f.pull - f'.pull :=
  map_sub (pullL X Y) f f'

@[simp] lemma pull_smul (r : ℚ) (f : M X Y) :
    (r • f).pull = r • (f.pull) :=
  map_smul (pullL X Y) r f

@[simp] lemma pull_zsmul (r : ℤ) (f : M X Y) :
    (r • f).pull = r • (f.pull) :=
  map_zsmul (pullL X Y) r f

lemma pull_sum {ι : Type*} (s : Finset ι) (f : ι → M X Y) :
    (∑ i ∈ s, f i).pull = ∑ i ∈ s, (f i).pull :=
  map_sum (pullL X Y) f s

@[simp] lemma pull_comp (f : M X Y) (g : M Y Z) (x) :
    (f ≫ᵐ g).pull x = f.pull (g.pull x) :=
  model.pull_comp f g x

@[simp] lemma pull_m {i} (u : X.Hom Y i) (x) : u.m.pull x = u.BQ x :=
  model.pull_lift u x

@[simp] lemma pull_of (u : S ⟶ T) (x) : (of u).pull x = u.BQ x :=
  pull_m _ _

@[simp] lemma pull_id (X : Obj) (x) : (id X).pull x = x := by
  rw [id,pull_m,Dia.Hom.BQ_id]; rfl

@[simp] lemma pull_one (X : Obj) : (1 : M X X).pull = LinearMap.id :=
  LinearMap.ext (pull_id X)

@[simp] lemma pull_mul (f g : M X X) (x) : (f*g).pull x = f.pull (g.pull x) :=
  pull_comp f g x

lemma pull_comp' (f : M X Y) (g : M Y Z) :
    (f ≫ᵐ g).pull = f.pull.comp g.pull :=
  LinearMap.ext (pull_comp f g)

variable {f g : M X Y}

lemma Deg.pull_deg (h : f.Pure a b) : Y.BQ.OfDeg X.BQ a f.pull :=
  model.degree (p := (a,b)) h.part_eq

lemma Deg.pull_deg_co (h : f.Co a) : Y.BQ.OfDeg X.BQ a f.pull := by
  intro i x hx
  induction h using Deg.induction with
  | zero => simp
  | pure _ _ _ hf h => exact h ▸ hf.pull_deg hx
  | add _ _ _ _ h k => rw [pull_add, LinearMap.add_apply]; exact h.add k

lemma Deg.pull_graded (h : f.Pure 0 b) : Y.BQ.Graded X.BQ f.pull :=
  DG.ofDeg_zero.mp h.pull_deg

/-- Invisible on total cohomology. -/
def Ghost (f : M X Y) : Prop := f.pull = 0

lemma ghost_iff : f.Ghost ↔ ∀ x, f.pull x = 0 :=
  ⟨fun h x => by rw [show f.pull = 0 from h]; rfl, fun h => by unfold Ghost; exact LinearMap.ext h⟩

namespace Ghost

lemma apply (h : f.Ghost) (x) : f.pull x = 0 := ghost_iff.mp h x

lemma zero : (0 : M X Y).Ghost := pull_zero

lemma add (h : f.Ghost) (k : g.Ghost) : (f+g).Ghost := by
  rw [Ghost,pull_add,show f.pull = _ from h,show g.pull = _ from k,add_zero]

lemma neg (h : f.Ghost) : (-f).Ghost := by
  rw [Ghost,pull_neg,show f.pull = _ from h,neg_zero]

lemma smul (h : f.Ghost) (r : ℚ) : (r • f).Ghost := by
  rw [Ghost,pull_smul,show f.pull = _ from h,smul_zero]

lemma pre (h : f.Ghost) (u : M Z X) : (u ≫ᵐ f).Ghost :=
  ghost_iff.mpr fun x => by rw [pull_comp,h.apply,map_zero]

lemma post (h : f.Ghost) (v : M Y Z) : (f ≫ᵐ v).Ghost :=
  ghost_iff.mpr fun x => by rw [pull_comp,h.apply]

end Ghost

/-! ## Classes `M X point` -/

/-- Evaluate by pulling the unit class. -/
def eval (x : M X point) : X.BQ := x.pull (QP.trivial ℚ).bqOne

def evalL (X : Obj) : M X point →ₗ[ℚ] X.BQ :=
  (pullL X point).flip (QP.trivial ℚ).bqOne

@[simp] lemma evalL_apply (x : M X point) : evalL X x = x.eval := rfl

@[simp] lemma eval_zero :
    (0 : M X point).eval = 0 :=
  map_zero (evalL X)

@[simp] lemma eval_add (x x' : M X point) :
    (x+x').eval = x.eval + x'.eval :=
  map_add (evalL X) x x'

@[simp] lemma eval_neg (x : M X point) :
    (-x).eval = -(x.eval) :=
  map_neg (evalL X) x

@[simp] lemma eval_sub (x x' : M X point) :
    (x-x').eval = x.eval - x'.eval :=
  map_sub (evalL X) x x'

@[simp] lemma eval_smul (r : ℚ) (x : M X point) :
    (r • x).eval = r • (x.eval) :=
  map_smul (evalL X) r x

@[simp] lemma eval_zsmul (r : ℤ) (x : M X point) :
    (r • x).eval = r • (x.eval) :=
  map_zsmul (evalL X) r x

lemma eval_sum {ι : Type*} (s : Finset ι) (x : ι → M X point) :
    (∑ i ∈ s, x i).eval = ∑ i ∈ s, (x i).eval :=
  map_sum (evalL X) x s

@[simp] lemma eval_comp (f : M X Y) (x : M Y point) :
    (f ≫ᵐ x).eval = f.pull x.eval :=
  pull_comp _ _ _

/-- Unit class. -/
def top (S : QP ℚ) : M (Dia.of S) point := of S.toTrivial

lemma pure_top (S : QP ℚ) : (top S).Pure 0 0 := pure_of _

@[simp] lemma of_top (u : S ⟶ T) : of u ≫ᵐ top T = top S := by
  rw [top,← of_comp,top]
  exact congrArg _ (Subsingleton.elim ..)

@[simp] lemma eval_top (S : QP ℚ) : (top S).eval = S.bqOne := by
  rw [eval,top,pull_of]
  exact QP.Hom.BQ_one _

variable {x y : M X point}

lemma ghost_eval : x.Ghost ↔ x.eval = 0 := by
  refine ⟨fun h => h.apply _,fun h => ghost_iff.mpr fun y => ?_⟩
  obtain ⟨r,rfl⟩ := QP.trivial_bqOne.2 y
  rw [map_smul]
  change r • x.eval = 0
  rw [h,smul_zero]

lemma Deg.eval_deg (hx : x.Pure a b) : X.BQ.Deg a x.eval :=
  (hx.pull_deg (QP.deg_bqOne _)).cast (zero_add _)

lemma Deg.ghost (hx : x.Pure a b) (h : X.BQ.Vanishes a) : x.Ghost :=
  ghost_eval.mpr (h hx.eval_deg)

/-- Normalization. There is a weight-one class on the multiplicative group
with nonzero evaluation in degree one. -/
theorem exists_gm :
    ∃ x : M (Dia.of (QP.gm ℚ)) point, x.Pure 1 1 ∧ x.eval ≠ 0 := by
  obtain ⟨x,h,k⟩ := model.gm
  exact ⟨x,pure_iff.mpr h,fun he => k (ghost_eval.mpr he)⟩

/-! ## Vanishing by degree -/

/-- If there are no matching edge degrees, ghost means zero. -/
theorem Deg.zero_of_gap (hf : f.Pure a b) (h : f.Ghost)
    (gap : ∀ i, ¬ Y.BQ.Vanishes i → X.BQ.Vanishes (i+a-1)) : f = 0 :=
  model.gap (p := (a,b)) hf.part_eq h gap

theorem Deg.eq_of_gap (hf : f.Pure a b) (hg : g.Pure a b) (h : ∀ z, f.pull z = g.pull z)
    (gap : ∀ i, ¬ Y.BQ.Vanishes i → X.BQ.Vanishes (i+a-1)) : f = g :=
  sub_eq_zero.mp <| (hf.sub hg).zero_of_gap (ghost_iff.mpr (by simp [h])) gap

theorem Deg.zero_of_class (hx : x.Pure a b) (h : x.eval = 0)
    (gap : X.BQ.Vanishes (a-1)) : x = 0 := by
  apply hx.zero_of_gap (ghost_eval.mpr h)
  intro i hi
  have hi' : i = 0 := by
    by_contra hn
    exact hi (QP.single_trivialBQ.vanishes hn)
  simpa [hi'] using gap

theorem Deg.eq_of_eval (hx : x.Pure a b) (hy : y.Pure a b) (h : x.eval = y.eval)
    (gap : X.BQ.Vanishes (a-1)) : x = y :=
  sub_eq_zero.mp ((hx.sub hy).zero_of_class (by simp [h]) gap)

theorem Deg.zero_of_vanish (hf : f.Pure a b)
    (gap : ∀ i, ¬ Y.BQ.Vanishes i → X.BQ.Vanishes (i+a) ∧ X.BQ.Vanishes (i+a-1)) :
    f = 0 := by
  refine hf.zero_of_gap (ghost_iff.mpr fun z => ?_) (fun i hi => (gap i hi).2)
  induction z using DG.induction with
  | deg i z hz =>
    by_cases h : Y.BQ.Vanishes i
    · rw [h hz,map_zero]
    exact (gap i h).1 (hf.pull_deg hz)
  | add _ _ h k => rw [map_add,h,k,add_zero]

theorem Deg.zero_of_high (hf : f.Co a) {m n : ℤ}
    (hx : X.BQ.LE m) (hy : Y.BQ.GE n) (h : m+1 < n+a) : f = 0 := by
  induction hf using Deg.induction with
  | zero => rfl
  | add _ _ _ _ h k => rw [h,k,add_zero]
  | pure c _ _ hf hc =>
    have : c=a := hc
    apply hf.zero_of_vanish
    intro i hi
    have : n ≤ i := le_of_not_gt (fun k => hi (hy k))
    exact ⟨hx (by omega), hx (by omega)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M
