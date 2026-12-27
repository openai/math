module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.QOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tilt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# The pointwise finite depth category

Raw forward matrices and relation to their cuts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Spot

variable {X : RList} {n m : ℕ}

/-- Standard cut with fixed slope: levels `-s * √d`. -/
@[instance_reducible] def slope (X : RList) (s : ℝ) : Spot X where
  sh := X.cut
  ι _ := Subtype.val
  inj _ := Subtype.val_injective
  range _ := Subtype.range_val
  lvl i := X.level s i
  bound := by
    refine ⟨|s| * 2, fun i => ?_⟩
    rw [RList.level,abs_mul,abs_neg,mul_assoc,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rcases Nat.eq_zero_or_pos (X.d i) with h | h
    · rw [h,Nat.cast_zero,Real.sqrt_zero]
      positivity
    · have hi : (1:ℝ) ≤ X.r i := by exact_mod_cast (Nat.sqrt_pos.mpr h)
      linarith [X.sqrt_le_r i]

@[simp] lemma ι_slope (s : ℝ) (i : X.cut n) :
    (slope X s).ι n i = i.val := rfl

@[simp] lemma lvl_slope (s : ℝ) (i : X) :
    (slope X s).lvl i = X.level s i := rfl

lemma incl_slope (s : ℝ) (h : n ≤ m) :
    (slope X s).incl h = X.cutMap h := by
  exact Function.Embedding.ext fun i =>
    Subtype.ext ((slope X s).ι_incl h i)

end BSD.P6.Spot

namespace BSD.P6.Route

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}
variable {X Y Z : RList}
open Log

/-- Precision context at a fixed placement. -/
abbrev point (W : C) : PMBase W ℕ where
  u D := ell D
  prec D := D
  prec_nonneg D := Nat.cast_nonneg _

lemma point_next :
    Reindex (point W).ctrl Nat.succ (point W).ctrl := by
  refine ((point W).rePull Nat.succ).trans
    (PMBase.weaken _ _ ?_ (fun _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) (fun _ => Nat.cast_le.mpr (Nat.le_succ _)))
  change Poly (fun D : ℕ => ell D) (fun D : ℕ => ell D.succ)
  simp only [Nat.cast_succ]
  growth_bound

/-- Shape from a Spot. -/
abbrev spotShape (W : C) (s : Spot X) : QShape (point W) :=
  ⟨s.sh, mSize_iff.mpr s.moderate_card⟩

/-- Standard cut shape. -/
@[instance_reducible]
def cut (W : C) (X : RList) : QShape (point W) where
  sh := X.cut
  size := (spotShape W (Spot.slope X 1)).size

abbrev CQ (W : C) (X Y : RList) :=
  QMat (cut W X) (cut W Y)

def drop (W : C) (X : RList) :
    QMat ((cut W X).pull point_next) (cut W X) :=
  .select fun D => X.cutMap (Nat.le_succ D)

/-- Compatible with adjacent projections. -/
def Compatible (f : CQ W X Y) : Prop :=
  drop W Y * f.pull point_next = f * drop W X

abbrev Rect (W : C) (X Y : RList) :=
  QMat ((cut W X).pull point_next) (cut W Y)

/-- Difference for the compatibility square. -/
def diff (f : CQ W X Y) : Rect W X Y :=
  drop W Y * f.pull point_next - f * drop W X

lemma compatible_iff (f : CQ W X Y) : Compatible f ↔ diff f = 0 :=
  sub_eq_zero.symm

lemma diff_sub (f g : CQ W X Y) : diff (f-g) = diff f - diff g := by
  rw [diff,diff,diff,QMat.pull_sub,QMat.mul_sub,QMat.sub_mul]
  abel

lemma Compatible.mul_left_diff {f : CQ W Y Z}
    (hf : Compatible f) (g : CQ W X Y) :
    diff (f*g) = f * diff g := by
  rw [diff,diff,QMat.mul_sub,QMat.pull_mul, ← QMat.mul_assoc, hf]
  simp only [QMat.mul_assoc]

lemma Compatible.mul_right_diff {g : CQ W X Y}
    (hg : Compatible g) (f : CQ W Y Z) :
    diff (f*g) = diff f * g.pull point_next := by
  rw [diff,diff,QMat.sub_mul,QMat.pull_mul,QMat.mul_assoc f, ← hg]
  simp only [QMat.mul_assoc]

lemma QMat.Supported.diff {S} {f : CQ W X Y}
    (hf : QMat.Supported S f) :
    QMat.Supported S (diff f) :=
  ((QMat.Supported.select _).mul (hf.pull point_next)).sub
    (hf.mul (.select _))

open RMat

/-- Forward bound before tilting. -/
def ForwardBound (f : RMat W X Y) : Prop :=
  Decay 0 (gap X Y 1) f

def compress (f : RMat W X Y) :
    PMMF W (cut W Y).sh (cut W X).sh :=
  fun _ i j => f i.val j.val

/-- A finite matrix obtained by compression. -/
structure CutOf (g : CQ W X Y) (f : RMat W X Y) : Prop where
  forward : ForwardBound f
  repr : g.Represents (compress f)

lemma CutOf.unique {g g' : CQ W X Y} {f} (h : CutOf g f) (h' : CutOf g' f) :
    g = g' :=
  h.repr.unique h'.repr

lemma CutOf.zero : CutOf (0 : CQ W X Y) 0 :=
  ⟨Decay.zero, .zero⟩

lemma CutOf.add {g g' : CQ W X Y} {f f'} (h : CutOf g f) (h' : CutOf g' f') :
    CutOf (g+g') (f+f') :=
  ⟨Decay.add h.forward h'.forward, h.repr.add h'.repr⟩

lemma CutOf.sub {g g' : CQ W X Y} {f f'} (h : CutOf g f) (h' : CutOf g' f') :
    CutOf (g-g') (f-f') :=
  ⟨Decay.sub h.forward h'.forward, h.repr.sub h'.repr⟩

lemma CutOf.neg {g : CQ W X Y} {f} (h : CutOf g f) :
    CutOf (-g) (-f) :=
  ⟨Decay.neg h.forward, h.repr.neg⟩

section Envelope

variable {m n : ℕ → Log.Shape}
variable {a : PMMF W m n}

lemma point_good (hm : (point W).Size m) (hn : (point W).Size n)
    (ha : ∃ B, PMMWeight (fun D : ℕ => ell D) (fun _ => 0)
      (fun _ => B) (fun _ => 0) a) :
    (point W).ctrl.Good a := by
  obtain ⟨B,h⟩ := ha
  refine ⟨hm,hn,fun _ _ _ _ => trivial, max 1 B,
    lt_max_of_lt_left zero_lt_one, ?_⟩
  exact h.relax (fun _ => by simp) (fun _ => by simp)

lemma point_good_decays (hm : (point W).Size m) (hn : (point W).Size n)
    {g : (Σ D, m D × n D) → ℝ}
    (ha : Decays (fun e => ell e.1) 0 g (fun e => a e.1 e.2.1 e.2.2)) :
    (point W).ctrl.Good a := by
  obtain ⟨_,_,h⟩ := ha.pm_zero
  exact point_good hm hn ⟨_,h⟩

lemma point_small (hm : (point W).Size m) (hn : (point W).Size n)
    (ha : Decays (fun e : Σ D, m D × n D => ell e.1) 0 (fun e => e.1)
      (fun e => a e.1 e.2.1 e.2.2)) :
    (point W).ctrl.Small a := by
  refine ⟨point_good_decays hm hn ha, ?_⟩
  obtain ⟨B,c,_,hc,h⟩ := ha.pm
  refine ⟨c,hc,max 1 B, lt_max_of_lt_left zero_lt_one, ?_⟩
  exact PMMWeight.relax (a := fun _ => 0) (b := fun _ => B) h (fun _ => by simp) (fun _ => by simp)

lemma small_entries (ha : (point W).ctrl.Small a)
    {J : Type*} (d : J → ℕ) (x : ∀ j, m (d j)) (y : ∀ j, n (d j)) :
    Decays (fun j => ell (d j)) 0 (fun j => d j)
      (fun j => a (d j) (x j) (y j)) := by
  obtain ⟨c,hc,B,_,h⟩ := ha.wt
  apply Decays.of_pm (b := B) (fun _ => by positivity) hc
  simpa [point] using h.entryAt d x y

lemma good_entries (ha : (point W).ctrl.Good a)
    {J : Type*} (d : J → ℕ) (x : ∀ j, m (d j)) (y : ∀ j, n (d j)) :
    Decays (fun j => ell (d j)) 0 (fun _ => 0)
      (fun j => a (d j) (x j) (y j)) := by
  obtain ⟨B,_,h⟩ := ha.wt
  apply Decays.of_pm (b := B) (fun _ => le_refl _) zero_lt_one
  simpa [point] using h.entryAt d x y

end Envelope

lemma ell_r_poly {J : Type*} {d : J → ℕ} {x : J → X}
    (hx : ∀ j, X.d (x j) ≤ d j) :
    Poly (fun j => ell (d j)) (fun j => ell (X.r (x j))) :=
  (Poly.refl _).of_le fun j => by
    simpa [abs_of_nonneg (ell_nonneg _)] using (X.r_le _).trans (hx j)

lemma size_poly {J : Type*} {d : J → ℕ} {x : J → X} {y : J → Y}
    (hy : ∀ j, Y.d (y j) ≤ d j)
    (hx : ∀ j, X.d (x j) ≤ d j) :
    Poly (fun j => ell (d j)) (fun j => RMat.size X Y (y j, x j)) :=
  (ell_r_poly hy).add (ell_r_poly hx)

lemma compress_good {f : RMat W X Y} (hf : ForwardBound f) :
    (point W).ctrl.Good (compress f) := by
  let J := Σ D, Y.cut D × X.cut D
  have h := (Decays.reindex hf (fun j : J => (j.2.1.val, j.2.2.val))).mono
    (size_poly (fun j => j.2.1.prop) (fun j => j.2.2.prop))
  exact point_good_decays (cut W Y).size (cut W X).size h

lemma ForwardBound.exists_cut {f : RMat W X Y} (hf : ForwardBound f) :
    ∃ g : CQ W X Y, CutOf g f :=
  ⟨QMat.mk _ (compress_good hf), hf, QMat.represents_mk ..⟩

/-- Formula for a representative of the difference. -/
def diffRaw (a : PMMF W (cut W Y).sh (cut W X).sh) :
    PMMF W (cut W Y).sh ((cut W X).pull point_next).sh :=
  fun D y x =>
    a (D+1) (Y.cutMap (Nat.le_succ D) y) x -
    if h : X.d x.val ≤ D then a D y ⟨x.val,h⟩ else 0

lemma QMat.Represents.diff {f : CQ W X Y} {a} (h : f.Represents a) :
    (Route.diff f).Represents (diffRaw a) := by
  unfold Route.diff drop
  refine ((QMat.Represents.select _).mul (h.pull point_next)).sub (h.mul (.select _)) |>.congr ?_
  ext D y x : 3
  rw [MF.sub_apply, Matrix.sub_apply, diffRaw, MF.select_mul_apply]
  refine congrArg (_ - ·) ?_
  rw [MF.mul_apply, Matrix.mul_apply]
  split_ifs with hx
  · rw [Finset.sum_eq_single_of_mem ⟨x.val,hx⟩ (Finset.mem_univ _)]
    · erw [MF.select_apply, _root_.ite_eq_left rfl, _root_.mul_one]
    · intro j _ hj
      rw [MF.select_apply, _root_.ite_eq_right, MulZeroClass.mul_zero]
      exact fun e => hj ((X.cutMap (Nat.le_succ D)).injective e)
  · apply Finset.sum_eq_zero
    intro j _
    rw [MF.select_apply, _root_.ite_eq_right, MulZeroClass.mul_zero]
    exact fun e => hx ((X.mem_range_cutMap (Nat.le_succ D) _).mp ⟨j,e⟩)

lemma QMat.Represents.compatible_iff {f : CQ W X Y} {a} (h : f.Represents a) :
    Compatible f ↔ (point W).ctrl.Small (diffRaw a) := by
  rw [Route.compatible_iff, h.diff.eq_iff .zero, Control.Rel, sub_zero]

lemma CutOf.compatible {g : CQ W X Y} {f} (h : CutOf g f) :
    Compatible g := by
  rw [h.repr.compatible_iff]
  apply point_small (cut W Y).size ((cut W X).pull point_next).size
  let J := Σ D, Y.cut D × X.cut (D+1)
  have hp : Poly (fun j : J => ell j.1) (fun j => ell (j.1+1 : ℕ)) := by
    push_cast
    growth_bound
  have k := Decays.reindex h.forward (fun j : J => (j.2.1.val, j.2.2.val))
  have k := k.mono (hp.trans (size_poly (fun j => j.2.1.prop.trans (Nat.le_succ _))
    (fun j => j.2.2.prop)))
  have k := Decays.ite (fun j : J => X.d j.2.2.val ≤ j.1) .zero k
  refine (k.of_le_nz (g' := fun j : J => j.1) ?_).congr ?_
  · rintro ⟨D,y,x⟩ h
    dsimp only at h ⊢
    split_ifs at h with hx
    · exact (h rfl).elim
    · rw [gap, one_mul, _root_.ite_eq_left (y.prop.trans_lt (not_le.mp hx))]
      exact Nat.cast_le.mpr (not_le.mp hx).le
  · rintro ⟨D,y,x⟩
    simp only [diffRaw, compress, RList.cutMap_val]
    split_ifs <;> simp

def RawSupported (S : Subalgebra ℝ (End W)) (f : RMat W X Y) : Prop :=
  ∀ i j, f i j ∈ Formal.support S

lemma CutOf.supported {S} {g : CQ W X Y} {f} (h : CutOf g f)
    (hf : RawSupported S f) : g.Supported S :=
  ⟨_,h.repr,fun _ _ _ => hf _ _⟩

lemma CutOf.zero_iff_small {g : CQ W X Y} {f} (h : CutOf g f) :
    g = 0 ↔ (point W).ctrl.Small (compress f) := by
  rw [h.repr.eq_iff .zero, Control.Rel, sub_zero]

end BSD.P6.Route

end OAI.NumberTheory.BirchSwinnertonDyer
