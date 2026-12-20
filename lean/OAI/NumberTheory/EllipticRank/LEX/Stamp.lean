module

public import OAI.NumberTheory.EllipticRank.LEX.Price
public import OAI.NumberTheory.EllipticRank.LEX.Canvas

/-! Test operations: dilation, timestamp, solidification. -/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow.Test
open DeskTheory
variable {P : Ports} {Ω A : Type} {ι : Type*}
  (T U : Test P Ω) (r : Read P Ω) (a b : ℝ)

/-- Induction for exact tests. -/
@[elab_as_elim]
theorem plain_induction {motive : Exact Ω → Prop} (T : Exact Ω)
    (zero : motive 0)
    (exact : ∀ (A : Type) (f : Ω → A) d, motive (.exact d f))
    (add : ∀ S T, motive S → motive T → motive (S + T)) :
    motive T := by
  induction T using Test.induction with
  | zero => exact zero
  | step r T ih =>
    refine add _ _ ?_ ih
    obtain ⟨d,_|i,f⟩ := r
    · exact exact _ _ _
    exact i.elim

/-- Induction for all tests. -/
@[elab_as_elim]
theorem four {motive : Test P Ω → Prop} (T : Test P Ω)
    (zero : motive 0)
    (exact : ∀ (A : Type) (f : Ω → A) d, motive (.exact d f))
    (probe : ∀ (p : P.Label) (f : Ω → P.Val p) d, motive (.probe d p f))
    (add : ∀ S T, motive S → motive T → motive (S + T)) :
    motive T := by
  induction T using Test.induction with
  | zero => exact zero
  | step r T ih =>
    refine add _ _ ?_ ih
    obtain ⟨d,_|_,f⟩ := r
    · exact exact _ _ _
    exact probe _ _ _

@[simp] lemma zero_stamp : (0 : Test P Ω).stamp a = 0 := rfl
@[simp] lemma singleton_stamp :
    ({r} : Test P Ω).stamp a = {r.retime (fun _ => a)} := rfl
@[simp] lemma exact_stamp (d) (f : Ω → A) :
    (exact d f : Test P Ω).stamp a = exact a f := rfl
@[simp] lemma probe_stamp (d p f) :
    (probe d p f : Test P Ω).stamp a = probe a p f := rfl
@[simp] lemma add_stamp : (T + U).stamp a = T.stamp a + U.stamp a := add_retime ..
@[simp] lemma sum_stamp (s : Finset ι) (T : ι → Test P Ω) :
    (∑ i ∈ s, T i).stamp a = ∑ i ∈ s, (T i).stamp a := sum_retime ..
@[simp] lemma pull_stamp (f : A → Ω) :
    (T.pull f).stamp a = (T.stamp a).pull f := pull_retime ..
@[simp] lemma widen_stamp (T : Exact Ω) :
    (widen (J := P) T).stamp a = widen (T.stamp a) := by
  induction T using plain_induction <;> simp [*]

@[simp] lemma zero_dil : (0 : Test P Ω).dil a = 0 := rfl
@[simp] lemma singleton_dil :
    ({r} : Test P Ω).dil a = {r.retime (a * ·)} := rfl
@[simp] lemma exact_dil (d) (f : Ω → A) :
    (exact d f : Test P Ω).dil a = exact (a*d) f := rfl
@[simp] lemma probe_dil (d p f) :
    (probe d p f : Test P Ω).dil a = probe (a*d) p f := rfl
@[simp] lemma add_dil : (T + U).dil a = T.dil a + U.dil a := add_retime ..
@[simp] lemma sum_dil (s : Finset ι) (T : ι → Test P Ω) :
    (∑ i ∈ s, T i).dil a = ∑ i ∈ s, (T i).dil a := sum_retime ..
@[simp] lemma pull_dil (f : A → Ω) :
    (T.pull f).dil a = (T.dil a).pull f := pull_retime ..
@[simp] lemma widen_dil (T : Exact Ω) :
    (widen (J := P) T).dil a = widen (T.dil a) := by
  induction T using plain_induction <;> simp [*]

@[simp] lemma dil_dil : (T.dil a).dil b = T.dil (b * a) := by
  simp [dil, Function.comp_def, mul_assoc]

@[simp] lemma dil_one : T.dil 1 = T := by
  simp only [dil, one_mul]; exact T.retime_id

@[simp] lemma dil_zero : T.dil 0 = T.stamp 0 := by simp [dil, stamp]

@[simp] lemma retime_stamp (g) : (T.retime g).stamp a = T.stamp a :=
  retime_retime ..

@[simp] lemma dil_stamp : (T.dil a).stamp b = T.stamp b := retime_stamp ..
@[simp] lemma shift_stamp : (T.shift a).stamp b = T.stamp b := retime_stamp ..
@[simp] lemma stamp_stamp : (T.stamp a).stamp b = T.stamp b := retime_stamp ..
@[simp] lemma stamp_dil : (T.stamp a).dil b = T.stamp (b * a) := retime_retime ..

lemma stamp_mono {T U : Test P Ω} (h : T ≤ U) : T.stamp a ≤ U.stamp a :=
  retime_mono (fun _ _ _ => le_rfl) h

lemma stamp_le_stamp {a b} (h : a ≤ b) : T.stamp a ≤ T.stamp b :=
  T.retime_le_retime (fun _ => h)

lemma dil_mono {T U : Test P Ω} (p : 0 ≤ a) (h : T ≤ U) : T.dil a ≤ U.dil a :=
  retime_mono (fun _ _ l => mul_le_mul_of_nonneg_left l p) h

@[simp] lemma zero_solid : (0 : Test P Ω).solid = 0 := rfl
@[simp] lemma singleton_solid : ({r} : Test P Ω).solid = exact r.depth r.fn := rfl

@[simp] lemma exact_solid (d) (f : Ω → A) :
    (exact d f : Test P Ω).solid = exact d f := rfl
@[simp] lemma probe_solid (d p f) : (probe d p f : Test P Ω).solid = exact d f := rfl
@[simp] lemma add_solid : (T + U).solid = T.solid + U.solid := Multiset.map_add ..
@[simp] lemma sum_solid (s : Finset ι) (T : ι → Test P Ω) :
    (∑ i ∈ s, T i).solid = ∑ i ∈ s, (T i).solid := by
  let h : Test P Ω →+ Exact Ω := ⟨⟨solid,rfl⟩,add_solid⟩
  exact map_sum h T s

@[simp] lemma pull_solid (f : A → Ω) : (T.pull f).solid = T.solid.pull f := by
  induction T using four <;> simp [*]

@[simp] lemma retime_solid (g) : (T.retime g).solid = T.solid.retime g := by
  induction T using four <;> simp [*]

@[simp] lemma stamp_solid : (T.stamp a).solid = T.solid.stamp a := retime_solid ..
@[simp] lemma dil_solid : (T.dil a).solid = T.solid.dil a := retime_solid ..
@[simp] lemma shift_solid : (T.shift a).solid = T.solid.shift a := retime_solid ..

@[simp] lemma widen_solid (X : Exact Ω) : (widen (J := P) X).solid = X := by
  induction X using plain_induction <;> simp [*]

@[simp] lemma widen_plain (X : Exact Ω) : widen X = X := by
  induction X using plain_induction <;> simp [*]

@[simp] lemma solid_plain (X : Exact Ω) : X.solid = X := by
  induction X using plain_induction <;> simp [*]

@[simp] lemma widen_pull (X : Exact Ω) (f : A → Ω) :
    (widen (J := P) X).pull f = widen (X.pull f) := by
  induction X using plain_induction <;> simp [*]

@[simp] lemma widen_retime (X : Exact Ω) (g) :
    (widen (J := P) X).retime g = widen (X.retime g) := by
  induction X using plain_induction <;> simp [*]

@[simp] lemma widen_shift (X : Exact Ω) :
    (widen (J := P) X).shift a = widen (X.shift a) := widen_retime ..

lemma Agree.widen {U : Exact Ω} {a x y}
    (h : (DeskTheory.widen (J := P) U).Agree a x y) : U.Agree a x y :=
  fun _ l _ _ m => h l (Multiset.mem_map.mpr ⟨_,m,rfl⟩)

lemma widen_mono {X Y : Exact Ω} (h : X ≤ Y) : widen (J := P) X ≤ widen Y := by
  induction X using plain_induction with
  | zero => simp
  | exact =>
    rw [widen_exact, exact_le]
    exact fun _ _ a => exact_le.mp h a.widen
  | add _ _ i j =>
    rw [map_add]
    exact add_le.mpr ⟨i (fst_le.trans h),j (snd_le.trans h)⟩

lemma le_solid : T ≤ widen T.solid := by
  induction T using four with
  | zero => exact nonneg
  | exact => exact le_rfl
  | probe => exact probe_le.mpr (.determined (exact_le.mp le_rfl))
  | add _ _ i j => rw [add_solid, map_add]; exact add_le_add i j

lemma Agree.solid {T : Test P Ω} {a x y} (h : T.solid.Agree a x y) : T.Agree a x y :=
  fun _ l _ _ m => h l (Multiset.mem_map.mpr ⟨_,m,rfl⟩)

lemma Can.solid {T : Test P Ω} {r} (h : T.Can r) : T.solid.Determines r.depth r.fn := by
  induction h with
  | determined d => exact fun _ _ a => d a.solid
  | givenProbe l m => exact fun _ _ a => a l (Multiset.mem_map.mpr ⟨_,m,rfl⟩)
  | @subProbe _ _ f g _ _ i j =>
    intro x y a
    change f x - g x = _
    exact congrArg₂ (· - ·) (i a) (j a)

lemma solid_mono {T U : Test P Ω} (h : T ≤ U) : T.solid ≤ U.solid := by
  intro _ m
  obtain ⟨r,m',rfl⟩ := Multiset.mem_map.mp m
  exact can_exact.mpr (h m').solid

lemma Stitch.dil {T X : Test P Ω} {Q} {Y : Test Q Ω} {a}
    (h : Stitch X Y T) (ha : 0 ≤ a) : Stitch (X.dil a) (Y.dil a) (T.dil a) := by
  induction h with
  | @give k f d e l r =>
    change Stitch _ _ {⟨a*(d+e),k,f⟩}
    rw [mul_add]
    exact .give _ _ (l.retime (g := (a * ·)) fun _ _ t => mul_le_mul_of_nonneg_left t ha)
      (dil_mono _ ha r)
  | zero => exact .zero
  | add _ _ i j => rw [add_dil]; exact i.add j
  | down _ l i => exact i.down (dil_mono _ ha l)

lemma Stitch.pair {T U X X' : Test P Ω} {Q} {Y Y' : Test Q Ω}
    (h : Stitch X Y T) (j : Stitch X' Y' U) : Stitch (X + X') (Y + Y') (T + U) :=
  (h.up fst_le fst_le).add (j.up snd_le snd_le)

lemma Stitch.parallel {Q} {s : Finset ι} {T X : ι → Test P Ω} {Y : ι → Test Q Ω}
    (h : ∀ i ∈ s, Stitch (X i) (Y i) (T i)) :
    Stitch (∑ i ∈ s, X i) (∑ i ∈ s, Y i) (∑ i ∈ s, T i) :=
  Stitch.sum fun i m => (h i m).up (le_sum m) (le_sum m)

lemma stitch_dil : Stitch (T.dil a) (T.solid.dil b) (T.dil (a+b)) := by
  induction T using Test.induction with
  | zero => exact .zero
  | step r T ih =>
    rw [add_dil, add_solid, add_dil, add_dil]
    refine Stitch.pair ?_ ih
    change Stitch _ _ {⟨(a+b)*r.depth,_,_⟩}
    rw [add_mul]
    exact .give _ _ (singleton_le.mp le_rfl) le_rfl

lemma stitch_widen_dil (X : Exact Ω) :
    Stitch (widen (J := P) (X.dil a)) (X.dil b) (widen (X.dil (a+b))) := by
  simpa using stitch_dil (widen (J := P) X) a b

end OAI.NumberTheory.RankCircuits.Flow.Test

namespace OAI.NumberTheory.EllipticRank.LEX.Env
open OAI.NumberTheory.RankCircuits Flow DeskTheory
variable {E : Env} {P : Ports} {T : Test P E.Ω} {X : Exact E.Ω} {a : ℝ}

namespace Based
variable {s : Set E.Root}

@[simp] lemma widen_iff : Based s (widen (J := P) X) ↔ Based s X := by
  induction X using Test.plain_induction <;> simp [*]

@[simp] lemma solid_iff : Based s T.solid ↔ Based s T := by
  induction T using Test.four <;> simp [*]

@[simp] lemma stamp_iff : Based s (T.stamp a) ↔ Based s T := retime_iff
@[simp] lemma dil_iff : Based s (T.dil a) ↔ Based s T := retime_iff
@[simp] lemma shift_iff : Based s (T.shift a) ↔ Based s T := retime_iff

end Based

namespace Scoped
variable {s : Set E.Spot}

@[simp] lemma widen_iff : Scoped s (widen (J := P) X) ↔ Scoped s X := by
  induction X using Test.plain_induction <;> simp [*]

@[simp] lemma solid_iff : Scoped s T.solid ↔ Scoped s T := by
  induction T using Test.four <;> simp [*]

@[simp] lemma stamp_iff : Scoped s (T.stamp a) ↔ Scoped s T := retime_iff
@[simp] lemma dil_iff : Scoped s (T.dil a) ↔ Scoped s T := retime_iff
@[simp] lemma shift_iff : Scoped s (T.shift a) ↔ Scoped s T := retime_iff

end Scoped

end OAI.NumberTheory.EllipticRank.LEX.Env
