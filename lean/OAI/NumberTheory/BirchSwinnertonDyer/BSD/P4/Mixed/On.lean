module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Rod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Reel.ReelWork
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MixedWheel
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectSensors

/-! # Landing on V, and small projector bookkeeping -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
namespace BSD.P4.Mixed
open P2 Log

variable {α : Type} {r : Reel α}
  {R : Realization} [R.World] {a b c : UW} {s : Rod a b c}

namespace Reel
variable (r R) (j : α) {m n k : BSD.Shape}

lemma mat_zero : r.mat R (0 : Matrix n m ℤ) j = 0 :=
  R.archInt_zero ..

lemma mat_one : r.mat R (1 : Matrix n n ℤ) j = 𝟙 _ :=
  R.archInt_one ..

lemma mat_add (f g : Matrix n m ℤ) :
    r.mat R (f + g) j = r.mat R f j + r.mat R g j :=
  R.archInt_add ..

@[reassoc] lemma mat_comp (f : Matrix n m ℤ) (g : Matrix k n ℤ) :
    r.mat R f j ≫ r.mat R g j = r.mat R (g * f) j :=
  (R.archInt_mul ..).symm

lemma trunc_mat (f : Matrix n m ℤ) :
    r.trunc R m j ≫ r.mat R f j = r.mat R f j ≫ r.trunc R n j := by
  simp only [trunc, mat, Band.crop, Band.back, Band.mat, assoc,
    Realization.cropL_archInt, Realization.cropL_archInt_assoc]

lemma trunc_mat_assoc (f : Matrix n m ℤ) {Z} (g : r.roll R n j ⟶ Z) :
    r.trunc R m j ≫ r.mat R f j ≫ g = r.mat R f j ≫ r.trunc R n j ≫ g := by
  rw [← assoc, r.trunc_mat, assoc]

lemma mat_short (f : Matrix n m ℤ) :
    r.mat R f j ≫ r.short R n j =
      r.short R m j ≫ R.archInt _ _ _ f :=
  (R.cropL_archInt f).symm

end Reel

namespace Test
open _root_.CategoryTheory.Subobject CategoryTheory.Subobject
variable {u : Test R} {X Y : R.sat.RAb} {x y : X ⟶ u.reel a.ι}

lemma In.pre (h : u.In a x) (f : Y ⟶ X) : u.In a (f ≫ x) :=
  (imageSubobject_comp_le ..).trans h

lemma in_iff : u.In a x ↔ x ≫ (u.V a).proj = 0 := by
  rw [← image_le_kernel_iff,kernel_proj]; rfl

lemma In.sub (h : u.In a x) (k : u.In a y) : u.In a (x-y) := by
  rw [in_iff,sub_comp,in_iff.mp h,in_iff.mp k, sub_self]

lemma In.add (h : u.In a x) (k : u.In a y) : u.In a (x+y) := by
  rw [in_iff,add_comp,in_iff.mp h,in_iff.mp k, add_zero]

lemma In.kmap (h : u.In a x) (b : UW)
    {f : Matrix b.ι a.ι ℤ} (hf : a.coeff.IsKEquivariant b.coeff f) :
    u.In b (x ≫ u.mat f) := by
  rw [In,image_comp]; exact (push_mono _ h).trans (u.natural a b f hf)

lemma In.map (h : u.In a x) (b : UW) (f : a.coeff ⟶ b.coeff) :
    u.In b (x ≫ u.mat f.matrix) :=
  h.kmap _ f.isEquivariant.isKEquivariant

section
variable (u) {m n k : BSD.Shape}

lemma mat_zero : u.mat (0 : Matrix n m ℤ) = 0 := by
  rw [mat,Band.mat,R.archInt_zero,Functor.map_zero]

lemma mat_one : u.mat (1 : Matrix n n ℤ) = 𝟙 _ := by
  rw [mat,Band.mat,R.archInt_one,u.eye.map_id]

lemma mat_add (f g : Matrix n m ℤ) :
    u.mat (f + g) = u.mat f + u.mat g := by
  simp only [mat,Band.mat,R.archInt_add,Functor.map_add]

@[reassoc] lemma mat_comp (f : Matrix n m ℤ) (g : Matrix k n ℤ) :
    u.mat f ≫ u.mat g = u.mat (g * f) := by
  simp only [mat,Band.mat,R.archInt_mul,Functor.map_comp]
end

lemma Fits.returnLeft (fit : u.Fits s) (z : Matrix.Splitting s.i.matrix s.p.matrix)
    {x : X ⟶ u.reel b.ι} (h : u.In b x) (e : x ≫ u.mat s.p.matrix = 0) :
    u.In a (x ≫ u.mat z.r) ∧ (x ≫ u.mat z.r) ≫ u.mat s.i.matrix = x := by
  constructor
  · rw [In,image_comp]
    refine (push_mono _ ((le_inf h (image_le_kernel_iff.mpr e)).trans fit.kernel)).trans ?_
    rw [← push_comp,u.mat_comp,z.ri,u.mat_one,push_id]
  · conv_rhs =>
      rw [← comp_id x,← u.mat_one, ← z.id,u.mat_add,
        ← u.mat_comp,← u.mat_comp,comp_add,← assoc,← assoc x (u.mat _),e,zero_comp,add_zero]

@[expose] def Holds (u : Test R) (a : UW) (w : u.reel a.ι ⟶ u.reel a.ι) : Prop :=
  ∀ {X} (x : X ⟶ u.reel a.ι), u.In a x → x ≫ w = x

lemma Holds.image {w} (h : u.Holds a w) :
    u.V a ≤ imageSubobject w := by
  have k : u.In a (u.V a).arrow := (image_arrow _).le
  have l := imageSubobject_comp_le (u.V a).arrow w
  rwa [h _ k,image_arrow] at l

lemma holds_iff {w} :
    u.Holds a w ↔ u.V a ≤ kernelSubobject (w - 𝟙 _) := by
  constructor
  · intro h
    rw [le_kernel_iff, comp_sub, comp_id]
    exact sub_eq_zero.mpr (h _ (image_arrow _).le)
  · intro h X x k
    rw [← sub_eq_zero]
    have e := image_le_kernel_iff.mp (k.trans h)
    simpa using e

end Test

namespace Tape
open _root_.CategoryTheory.Subobject CategoryTheory.Subobject

variable (x : Tape R r a) (i : α) (p : Nat.Primes) (k : ℕ)

lemma on : (r.test R i p k).In a (x.see i p k) := (x.range ..).le

lemma holds : (r.test R i p k).Holds a (x.see i p k) := by
  rw [Test.holds_iff, ← x.range,image_le_kernel_iff]
  rw [comp_sub,comp_id,see,← Functor.map_comp,x.idem,sub_self]

lemma make (a : UW) (f : r.path R a.ι a.ι)
    (tidy : r.Tidy f)
    (keep : ∀ i, f i ≫ r.short R a.ι i = r.short R a.ι i)
    (tail : ∀ i, r.trunc R a.ι i ≫ f i = f i)
    (test : ∀ i p k,
      (r.test R i p k).In a ((R.eye p k).map (f i)) ∧
      (r.test R i p k).Holds a ((R.eye p k).map (f i))) :
    ∃ x : Tape R r a, x.f = f := by
  refine ⟨⟨f,tidy,keep,tail,?_,?_⟩,rfl⟩
  · intro i
    refine R.joint_eye ⟨2,Nat.prime_two⟩ _ _ fun k => ?_
    rw [Functor.map_comp]
    exact (test ..).2 _ (test ..).1
  · intro i p k
    exact le_antisymm (test ..).1 (Test.Holds.image (test i p k).2)

end BSD.P4.Mixed.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
