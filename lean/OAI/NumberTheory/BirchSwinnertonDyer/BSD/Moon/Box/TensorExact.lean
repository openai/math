module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TensorTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Reflect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Layer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ConeExact

/-! Closure operations for primary objects. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public section

namespace BSD.Moon.Box

open CategoryTheory

variable {X : Land} {p : Nat.Primes} {A B C : Box X} {i : ℤ}

namespace RawPrimary

variable {u : A.raw B} {v : B.raw C}

theorem of_monic (b : RawPrimary p B) (h : u.Monic) : RawPrimary p A :=
  fun x => (b x).of_injective (h x)

theorem of_epic (a : RawPrimary p A) (h : u.Epic) : RawPrimary p B :=
  fun x => (a x).of_surjective (h x)

theorem of_exact (a : RawPrimary p A) (c : RawPrimary p C) (h : u.Exact v) :
    RawPrimary p B :=
  fun x => Moon.primary.of_exact (h x) (a x) (c x)

theorem of_bij (h : u.Bij) : RawPrimary p A ↔ RawPrimary p B :=
  ⟨fun a => a.of_epic h.epic,fun b => b.of_monic h.monic⟩

theorem sub (a : RawPrimary p A) (S : A.Sub) : RawPrimary p S.sub :=
  a.of_monic S.monic_ι

theorem quot (a : RawPrimary p A) (S : A.Sub) : RawPrimary p S.quot :=
  a.of_epic S.epic_π

theorem slice (a : RawPrimary p A) (i) : RawPrimary p (A.slice i) :=
  a.of_monic (A.monic_sliceIn i)

end RawPrimary

theorem primary_iff : Primary p A ↔ RawPrimary p A.H := Iff.rfl

theorem Primary.raw (a : Primary p A) : RawPrimary p A.H := a

theorem Primary.Hi (a : Primary p A) (i) : RawPrimary p (A.Hi i) := a.raw.slice i

theorem RawZeroD.primary_iff (h : A.RawZeroD) : Primary p A ↔ RawPrimary p A :=
  (RawPrimary.of_bij h.bij_classIso).symm

theorem Primary.of_retract {s : A ⟶ B} {t : B ⟶ A}
    (b : Primary p B) (h : s ≫ t = 𝟙 A) : Primary p A :=
  b.raw.of_monic (u := Hmap s) (fun x =>
    Function.LeftInverse.injective (g := Hmap t x) (by
      intro a; rw [← Hmap_comp_apply,h,Hmap_id]; rfl))

theorem Primary.iso (a : Primary p A) (s : A ⟶ B) [IsIso s] : Primary p B :=
  a.of_retract (IsIso.inv_hom_id s)

theorem primary_iff_iso (s : A ⟶ B) [IsIso s] : Primary p A ↔ Primary p B :=
  RawPrimary.of_bij (bij_Hmap s)

theorem primary_of_zero (p : Nat.Primes) (z : Limits.IsZero A) : Primary p A := by
  intro x t
  have := (isZero_iff.mp z x).subsingleton
  rw [Subsingleton.elim t 0]
  exact tors_zero

variable {s : A ⟶ B} {t : B ⟶ C} {u : C ⟶ A}

theorem Exact.primary (h : Exact s t) (d : Deg i s) (a : Primary p A) (c : Primary p C) :
    Primary p B :=
  a.raw.of_exact c.raw (h.hmap d)

theorem Triangle.primary (h : Triangle s t u) (a : Primary p A) (c : Primary p C) :
    Primary p B :=
  h.middle.primary h.df a c

theorem Triangle.primary_left (h : Triangle s t u) (b : Primary p B) (c : Primary p C) :
    Primary p A :=
  h.left.primary h.dh c b

theorem Triangle.primary_right (h : Triangle s t u) (a : Primary p A) (b : Primary p B) :
    Primary p C :=
  h.right.primary h.dg b a

theorem Primary.τle (a : Primary p A) (i) : Primary p (τle i A) :=
  a.raw.of_monic (τcut i A).ses.monic

theorem Primary.τgt (a : Primary p A) (i) : Primary p (τgt i A) :=
  a.raw.of_epic (τcut i A).ses.epic

end BSD.Moon.Box

end

/-!
# Exactness of tensor
-/

public noncomputable section

namespace BSD.Moon.Box

open CategoryTheory CategoryTheory.Limits

variable {X : Land} {p : Nat.Primes}
variable {A B C : Box X} {i j k : ℤ}
variable {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ A}

theorem Exact.infMap (s : Exact f g) : Exact (infMap f) (infMap g) :=
  s.equiv (dcl A.infIn) (dcl B.infIn) (dcl C.infIn)
    (infIn_infMap _).symm (infIn_infMap _).symm

variable (p)

theorem Exact.whiskerRight (s : Exact f g) (df : Deg i f) (D : Box X) :
    Exact (f ▷[p] D) (g ▷[p] D) := by
  rw [tensorR,tensorR]
  exact s.infMap.act df.infMap (boxdot.opR p D.inflate)
    (boxdot.cleanR (divisible_inflate _))
    (boxdot.cleanR (divisible_inflate _))
    (boxdot.cleanR (divisible_inflate _))

theorem LES.whiskerRight (s : LES f g h)
    (df : Deg i f) (dg : Deg j g) (dh : Deg k h) (D : Box X) :
    LES (f ▷[p] D) (g ▷[p] D) (h ▷[p] D) :=
  ⟨s.left.whiskerRight p dh D, s.middle.whiskerRight p df D, s.right.whiskerRight p dg D⟩

theorem Triangle.whiskerRight (s : Triangle f g h) (D : Box X) :
    Triangle (f ▷[p] D) (g ▷[p] D) (h ▷[p] D) :=
  ⟨s.les.whiskerRight p s.df s.dg s.dh D,
    s.df.whiskerRight p D, s.dg.whiskerRight p D, s.dh.whiskerRight p D⟩

theorem Exact.whiskerLeft (s : Exact f g) (df : Deg i f) (D : Box X) :
    Exact (D ◁[p] f) (D ◁[p] g) := by
  rw [tensorL,tensorL]
  exact s.infMap.act df.infMap (boxdot.opL p D.inflate)
    (boxdot.cleanL (divisible_inflate _))
    (boxdot.cleanL (divisible_inflate _))
    (boxdot.cleanL (divisible_inflate _))

theorem LES.whiskerLeft (s : LES f g h)
    (df : Deg i f) (dg : Deg j g) (dh : Deg k h) (D : Box X) :
    LES (D ◁[p] f) (D ◁[p] g) (D ◁[p] h) :=
  ⟨s.left.whiskerLeft p dh D, s.middle.whiskerLeft p df D, s.right.whiskerLeft p dg D⟩

theorem Triangle.whiskerLeft (s : Triangle f g h) (D : Box X) :
    Triangle (D ◁[p] f) (D ◁[p] g) (D ◁[p] h) :=
  ⟨s.les.whiskerLeft p s.df s.dg s.dh D,
    s.df.whiskerLeft p D, s.dg.whiskerLeft p D, s.dh.whiskerLeft p D⟩

theorem isZero_tensor_of_left (a : IsZero A) (B : Box X) : IsZero (A ⊙[p] B) := by
  rw [IsZero.iff_id_eq_zero] at a ⊢
  rw [← whiskerRight_id, a, map_zero]

theorem isZero_tensor_of_right (b : IsZero B) (A : Box X) : IsZero (A ⊙[p] B) := by
  rw [IsZero.iff_id_eq_zero] at b ⊢
  rw [← whiskerLeft_id, b, map_zero]

theorem LES.coreIso_iff (s : LES f g h)
    (df : Deg i f) (dg : Deg j g) (dh : Deg k h) :
    CoreIso p f ↔ IsZero (U p X ⊙[p] C) :=
  (s.whiskerLeft p df dg dh (U p X)).isIso_iff

theorem Triangle.coreIso_iff (s : Triangle f g h) :
    CoreIso p f ↔ IsZero (U p X ⊙[p] C) :=
  s.les.coreIso_iff p s.df s.dg s.dh

end BSD.Moon.Box

end

/-! Cohomological bounds and scalar actions. -/

public section

namespace BSD.Moon.Box

open CategoryTheory

variable {X : Land} {A B : Box X} {p : Nat.Primes} {m n : ℤ}

section

variable (v : X.Inv p) (j : ℤ)

/-- Stalkwise, twist has the same cohomology as coreflection. -/
theorem vanishes_twist (h : Primary p A) :
    (twist v j A).Vanishes m ↔ A.Vanishes m := by
  have := isIso_leftUnitor h
  exact (deg_leftUnitor (p := p)).vanishes_iff₀ _

theorem ge_twist (h : Primary p A) :
    GE (twist v j A) m ↔ GE A m := by
  simp only [ge_iff, vanishes_twist v j h]

theorem le_twist (h : Primary p A) :
    LE (twist v j A) m ↔ LE A m := by
  simp only [le_iff, vanishes_twist v j h]

theorem single_twist (h : Primary p A) :
    Single (twist v j A) m ↔ Single A m := by
  simp only [single_iff, ge_twist v j h, le_twist v j h]

end

theorem GE.tensor (p : Nat.Primes) (a : GE A m) (b : GE B n) :
    GE (A ⊙[p] B) (m+n) := by
  have := a.iso_toGE
  have := b.iso_toGE
  rw [((deg_toGE m A).tensorHom (p := p) (deg_toGE n B)).ge_iff₀]
  exact (RawGE.tensor p (rawGE_τge _ _) (rawGE_τge _ _)).derived

theorem Hmap_scale (h : Primary p A) (r : ℤ_[p]) (x) {t : A.H.stalk x}
    {k} (ht : Killed p k t) :
    Hmap (scale h r) x t = (PadicInt.toZModPow k r).val • t := by
  let i := (PadicInt.toZModPow k r).val
  have : r - i ∈ RingHom.ker (PadicInt.toZModPow k) := by
    simp [RingHom.mem_ker,i]
  rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at this
  obtain ⟨a,ha⟩ := this
  have e : r = i + p.val ^ k • a := by
    rw [nsmul_eq_mul, Nat.cast_pow, ← ha]
    abel
  change _ = i • t
  rw [e, map_add, scale_natCast, map_nsmul, map_add,
    map_nsmul, map_nsmul, Hmap_id]
  change i • t + p.val ^ k • Hmap (scale h a) x t = _
  rw [(ht.map _).eq, add_zero]

end BSD.Moon.Box

end
end OAI.NumberTheory.BirchSwinnertonDyer
