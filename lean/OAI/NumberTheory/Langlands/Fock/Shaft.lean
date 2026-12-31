module

public import OAI.NumberTheory.Langlands.Price.MapBounded
public import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import OAI.NumberTheory.Langlands.Cuts.IntegralEuler
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Cuts.CohExact
import OAI.NumberTheory.Langlands.AFExact

/-! Phase and mass properties used in the mirror of a seal. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock

open DG CategoryTheory

variable {C D E : TriCat.{0}}

/-- Preserves phases (up to translation) and scales mass. -/
structure Shaft (P : Price C) (Q : Price D) (f : C → D) (d : ℝ) : Prop where
  highShift {p X} : P.High p X → Q.High (p+d) (f X)
  lowShift {p X} : P.Low p X → Q.Low (p+d) (f X)
  mass : ∃ k, ∀ X, Q.mass (f X) = k * P.mass X

variable {P : Price C} {Q : Price D} {R : Price E}
    {f : C → D} {d : ℝ} {F : C ⥤ D}

namespace Shaft

lemma high (r : Shaft P Q f 0) {p X} (h : P.High p X) : Q.High p (f X) := by
  simpa using r.highShift h

lemma low (r : Shaft P Q f 0) {p X} (h : P.Low p X) : Q.Low p (f X) := by
  simpa using r.lowShift h

lemma of_scale (high : ∀ {p X}, P.High p X → Q.High p (f X))
    (low : ∀ {p X}, P.Low p X → Q.Low p (f X))
    {k} (mass : ∀ X, Q.mass (f X) = k * P.mass X) : Shaft P Q f 0 :=
  ⟨fun h => by rw [add_zero]; exact high h,
    fun h => by rw [add_zero]; exact low h, _,mass⟩

lemma display (h : P.Display Q F) : Shaft P Q F.obj 0 :=
  of_scale (fun t => h.high t) (fun t => h.low t) (k := 1) (by simp [h.mass])

lemma trans {g : D → E} (r : Shaft P Q f 0) (s : Shaft Q R g d) :
    Shaft P R (fun x => g (f x)) d where
  highShift t := s.highShift (r.high t)
  lowShift t := s.lowShift (r.low t)
  mass := by
    obtain ⟨k,u⟩ := r.mass
    obtain ⟨l,v⟩ := s.mass
    exact ⟨l*k, fun x => by rw [v, u, mul_assoc]⟩

lemma iso (r : Shaft P Q f d) {f'} (e : ∀ X, f X ≅ f' X) :
    Shaft P Q f' d where
  highShift t := Q.high_iso (r.highShift t) (e _)
  lowShift t := Q.low_iso (r.lowShift t) (e _)
  mass := r.mass.imp fun _ h X => (Q.mass_iso (e X)).symm.trans (h X)

lemma reflect {G : D ⥤ E} (h : Q.Display R G)
    (r : Shaft P R (fun x => G.obj (f x)) d) : Shaft P Q f d where
  highShift t := h.high_iff.mp (r.highShift t)
  lowShift t := h.low_iff.mp (r.lowShift t)
  mass := r.mass.imp fun _ k X => (h.mass _).symm.trans (k X)

lemma bounded (r : Shaft P Q F.obj d) : P.MapBounded Q F where
  phase := by
    refine ⟨|d|,?_,?_⟩
    · intro p X h q hq
      have g := r.highShift (h (a := q-d) (by linarith [neg_le_abs d]))
      simpa using g
    · intro p X h
      exact Q.low_mono (r.lowShift h) (by linarith [le_abs_self d])
  mass := r.mass.imp fun _ k X => (k X).le

lemma shift (P : Price C) (n : ℤ) : Shaft P P (fun X => C.shift X n) n where
  highShift := (P.high_shift_int n).mpr
  lowShift := (P.low_shift_int n).mpr
  mass := ⟨1, fun X => by
    rw [one_mul]
    exact TriCat.shift_ind (p := fun n => P.mass (C.shift X n) = P.mass X)
      (by simp) (fun m => by rw [P.mass_susp (C.susp_shift X m)]) n⟩

end Shaft

/-- Displays inject arrows inside any given heart. -/
lemma faithful_heart [F.Additive] (h : P.Display Q F) {p X Y}
    (x : P.Ioc p (p+1) X) (y : P.Ioc p (p+1) Y) (a b : X ⟶ Y)
    (e : F.map a = F.map b) : a = b := by
  have u : ∀ ⦃Z⦄, P.Ioc p (p+1) Z → Q.Ioc p (p+1) (F.obj Z) :=
    fun _ g => ⟨h.high g.1,h.low g.2⟩
  have l := (Cuts.heartAF_exact h.exact u).faithful_iff.mpr (fun Z w => ?_)
  · let a' : @Mor (P.heart p) ⟨X,x⟩ ⟨Y,y⟩ := .heart a
    let b' : @Mor (P.heart p) ⟨X,x⟩ ⟨Y,y⟩ := .heart b
    have eq : a' = b' := l (Mor.unheart_inj e)
    exact congrArg Mor.unheart eq
  · apply Mor.unheart_inj
    exact (Limits.IsZero.iff_id_eq_zero Z.1).mp (h.isZero_iff.mp
      ((Limits.IsZero.iff_id_eq_zero _).mpr (congrArg Mor.unheart w)))

variable {A : DGCat.{0}} [Stable A] {U : Price A.triCat}

/-- Negative degree across images, for pairs in a common heart. -/
lemma Shaft.vanish {f g : C → A.triCat} (r : Shaft P U f 0) (s : Shaft P U g d) (l : d ≤ 0)
    {X Y p} (x : P.Ioc p (p+1) X) (y : P.Ioc p (p+1) Y) :
    Subsingleton ((A.hom (f X) (g Y)).H (-1)) := by
  have a := (U.low_shift_int (-1)).mpr (s.lowShift y.2)
  have b : U.Low p _ := U.low_mono a (by push_cast; linarith)
  have k := U.orth (r.high x.1) b
  exact ⟨fun _ _ => (DGCat.Shift.targetTri ..).injective ((k _).trans (k _).symm)⟩

end OAI.NumberTheory.Langlands.Fock
