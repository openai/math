module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro.Quilt.Breeze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro.Quilt.Climb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro.Perturb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TwoUnits

/-!
# Perturbation with rowwise contraction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro

open CategoryTheory Category Limits Preadditive HomologicalComplex
open SharedCat Mix

variable {I : Type} [LinearOrder I] {J : Finset I}
variable {C : Type*} [Category* C] [Preadditive C]
variable {M : Mix J J ⥤ C} {d : ℤ}

namespace Quilt

variable [FDel C]

/-- Row contractions through one below top. -/
structure Brake (Q : Quilt M d) where
  row (a) (i j : ℤ) : (Q.R a).X i ⟶ (Q.R a).X j
  fast a i j : Del 0 (row a i j)
  eq a i : i - d < J.card →
    row a i (i-1) ≫ (Q.R a).d (i-1) i + (Q.R a).d i (i+1) ≫ row a (i+1) i = 𝟙 _

namespace Brake

variable {Q : Quilt M d} (P : Q.Brake)
variable {r B : ℝ} (w : Q.Breeze r B)

def h (i j) := (Q.p i).diag (Q.p j) (fun a => P.row a i j)

def N (f : ∀ i j, Q.X i ⟶ Q.X j) (i) :=
  P.h i (i-1) ≫ f (i-1) i + f i (i+1) ≫ P.h (i+1) i

lemma h_climbs (i j) : Q.Climbs 0 (P.h i j) := Q.climbs_diag _

include w in
lemma h_fast (i j) : Del 0 (P.h i j) := w.diag _ (fun a => P.fast a i j)

lemma n0 (i) (hi : i - d < J.card) : P.N Q.d0 i = 𝟙 _ := by
  refine (Q.p i).ι_ext fun a => ?_
  rw [N, comp_add, comp_id]
  simp only [h, d0, Parts.ι_diag_assoc, Parts.ι_diag]
  rw [← assoc, ← assoc, ← add_comp, P.eq a i hi, id_comp]

variable [HasFiniteBiproducts C]

lemma nil (i) : End.of (P.N Q.d1 i) ^ J.card = 0 := by
  have ht : Q.Climbs 1 (Q.d1 (i-1) i) := by
    have := Q.climbs_d1 (i-1)
    rw [sub_add_cancel] at this
    exact this
  exact (((P.h_climbs i _).comp ht).add ((Q.climbs_d1 i).comp (P.h_climbs _ i))).nil

/-- On the actual equalizer complex: `dh+hd`. -/
def spin : Q.loop ⟶ Q.loop := Homotopy.nullHomotopicMap' (fun i j _ => P.h i j)

lemma spin_f (i) : P.spin.f i = P.N Q.δ i := by
  rw [spin, Homotopy.nullHomotopicMap'_f
    (show i-1+1=i by omega) (show i+1=i+1 by rfl), add_comm]
  rfl

lemma weak (i) : WeakNullAt P.spin i :=
  ⟨P.h i (i-1), P.h (i+1) i, P.spin_f i⟩

lemma eq_low (i) (hi : i - d < J.card) :
    P.spin.f i = 𝟙 _ + P.N Q.d1 i + P.N Q.d2 i := by
  rw [P.spin_f, ← P.n0 i hi]
  simp only [N, Q.decomp, comp_add, add_comp]
  abel

include w

omit [HasFiniteBiproducts C] in
lemma delay {v : ℝ} {f : ∀ i j, Q.X i ⟶ Q.X j}
    (hf : ∀ i, Del v (f i (i+1))) (i) : Del v (P.N f i) := by
  have := hf (i-1)
  rw [sub_add_cancel] at this
  exact ((P.h_fast w i _).zero_comp this).add ((hf i).comp_zero (P.h_fast w _ i))

variable (hr : 0 ≤ r) (pos : J.card * r < B)
variable {D : Type*} [Category* D] (F : C ⥤ D) (hf : Inverting F)
include P hr pos hf

lemma unit (i) (hi : i - d < J.card) : IsIso (F.map (P.spin.f i)) := by
  rw [P.eq_low i hi]
  exact perturb F hf _ _ _ hr (P.delay w w.del_d1 i) (P.nil i)
    (P.delay w w.del_d2 i) pos

/-- Exactness of the realized equalizer. -/
lemma absolute [Preadditive D] [F.Additive] (i) (hi : i - d < J.card) :
    AbsoluteExactAt ((F.mapHomologicalComplex _).obj Q.loop) i :=
  ((P.weak i).map F).prev_unit
    (P.unit w hr pos F hf (i-1) (by omega))
    (P.unit w hr pos F hf i hi)

end Brake

end Quilt

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro
