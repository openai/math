module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Upgrade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxPrimary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cohom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LeftExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Show.KSim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LeftH
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedTrunc

/-!
# Compact push: properties

Core comparison isomorphisms; `Upgrade` gives naturality in the input.
We do not need coherence of systems of isomorphisms.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits
namespace BSD.Moon.Box

variable {X Y Z W : Land} {f : X ⟶ Y} {p : Nat.Primes}

section

variable {A B C : Box X} {a : A ⟶ B} {b : B ⟶ C} {c : C ⟶ A}
  {i j k : ℤ}

theorem Exact.km (s : Exact a b) (da : Deg i a) (db : Deg j b) (f : X ⟶ Y) :
    Exact (km f a) (km f b) :=
  (s.lm da _).rm (db.lm _) _

theorem LES.km (s : LES a b c) (da : Deg i a) (db : Deg j b)
    (dc : Deg k c) (f : X ⟶ Y) :
    LES (km f a) (km f b) (km f c) :=
  (s.lm da db dc _).rm (da.lm _) (db.lm _) (dc.lm _) _

theorem Triangle.km (s : Triangle a b c) (f : X ⟶ Y) :
    Triangle (km f a) (km f b) (km f c) :=
  (s.lm _).rm _

theorem isZero_K (z : IsZero A) (f : X ⟶ Y) : IsZero (K! f A) :=
  isZero_R (isZero_left z _) _

theorem GE.K (h : A.GE i) (f : X ⟶ Y) : (K! f A).GE i := by
  exact (h.left _).R _

theorem Primary.K (h : Primary p A) (f : X ⟶ Y) : Primary p (K! f A) := by
  exact Show.good_rt _ (Show.good_lt _ h)

end

noncomputable def K_proper (v : Y.Inv p) (hf : Proper f) :
    Upgrade (Primary p) (K! f) (R f)
      (fun t => km f t) (fun t => rm f t) := by
  exact Classical.choice (Show.upgrade (Show.shr_proper v hf Show.good_self))

noncomputable def K_id (v : X.Inv p) :
    Upgrade (Primary p) (K! (𝟙 X)) (fun A => A)
      (fun t => km (𝟙 X) t) (fun t => t) := by
  exact Classical.choice (Show.upgrade (Show.shr_id v Show.good_self))

noncomputable def K_et (v : Y.Inv p) (hf : Et f) (hs : SepMap f) :
    Upgrade (Primary p) (K! f) (left hf)
      (fun t => km f t) (fun t => lm hf t) := by
  exact Classical.choice (Show.upgrade (Show.shr_et v hf hs Show.good_self))

noncomputable def K_comp {g : Y ⟶ Z} (v : Z.Inv p) (hg : Compact g) (hfg : Compact (f ≫ g)) :
    Upgrade (Primary p) (K! (f ≫ g)) (fun A => K! g (K! f A))
      (fun t => km (f ≫ g) t) (fun t => km g (km f t)) := by
  exact Classical.choice (Show.upgrade (Show.shr_comp v hg hfg Show.good_self))

noncomputable def K_bc {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z}
    (v : Y.Inv p) (hf : Compact f) (sq : PB a b f g) :
    Upgrade (Primary p) (fun A => pull g (K! f A)) (fun A => K! b (pull a A))
      (fun t => pb g (km f t)) (fun t => km b (pb a t)) := by
  exact Classical.choice (Show.upgrade (Show.shr_over v hf sq Show.good_self))

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
