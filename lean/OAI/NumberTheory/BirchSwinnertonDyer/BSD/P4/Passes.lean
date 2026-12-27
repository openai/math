module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Moving.Tracks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Brume.Dew
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor.Rain

/-!
# Tools for descent to slots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4

open P3 P2 SharedCat _root_.CategoryTheory CategoryTheory Limits
open scoped SharedCat.Cut

namespace Across

open QSlot

variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] {r : T → T → Prop}
  {ps qs : List (Cut T)}

section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F : C ⥤ D} {X Y : T ⥤ C} {f : Across.One F X Y r}

/-- Motion respects slot kernels. -/
def Passes (f : Across.One F X Y r) (ps qs : List (Cut T)) : Prop :=
  ∀ x y (h : r x y) (p : Cut T), p ∈ ps →
    F.map (X.map (homOfLE (sub_le_self x p.2))) ≫ f.app x y h ≫ F.map ((π Y qs).app y) = 0

namespace Passes

variable [F.Additive] [∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F]

lemma exists_app (m : f.Passes ps qs) (x y) (h : r x y) :
    ∃ a, F.map ((π X ps).app x) ≫ a = f.app x y h ≫ F.map ((π Y qs).app y) :=
  (isQuotient_whiskerRight_π F X ps x).factors _ (m x y h)

variable (m : f.Passes ps qs)

def arrow (x y) (h : r x y) := (m.exists_app x y h).choose

@[reassoc]
lemma π_arrow (x y h) :
    F.map ((π X ps).app x) ≫ m.arrow x y h = f.app x y h ≫ F.map ((π Y qs).app y) :=
  (m.exists_app x y h).choose_spec

def slot : Across.One F (QSlot X ps) (QSlot Y qs) r where
  app := m.arrow
  naturality {x x' y y'} a b h h' := by
    have := epi_map_π_app F X ps x
    rw [← cancel_epi (F.map ((π X ps).app x)), ← F.map_comp_assoc,
      ← (π X ps).naturality,F.map_comp_assoc, π_arrow,π_arrow_assoc,
      f.naturality_assoc a b h h',← F.map_comp,(π Y qs).naturality,F.map_comp]

@[reassoc]
lemma π_slot (x y h) :
    F.map ((π X ps).app x) ≫ m.slot.app x y h = f.app x y h ≫ F.map ((π Y qs).app y) :=
  m.π_arrow x y h

lemma window_res (ps' qs') (hX hY) (x y) (h : Corners r ps' qs' x y) :
    F.map ((res X ps' ps hX).app x) ≫ m.slot.app x y h.top =
    (f.qslot ps' qs').app x y h ≫ F.map ((res Y qs' qs hY).app y) := by
  symm
  have := epi_map_π_app F X ps' x
  rw [← cancel_epi (F.map ((π X ps').app x)), π_qslot_assoc, ← F.map_comp, π_res_app,
    ← F.map_comp_assoc, π_res_app, π_slot]

end Passes

end

variable {I : Type}

section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F : C ⥤ D} [F.Additive] [PreservesFiniteColimits F]
  {X Y : Sh I T C} {f : Across.One (charts I F) X Y r}

@[reassoc]
lemma Passes.π_slot_Γ [HasLimitsOfShape (Chart I) C] [PreservesLimitsOfShape (Chart I) F]
    (m : f.Passes ps qs) (x y h) :
    F.map ((Γmap (π X ps)).app x) ≫ m.slot.Γ.app x y h =
      f.Γ.app x y h ≫ F.map ((Γmap (π Y qs)).app y) :=
  onSections_square F F _ _ _ _ (m.π_slot x y h)

end

open Patch

universe v
variable {P : Type*} [Category.{v} P] [Preadditive P]
  {C : Type*} [Category* C] [Abelian C]
  {F : C ⥤ Obj P}
  {X Y : Sh I T C} {f : Across.One (charts I F) X Y r}

variable {X' Y' : Sh I T C} {f' : Across.One (charts I F) X' Y' r}

omit [Abelian C] in
lemma peak_square (u : X ⟶ X') (v : Y ⟶ Y') {x y} (h : r x y)
    (e : ∀ j (a : TestAb P) z,
      testNat v (F ⋙ Obj.eval a) (f.peak (Obj.eval a) j h z) =
        f'.peak (Obj.eval a) j h (testNat u (F ⋙ Obj.eval a) z)) :
    (charts I F).map (u.app x) ≫ f'.app x y h =
      f.app x y h ≫ (charts I F).map (v.app y) := by
  ext j a z
  have w := e j a (testWrite X (F ⋙ Obj.eval a) x j z)
  rw [testNat_write,peak_write,peak_write,testNat_write] at w
  exact testWrite_injective _ _ _ _ w.symm

end Across
end BSD.P4

namespace BSD.P4.Moving

open _root_.CategoryTheory CategoryTheory P3 P2 SharedCat
open Bead (Spec)
open scoped _root_.Matrix

variable {p : Nat.Primes} {s : Spec} {V : Primary} {d : ℝ}
  {l : Module.Dual ℚ_[p] (V.dR p)}
  {u : V.obj.ι → Brume p}

private lemma rep_asc (h : Vapor.RepRow V s.lo s.hi 1 s.hi l u) (m : After s d) :
    Vapor.RepRow V s.lo s.hi 1 s.hi l (u ᵥ* Brume.asc p V s.hi d) := by
  have e : Vapor.row V s.lo s.hi 1 d l = Vapor.row V s.lo s.hi 1 s.hi l := by
    ext i j q k hk
    change ((Vapor.row V s.lo s.hi 1 d l).map (Vapor.eval q k hk)) i j =
      ((Vapor.row V s.lo s.hi 1 s.hi l).map (Vapor.eval q k hk)) i j
    have g := m.2.trans (add_le_add le_rfl (Rigid.Day.log_two p))
    rw [Vapor.eval_row_short _ m.1 g,Vapor.eval_row_short _ le_rfl (m.1.trans g)]
  intro j
  rw [← Vapor.row_asc _ le_rfl m.1,e]
  simp [Matrix.vecMul,dotProduct,Matrix.mul_apply,h _]

/-- The target row in the movement calculation pulls back along a
cutoff ascent to the desired row. -/
lemma asc_waft {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
    {S : Sense R p I} {i : I}
    {f : S.slot (.ins (.plus V) i s.hi) (cuts p i s) ⟶ S.slot (.ins (.plus V) i d) (cuts p i s)}
    (h : Vapor.RepRow V s.lo s.hi 1 s.hi l u) (m : After s d)
    (hf : S.Tints i f (Brume.asc p V s.hi d)) :
    f ≫ waft S i (.plus V) d s u = waft S i (.plus V) s.hi s u := by
  have hk : S.Killed (cuts p i s) (LegTwist.legCut i ((1 : ℕ) • Leg.strip s.lt.le)) := by
    rw [one_smul]
    exact fun _ => QSlot.killed _ (List.mem_singleton.mpr rfl)
  refine Eq.trans ?_ (Sense.waft_eq hk none (rep_asc h m) h)
  exact Sense.Tints.comp_waft (bg := none) (axes i (.plus V) d) _ u
    (f := f) (M := Brume.asc p V s.hi d) hf (axes i (.plus V) s.hi)

end BSD.P4.Moving

end OAI.NumberTheory.BirchSwinnertonDyer
