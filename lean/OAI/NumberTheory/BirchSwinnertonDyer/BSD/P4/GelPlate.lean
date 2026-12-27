module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GelLit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Gravel

/-!
# Exposure at a residual stage

Descend the gel in exactly the same way as the shift itself.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory Category Limits
open Local Gel Splice

namespace Splice.Retinue.Plays

variable {C : Type*} [Category* C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]
variable {p : Nat.Primes} {I : Type*} [Fintype I]
variable {X : I → C} {Y : C}
variable {A : ∀ i, Slot p (X i)} {B : Slot p Y} {r : Retinue X Y}

def exposure (h : r.Plays A B) (a : ∀ i, (A i).Exposure)
    (d : ∀ j, r.Desc fun i => (a i).e j) : B.Exposure where
  toDye := .joint r.u (fun i => (a i).toDye)
    (fun _ _ => r.ext_left)
    (fun j => r.act fun i => (a i).e j)
    (fun i j => (d j i).symm)
  commute j k := r.ext_left fun i => by
    change r.u i ≫ B.x k ≫ r.act (fun z => (a z).e j) =
      r.u i ≫ r.act (fun z => (a z).e j) ≫ B.x k
    rw [← assoc, ← h.sync,assoc, ← d j i, ← assoc,(a i).commute,assoc,h.sync, ← assoc,d j i,assoc]
  gain j k s t := (h.fits s t).move (h.fits _ _) (fun i => by
    rw [assoc,d j i, ← assoc,h.sync,assoc]
    rfl) (fun i => (a i).gain j k s t)
  loss j k s t := (h.fits _ _).move (h.fits s t) (fun i => by
    rw [← cancel_mono (B.x k),assoc,assoc,assoc,assoc,
      IsIso.inv_hom_id,comp_id, ← h.sync,IsIso.inv_hom_id_assoc,d j i]
    rfl) (fun i => (a i).loss j k s t)

end Splice.Retinue.Plays

namespace Basin
open P2 Shore Rope

variable (B : Basin) (D : Design) (Y : Primary) (n : ℤ)

/-- As in Brought.desc; that lemma does not need invertibility. -/
lemma ushered_desc {C : Type*} [Category* C] [Preadditive C]
    (F : Calm B.R ⥤ C) [F.Additive]
    {y : ∀ i : Center n, F.obj (B.spur D Y 0 i) ⟶ F.obj (B.spur D Y 0 i)}
    (hy : ∀ (i : Center n) (a : Petal) (j : ℕ) (h : a.Add (.cell n i) j),
      ∃ z : F.obj (B.skiff D Y a) ⟶ F.obj (B.skiff D Y a),
        z ≫ F.map (B.insertLeaf D Y h) = F.map (B.insertLeaf D Y h) ≫ y i) :
    ((B.squad D Y n).image F).Desc y := by
  apply Retinue.desc_diagonal
  · intro i j ne
    change F.map (B.give D Y i) ≫ F.map (B.take D Y j) = _
    rw [← F.map_comp, B.give_take_ne D Y ne, F.map_zero]
  · intro i
    change (F.map (B.give D Y i) ≫ F.map (B.take D Y i)) ≫ y i ≫ F.map (B.give D Y i) = _
    rw [← F.map_comp, give_take, weight, Wheel.map_weight]
    refine ((B.wheel D Y (.infinite ())).map F).weight_post _ (fun j hj => ?_)
    change F.map (B.insertLeaf D Y (Petal.add hj)) ≫ y i ≫ F.map (B.give D Y i) = _
    obtain ⟨z,e⟩ := hy i _ _ (Petal.add hj)
    erw [← assoc, ← e, assoc, ← F.map_comp, B.insert_give, F.map_zero, comp_zero]


namespace Gravel

variable {B} (g : B.Gravel) (p : Nat.Primes)

def spurExposure (β : ℝ) (i : Center n) :
    ((g.spur Y p D 0 i).slot β).Exposure :=
  ((g.seats _).lit Y p).exposure ((g.spur Y p D 0 i).buoyant.beach_shoal p) β

def hubExposure (β : ℝ) : ((g.hub Y p D n).slot β).Exposure :=
  (g.hub_plays Y p D n β).exposure (g.spurExposure D Y n p β) fun j =>
    B.ushered_desc D Y n (Calm.swollen _ p) (fun i _ _ h => by
      have e := B.graft D h
      exact ⟨lim.map (((g.sat e.le).lit Y p).e j), show lim.map _ ≫ lim.map _ = lim.map _ ≫ lim.map _ by
        rw [← lim.map_comp, ← lim.map_comp]
        exact congrArg lim.map ((g.sat e.le).lit_cArr Y p (g.seats _) e.le e.center.symm j)⟩)

end Gravel
end Basin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
