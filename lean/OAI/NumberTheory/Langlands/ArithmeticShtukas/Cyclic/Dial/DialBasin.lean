module

public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial.DialStrike
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial.DialCoords
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Plane.PlaneChart
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect
import OAI.NumberTheory.Langlands.AG.OpenImm.PerfectionOpenSlice
import OAI.NumberTheory.Langlands.AG.AffSpace.Geometry

/-!
# Transverse bays around fixed solutions of dial
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial
open _root_.CategoryTheory AG Space

open LatticeModifications Diag

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {θ : Equiv.Perm E} (d : Dial p k n E θ)

private lemma openLift {X Y : Space k} [PerfectLocal p X] [PerfectLocal p Y]
    [Zariski X] [Zariski Y] {U : Set Y.Pt} (ho : IsOpen U)
    (f : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p], X A → Y A)
    (fn : ∀ {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
      (g : A ⟶ B) (x : X A), f (X.map g x) = Y.map g (f x))
    (fi : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p], Function.Injective (f (A := A)))
    (fu : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (y : Y A),
      y ∈ Set.range f ↔ ∀ q, point y q ∈ U) :
    ∃ j : X ⟶ Y, OpenImm j ∧ ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A),
      j.app x = f x := by
  have l := openImm_onSet ho
  have := l.perfectLocal p
  have := l.relZariski.dom
  let g : X ⟶ (Y.onSet U).space :=
    PerfectLocal.lift p (fun x => ⟨f x, (fu _).mp ⟨x,rfl⟩⟩)
      (fun _ _ => Subtype.ext (fn ..))
  have e {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) : (g.app x).val = f x := by
    unfold g
    erw [PerfectLocal.lift_app]

  have iso : PerfectEquiv p g := by
    intro A _
    constructor
    · intro x y h
      exact fi A ((e _).symm.trans (h ▸ e _))
    · intro y
      obtain ⟨x,h⟩ := (fu y.val).mpr y.property
      exact ⟨x,Subtype.ext ((e x).trans h)⟩
  have := iso.isIso
  exact ⟨g ≫ _, (OpenImm.of_isIso _).comp l, fun x => e x⟩

variable [Finite E]

local instance cubicle_scheme {ι : Type} : IsScheme (cubicle k ι) := by
  let e : cubicle k ι ≅ AffSpace (pt k) ι := {
    hom := ⟨fun x => (⟨⟩,x), fun _ _ => rfl⟩
    inv := ⟨fun y => y.2, fun _ _ => rfl⟩
  }
  have : IsIso e.hom := ⟨e.inv,e.hom_inv_id,e.inv_hom_id⟩
  exact (OpenImm.of_isIso e.hom).scheme

local instance W_zar : Zariski d.W := by unfold W; infer_instance

attribute [local instance] perfectPt

local instance W_pl : PerfectLocal p d.W := by unfold W; infer_instance

open Plane

variable [Grass.API]
attribute [local instance] Grass.scheme

omit [Finite E] [Grass.API] in
private lemma office_nat (e : d.RingSet) {C D : CommAlgCat.{0} k}
    [PerfectRing C p] [PerfectRing D p] (f : C ⟶ D) (x : d.W C) :
    ofGrass.symm (d.coords (d.W.map f x) e) =
      (Grassmann k n _).map f (ofGrass.symm (d.coords x e)) := by
  apply ofGrass.injective
  rw [ofGrass_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply, d.coords_map]

private def office (e : d.RingSet) : d.W ⟶ Grassmann k n (n-d.r) :=
  PerfectLocal.lift p (fun x => ofGrass.symm (d.coords x e)) (d.office_nat e)

variable {C D : CommAlgCat.{0} k} [PerfectRing C p] [PerfectRing D p]

private lemma office_coords (x : d.W C) (e : d.RingSet) :
    ofGrass ((d.office e).app x) = d.coords x e := by
  rw [office, PerfectLocal.lift_app p _ (d.office_nat e), Equiv.apply_symm_apply]

variable (i : Pivot n (n-d.r))

private def hood : Set d.W.Pt :=
  ⋂ e, (ptMap (d.office e)) ⁻¹' chartOpen i

private lemma hood_open : IsOpen (d.hood i) :=
  isOpen_iInter_of_finite (fun _ => (isOpen_chartOpen i).preimage (continuous_ptMap _))

private lemma mem_hood (x : d.W C) :
    (∀ q, point x q ∈ d.hood i) ↔ ∀ e, d.coords x e ∈ Set.range (chart i) := by
  simp only [hood, Set.mem_iInter, Set.mem_preimage, ptMap_point,
    ← d.office_coords, mem_chart]
  exact forall_comm

private abbrev Seats := d.RingSet × Coords i

variable (a : d.RingSet → Coords i → k)

private lemma charted :
    ∃ j : Bay p k (d.Seats i) ⟶ d.W, OpenImm j ∧
      ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (z : Bay p k (d.Seats i) A) e,
      d.coords (j.app z) e = chart i (fun t => algebraMap k A (a e t) + coord p k z (e,t)) := by
  let X := Bay p k (d.Seats i)
  have pick (A : CommAlgCat.{0} k) (_ : PerfectRing A p) (z : X A) :=
    d.coords_surjective (C := A)
      (fun e => chart i (fun t => algebraMap k A (a e t) + coord p k z (e,t)))
  let f {A : CommAlgCat.{0} k} [PerfectRing A p] (z : X A) := (pick A inferInstance z).choose
  have hf {A : CommAlgCat.{0} k} [PerfectRing A p] (z : X A) e :
      d.coords (f z) e = chart i (fun t => algebraMap k A (a e t) + coord p k z (e,t)) :=
    congrFun (pick A inferInstance z).choose_spec e
  refine Exists.elim (openLift (p := p) (X := X) (d.hood_open i) f ?_ ?_ ?_)
    (fun j ⟨ho,hj⟩ => ⟨j,ho,fun z e => (congrArg (fun x => d.coords x e) (hj z)).trans (hf z e)⟩)
  · intro A B _ _ g z
    refine d.coords_injective (funext fun e => ?_)
    rw [hf, d.coords_map, hf, base_chart]
    refine congrArg _ (funext fun t => ?_)
    exact ((map_add g.hom _ _).trans (congrArg (· + _) (g.hom.commutes _))).symm
  · intro A _ x y h
    suffices coord p k x = coord p k y from (perfection.proj_bijective p).injective this
    funext ⟨e,t⟩
    have r := hf x e
    rw [h, hf] at r
    exact add_left_cancel (congrFun (chart_injective i r.symm) t)
  · intro A _ y
    rw [mem_hood]
    constructor
    · rintro ⟨z,rfl⟩ e; exact ⟨_,(hf z e).symm⟩
    · intro h
      choose b hb using h
      have surj : Function.Surjective (coord p k : X A → _) :=
        (perfection.proj_bijective p).surjective
      obtain ⟨z,hz⟩ := surj (fun (e,t) => b e t - algebraMap k A (a e t))
      refine ⟨z,d.coords_injective (funext fun e => ?_)⟩
      rw [hf, ← hb, hz]
      exact congrArg _ (funext fun t => add_sub_cancel _ _)

attribute [local instance] basePerfect

public theorem basin_all (y : pt k ⟶ d.axle) : d.Basin y := by
  obtain ⟨b,hb⟩ := chart_cover (d.axes y (cycleSet.base θ d.σ))
  have h : ∀ e, d.axes y e ∈ Set.range (chart b) :=
    cycleSet.propagate θ d.σ hb (fun e he _ => by
      obtain ⟨c,hc⟩ := he
      rw [show cycleSet.step θ d.σ = d.next from rfl, d.axes_next, ← hc, base_chart]
      exact ⟨_,rfl⟩)
  choose c hc using h
  obtain ⟨j,ho,hj⟩ := d.charted b c
  let s : d.Seats b → d.Seats b := fun (e,t) => (d.next.symm e,t)
  refine ⟨d.Seats b, inferInstance, s, j, ho,
    PerfectLocal.hom_ext p (fun A _ z => d.coords_injective (funext fun e => ?_)),
    ground.injective (d.coords_injective (funext fun e => ?_))⟩
  · have w := d.axes_next y (d.next.symm e)
    rw [Equiv.apply_symm_apply, ← hc, ← hc, base_chart] at w
    rw [comp_app, d.coords_spin, comp_app, hj, hj, base_chart]
    refine congrArg _ (funext fun t => ?_)
    have zc : c e t = c (d.next.symm e) t ^ p := congrFun (chart_injective _ w) t
    rw [coord_surge, map_add, zc, map_pow]; rfl
  · change d.axes y e = d.coords (j.app ((origin p k _).app (A := baseAlg k) ⟨⟩)) e
    rw [hj]
    exact (hc e).symm.trans (congrArg _ (funext fun _ => (add_zero _).symm))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Dial
