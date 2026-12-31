module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Income
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Zoom

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Aperture.Moonbeam

/-!
# An earned Rose survives enlargement
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]
variable [Db.Law]

theorem Rose.across
    {ρ : Jacquard a M} {Ω : M} {ℓ : Qty} {R R' : Row M a.br.C.Obj}
    {B b : LotBatch a} {A A' : a.br.C.Obj} {s : Brine.Spot (value B) A}
    {u : R.src ⟶ A} {f : Tape a.bow.M B b}
    (h : Rose ρ Ω ℓ R s u f)
    (i : R ≅ R') (j : A ≅ A') (u' : R'.src ⟶ A')
    (e : u ≫ j.hom = i.hom.src ≫ u') :
    Rose ρ Ω ℓ R' (s.across j.hom) u' f := by
  refine ⟨h.1.across _, fun l => ?_⟩
  obtain ⟨g, ⟨p, hp, eq⟩, r, hr⟩ := h.2 l
  refine ⟨j.inv ≫ g, ⟨p, hp, ?_⟩, i.symm ≪≫ r, ?_⟩
  · change _ = (s.mark ≫ j.hom) ≫ _
    erw [Category.assoc, Iso.hom_inv_id_assoc]
    exact eq
  · change i.inv.src ≫ r.hom.src = _
    rw [← cancel_epi i.hom.src]
    have hj : i.hom.src ≫ i.inv.src = 𝟙 _ := (Row.srcIso i).hom_inv_id
    rw [← Category.assoc, hj, Category.id_comp, hr, ← Category.assoc i.hom.src,
      ← e, Category.assoc, Iso.hom_inv_id_assoc]

open Probe
variable {F : Face} {σ : Type} [Fintype σ] {d : σ → ℕ}
    {L N : Layout S} {k : Wind L N} {b : Aperture a.bow F d}
    {A : Dock a.bow F L} {D : Dock a.bow F N}

local notation "w" => (Winch.boost k : Winch a.bow F L N)

@[instance_reducible] def zoom
    (z : b.Zoom A D k 1) (t : Line ℚ d) :
    b.snapshot A 1 t ≅ ((w).send A D).h ⋙ b.snapshot D 1 t :=
  NatIso.ofComponents
    (fun X => isoV (isoV z.iso X) (corner d t.level))
    (by
      intro X Y f
      have e := atV_nat z.iso.hom f
      rw [DGCat.Obj.comp_h_map] at e
      have e' := congrArg (atV · (corner d t.level)) e
      rw [atV_comp, atV_comp] at e'
      exact e')

/-- Pupil computes directly through zoom and the line. -/
theorem pupil_zoom (z : b.Zoom A D k 1) (t : Line ℚ d)
    (v : a.bow.Cell F L) (e : b.Sees v.y t) :
    (b.pupil A 1 v t).across
      ((zoom z t).hom.app _ ≫
        (b.snapshot D 1 t).map ((w).line A D v.y v.X)) =
    b.pupil D 1 ⟨(w).word v.y, v.X⟩ t := by
  unfold Brine.Spot.across Aperture.pupil Brine.Spot.under
  dsimp only
  erw [Category.assoc]
  have g :
      (b.faceSpot A 1 v t).mark ≫
         (zoom z t).hom.app _ ≫
           (b.snapshot D 1 t).map ((w).line A D v.y v.X) =
      (b.faceSpot D 1 ⟨(w).word v.y, v.X⟩ t).mark :=
    z.ink v.y v.X t e
  erw [g]
  rfl

theorem magnify
    {ρ : Jacquard a M} {Ω : M} {ℓ : Qty} {q : Row M A.D.Obj}
    (tight : (w).Tight A D) (z : b.Zoom A D k 1) (t : Line ℚ d)
    (v : a.bow.Cell F L) (e : b.Sees v.y t) (i : q.src ⟶ A.cell v.y v.X)
    {B : LotBatch a}
    {f : Tape a.bow.M (b.box v.y v.X t) B}
    (h : Rose ρ Ω ℓ (q.map (b.snapshot A 1 t))
      (b.pupil A 1 v t) ((b.snapshot A 1 t).map i) f) :
    Rose ρ Ω ℓ ((q.map ((w).send A D).h).map (b.snapshot D 1 t))
      (b.pupil D 1 ⟨(w).word v.y, v.X⟩ t)
      ((b.snapshot D 1 t).map (((w).send A D).h.map i ≫ (w).line A D v.y v.X))
      f := by
  erw [← pupil_zoom z t v e]
  apply h.across (q.moveIso (zoom z t))
    ((zoom z t).app _ ≪≫ (b.snapshot D 1 t).mapIso (tight.grip _ _))
  change _ ≫ (zoom z t).hom.app _ ≫ _ = _
  erw [← Category.assoc, NatTrans.naturality, Category.assoc, Functor.map_comp]
  rfl

variable [SealLaw] [PrismLaw] [PricingAPI] [InkLaw]
  [Rollout.Tools] [WinchLaw] [S.Pulls] [a.U.CI]

theorem income_of_here
    {p : Lab.Stencil σ F}
    (c : Cup a.port a.recd F p d) (h : c.Good L)
    {ρ : Jacquard a M} {Ω : M} {ℓ : Qty}
    {q : Row M (a.dock F L).D.Obj}
    (v : a.bow.Cell F L) (i : q.src ⟶ (a.dock F L).cell v.y v.X)
    (t : Line ℚ d) {B : LotBatch a}
    (f : Tape a.bow.M (c.aperture.box v.y v.X t) B)
    (oy : (a.dock F L).Open) (oa : c.aperture.Opens (a.dock F L))
    (e : c.aperture.Sees v.y t)
    (here :
      let s := c.aperture.snapshot (a.dock F L) 1 t
      Rose ρ Ω ℓ (q.map s) (c.aperture.pupil (a.dock F L) 1 v t)
        (s.map i) f) :
    Income c h ρ Ω ℓ q v i t f where
  here := here
  there {N} j eq py pa := by
    have xt : (Winch.boost j).Tight (a.dock F L) (a.dock F N) :=
      (Winch.clear («w» := .boost j) oy py le_rfl pa oa).tight
    have m := InkLaw.good a.br
    obtain ⟨z⟩ := Aperture.exists_zoom eq xt (oa.inked_top m) (pa.inked_top m)
    exact magnify xt z _ _ e i here

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
