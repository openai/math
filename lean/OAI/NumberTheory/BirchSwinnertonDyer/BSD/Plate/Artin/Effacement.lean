module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.Dies
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Sheaf

/-!
# Sheaf effacement lemma

Over an erasing space, for a sheaf complex with finite locally
constant cohomology, any relative class dies after pullback to
a pointed finite cover.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin

open Sing Function

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {M : Type} [AddCommGroup M]

private abbrev toSingS (X : Type) [TopologicalSpace X] (M : Type) [AddCommGroup M] :
    (Co X M).Hom (CoSheaf X M).RΓ :=
  (CoSheaf X M).η.Γ.comp (CoSheaf.toΓ X M)

private lemma qi_singS (h : Nice X) : (toSingS X M).QI := by
  have := h.mt
  have f : (CoSheaf X M).Flabby := fun _ _ => CoSheaf.res_surjective _ M
  exact (flab f).comp (DG.Hom.qi_of_bijective _ (CoSheaf.toΓ_bijective X M))

private lemma ev_toSingS (x : X) (a : Co X M) :
    (CoSheaf X M).evR x (toSingS X M a) = CoSheaf.germ X M x a :=
  (CoSheaf X M).evR_η x _

/-- First kill in absolute cohomology with the singular sheaf:
lift a relative class to a singular class vanishing at x and erase. -/
private lemma abs_singS (h : Erases X) [Finite M]
    {x : X} {a} (ha : RelCycle ((CoSheaf X M).evR x) a) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (p : CMap Y X), IsFiniteCover p ∧ x ∈ Set.range p ∧
      (CoSheaf Y M).RΓ.Boundary ((CoSheaf.pull p M).RΓ a) := by
  obtain ⟨c,hc,e⟩ := ha.lift (CoSheaf.germ_surjective X M x) (Sheaf.evR_surjective _ _)
    (toSingS X M) (DG.id _) (ev_toSingS x) (qi_singS h.nice)
    (DG.Hom.qi_of_bijective _ bijective_id)
  obtain ⟨Y,_,p,hp,hx,d⟩ := h.kill x ((Co X M).cl c hc.1) (by
    rw [bAtPt_cl]; exact (CoSheaf.germ_eq_zero.mp hc.2).atPt)
  let q : CMap Y X := ⟨p,hp.continuous⟩
  rw [DG.Hom.H_cl,DG.cl_eq_zero] at d
  have g := (CoSheaf.pull q M).RΓ.boundary e.boundary
  rw [map_sub,toSingS,DG.Hom.comp_apply,Sheaf.Map.RΓ_η,CoSheaf.pull_toΓ] at g
  change (CoSheaf Y M).RΓ.Boundary
    ((CoSheaf.pull q M).RΓ a - toSingS Y M (pull hp.continuous M c)) at g
  exact ⟨Y,_,q,hp,hx,by simpa using g.add ((toSingS Y M).boundary d)⟩

variable (M)

private abbrev move (p : CMap Y X) (d) : (UnitSheaf X M d).Map p (UnitSheaf Y M d) :=
  Sheaf.constMap _ _ p (DG.id _)

private abbrev drop (d : ℤ) : (DG.single M d).Hom (DG.single M) (-d) :=
  DG.homOfSingle _ _ _ (AddMonoidHom.id M)
    (by rw [add_neg_cancel]; exact fun _ => DG.single_deg _) (fun _ => rfl)

private abbrev cmp (d) : (UnitSheaf X M d).Hom (CoSheaf X M) (-d) :=
  (CoSheaf.cnst X M).composeLeft (Sheaf.constMap _ _ (.id X) (drop M d))

private lemma cmp_qi (h : Nice X) (d) : (cmp (X := X) M d).RΓ.QI := by
  have := h.lc
  apply derives
  intro x
  exact (CoSheaf.cnst_qi M x).composeLeft ((drop M d).qi_of_bijective bijective_id)

private lemma ev_unit (x : X) (d) : Surjective ((UnitSheaf X M d).evR x).H := by
  intro b
  obtain ⟨c,hc,rfl⟩ := DG.exists_cl _ b
  have kz := (Sheaf.constSection X (DG.single M d) ⟨_,(DG.single_single M d).ge⟩).cycle hc
  exact ⟨_,(DG.Hom.H_cl _ _ ((UnitSheaf X M d).η.Γ.cycle kz)).trans
    (DG.cl_congr (Sheaf.evR_η _ x _))⟩

/-- Then for a shifted finite constant sheaf: compare absolute classes
via the shifted map to the singular sheaf. Recover relative death
as constant sections give stalk lifts. -/
private lemma unit (h : Erases X) [Finite M] (d) : DiesOut (UnitSheaf X M d) := by
  intro x a ha
  obtain ⟨Y,_,p,hp,⟨y,rfl⟩,e⟩ := abs_singS h
    (x := x) (a := (cmp M d).RΓ a) ⟨(cmp M d).RΓ.cycle ha.1,
      by rw [Sheaf.Map.evR_RΓ,ha.2,map_zero]⟩
  have eq :
      (cmp M d).RΓ ((move M p d).RΓ a) = (CoSheaf.pull p M).RΓ ((cmp M d).RΓ a) := by
    apply Sheaf.Map.RΓ_square
    exact fun y b => (CoSheaf.pull_cnst p y (drop M d b)).symm
  have c := ha.derive (move M p d)
  exact Dies.via ha hp (move M p d) (fun _ => DG.Hom.qi_of_bijective _ bijective_id)
    (RelBoundary.from_absolute (Sheaf.evR_surjective _ _) (ev_unit M y d) c.2
      ((cmp M d).RΓ.H_injective_iff.mp (cmp_qi M (h.nice.pull hp) d).1 _ c.1 (eq.symm ▸ e)))

variable {A : Sheaf X}

/-- Amplitude induction in the case of constant cohomology. -/
private lemma width (h : Erases X) {D : DG} [Finite D] {i d}
    (lo : D.GE i) (hA : PeakH A D d) (n : ℕ) (hn : d < i + n) :
    DiesOut A := by
  induction n generalizing X d with
  | zero => exact .acyclic (hA.acyclic lo (by omega))
  | succ n ih =>
    have := h.nice.lc
    obtain ⟨B,u,v,q,s,k⟩ := hA.step
    exact .qi u q (.ses (v.ses_ker s) (unit _ h d)
      (fun p hp => ih (h.pull hp) (k.pull p) (by omega)))

/-- Sheaf effacement lemma. -/
theorem effacement (h : Erases X) (hA : Habitable A) : DiesOut A := by
  have := h.nice.lc
  intro x a ha
  obtain ⟨Y,_,p,D,d,hp,⟨y,rfl⟩,_,k⟩ := hA.trivial x
  obtain ⟨i,_,lo,_⟩ := finite_bounds D
  exact .of_pull hp y (width (h.pull hp) lo k (d+1-i).toNat (by omega) y _ (ha.derive _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin
