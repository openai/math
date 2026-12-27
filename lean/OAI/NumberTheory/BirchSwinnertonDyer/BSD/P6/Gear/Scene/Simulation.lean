module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Scene
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Scene.Impl.SimulationImpl

/-!
# Simulation of gear in different scenes

A move between short systems extends to long systems in any scenes
by uniqueness of extensions. Thus intertwinement and persistence
are preserved. For persistence, we must ensure no new long stars
are added on the old axes.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSD.P3.Stars BSD.SharedCat

namespace BSD.P6.Gear.Scene

variable {I G : Type} [LinearOrder I] [Group G]
  {p q : Aster I G → Prop} {d d' : Base I G}
  {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D]
  [FDel C] [HasFastSums C]
  {X : Subtype p ⥤ C} (s : Scene d X)
  {Y : Subtype q ⥤ D} {h : p ≤ q} {F : C ⥤ D}

omit [LinearOrder I] [HasFastSums C] in
lemma factors (v : Move h F X Y) (le : d.Valid ≤ q) (hy : Subdivision Y)
    (U : FKar C ⥤ D) [U.Additive] (η : FKar.of C ⋙ U ≅ F) :
    s.Factors v le := by
  exact Impl.factors s v le hy U η

/-- The new scene has at least the old axes, with same palette. -/
structure Enlarge (d d' : Base I G) : Prop where
  axes : d.axes ⊆ d'.axes
  palette : d.palette = d'.palette

omit [LinearOrder I] [Group G] in
lemma Enlarge.refl (d : Base I G) : Enlarge d d := ⟨le_rfl,rfl⟩

omit [LinearOrder I] [Group G] in
lemma Enlarge.long (e : Enlarge d d') : d.Valid ≤ d'.Valid :=
  fun _ ⟨h,h'⟩ => ⟨h.trans e.axes, by rwa [← e.palette]⟩

omit [LinearOrder I] [Group G] in
lemma Enlarge.short (e : Enlarge d d') (ℓ) : d.Short ℓ ≤ d'.Short ℓ :=
  fun _ ⟨h,h'⟩ => ⟨e.long _ h, h'⟩

variable [FDel D] (t : Scene d' Y) [F.Additive] [PreservesDel F]
  (v : Move h F X Y)


omit [LinearOrder I] [HasFastSums C] in
lemma factors_trans (e : Enlarge d d') :
    s.Factors (v.trans t.step) e.long := by
  refine s.factors _ e.long t.placid.toSubdivision (FKar.map F) ?_
  have h (X) : (FKar.of C ⋙ FKar.map F).obj X = (F ⋙ FKar.of D).obj X :=
    FKar.ext rfl (by change F.map (𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _; rw [F.map_id])
  refine NatIso.ofComponents (fun X => eqToIso (h X)) ?_
  intro X Y f
  apply FKar.hom_ext
  change FKar.Hom.f (_ ≫ eqToHom (h Y)) = FKar.Hom.f (eqToHom (h X) ≫ _)
  rw [FKar.comp_f, FKar.comp_f,FKar.eqToHom_f,FKar.eqToHom_f]
  change F.map f ≫ F.map (𝟙 _) ≫ 𝟙 _ = (F.map (𝟙 _) ≫ 𝟙 _) ≫ F.map f
  simp


variable [HasFastSums D] {s} {k : ℤ} {A B : Sample p} {K L : CochainComplex C ℤ}
  {a : Gear X A K} {b : Gear X B L} {f : PMor k K L}

lemma Fits.map (e : Enlarge d d') (hf : s.Fits a b f) :
    t.Fits (v.push a) (v.push b) (f.map F) := by
  have h := hf.escape (s.factors_trans t v e)
  rw [Gear.Fits, Move.trans_arrow] at h
  exact h

lemma Local.map (e : Enlarge d d') (hf : s.Local a b f) :
    t.Local (v.push a) (v.push b) (f.map F) := by
  have h := hf.escape (s.factors_trans t v e)
  rw [Gear.Local, Move.trans_arrow] at h
  exact h

lemma Stays.map (e : Enlarge d d') (hf : s.Stays a b f) :
    t.Stays (v.push a) (v.push b) (f.map F) := by
  have h := hf.escape (s.factors_trans t v e)
    (fun _ hz sub => ⟨Set.Subset.trans sub (s.up B).axes, by rw [e.palette]; exact hz.2⟩)
  rw [Gear.Stays, Move.trans_arrow] at h
  exact h

end BSD.P6.Gear.Scene

end OAI.NumberTheory.BirchSwinnertonDyer
