import OAI.CategoryTheory.DG.ActionOnCohomology
import OAI.CategoryTheory.DG.DGCat.QuasiEquivalence
import OAI.CategoryTheory.DG.DGModule.Cofibrations
import OAI.CategoryTheory.DG.GrassmannH.HomogeneousMaps
import OAI.CategoryTheory.DG.QuantumShift

/-!
Marked cohomology classes in a representation pull back along a functor and shift with the grading.
-/

namespace OAI.CategoryTheory.BigradedDG.MarkedRepresentation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG

structure MarkedFamily {A : DG.DGCat} {I : Type} (x : I → A.Obj) where
  carrier : DGModule A
  pt : ∀ i, GrassmannH (carrier.C (x i))

namespace MarkedFamily

variable {A B : DG.DGCat} {I : Type} {x : I → A.Obj}

/-- Same marked module. -/
def Same (X Y : MarkedFamily x) : Prop :=
  ∃ e : Ho.of X.carrier ≅ Ho.of Y.carrier, ∀ i,
    DerivedHom.mapModuleH e.hom (X.pt i) = Y.pt i

variable {X Y Z : MarkedFamily x}

@[refl]
lemma Same.refl (X : MarkedFamily x) : X.Same X :=
  ⟨Iso.refl _, fun i => DerivedHom.mapModuleH_id (X.pt i)⟩

@[symm]
lemma Same.symm (s : X.Same Y) : Y.Same X := by
  obtain ⟨e, h⟩ := s
  exact ⟨e.symm, fun i => by
    rw [← h i, ← DerivedHom.mapModuleH_comp, Iso.symm_hom, e.hom_inv_id, DerivedHom.mapModuleH_id]⟩

lemma Same.trans (s : X.Same Y) (t : Y.Same Z) : X.Same Z :=
  let ⟨e, h⟩ := s
  let ⟨f, g⟩ := t
  ⟨e ≪≫ f, fun i => by rw [Iso.trans_hom, DerivedHom.mapModuleH_comp, h, g]⟩

instance : Trans (Same (x := x)) Same Same := ⟨Same.trans⟩

lemma via (f : X.carrier ⟶ Y.carrier) (hf : WeakEq f)
    (h : ∀ i, GrassmannH.arrow (f.app (x i)) (X.pt i) = Y.pt i) :
    X.Same Y :=
  ⟨hf.isoHo, fun i => (DerivedHom.mapModuleH_ho ..).trans (h i)⟩

def pull (f : A ⟶ B) (x : I → A.Obj)
    (X : MarkedFamily (f.obj ∘ x)) : MarkedFamily x :=
  ⟨DGModule.restrict f X.carrier, X.pt⟩

def shift (n : ℤ) (X : MarkedFamily x) : MarkedFamily x :=
  ⟨X.carrier.shiftQ n, fun i => GrassmannH.shift n (X.pt i)⟩

def representable (s : A ⟶ B) (b : B.Obj)
    (m : ∀ i, GrassmannHomH B b (s.obj (x i))) : MarkedFamily x :=
  ⟨DGModule.restrict s (DGModule.corep b), m⟩

def diagonal (p : A ⟶ B ⊗ DGCat.opp.obj B)
    (m : ∀ i, GrassmannHomH B (p.obj (x i)).2 (p.obj (x i)).1) : MarkedFamily x :=
  ⟨DGModule.restrict p (TotalKernel.diagonal B), m⟩

end MarkedFamily

end

end OAI.CategoryTheory.BigradedDG.MarkedRepresentation

/-! Marked zigzags and quantum shifts. -/

namespace OAI.CategoryTheory.BigradedDG.MarkedRepresentation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open OAI.Algebra.BigradedComplex BigradedDG

namespace MarkedFamily

variable {A : DG.DGCat} {I : Type} {x : I → A.Obj}
variable {X Y : MarkedFamily x}

theorem induct {motive : MarkedFamily x → MarkedFamily x → Prop} (h : X.Same Y)
    (via : ∀ {X Y : MarkedFamily x} (f : X.carrier ⟶ Y.carrier), WeakEq f →
      (∀ i, GrassmannH.arrow (f.app (x i)) (X.pt i) = Y.pt i) → motive X Y)
    (symm : ∀ {X Y}, motive X Y → motive Y X)
    (trans : ∀ {X Y Z}, motive X Y → motive Y Z → motive X Z) :
    motive X Y := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨M, p, N, f, q, hp, hq, e⟩ := cofibrationAxioms.zig d.hom
  have := hp.isIso
  have := hq.isIso
  have hf : WeakEq f := CofCategory.sat _ (by rw [← e]; infer_instance)
  choose s hs using fun i =>
    ((GrassmannH.arrow_bij (p.app (x i))).mpr (hp (x i))).surjective (X.pt i)
  obtain ⟨t, ht⟩ : ∃ t : ∀ i : I, GrassmannH (N.C (x i)),
      ∀ i, GrassmannH.arrow (q.app (x i)) (Y.pt i) = t i := ⟨(fun i => GrassmannH.arrow (q.app (x i)) (Y.pt i)), fun _ => rfl⟩
  have est (i : I) : GrassmannH.arrow (f.app (x i)) (s i) = t i := by
    rw [← DerivedHom.mapModuleH_ho, ← e, DerivedHom.mapModuleH_comp, DerivedHom.mapModuleH_ho p, hs,
        DerivedHom.mapModuleH_comp, hd, DerivedHom.mapModuleH_ho, ht]
  exact trans (Y := ⟨M, s⟩) (symm (via p hp hs)) (trans (Y := ⟨N, t⟩)
    (via f hf est) (symm (via q hq ht)))

lemma arrow_tilt (n : ℤ) {U V : Cochain} (f : U ⟶ V) (x : GrassmannH U) :
    GrassmannH.arrow (QDegree.shiftQMap rfl f) (GrassmannH.shift n x) =
      GrassmannH.shift n (GrassmannH.arrow f x) :=
  Grassmann.ext fun _ => rfl

theorem Same.shift (n : ℤ) (h : X.Same Y) : (X.shift n).Same (Y.shift n) := by
  refine induct (motive := fun U V => (U.shift n).Same (V.shift n)) h ?_ Same.symm Same.trans
  intro X Y f hf e
  refine via (DGModule.shiftQMap (s := n) rfl f) ((DGModule.weakEq_shiftQMap_iff rfl f).mpr hf)
    fun i => (arrow_tilt n (f.app (x i)) (X.pt i)).trans (congrArg (GrassmannH.shift n) (e i))

theorem shift_zero (X : MarkedFamily x) : X.Same (X.shift 0) := by
  refine via (DGModule.shiftQZero X.carrier).hom (WeakEq.iso _) fun i => Grassmann.ext fun s => ?_
  change mapH (X.carrier.C (x i)).id (Grassmann.coeff s (X.pt i)) = _
  rw [mapH_id]
  rfl

theorem shift_add (X : MarkedFamily x) {s t u : ℤ} (h : s+t = u) :
    ((X.shift t).shift s).Same (X.shift u) := by
  refine via (DGModule.shiftQAdd h X.carrier).hom (WeakEq.iso _) fun i => Grassmann.ext fun w => ?_
  change mapH (X.carrier.C (x i)).id (Grassmann.coeff w (X.pt i)) = _
  rw [mapH_id]
  rfl

theorem shift_move {s t : ℤ} (h : s+t = 0) (e : (X.shift t).Same Y) :
    (Y.shift s).Same X :=
  ((e.shift s).symm.trans (shift_add X h)).trans (shift_zero X).symm

end MarkedFamily

end

end OAI.CategoryTheory.BigradedDG.MarkedRepresentation

namespace OAI.CategoryTheory.BigradedDG.MarkedRepresentation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
open DG.DGCat

variable {A B C D : DG.DGCat} {I : Type} {x : I → A.Obj}

def send (f : B ⟶ C) {b b' : B.Obj} {c c' : C.Obj}
    (e : f.obj b = c) (e' : f.obj b' = c') :
    GrassmannHomH B b b' → GrassmannHomH C c c' :=
  GrassmannH.arrow (on f e e')

section
variable (f : B ⟶ C) (g : C ⟶ D) {b b' : B.Obj} {c c' : C.Obj} {d d' : D.Obj}

lemma send_id (m : GrassmannHomH B b b') : send (𝟙 B) rfl rfl m = m :=
  GrassmannH.arrow_id m

lemma send_comp (e : f.obj b = c) (e' : f.obj b' = c')
    (a : g.obj c = d) (a' : g.obj c' = d') (m : GrassmannHomH B b b') :
    send g a a' (send f e e' m) =
      send (f ≫ g) ((congrArg _ e).trans a) ((congrArg _ e').trans a') m := by
  rw [send, send, ← GrassmannH.arrow_comp, on_comp]; rfl

lemma send_congr {f f' : B ⟶ C} (h : f = f')
    (e : f.obj b = c) (e' : f.obj b' = c')
    (a : f'.obj b = c) (a' : f'.obj b' = c') (m : GrassmannHomH B b b') :
    send f e e' m = send f' a a' m := by cases h; rfl

def wire (e : b = b') : GrassmannHomH B b b' :=
  e ▸ GrassmannH.ident B b

lemma send_wire (e : f.obj b = c) (e' : f.obj b' = c') (h : b = b') :
    send f e e' (wire h) =
      wire (e.symm.trans ((congrArg _ h).trans e')) := by
  cases h; cases e; cases e'
  exact GrassmannH.via_ident ..

end

namespace MarkedFamily

theorem representable_ff {s : A ⟶ B} {t : A ⟶ C} {b : B.Obj} {c : C.Obj}
    (m : ∀ i, GrassmannHomH B b (s.obj (x i)))
    (n : ∀ i, GrassmannHomH C c (t.obj (x i)))
    (f : B ⟶ C) (hf : DGCat.QuasiFullyFaithful f) (e : s ≫ f = t) (eb : f.obj b = c)
    (h : ∀ i, send f eb (obj_congr e (x i)) (m i) = n i) :
    (representable s b m).Same (representable t c n) := by
  cases e; cases eb
  let k : DGModule.corep b ⟶ DGModule.restrict f (DGModule.corep (f.obj b)) :=
    ⟨fun a => f.map b a, fun _ _ => f.map_comp ..⟩
  exact via ((DGModule.pull s).map k) (fun _ => hf _ _) h

theorem diagonal_ff {s : A ⟶ B ⊗ opp.obj B} {t : A ⟶ C ⊗ opp.obj C}
    (m : ∀ i, GrassmannHomH B (s.obj (x i)).2 (s.obj (x i)).1)
    (n : ∀ i, GrassmannHomH C (t.obj (x i)).2 (t.obj (x i)).1)
    (f : B ⟶ C) (hf : DGCat.QuasiFullyFaithful f) (e : s ≫ (f ⊗ₘ opp.map f) = t)
    (h : ∀ i, send f (congrArg Prod.snd (obj_congr e (x i)))
      (congrArg Prod.fst (obj_congr e (x i))) (m i) = n i) :
    (diagonal s m).Same (diagonal t n) := by
  cases e
  exact via ((DGModule.pull s).map (TotalKernel.diag.map f).hom) (fun _ => hf _ _) h

def twist (s : A ⟶ B ⊗ opp.obj B)
    (m : ∀ i, (s.obj (x i)).2 = (s.obj (x i)).1) : MarkedFamily x :=
  diagonal s (fun i => wire (m i))

theorem twist_ff {s : A ⟶ B ⊗ opp.obj B} {t : A ⟶ C ⊗ opp.obj C}
    (m : ∀ i, (s.obj (x i)).2 = (s.obj (x i)).1)
    (n : ∀ i, (t.obj (x i)).2 = (t.obj (x i)).1)
    (f : B ⟶ C) (hf : DGCat.QuasiFullyFaithful f) (e : s ≫ (f ⊗ₘ opp.map f) = t) :
    (twist s m).Same (twist t n) :=
  diagonal_ff _ _ f hf e fun _ => send_wire ..

end MarkedFamily

end

end OAI.CategoryTheory.BigradedDG.MarkedRepresentation
