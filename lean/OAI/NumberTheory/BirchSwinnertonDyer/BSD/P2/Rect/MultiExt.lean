module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Lines
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.MultiProof.MultiProof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MultiArc

/-!
Extension from sections to arcs on finitely many axes,
strictly unique with specified calibrations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory


variable {P W : Type*}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W]
  {o : I → W} {z : ∀ i, Zoom P (o i)}
  {V V' : Net (I → P) C} {F G : Net (I → Arc P) C}
variable [Preadditive C] [Finite I] [Flexible P]

namespace BoxLaw

theorem exists_arced (h : BoxLaw o V) (z : ∀ i, Zoom P (o i)) :
    ∃ F, ArcLaw o F ∧ CalLaw z F ∧ secsNet F = V :=
  MultiProof.exists_arced h z

variable (h : BoxLaw o V) (z : ∀ i, Zoom P (o i))

def prolong : Net (I → Arc P) C :=
  (h.exists_arced z).choose.resetObj (fun x => V.obj (reps z x)) fun x =>
    ((h.exists_arced z).choose_spec.2.1.obj_rep x).trans
      (Functor.congr_obj (h.exists_arced z).choose_spec.2.2 (reps z x))

theorem prolong_obj (x : I → Arc P) : (h.prolong z).obj x = V.obj (reps z x) := rfl

theorem prolong_arc : ArcLaw o (h.prolong z) := by
  rw [prolong, Functor.resetObj_eq]
  exact (h.exists_arced z).choose_spec.1

theorem prolong_cal : CalLaw z (h.prolong z) := by
  rw [prolong, Functor.resetObj_eq]
  exact (h.exists_arced z).choose_spec.2.1

theorem prolong_secs : secsNet (h.prolong z) = V := by
  rw [prolong, Functor.resetObj_eq]
  exact (h.exists_arced z).choose_spec.2.2

theorem prolong_go {a b} (k : a ≤ b) :
    (h.prolong z).go (sections_mono k) = V.go k := by
  have e : (h.prolong z).go (sections_mono k) ≫ 𝟙 _ = 𝟙 _ ≫ V.go k :=
    Functor.congr_go (h.prolong_secs z) k
  rw [Category.comp_id, Category.id_comp] at e
  exact e

end BoxLaw

namespace ArcLaw
variable {o' : I → W}

theorem secsNat_bij (f : ArcLaw o F) (g : ArcLaw o' G) :
    Function.Bijective (secsNat (V := F) (V' := G)) :=
  f.secsNat_bijective g

variable (f : ArcLaw o F) (g : ArcLaw o' G)

include f g in
theorem nat_ext {α β : F ⟶ G}
    (e : ∀ a, α.app (sections a) = β.app (sections a)) : α = β :=
  (f.secsNat_bij g).injective (NatTrans.ext (funext e))

def liftNat (α : secsNet F ⟶ secsNet G) : F ⟶ G :=
  ((f.secsNat_bij g).surjective α).choose

theorem secs_liftNat (α : secsNet F ⟶ secsNet G) : secsNat (f.liftNat g α) = α :=
  ((f.secsNat_bij g).surjective α).choose_spec

theorem liftNat_app (α : secsNet F ⟶ secsNet G) (a) :
    (f.liftNat g α).app (sections a) = α.app a := NatTrans.congr_app (f.secs_liftNat g α) _

def liftIso (e : secsNet F ≅ secsNet G) : F ≅ G where
  hom := f.liftNat g e.hom
  inv := g.liftNat f e.inv
  hom_inv_id := f.nat_ext f fun a => by
    rw [NatTrans.comp_app,liftNat_app,liftNat_app]; exact e.hom_inv_id_app a
  inv_hom_id := g.nat_ext g fun a => by
    rw [NatTrans.comp_app,liftNat_app,liftNat_app]; exact e.inv_hom_id_app a

/-- Uniqueness of calibrated extensions. -/
theorem unique (f : ArcLaw o F) (g : ArcLaw o G)
    (cf : CalLaw z F) (cg : CalLaw z G)
    (e : secsNet F = secsNet G) : F = G := by
  let α := f.liftNat g (eqToHom e)
  have s (x) : Same (α.app x) (𝟙 (F.obj x)) := by
    apply Same.cast_obs (T := F.obj (sections (reps z x)))
    refine (cf.natural cg g α x).trans ?_
    dsimp only [α]
    rw [liftNat_app,eqToHom_app]
    exact .cast_id _
  let ho (x) := (s x).tgt.symm
  have w (x) : α.app x = eqToHom (ho x) := by simpa using (s x).conj
  exact Functor.eq_of_go ho fun _ => by rw [← w,← w,α.go_naturality]

end ArcLaw

namespace BoxLaw
variable {o' : I → W} (h : BoxLaw o V) (h' : BoxLaw o' V')
  (z : ∀ i, Zoom P (o i)) (z' : ∀ i, Zoom P (o' i))

def prolongNat (α : V ⟶ V') : h.prolong z ⟶ h'.prolong z' :=
  (h.prolong_arc z).liftNat (h'.prolong_arc z')
    (eqToHom (h.prolong_secs z) ≫ α ≫ eqToHom (h'.prolong_secs z').symm)

theorem prolongNat_sections (α : V ⟶ V') (a : I → P) :
    (h.prolongNat h' z z' α).app (sections a) = α.app a := by
  unfold prolongNat
  refine (ArcLaw.liftNat_app ..).trans ?_
  simp only [NatTrans.comp_app,eqToHom_app]
  exact (Category.id_comp _).trans (Category.comp_id _)

theorem prolongNat_id : h.prolongNat h z z (𝟙 V) = 𝟙 _ :=
  (h.prolong_arc z).nat_ext (h.prolong_arc z) (h.prolongNat_sections h z z (𝟙 V))

theorem prolongNat_comp {o''} {V'' : Net (I → P) C} (h'' : BoxLaw o'' V'')
    (z'' : ∀ i, Zoom P (o'' i))
    (α : V ⟶ V') (β : V' ⟶ V'') :
    h.prolongNat h'' z z'' (α ≫ β) = h.prolongNat h' z z' α ≫ h'.prolongNat h'' z' z'' β :=
  (h.prolong_arc z).nat_ext (h''.prolong_arc z'') fun a => by
    rw [NatTrans.comp_app,prolongNat_sections,prolongNat_sections,prolongNat_sections]
    rfl
end BoxLaw

/-- Curried family extension. -/
def prolongFamily {S : Type*} [Category* S] {o : S → I → W}
    (V : S ⥤ Net (I → P) C)
    (h : ∀ s, BoxLaw (o s) (V.obj s)) (z : ∀ s i, Zoom P (o s i)) :
    S ⥤ Net (I → Arc P) C where
  obj s := (h s).prolong (z s)
  map f := (h _).prolongNat (h _) _ _ (V.map f)
  map_id _ := by rw [V.map_id, BoxLaw.prolongNat_id]
  map_comp _ _ := by rw [V.map_comp]; exact BoxLaw.prolongNat_comp ..

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
