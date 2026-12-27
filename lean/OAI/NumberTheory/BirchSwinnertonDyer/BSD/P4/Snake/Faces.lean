module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Fan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.TupleMap

/-!
# Positive faces

Face diagrams for positive systems. The strand from the tuple
is a section of the diagram.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι T C : Type*} [LinearOrder ι] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

variable {K L M : Finset ι} {i j k : ι} {F G : List (Edge ι)}

variable {s s' : Faces K}

lemma cover_ray (hi : i ∈ s.val) (lt : i < apex s) :
    S.Covers (rays s) [(i,apex s)] :=
  .mem (mem_rays.mpr ⟨mem_fringe.mpr ⟨hi,lt⟩, rfl⟩)

lemma Scene.Tri.cover (g : S.Tri K) (hi : i ∈ s.val) (hj : j ∈ s.val) (lt : i < j) :
    S.Covers (rays s) [(i,j)] := by
  rcases (le_apex hj).eq_or_lt with rfl|l
  · exact cover_ray hi lt
  exact .guard (g (s.property.1 hi) (s.property.1 hj) (apex_in _) lt l)
    (cover_ray hi (lt.trans l)) (cover_ray hj l)

lemma Scene.Tri.rays_mono (g : S.Tri K) (h : s ≤ s') :
    S.Covers (rays s') (rays s) := by
  rintro ⟨i,j⟩ he
  obtain ⟨hi, rfl⟩ := mem_rays.mp he
  obtain ⟨hi, lt⟩ := mem_fringe.mp hi
  exact (g.cover (h hi) (h (apex_mem s)) lt).ent

namespace PosSys
variable (X : PosSys S C K)

/-- Transport, including the identity case. -/
def hop (hi : i ∈ K) (hj : j ∈ K) (h : i ≤ j) (e : i < j → S.Covers F [(i,j)]) :
    (X.v hi).slot F ⟶ (X.v hj).slot F :=
  if lt : i < j then (X.t hi hj lt).ar F (e lt)
  else eqToHom (by obtain rfl := h.eq_of_not_lt lt; rfl)

section
variable (hi : i ∈ K) (hj : j ∈ K) (h : i ≤ j) (e : i < j → S.Covers F [(i,j)])

@[simp]
lemma hop_self (e : i < i → S.Covers F [(i,i)]) :
    X.hop hi hi le_rfl e = 𝟙 _ := by simp [hop]

lemma hop_lt (lt : i < j) :
    X.hop hi hj lt.le e = (X.t hi hj lt).ar F (e lt) := by simp [hop, lt]

@[reassoc]
lemma hop_res (g : S.Covers G F) :
    X.hop hi hj h e ≫ (X.v hj).res g =
      (X.v hi).res g ≫ X.hop hi hj h (fun l => g.trans (e l)) := by
  rcases h.eq_or_lt with rfl|lt
  · simp
  rw [hop_lt (lt := lt), hop_lt (lt := lt)]
  exact ((X.t ..).res _ g).symm

lemma hop_comp (hk : k ∈ K) (l : j ≤ k)
    (f : j < k → S.Covers F [(j,k)]) (g : i < k → S.Covers F [(i,k)]) :
    X.hop hi hj h e ≫ X.hop hj hk l f =
      X.hop hi hk (h.trans l) g := by
  rcases h.eq_or_lt with rfl|ij
  · simp
  rcases l.eq_or_lt with rfl|jk
  · simp
  rw [hop_lt (lt := ij), hop_lt (lt := jk), hop_lt (lt := ij.trans jk)]
  exact X.tri ..

@[reassoc]
lemma leg_hop :
    (X.leg hi).ar F .nil ≫ X.hop hi hj h e =
      (X.leg hj).ar F .nil := by
  rcases h.eq_or_lt with rfl|lt
  · simp
  rw [hop_lt (lt := lt), law]

end

/-- Positive face diagram. -/
def faces : Faces K ⥤ T ⥤ C where
  obj s := (X.v (apex_in s)).slot (rays s)
  map {s t} f := (X.v _).res (X.guard.rays_mono (leOfHom f)) ≫
    X.hop _ _ (apex_mono (leOfHom f)) (cover_ray ((leOfHom f) (apex_mem s)))
  map_id s := by simp
  map_comp f g := by
    rw [Category.assoc, hop_res_assoc, Bundle.res_trans_assoc]
    exact congrArg (_ ≫ ·) (X.hop_comp ..).symm

lemma faces_obj (s : Faces K) :
    X.faces.obj s = (X.v (apex_in s)).slot (rays s) := rfl

lemma faces_map (f : s ⟶ s') :
    X.faces.map f =
      (X.v (apex_in s)).res (X.guard.rays_mono (leOfHom f)) ≫
      X.hop _ (apex_in s') (apex_mono (leOfHom f))
        (cover_ray ((leOfHom f) (apex_mem s))) := rfl

lemma faces_sub (u : L ⊆ K) :
    (subfan u).functor ⋙ X.faces = (X.sub u).faces := rfl

/-- Strand to a face. -/
def strand (s : Faces K) : X.tuple.obj ⟶ X.faces.obj s :=
  (X.leg (apex_in s)).hom ≫ (X.v _).π (rays s)

@[reassoc]
lemma strand_map (f : s ⟶ s') :
    X.strand s ≫ X.faces.map f = X.strand s' := by
  unfold strand
  erw [faces_map, Category.assoc, Bundle.π_res_assoc,
    ← On.π_ar_assoc, leg_hop, On.π_ar]

lemma res_strand (u : L ⊆ K) (s : Faces L) :
    (X.res u).hom ≫ (X.sub u).strand s = X.strand (subfan u s) :=
  X.res_leg_hom_assoc u (apex_in s) _

namespace Hom

variable {X} {Y Z : PosSys S C K} (a : Hom [] X Y)

@[reassoc]
lemma hop_sq (hi : i ∈ K) (hj : j ∈ K) (h : i ≤ j) (e : i < j → S.Covers F [(i,j)]) :
    (a.v hi).ar F .nil ≫ Y.hop hi hj h e =
      X.hop hi hj h e ≫ (a.v hj).ar F .nil := by
  rcases h.eq_or_lt with rfl|lt
  · simp
  rw [hop_lt (lt := lt), hop_lt (lt := lt), sq]

def faces : X.faces ⟶ Y.faces where
  app s := (a.v (apex_in s)).ar (rays s) .nil
  naturality s t f := by
    erw [faces_map, faces_map, Category.assoc, ← hop_sq,
      (a.v (apex_in s)).res_assoc .nil]

lemma faces_app (s : Faces K) :
    a.faces.app s = (a.v (apex_in s)).ar (rays s) .nil := rfl

@[simp]
lemma faces_id : faces (X := X) id = 𝟙 X.faces := rfl

lemma faces_comp (b : Hom [] Y Z) :
    (a.comp b).faces = a.faces ≫ b.faces := rfl

lemma faces_sub (u : L ⊆ K) :
    Functor.whiskerLeft (subfan u).functor a.faces = (a.sub u).faces := rfl

@[reassoc]
lemma map_strand (s : Faces K) :
    (a.map .nil).hom ≫ Y.strand s =
      X.strand s ≫ a.faces.app s := by
  unfold strand
  erw [map_leg_hom_assoc, faces_app, Category.assoc, On.π_ar]

end Hom
end PosSys
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
