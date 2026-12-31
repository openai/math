module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Lodge.Sleeve
public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Pad
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Picture.Crop
import OAI.NumberTheory.Langlands.TriSum

/-! # Padding and excision of sleeves -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Lodge

open DG _root_.CategoryTheory Limits CategoryTheory.Langlands.Form

variable {C : TriCat.{0}} {G H : Graph} {X Y Z : C}

set_option backward.isDefEq.lazyProjDelta false


lemma padded {N : G.Rep C} {u : H.Map G} (p : N.Padded u) :
    Nonempty (Suit N (N.pre u)) := by
  obtain ⟨n,r,a,id,edge,_⟩ := p
  let piece x i : Sleeve (N.pre u) (N.obj x) :=
    ⟨.var (r x i),(a x).put i,(a x).get i⟩
  choose b whole src tgt using fun x => Sleeve.patches (piece x) (a x).total
  refine ⟨b,whole,fun x => src x _ _ fun i => tgt x _ _ fun j => ?_,
    fun {x y} e => src x _ _ fun i => tgt y _ _ fun j => ?_⟩
  · refine (Wedge.Picture.fraction_span (D := fun _ : Unit => C) (fun _ => 𝟭 _) (id x i j)).congr ?_
    intro _
    rw [Category.id_comp]
    rfl
  · exact Wedge.Picture.fraction_span (D := fun _ : Unit => C)
      (fun _ => 𝟭 _) (edge x y e i j)

namespace Sleeve

variable {M : H.Rep C} (a : Sleeve M X)

def reflect : X ⊞ a.item ⟶ X ⊞ a.item :=
  𝟙 _ - biprod.desc (𝟙 X) (-a.put) ≫ biprod.lift (𝟙 X) (-a.get)

lemma reflect_inl :
    biprod.inl ≫ a.reflect = a.get ≫ biprod.inr := by
  apply biprod.hom_ext <;> simp [reflect]

lemma reflect_fst :
    a.reflect ≫ biprod.fst = biprod.snd ≫ a.put := by
  apply biprod.hom_ext' <;> simp [reflect]

variable {a}

lemma Whole.reflect_sq (h : a.Whole) : a.reflect ≫ a.reflect = 𝟙 _ := by
  have dbl : biprod.lift (𝟙 X) (-a.get) ≫ biprod.desc (𝟙 X) (-a.put) = 𝟙 _ + 𝟙 _ := by
    rw [biprod.lift_desc]
    unfold Whole extent at h
    simp [h]
  unfold reflect
  rw [Preadditive.sub_comp, Preadditive.comp_sub (biprod.desc _ _ ≫ _),
    Category.comp_id,Category.assoc,← Category.assoc (biprod.lift ..) (biprod.desc ..),dbl]
  simp [item]

def Whole.clasp (h : a.Whole) : X ⊞ a.item ≅ X ⊞ a.item :=
  ⟨a.reflect,a.reflect,h.reflect_sq,h.reflect_sq⟩

variable {b : Sleeve M Y}

lemma Whole.exchange (h : a.Whole) (k : b.Whole) (f : X ⟶ Y) :
    biprod.map f 0 ≫ k.clasp.hom =
      h.clasp.hom ≫ biprod.map 0 (a.put ≫ f ≫ b.get) := by
  have z : biprod.map f (0 : a.item ⟶ b.item) =
      biprod.fst ≫ f ≫ biprod.inl := by
    apply biprod.hom_ext' <;> simp
  rw [z, ← cancel_epi h.clasp.inv, Iso.inv_hom_id_assoc]
  change a.reflect ≫ (_ ≫ _ ≫ _) ≫ b.reflect = _
  rw [Category.assoc,Category.assoc,reflect_inl,
    ← Category.assoc a.reflect,reflect_fst]
  apply biprod.hom_ext' <;> simp [item]

private lemma pair_cone {L P Q R : C} {f : X ⟶ Y} {g : P ⟶ Q}
    (h : IsCone f L) (k : IsCone g R) :
    IsCone (biprod.map f g) (L ⊞ R) := by
  obtain ⟨_,s⟩ := h
  obtain ⟨_,t⟩ := k
  exact ⟨_,s.biprod_map t⟩

def Script (M : H.Rep C) (X : C) := ∃ e : Ticket H, Nonempty (e.eval M ≅ X)

lemma script_pad {f : X ⟶ Y} (leg : a.Legible b f)
    (s : IsCone (a.put ≫ f ≫ b.get) Z) : Script M Z := by
  obtain ⟨x,y,e,g⟩ := Fraction.cloud (C := fun _ => C) leg (fun _ => s)
  let t : Ticket H := ⟨x,y,e⟩
  exact ⟨t,(t.cone M).iso (g ())⟩

/-- Exchange of cones modulo tickets. -/
lemma Whole.excise {f : X ⟶ Y} {L}
    (h : a.Whole) (k : b.Whole) (leg : a.Legible b f)
    (s : IsCone f Z) (t : IsCone (0 : X ⟶ Y) L) :
    ∃ P Q : C, Script M P ∧ Script M Q ∧ Nonempty (Z ⊞ P ≅ L ⊞ Q) := by
  obtain ⟨P,i⟩ := exists_cone (0 : a.item ⟶ b.item)
  obtain ⟨Q,j⟩ := exists_cone (a.put ≫ f ≫ b.get)
  refine ⟨P,Q, script_pad (a.blank b) ?_, script_pad leg j, ?_⟩
  · simpa using i
  · exact ((pair_cone s i).conj h.clasp k.clasp (h.exchange k f)).iso (pair_cone t j)

end Sleeve
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Lodge
