module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.CatCenter.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Inverted

/-!
# Invertibility and exchange with an exact denominator

In `exchange`, a short exact row and a right exact row share a middle
object. A scaled inverse for one cross-composite gives a scaled inverse
for the other with the same denominator.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.SharedCat.QSlot

variable {C : Type*} [Category* C] [Abelian C]

/-- Two rows with shared middle object, one short exact, one right exact.
A scaled projection onto one piece gives a scaled projection onto the other,
thus exchanging scaled inverse problems. -/
lemma exchange {P' P Q' Q X : C}
    {pi : P' ⟶ X} {pr : X ⟶ P} {qi : Q' ⟶ X} {qr : X ⟶ Q} {z : CatCenter C}
    (hp : ExactPair pi qr) [Epi qr] (hq : IsSES qi pr) (h : z.Invertible (pi ≫ pr)) :
    z.Invertible (qi ≫ qr) := by
  obtain ⟨s,l,r⟩ := h
  have := hq.mono
  let f := z.app X - pr ≫ s ≫ pi
  have k : f ≫ pr = 0 := by
    simp only [f, Preadditive.sub_comp, Category.assoc, r, z.naturality, sub_self]
  have j : pi ≫ hq.lift f k = 0 := by
    rw [← cancel_mono qi, Category.assoc, hq.lift_f, zero_comp]
    unfold f
    rw [Preadditive.comp_sub, ← Category.assoc, ← Category.assoc, l, z.naturality, sub_self]
  refine ⟨hp.desc _ j, ?_, ?_⟩
  · rw [Category.assoc, hp.g_desc, ← cancel_mono qi, Category.assoc, hq.lift_f]
    simp [f, Preadditive.comp_sub, hq.zero_assoc, z.naturality]
  · rw [← cancel_epi qr, hp.g_desc_assoc, hq.lift_f_assoc]
    simp [f, Preadditive.sub_comp, hp.zero, z.naturality]

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {F G : T ⥤ C} {p q : Cut T}
open scoped Cut

private lemma row {r : Cut T} (e : r = p + q) :
    ∃ i : Sat.translateBack q.val ⋙ QSlot F [p] ⟶ QSlot F [r],
      ExactPair i (shrink F (show q ≤ r by rw [e]; exact le_add_self)) ∧
      i ≫ shrink F (show p ≤ r by rw [e]; exact self_le_add_right _ _) =
        increase (QSlot F [p]) q := by
  subst r
  exact ⟨_, exact_tail_shrink .., tail_shrink ..⟩

/-- If p regular on F, any scale inverting q on F/p
inverts p on F/q as well. -/
lemma scaled_exchange {z : CatCenter (T ⥤ C)} (hp : Reg F p)
    (h : z.Invertible (increase (QSlot F [p]) q)) :
    z.Invertible (increase (QSlot F [q]) p) := by
  obtain ⟨_,ex,e⟩ := row (F := F) (add_comm q p)
  rw [← e] at h
  rw [← tail_shrink]
  exact exchange ex (hp.ses_tail_shrink q) h

omit [Abelian C] in
lemma scaled_iso {z : CatCenter (T ⥤ C)} (i : F ≅ G)
    (h : z.Invertible (increase G p)) :
    z.Invertible (increase F p) := by
  let φ := (CategoryTheory.Functor.whiskeringLeft T T C).obj (Sat.translateBack p.val)
  let j : Sat.translateBack p.val ⋙ F ≅ Sat.translateBack p.val ⋙ G := φ.mapIso i
  have e : increase F p ≫ i.hom = j.hom ≫ increase G p :=
    NatTrans.ext <| funext fun _ => i.hom.naturality _
  have k := (h.iso_comp j.hom).comp_iso i.inv
  rwa [← e, Category.assoc, i.hom_inv_id, Category.comp_id] at k

variable {y z : CatCenter C}

private lemma back {f : F ⟶ G} (h : z.onDiagram.Invertible f) (q : Cut T) :
    z.onDiagram.Invertible (CategoryTheory.Functor.whiskerLeft (Sat.translateBack q.val) f) :=
  h.map (F := (CategoryTheory.Functor.whiskeringLeft T T C).obj _) fun _ => rfl

lemma scaled_crossing {f : Sat F G 0} {g : Sat G F p.val}
    (pair : f.InvertedBy g) (hf : z.onDiagram.Invertible f.nat)
    (hg : g.IsInvertible) :
    z.onDiagram.Invertible (increase F p) := by
  have e : CategoryTheory.Functor.whiskerLeft (Sat.translateBack p.val) f.nat ≫
      g.asNat' = increase F p := by
    ext x
    exact pair.left_app (add_zero _).le (sub_add_cancel ..).le
  rw [← e]
  have := Sat.IsInvertible.iff_asNat'.mp hg
  exact (back hf p).comp_iso _

lemma scaled_add
    (h : y.onDiagram.Invertible (increase F p))
    (k : z.onDiagram.Invertible (increase F q)) :
    (y * z).onDiagram.Invertible (increase F (p+q)) := by
  let e (x : T) : x - (p+q).val = x - q.val - p.val := by simp; abel
  let i : Sat.translateBack (p+q).val ⋙ F ≅
      Sat.translateBack q.val ⋙ Sat.translateBack p.val ⋙ F :=
    NatIso.ofComponents (fun x => F.mapIso (eqToIso (e x))) (by
      intro x y f
      change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
      rw [← F.map_comp, ← F.map_comp]
      rfl)
  have eq : increase F (p+q) = i.hom ≫
      CategoryTheory.Functor.whiskerLeft (Sat.translateBack q.val) (increase F p) ≫
      increase F q := by
    ext
    change F.map _ = F.map _ ≫ F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp]
    rfl
  rw [eq, map_mul]
  exact ((back h q).comp k).iso_comp _

lemma scaled_nsmul (h : z.onDiagram.Invertible (increase F p)) (n : ℕ) :
    (z^n).onDiagram.Invertible (increase F (n • p)) := by
  induction n with
  | zero =>
    rw [zero_nsmul]
    have : IsIso (increase F 0) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro x
      change IsIso (F.map (eqToHom (sub_zero x)))
      infer_instance
    exact .of_iso ..
  | succ n ih =>
    rw [succ_nsmul, pow_succ]
    exact scaled_add ih h

end BSD.SharedCat.QSlot

end OAI.NumberTheory.BirchSwinnertonDyer
