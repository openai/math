module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT

/-!
# Two-color decomposition, CRT projectors

Suppose the images of two increases give a direct sum,
and each projection admits a factorization (not necessarily unique)
through the corresponding increase.
This property is absolute (passes along any additive functor).

The resulting projector is central: automatic compatibility
for comparisons respecting images of both increases.

We in particular get these properties on the slot by the sum
of two cuts, if they satisfy ordinary CRT (no frames needed).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.SharedCat.QSlot

section
variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
variable {X Y Z : C}

/-- The images of f and g are complementary via e, with partial lifts.
Our orientation: projection **kills** f. -/
structure SplitsAlong (f : X ⟶ Z) (g : Y ⟶ Z) (e : Z ⟶ Z) : Prop where
  left : f ≫ e = 0
  right : g ≫ e = g
  via_right : ∃ u, u ≫ g = e
  via_left : ∃ v, v ≫ f = 𝟙 Z - e

namespace SplitsAlong
variable {f : X ⟶ Z} {g : Y ⟶ Z} {e : Z ⟶ Z} (h : SplitsAlong f g e)
include h

theorem ext {W} {s t : Z ⟶ W} (hl : f ≫ s = f ≫ t) (hr : g ≫ s = g ≫ t) : s = t := by
  obtain ⟨u,hu⟩ := h.via_right
  obtain ⟨v,hv⟩ := h.via_left
  have eq : 𝟙 Z = u ≫ g + v ≫ f := by rw [hu,hv,add_sub_cancel]
  rw [← Category.id_comp s, ← Category.id_comp t, eq]
  simp [Preadditive.add_comp,hl,hr]

theorem unique {e'} (hl : f ≫ e' = 0) (hr : g ≫ e' = g) : e = e' :=
  h.ext (h.left.trans hl.symm) (h.right.trans hr.symm)

theorem symm : SplitsAlong g f (𝟙 Z - e) where
  left := by rw [Preadditive.comp_sub, Category.comp_id, h.right, sub_self]
  right := by rw [Preadditive.comp_sub, Category.comp_id, h.left, sub_zero]
  via_right := h.via_left
  via_left := by rw [sub_sub_cancel]; exact h.via_right

theorem map (L : C ⥤ D) [L.Additive] : SplitsAlong (L.map f) (L.map g) (L.map e) where
  left := by rw [← L.map_comp,h.left,L.map_zero]
  right := by rw [← L.map_comp,h.right]
  via_right := by
    obtain ⟨u,hu⟩ := h.via_right
    exact ⟨L.map u, by rw [← L.map_comp,hu]⟩
  via_left := by
    obtain ⟨v,hv⟩ := h.via_left
    exact ⟨L.map v, by rw [← L.map_comp,hv,L.map_sub,L.map_id]⟩

theorem commute {X' Y' Z' : C} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {e' : Z' ⟶ Z'}
    (h' : SplitsAlong f' g' e') {s : Z ⟶ Z'}
    (hl : ∃ u, f ≫ s = u ≫ f') (hr : ∃ v, g ≫ s = v ≫ g') : e ≫ s = s ≫ e' := by
  apply h.ext
  · obtain ⟨u,hu⟩ := hl
    rw [← Category.assoc,h.left,zero_comp,← Category.assoc,hu,
      Category.assoc,h'.left,comp_zero]
  · obtain ⟨v,hv⟩ := hr
    rw [← Category.assoc,h.right,← Category.assoc,hv,Category.assoc,h'.right]

end SplitsAlong
end

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

/-- Absolutely splits along two cuts. -/
def Tint {C : Type*} [Category* C] [Preadditive C] (F : T ⥤ C) (p q : Cut T) : Prop :=
  ∀ d, ∃ e, SplitsAlong (inc F p d) (inc F q d) e

namespace Tint

section
variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
variable {F : T ⥤ C} {p q : Cut T} (h : Tint F p q)
include h

def proj : End F where
  app d := (h d).choose
  naturality d d' t := ((h d).choose_spec.commute (h d').choose_spec
    ⟨_, ((increase F p).naturality t).symm⟩ ⟨_, ((increase F q).naturality t).symm⟩).symm

theorem splits (d) : SplitsAlong (inc F p d) (inc F q d) (h.proj.app d) :=
  (h d).choose_spec

theorem post (L : C ⥤ D) [L.Additive] : Tint (F ⋙ L) p q :=
  fun d => ⟨_, (h.splits d).map L⟩

theorem left (d) : inc F p d ≫ h.proj.app d = 0 := (h.splits d).left

theorem right (d) : inc F q d ≫ h.proj.app d = inc F q d := (h.splits d).right

theorem unique (x : End F)
    (hl : ∀ d, inc F p d ≫ x.app d = 0)
    (hr : ∀ d, inc F q d ≫ x.app d = inc F q d) :
    h.proj = x :=
  NatTrans.ext (funext fun d => (h.splits d).unique (hl d) (hr d))

theorem proj_post (L : C ⥤ D) [L.Additive] :
    (h.post L).proj = Functor.whiskerRight h.proj L :=
  (h.post L).unique _ (fun d => ((h.splits d).map L).left) (fun d => ((h.splits d).map L).right)

theorem symm : Tint F q p := fun d => ⟨_, (h.splits d).symm⟩

theorem proj_symm : h.symm.proj = 1 - h.proj :=
  h.symm.unique _ (fun d => (h.splits d).symm.left) (fun d => (h.splits d).symm.right)

theorem central (x : End F) : Commute h.proj x :=
  NatTrans.ext (funext fun d => ((h.splits d).commute (h.splits d)
    ⟨_, x.naturality _⟩ ⟨_, x.naturality _⟩).symm)

variable {p' q' p'' q'' : Cut T}

omit h [Preadditive C] in
private theorem factor {a : Cut T} {c d : T} (f : c ⟶ d) (le : c ≤ d - a.val) :
    ∃ u, u ≫ inc F a d = F.map f :=
  ⟨F.map (homOfLE le), (F.map_comp ..).symm.trans (congrArg F.map (Subsingleton.elim ..))⟩

theorem right_of_le (ht : q ≤ q') (d) : inc F q' d ≫ h.proj.app d = inc F q' d := by
  obtain ⟨u,hu⟩ : ∃ u, u ≫ inc F q d = inc F q' d :=
    factor _ (sub_le_sub_left (show q.val ≤ q'.val from ht) d)
  rw [← hu, Category.assoc, h.right]

theorem proj_one (ht : q.val ≤ 0) : h.proj = 1 := by
  apply NatTrans.ext
  funext d
  obtain ⟨u,hu⟩ := factor (F := F) (a := q) (𝟙 d) (by simpa using ht)
  rw [F.map_id] at hu
  change _ = 𝟙 _
  rw [← Category.id_comp (h.proj.app d), ← hu, Category.assoc, h.right]

/-- Boolean meet via inequalities on complements alone. -/
theorem proj_mul (a : Tint F p' q') (b : Tint F p'' q'')
    (ha : q' ≤ q) (hb : q'' ≤ q) (hs : q ≤ q'' + q') :
    h.proj = a.proj * b.proj := by
  let x := a.proj * b.proj
  have hr (d) : inc F q d ≫ x.app d = inc F q d := by
    change _ ≫ b.proj.app d ≫ a.proj.app d = _
    rw [← Category.assoc, b.right_of_le hb, a.right_of_le ha]
  have via (d) : ∃ u, u ≫ inc F q d = x.app d := by
    obtain ⟨u,hu⟩ := (b.splits d).via_right
    obtain ⟨v,hv⟩ := (a.splits (d-q''.val)).via_right
    have ⟨w,hw⟩ : ∃ w, w ≫ inc F q d = inc F q' _ ≫ inc F q'' d := by
      unfold inc
      rw [← F.map_comp]
      exact factor _ (by rw [sub_sub]; exact sub_le_sub_left (show q.val ≤ q''.val + q'.val from hs) d)
    refine ⟨u ≫ v ≫ w, ?_⟩
    have eq : inc F q'' d ≫ a.proj.app d = _ := a.proj.naturality _
    change _ = b.proj.app d ≫ a.proj.app d
    rw [Category.assoc, Category.assoc, hw, ← Category.assoc v, hv, ← hu, Category.assoc, eq]
  -- x and h agree on right; images right => commute => equal
  apply NatTrans.ext
  funext d
  calc
    _ = h.proj.app d ≫ x.app d := by
      obtain ⟨u,hu⟩ := (h.splits d).via_right
      rw [← hu, Category.assoc, hr]
    _ = x.app d ≫ h.proj.app d := congrArg (fun f : End F => f.app d) (h.central x).eq.symm
    _ = x.app d := by
      obtain ⟨u,hu⟩ := via d
      rw [← hu, Category.assoc, h.right]
end

section
variable {C : Type*} [Category* C] [Preadditive C]
variable {F G H : T ⥤ C} {p q : Cut T}

private theorem kill {a : F ⟶ G} (b : G ⟶ F) (h : Killed G p) (d) :
    inc F p d ≫ (a ≫ b).app d = 0 := by
  have e : inc F p d ≫ a.app d = _ ≫ inc G p d := a.naturality _
  rw [NatTrans.comp_app,← Category.assoc, e, h d, comp_zero, zero_comp]

omit [Preadditive C] in
private theorem via {a : F ⟶ G} (b : G ⟶ F) (d) (h : IsIso (inc G q d)) :
    ∃ u, u ≫ inc F q d = (a ≫ b).app d := by
  refine ⟨a.app d ≫ inv (inc G q d) ≫ b.app _, ?_⟩
  have e : inc G q d ≫ b.app d = _ ≫ inc F q d := b.naturality _
  rw [Category.assoc, Category.assoc, ← e, IsIso.inv_hom_id_assoc, NatTrans.comp_app]

theorem of_sum (a : F ⟶ G) (b : G ⟶ F) (c : F ⟶ H) (e : H ⟶ F)
    (eq : a ≫ b + c ≫ e = 𝟙 F)
    (hG : Killed G p) (hH : Killed H q)
    (hg : ∀ d, IsIso (inc G q d)) (hh : ∀ d, IsIso (inc H p d)) :
    Tint F p q := by
  intro d
  have h : (a ≫ b).app d + (c ≫ e).app d = 𝟙 _ := congrArg (fun f => f.app d) eq
  refine ⟨(a ≫ b).app d, kill b hG d, ?_, via b _ (hg d), ?_⟩
  · simpa only [Preadditive.comp_add, kill e hH, add_zero, Category.comp_id]
      using congrArg (fun t => inc F q d ≫ t) h
  · rw [← h, add_sub_cancel_left]
    exact via e d (hh d)
end

section
variable {C : Type*} [Category* C] [Abelian C] {p q : Cut T}
open scoped Cut
attribute [local instance] Abelian.hasFiniteBiproducts

theorem slot (F : T ⥤ C)
    (hp : ∀ d, IsIso (inc (QSlot F [p]) q d))
    (hq : ∀ d, IsIso (inc (QSlot F [q]) p d)) :
    Tint (QSlot F [p+q]) p q := by
  let m := biprod.lift (shrink F (show p ≤ p+q from le_self_add)) (shrink F (show q ≤ p+q from le_add_self))
  have : IsIso m := isIso_shrink F ((NatTrans.isIso_iff_isIso_app _).mpr hp)
  refine of_sum (m ≫ biprod.fst) (biprod.inl ≫ inv m) (m ≫ biprod.snd)
    (biprod.inr ≫ inv m) ?_ ?_ ?_ hp hq
  · rw [Category.assoc,Category.assoc,← Preadditive.comp_add,← Category.assoc biprod.fst,
      ← Category.assoc biprod.snd, ← Preadditive.add_comp, biprod.total, Category.id_comp, IsIso.hom_inv_id]
  · exact killed F List.mem_cons_self
  · exact killed F List.mem_cons_self

end
end Tint
end BSD.SharedCat.QSlot

end OAI.NumberTheory.BirchSwinnertonDyer
