module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Pad
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.Change

/-!
# Transitions between pads

We pad both ends independently.
Write `X ⟦ᵖ p⟧` for the object p-padded (on the left).
Transitions: add a common pad, from the left.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable

open CategoryTheory CategoryTheory.Category MonoidalCategory
open Function

/-- Object padded by p. -/
scoped notation:max X:max " ⟦ᵖ " p "⟧" => L p ⊗ X

variable {X Y Z : Obj} {p q r u v s t w : Pad}

/-- Merge two successive pads on X. -/
def gather (a : Fuse r p u) (X : Obj) : (X ⟦ᵖ p⟧) ⟦ᵖ r⟧ ≅ X ⟦ᵖ u⟧ :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (merge a) X

lemma gather_hom (a : Fuse r p u) (X : Obj) :
    (gather a X).hom = (α_ _ _ _).inv ≫ (merge a).hom ▷ X := rfl

lemma gather_natural (a : Fuse r p u) (f : X ⟶ Y) :
    (gather a X).hom ≫ L u ◁ f = L r ◁ L p ◁ f ≫ (gather a Y).hom := by
  rw [gather_hom,gather_hom,assoc, ← exchange]
  simp only [tensor_whiskerLeft, assoc, Iso.inv_hom_id_assoc]

lemma gather_assoc (a : Fuse s p u) (b : Fuse r u w)
    (c : Fuse r s v) (d : Fuse v p w) (X : Obj) :
    whiskerLeftIso (L r) (gather a X) ≪≫ gather b X =
    gather c (X ⟦ᵖ p⟧) ≪≫ gather d X := by
  ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, gather_hom, whiskerLeft_comp,
    assoc, whiskerRight_tensor, Iso.hom_inv_id_assoc]
  conv_rhs =>
    rw [← comp_whiskerRight,merge_assoc c a d b]
  simp

/-- Transition: pad on left. -/
def up (a : Fuse r p u) (b : Fuse r q v) :
    (X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) →+ (X ⟦ᵖ u⟧ ⟶ Y ⟦ᵖ v⟧) :=
  (migrate (gather a X) (gather b Y)).comp (AddMonoidHom.mk' (L r ◁ ·) (by intros; simp))

lemma up_def (a : Fuse r p u) (b : Fuse r q v) (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) :
    up a b f = migrate (gather a X) (gather b Y) (L r ◁ f) := rfl

lemma up_inj (a : Fuse r p u) (b : Fuse r q v) :
    Injective (up (X := X) (Y := Y) a b) :=
  (migrate_inj _ _).comp (line r).left_injective

lemma up_left (a : Fuse r p u) (f : X ⟶ Y) :
    up a a (L p ◁ f) = L u ◁ f := by
  rw [up_def,migrate_eq,gather_natural]

lemma up_comp (a : Fuse r p u) (b : Fuse r q v) (c : Fuse r t w)
    (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) (g : Y ⟦ᵖ q⟧ ⟶ Z ⟦ᵖ t⟧) :
    up a b f ≫ up b c g = up a c (f ≫ g) := by
  rw [up_def,up_def,up_def,migrate_comp,whiskerLeft_comp]

lemma up_up {u' v'} (a : Fuse r p u) (b : Fuse r q v)
    (c : Fuse s u u') (d : Fuse s v v')
    (e : Fuse s r t) (a' : Fuse t p u') (b' : Fuse t q v')
    (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) :
    up c d (up a b f) = up a' b' f := by
  rw [up_def,up_def,left_migrate,migrate_trans,gather_assoc a c e a',gather_assoc b d e b',
    ← migrate_trans, ← up_def, up_left]
  rfl

lemma rise_split (h : Rise p q u v) : ∃ r, Fuse r p u ∧ Fuse r q v :=
  ⟨⟨u.pt-p.pt,sub_nonneg.mpr h.le⟩,sub_add_cancel .., by
    change u.pt - p.pt + q.pt = v.pt
    rw [sub_add_eq_add_sub,add_sub_assoc,h.deg, add_sub_cancel]⟩

lemma Fuse.unique (a : Fuse r p u) (b : Fuse s p u) : r = s :=
  Pad.ext (add_right_cancel (Eq.trans a (Eq.symm b)))

lemma rise_fuse (a : Fuse r p u) (b : Fuse r q v) : Rise p q u v where
  deg := by rw [← a, ← b, add_sub_add_left_eq_sub]
  le := by rw [← a,Prod.snd_add]; exact le_add_of_nonneg_left r.ok

private lemma raise_exists (h : Rise p q u v) :
    ∃ m : (X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) →+ (X ⟦ᵖ u⟧ ⟶ Y ⟦ᵖ v⟧),
      ∀ r (a : Fuse r p u) (b : Fuse r q v), m = up a b := by
  obtain ⟨r,a,b⟩ := rise_split h
  exact ⟨up a b, fun s a' b' => by obtain rfl := a.unique a'; rfl⟩

@[no_expose] def roll (X Y : Obj) : Roll (fun p q => X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) where
  raise h := (raise_exists h).choose
  inj h := by
    obtain ⟨_,a,b⟩ := rise_split h
    rw [(raise_exists h).choose_spec _ a b]
    exact up_inj ..
  trans {p q _ _ u v} h k x := by
    obtain ⟨r,a,b⟩ := rise_split h
    obtain ⟨s,c,d⟩ := rise_split k
    have a' : Fuse (s+r) p u := by rw [Fuse,Pad.pt_add,add_assoc,a,c]
    have b' : Fuse (s+r) q v := by rw [Fuse,Pad.pt_add,add_assoc,b,d]
    rw [(raise_exists h).choose_spec _ a b, (raise_exists k).choose_spec _ c d,
        (raise_exists (h.trans k)).choose_spec _ a' b']
    exact up_up _ _ _ _ (fuse_add s r) a' b' _

lemma roll_raise (h : Rise p q u v) (a : Fuse r p u) (b : Fuse r q v) :
    (roll X Y).raise h = up a b :=
  (raise_exists h).choose_spec _ a b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable
