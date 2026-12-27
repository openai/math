module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.Transition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.TapeLift

/-!
# Stable arrows

Underlying abelian groups, composition, lift from effective.

We use `Tape` for a small graded space combining
the direct limits over pads in varying bidegrees. `stamp`
takes an effective padded arrow to its class as a stable arrow.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable

open CategoryTheory CategoryTheory.Category MonoidalCategory

def tape (X Y) : Tape (roll X Y) := by
  letI (X Y : Obj) : Small.{0} (X ⟶ Y) := inferInstanceAs (Small.{0} (Eff X Y))
  exact (roll X Y).tape

def hom (X Y : Obj) : Band := (tape X Y).band

/-- Stable arrows. -/
scoped notation:10 X:11 " ⟶ˢ " Y:10 => Band.carrier (hom X Y)

variable {X Y Z W : Obj} {p q r u v : Pad}

def stamp : (X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) →+ (X ⟶ˢ Y) := (tape X Y).stamp

def Pure (d : Grid) (f : X ⟶ˢ Y) := (hom X Y).Pure d f

lemma pure (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) : Pure (q.pt - p.pt) (stamp f) :=
  (tape X Y).pure f

lemma stamp_inj {f g : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧} (e : stamp f = stamp g) : f = g :=
  (tape X Y).inj e


lemma stamp_eq_zero {f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧} (e : stamp f = 0) : f = 0 :=
  stamp_inj (e.trans (map_zero stamp).symm)

lemma stamp_up (a : Fuse r p u) (b : Fuse r q v) (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) :
    stamp (up a b f) = stamp f := by
  rw [← roll_raise (rise_fuse a b)]
  exact (tape X Y).stamp_raise _ f

lemma repr {d} {x : X ⟶ˢ Y} (h : Pure d x) :
    ∃ p q, ∃ f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧, q.pt-p.pt = d ∧ stamp f = x :=
  (tape X Y).output h

lemma repr₂ {d e} {x : X ⟶ˢ Y} {y : Y ⟶ˢ Z} (h : Pure d x) (k : Pure e y) :
    ∃ p q r, ∃ (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) (g : Y ⟦ᵖ q⟧ ⟶ Z ⟦ᵖ r⟧),
      q.pt - p.pt = d ∧ r.pt - q.pt = e ∧ stamp f = x ∧ stamp g = y :=
  (tape X Y).output₂ (tape Y Z) h k


@[elab_as_elim]
lemma induction {motive : (X ⟶ˢ Y) → Prop} (x)
    (basic : ∀ p q (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧), motive (stamp f))
    (add : ∀ x y, motive x → motive y → motive (x+y)) :
    motive x := by
  induction x using Band.induction with
  | pure _ _ h =>
    obtain ⟨_,_,f,-,rfl⟩ := repr h
    exact basic _ _ f
  | add _ _ a b => exact add _ _ a b

@[elab_as_elim]
lemma induction₂ {P : (X ⟶ˢ Y) → (Y ⟶ˢ Z) → Prop} (x y)
    (basic : ∀ p q r (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) (g : Y ⟦ᵖ q⟧ ⟶ Z ⟦ᵖ r⟧),
      P (stamp f) (stamp g))
    (add : ∀ x x' y, P x y → P x' y → P (x+x') y)
    (add' : ∀ x y y', P x y → P x y' → P x (y+y')) :
    P x y := by
  induction x using Band.induction with
  | pure _ _ h =>
    induction y using Band.induction with
    | pure _ _ k =>
      obtain ⟨_,_,_,f,g,-,-,rfl,rfl⟩ := repr₂ h k
      exact basic _ _ _ f g
    | add _ _ a b => exact add' _ _ _ a b
  | add _ _ a b => exact add _ _ _ a b

lemma lift {N : Type*} [AddCommGroup N]
    (m : ∀ {p q}, (X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) →+ N)
    (h : ∀ {p q u v r} (a : Fuse r p u) (b : Fuse r q v) f,
      m (up a b f) = m f) :
    ∃ M : (X ⟶ˢ Y) →+ N, ∀ {p q} (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧), M (stamp f) = m f := by
  refine (tape X Y).lift m ?_
  intro p q u v k f
  obtain ⟨_,a,b⟩ := rise_split k
  rw [roll_raise k a b]
  exact h ..

private lemma comp_exists :
    ∃ c : (X ⟶ˢ Y) →+ (Y ⟶ˢ Z) →+ (X ⟶ˢ Z),
      ∀ {p q r} (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) (g : Y ⟦ᵖ q⟧ ⟶ Z ⟦ᵖ r⟧),
        c (stamp f) (stamp g) = stamp (f ≫ g) := by
  refine (tape X Y).lift₂ (tape Y Z)
    (AddMonoidHom.mk' (fun f => AddMonoidHom.mk' (fun g => stamp (f ≫ g))
      (by intros; rw [Preadditive.comp_add,map_add]))
      (by intros; ext; simp [Preadditive.add_comp])) ?_
  intro p q s u v w a b f g
  obtain ⟨r,i,j⟩ := rise_split a
  obtain ⟨_,j',k⟩ := rise_split b
  obtain rfl := j.unique j'

  rw [roll_raise a i j, roll_raise b j k]
  change stamp (up i j f ≫ up j k g) = _
  rw [up_comp,stamp_up]
  rfl

@[no_expose] def seqS : (X ⟶ˢ Y) →+ (Y ⟶ˢ Z) →+ (X ⟶ˢ Z) := comp_exists.choose

scoped infixr:80 " ≫ˢ " => seqS

@[simp] lemma add_seq (x x' : X ⟶ˢ Y) (y : Y ⟶ˢ Z) :
    (x+x') ≫ˢ y = x ≫ˢ y + x' ≫ˢ y := by rw [map_add]; rfl

@[simp] lemma seq_add (x : X ⟶ˢ Y) (y y' : Y ⟶ˢ Z) :
    x ≫ˢ (y+y') = x ≫ˢ y + x ≫ˢ y' := map_add ..

lemma stamp_seq (f : X ⟦ᵖ p⟧ ⟶ Y ⟦ᵖ q⟧) (g : Y ⟦ᵖ q⟧ ⟶ Z ⟦ᵖ r⟧) :
    stamp f ≫ˢ stamp g = stamp (f ≫ g) :=
  comp_exists.choose_spec f g

lemma pure_seq {d e} {x : X ⟶ˢ Y} {y : Y ⟶ˢ Z} (h : Pure d x) (k : Pure e y) :
    Pure (d+e) (x ≫ˢ y) := by
  obtain ⟨p,q,r,_,_,rfl,rfl,rfl,rfl⟩ := repr₂ h k
  rw [add_comm,sub_add_sub_cancel,stamp_seq]
  exact pure _

lemma seq_assoc (x : X ⟶ˢ Y) (y : Y ⟶ˢ Z) (z : Z ⟶ˢ W) :
    (x ≫ˢ y) ≫ˢ z = x ≫ˢ y ≫ˢ z := by
  refine induction₂ x y ?_ ?_ ?_
  · intro p q r f g
    refine induction z ?_ ?_
    · intro u v k
      rw [← stamp_up (fuse_add u p) (fuse_add u q) f,
          ← stamp_up (fuse_add u q) (fuse_add u r) g,
          ← stamp_up (fuse_add u r).symm (fuse_add r v) k]
      simp only [stamp_seq,assoc]
    · intro _ _ h k
      rw [seq_add,h,k,seq_add,seq_add]
  · intro _ _ _ h k
    rw [add_seq,add_seq,h,k,add_seq]
  · intro _ _ _ h k
    rw [seq_add,add_seq,h,k,add_seq,seq_add]

/-- From effective. We can represent between any matching pads. -/
def eff : (X ⟶ Y) →+ (X ⟶ˢ Y) :=
  AddMonoidHom.mk' (fun f => stamp (L 0 ◁ f)) (by intros; simp)

lemma eff_eq (f : X ⟶ Y) (p : Pad) : eff f = stamp (L p ◁ f) := by
  rw [← up_left (fuse_zero p) f,stamp_up]
  rfl

lemma eff_seq (f : X ⟶ Y) (g : Y ⟶ Z) :
    eff (f ≫ g) = eff f ≫ˢ eff g := by
  simp only [eff_eq _ 0, whiskerLeft_comp, stamp_seq]

lemma eff_id (X : Obj) (p : Pad) : eff (𝟙 X) = stamp (𝟙 (X ⟦ᵖ p⟧)) := by
  rw [eff_eq _ p,whiskerLeft_id]


lemma id_seq (x : X ⟶ˢ Y) : eff (𝟙 X) ≫ˢ x = x := by
  refine induction x ?_ ?_
  · intro p q f
    rw [eff_id X p,stamp_seq,id_comp]
  · intro _ _ h k; rw [seq_add,h,k]

lemma seq_id (x : X ⟶ˢ Y) : x ≫ˢ eff (𝟙 Y) = x := by
  refine induction x ?_ ?_
  · intro p q f
    rw [eff_id Y q,stamp_seq,comp_id]
  · intro _ _ h k; rw [add_seq,h,k]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable
