module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two.Image

/-!
# Towers *within* a category

A limit *within* a full exact abelian subcategory is tested on its
probes, not necessarily a limit in the ambient category. Elementary
toolkit for assembling such towers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Stable.Two

open SharedCat

variable {A B : Type*} [Category* A] [Category* B]

/-- A tower with its putative limit. -/
structure Track (A : Type*) [Category* A] where
  obj : ℕ → A
  step (n) : obj (n+1) ⟶ obj n
  apex : A
  stem (n) : apex ⟶ obj n
  comm (n) : stem (n+1) ≫ step n = stem n

namespace Track

def post (X : Track A) (F : A ⥤ B) : Track B where
  obj n := F.obj (X.obj n)
  step n := F.map (X.step n)
  apex := F.obj X.apex
  stem n := F.map (X.stem n)
  comm n := by rw [← F.map_comp, X.comm]

def Test (X : Track A) (P : A) : Prop :=
  ∀ (b : ∀ n, P ⟶ X.obj n),
    (∀ n, b (n+1) ≫ X.step n = b n) →
    ∃! y : P ⟶ X.apex, ∀ n, y ≫ X.stem n = b n

/-- Discrepancies for this probe can be removed completely. -/
def Clean [Preadditive A] (X : Track A) (P : A) : Prop :=
  ∀ (b : ∀ n, P ⟶ X.obj n),
    ∃ y : ∀ n, P ⟶ X.obj n, ∀ n, y n - y (n+1) ≫ X.step n = b n

section
variable [Abelian A]

/-- Good tower internally, with optional cleanliness. -/
structure Good (F : B ⥤ A) (full : Prop) (X : Track A) : Prop where
  body (n) : F.essImage (X.obj n)
  peak : F.essImage X.apex
  test (P) : F.essImage P → X.Test P
  clean : full → ∀ P, F.essImage P → X.Clean P
end

def const (Z : A) : Track A :=
  ⟨fun _ => Z,fun _ => 𝟙 _,Z,fun _ => 𝟙 _,fun _ => Category.id_comp _⟩

section
variable [Abelian A]

lemma good_const (F : B ⥤ A) (full : Prop) {Z : A} (h : F.essImage Z) :
    (const Z).Good F full := by
  refine ⟨fun _ => h,h,?_,?_⟩
  · intro P _ b e
    change ∀ n, b (n+1) ≫ 𝟙 _ = b n at e
    refine ⟨b 0, fun n => (Category.comp_id _).trans ?_,
      fun y k => (Category.comp_id _).symm.trans (k 0)⟩
    induction n with
    | zero => rfl
    | succ n ih => exact ih.trans ((e n).symm.trans (Category.comp_id _))
  · intro _ P _ b
    change ℕ → (P ⟶ Z) at b
    let y : ℕ → (P ⟶ Z) := Nat.rec 0 (fun n z => z - b n)
    refine ⟨y,fun n => ?_⟩
    change y n - (y n - b n) ≫ 𝟙 _ = b n
    rw [Category.comp_id,sub_sub_cancel]

variable [Abelian B] {F : B ⥤ A} [F.Additive] {full : Prop}

lemma good_parts {ι : Type} [Finite ι] (X : Track A) (Y : ι → Track A)
    (p : ∀ n, Parts (fun i => (Y i).obj n) (X.obj n))
    (q : Parts (fun i => (Y i).apex) X.apex)
    (s : ∀ n i, X.step n ≫ (p n).π i = (p (n+1)).π i ≫ (Y i).step n)
    (a : ∀ n i, X.stem n ≫ (p n).π i = q.π i ≫ (Y i).stem n)
    (h : ∀ i, (Y i).Good F full) :
    X.Good F full := by
  refine ⟨fun n => parts_image F (p n) (fun i => (h i).body n),
    parts_image F q (fun i => (h i).peak),?_,?_⟩
  · intro P g b e
    have t (i) := (h i).test P g (fun n => b n ≫ (p n).π i) (fun n => by
      rw [Category.assoc,← s,← Category.assoc,e])
    choose y m u using t
    refine ⟨q.lift y,fun n => (p n).π_ext (fun i => ?_), fun z k => q.π_ext (fun i => ?_)⟩
    · rw [Category.assoc,a,q.lift_π_assoc]; exact m i n
    · rw [q.lift_π]
      exact u i _ fun n => by rw [Category.assoc,← a,← Category.assoc,k]
  · intro r P g b
    choose y m using fun i => (h i).clean r P g (fun n => b n ≫ (p n).π i)
    refine ⟨fun n => (p n).lift (fun i => y i n), fun n => (p n).π_ext (fun i => ?_)⟩
    rw [Preadditive.sub_comp,Category.assoc,s,Parts.lift_π,Parts.lift_π_assoc,m]

end

structure Over (F : A ⥤ B) (X : Track A) (Y : Track B) where
  bodies (n) : F.obj (X.obj n) ≅ Y.obj n
  peaks : F.obj X.apex ≅ Y.apex
  steps (n) : (bodies (n+1)).hom ≫ Y.step n = F.map (X.step n) ≫ (bodies n).hom
  stems (n) : peaks.hom ≫ Y.stem n = F.map (X.stem n) ≫ (bodies n).hom

lemma exists_lift (F : A ⥤ B) [F.Full] [F.Faithful] (Y : Track B)
    (body : ∀ n, F.essImage (Y.obj n)) (peak : F.essImage Y.apex) :
    ∃ X, Nonempty (Over F X Y) := by
  choose U i' using body
  obtain ⟨V,⟨j⟩⟩ := peak
  let i n := (i' n).some
  let X : Track A := {
    obj := U
    step := fun n => F.preimage ((i (n+1)).hom ≫ Y.step n ≫ (i n).inv)
    apex := V
    stem := fun n => F.preimage (j.hom ≫ Y.stem n ≫ (i n).inv)
    comm := fun n => F.map_injective (by simp [reassoc_of% (Y.comm n)])
  }
  exact ⟨X,⟨⟨i,j,by simp [X],by simp [X]⟩⟩⟩

namespace Over

variable {F : A ⥤ B} [F.Full] [F.Faithful] {X : Track A} {Y : Track B}
    (o : Over F X Y) {P : A} {Q : B} (p : F.obj P ≅ Q)

def wires {U V} (i : F.obj U ≅ V) : (P ⟶ U) ≃ (Q ⟶ V) where
  toFun a := p.inv ≫ F.map a ≫ i.hom
  invFun b := F.preimage (p.hom ≫ b ≫ i.inv)
  left_inv _ := F.map_injective (by simp)
  right_inv _ := by simp

lemma step_eq (n) (a) : wires p (o.bodies (n+1)) a ≫ Y.step n =
    wires p (o.bodies n) (a ≫ X.step n) := by simp [wires,o.steps]

lemma stem_eq (n) (a) : wires p o.peaks a ≫ Y.stem n =
    wires p (o.bodies n) (a ≫ X.stem n) := by simp [wires,o.stems]

include o p in
lemma test_iff : X.Test P ↔ Y.Test Q := by
  let e n := wires p (o.bodies n)
  unfold Test
  refine ((Equiv.piCongrRight e).forall_congr ?_)
  intro b
  refine imp_congr (forall_congr' (fun n => ?_))
    ((wires p o.peaks).existsUnique_congr (fun a => forall_congr' (fun n => ?_)))
  · change _ ↔ wires _ _ _ ≫ _ = e n (b n)
    rw [step_eq]; exact (e n).injective.eq_iff.symm
  · rw [stem_eq]; exact (e n).injective.eq_iff.symm

variable [Abelian A] [Abelian B] [F.Additive]

lemma wires_sub {U V} (i : F.obj U ≅ V) (a b) :
    wires p i (a - b) = wires p i a - wires p i b := by simp [wires]

include o p in
lemma clean_iff : X.Clean P ↔ Y.Clean Q := by
  let e n := wires p (o.bodies n)
  let e' := Equiv.piCongrRight e
  refine e'.forall_congr (fun b => e'.exists_congr (fun y => forall_congr' (fun n => ?_)))
  change _ ↔ wires p _ (y n) - wires p _ (y _) ≫ _ = e n (b n)
  rw [step_eq,← wires_sub]
  exact (e n).injective.eq_iff.symm

include o in
lemma good {full : Prop} (t : ∀ P, X.Test P) (c : full → ∀ P, X.Clean P) :
    Y.Good F full := by
  refine ⟨fun n => ⟨_,⟨o.bodies n⟩⟩,⟨_,⟨o.peaks⟩⟩,?_,?_⟩
  · rintro _ ⟨P,⟨p⟩⟩; exact (o.test_iff p).mp (t P)
  · rintro h _ ⟨P,⟨p⟩⟩; exact (o.clean_iff p).mp (c h P)

end Over
end Track
end BSD.P3.Stable.Two

end OAI.NumberTheory.BirchSwinnertonDyer
