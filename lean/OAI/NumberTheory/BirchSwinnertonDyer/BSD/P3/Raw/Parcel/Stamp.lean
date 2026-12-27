module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Passage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Mixed


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Parcel

open _root_.CategoryTheory CategoryTheory Limits Common Stars SharedCat

variable {S : Finset Nat.Primes} (p : Parcel S) (σ τ : ℝ → p.Cos)
    {live : Set ℝ}
    {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (P : Venue live C (.glob S)) {F : C ⥤ D} {J : Finset ℝ}

lemma stamp_same (agree : ∀ k ∈ J, σ k = τ k) (i x) :
    p.stamp σ J i x = p.stamp τ J i x :=
  congrArg _ (funext fun s => propext (forall₂_congr fun k h => by rw [agree k h]))

lemma stamp_disjoint (h : ¬ ∀ k ∈ J, σ k = τ k) (i x) :
    p.stamp σ J i x ≫ p.stamp τ J i x = 0 :=
  p.cut_disjoint fun _ a b => h fun k hk => (b k hk).symm.trans (a k hk)

lemma cut_slide {x} {P Q : p.Cos → Prop} (h : ∀ i, P i ↔ Q (x • i)) :
    p.cut P ≫ p.B.spin x = p.B.spin x ≫ p.cut Q := by
  refine p.ev_ext fun g => ?_
  rw [Category.assoc, Category.assoc, spin_ev]
  specialize h (p.slot (g*x))
  rw [slot_mul] at h
  by_cases a : Q (p.slot g)
  · rw [cut_ev _ a, spin_ev, cut_ev _ (h.mpr a)]
  · rw [cut_zero _ a, cut_zero _ (h.not.mpr a), comp_zero]

lemma slide {i j} (hi : i ∈ J) (hj : j ∈ J) (x) :
    p.stamp σ J i x ≫ p.original.turn J i j x = (p.mixed σ).turn J i j x := by
  change _ = p.original.turn .. ≫ _
  rw [p.spin_turn hi hj]
  exact p.cut_slide fun _ => forall₂_congr fun k _ => by rw [← mul_smul, rel_comp]

/-- Projection of the coinduced system to an assignment sector. -/
abbrev peel := (p.select σ).send P

/-- Inclusion at a single star. -/
abbrev back (a) : ((p.mixed σ).system P).obj a ⟶ (p.original.system P).obj a :=
  ((p.mixed σ).split P a).ι

def mask (a : (Node.glob S).Site live) :
    (p.original.system P).obj a ⟶ (p.original.system P).obj a :=
  P.act a (p.stamp σ a.val.face a.val.root)

lemma mask_eq (a) :
    p.mask σ P a = (p.mixed σ).projector P a :=
  (P.act_eq _ (p.fixed σ a.val.root_mem)).symm

lemma peel_back (a) :
    (p.peel σ P).app a ≫ p.back σ P a = p.mask σ P a := by
  have e := (p.select σ).app_ι (.refl P) a
  change _ = 𝟙 _ ≫ 𝟙 _ ≫ p.mask σ P a at e
  rw [Category.id_comp, Category.id_comp] at e
  exact e

lemma back_mask (a) : p.back σ P a ≫ p.mask σ P a = p.back σ P a := by
  rw [mask_eq]
  exact IdemSplit.ι_e _

lemma back_peel (a) : p.back σ P a ≫ (p.peel σ P).app a = 𝟙 _ := by
  rw [← cancel_mono (p.back σ P a), Category.assoc, peel_back, back_mask, Category.id_comp]

lemma back_disjoint (a) (h : ¬ ∀ k ∈ a.val.face, σ k = τ k) :
    p.back σ P a ≫ (p.peel τ P).app a = 0 := by
  rw [← cancel_mono (p.back τ P a), Category.assoc, peel_back, zero_comp,
    ← back_mask, Category.assoc, mask, mask, P.act_comp _ (p.label_stamp σ a.val.root_mem)
      (p.label_stamp τ a.val.root_mem), P.act_eq _ (p.stamp_disjoint σ τ h _), P.act_zero, comp_zero]

lemma mask_same (a) (h : ∀ k ∈ a.val.face, σ k = τ k) :
    p.mask σ P a = p.mask τ P a :=
  P.act_eq _ (p.stamp_same σ τ h _)

lemma mask_arrow {a b} (f : a ⟶ b) (e : a.val.face = b.val.face) :
    p.mask σ P a ≫ (p.original.system P).map f =
      (p.mixed σ).arrow P (leOfHom f) := by
  have k := p.original.map_ι P f
  change _ ≫ 𝟙 _ = 𝟙 _ ≫ _ at k
  rw [Category.comp_id, Category.id_comp] at k
  rw [k, Transport.arrow, Transport.arrow, mask, P.act_res_assoc _ (p.label_stamp σ a.val.root_mem),
    e, P.act_comp _ (p.label_stamp σ (e.subset a.val.root_mem))
      (p.original.label (e.subset a.val.root_mem) b.val.root_mem)]
  exact _ ≫= P.act_eq _ (p.slide σ (e.subset a.val.root_mem) b.val.root_mem)

lemma back_square {a b} (f : a ⟶ b) (e : a.val.face = b.val.face) :
    p.back σ P a ≫ (p.original.system P).map f =
      ((p.mixed σ).system P).map f ≫ p.back σ P b := by
  rw [← back_mask, Category.assoc, mask_arrow _ _ _ f e]
  exact ((p.mixed σ).map_ι P f).symm

variable {σ τ P}
  (X : Fold F (p.original.system P))
  (Y : Fold F ((p.mixed σ).system P))
  (Z : Fold F ((p.mixed τ).system P))

/-- Projection on formal faces. -/
abbrev read := X.go Y (p.peel σ P)

/-- Reinsert a sector, one face at a time. -/
def write (J : Finset ℝ) : Y.faces.obj J ⟶ X.faces.obj J :=
  X.limit.lift (fun a e => Y.proj a e.ge ≫ F.map (p.back σ P a)) (by
    intro a b f ea eb
    change (Y.proj a ea.ge ≫ F.map (p.back σ P a)) ≫ F.map ((p.original.system P).map f) =
      Y.proj b eb.ge ≫ F.map (p.back σ P b)
    rw [Category.assoc, ← F.map_comp, back_square _ _ _ f (ea.trans eb.symm),
      F.map_comp, Fold.proj_res_assoc])

omit [Abelian D] in
@[reassoc]
lemma write_proj (a) (e : a.val.face = J) :
    p.write X Y J ≫ X.proj a e.ge = Y.proj a e.ge ≫ F.map (p.back σ P a) :=
  X.limit.lift_proj _ _ a e

lemma write_read (J) : p.write X Y J ≫ (p.read X Y).app J = 𝟙 _ := by
  refine Y.hom_ext fun a e => ?_
  rw [read, Category.assoc, Fold.go_proj, p.write_proj_assoc X Y a e,
    ← F.map_comp, back_peel, F.map_id, Category.comp_id, Category.id_comp]

/-- Assignment idempotent on one formal face. -/
def stampFace (J) := (p.read X Y).app J ≫ p.write X Y J

lemma stamp_proj (a) (e : a.val.face = J) :
    p.stampFace X Y J ≫ X.proj a e.ge = X.proj a e.ge ≫ F.map (p.mask σ P a) := by
  rw [stampFace, Category.assoc, p.write_proj X Y a e,
    read, Fold.go_proj_assoc, ← F.map_comp, peel_back]

lemma stamp_eq (h : ∀ k ∈ J, σ k = τ k) :
    p.stampFace X Y J = p.stampFace X Z J := by
  refine X.hom_ext fun a e => ?_
  rw [p.stamp_proj X Y a e, p.stamp_proj X Z a e,
    p.mask_same σ τ P a (by rwa [e])]

lemma write_disjoint [F.Additive] (h : ¬ ∀ k ∈ J, σ k = τ k) :
    p.write X Y J ≫ (p.read X Z).app J = 0 := by
  refine Z.hom_ext fun a e => ?_
  rw [read, Category.assoc, Fold.go_proj, p.write_proj_assoc X Y a e, ← F.map_comp,
    back_disjoint _ _ _ _ _ (by rwa [e]), F.map_zero, comp_zero, zero_comp]

lemma by_agreement (h : ∀ k ∈ J, σ k = τ k) {T} (x : T ⟶ X.faces.obj J)
    (hx : x ≫ (p.read X Y).app J = 0) : x ≫ (p.read X Z).app J = 0 := by
  have e : x ≫ p.stampFace X Z J = 0 := by
    rw [← p.stamp_eq X Y Z h, stampFace, ← Category.assoc, hx, zero_comp]
  rw [← Category.comp_id ((p.read X Z).app J), ← p.write_read X Z J, ← Category.assoc _ (p.write ..)]
  exact (Category.assoc ..).symm.trans ((e =≫ _).trans zero_comp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Parcel
