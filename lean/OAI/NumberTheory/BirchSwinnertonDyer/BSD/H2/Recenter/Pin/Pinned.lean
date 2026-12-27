module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Carry

/-!
# The pinned rig

Change of registers for recentering a PRE system. We want two inclusions:

* old rig with zero directions;
* label assignment with direction given by the anchor.

Close under tensors while taking care of the count and grade laws.
Objects of the new rig have a pad (old register) and a label. They
have an actual underlying register with a direction, isomorphic to
the tensor of pad and assigned register with the indicated directions.
Only retain morphisms carrying the directions (by shear test) and
respecting the new grade.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter.Pin
open CAT CategoryTheory MonoidalCategory
open P2.Count (Scale)
open Functor.Monoidal

variable {P : Places} {G : Rig} {σ : Scale} (B : PRE P G σ)

abbrev heat (a : Label σ) := B.c none 1 a

lemma heat_unit : heat B (𝟙_ (Label σ)) = 0 := by
  apply Eq.symm
  rw [← dist_eq_zero]
  rw [heat, B.norm_c _ zero_le_one]
  simp

structure Token (A : G) where
  dir : B.gen.pt A
  pad : G
  lab : Label σ
  spec : ∃ e : pad ⊗ B.F.obj lab ≅ A, e ◃ (0 ⊗ₛ heat B lab) = dir

namespace Token

variable {A A' D D' : G}

def neutral (A : G) : Token B A where
  dir := 0
  pad := A
  lab := 𝟙_ _
  spec := ⟨(Iso.refl _ ⊗ᵢ (εIso B.F).symm) ≪≫ ρ_ _,by rw [heat_unit]; simp⟩

def label (a : Label σ) : Token B (B.F.obj a) where
  dir := heat B a
  pad := 𝟙_ _
  lab := a
  spec := ⟨λ_ _,by simp⟩

variable {B}

lemma count (x : Token B A) : cnt A = cnt x.pad := by
  obtain ⟨e,_⟩ := x.spec
  rw [← cnt_iso e, cnt_tensor, B.count, mul_one]

lemma mu_heat (a b : Label σ) :
    μIso B.F a b ◃ (heat B a ⊗ₛ heat B b) = heat B (a ⊗ b) :=
  B.ten_c none (Set.mem_Ici.mpr zero_le_one) a b

def mul (x : Token B A) (y : Token B D) : Token B (A ⊗ D) where
  dir := x.dir ⊗ₛ y.dir
  pad := x.pad ⊗ y.pad
  lab := x.lab ⊗ y.lab
  spec := by
    obtain ⟨e,he⟩ := x.spec
    obtain ⟨f,hf⟩ := y.spec
    refine ⟨(Iso.refl _ ⊗ᵢ (μIso B.F _ _).symm) ≪≫ shuffle4 .. ≪≫ (e ⊗ᵢ f), ?_⟩
    rw [Device.act_trans, Device.act_trans, Device.act_tensor, Device.act_refl, ← mu_heat,
      Device.symm_act_act, ← B.gen.ten_zero_zero, Device.act_shuffle4, Device.act_tensor, he,hf]

def Same (x : Token B A) (y : Token B D) : Prop :=
  Gd x.pad y.pad ∧ Nonempty (x.lab ≅ y.lab)

variable {x : Token B A} {x' : Token B A'} {y : Token B D} {y' : Token B D'}

lemma Same.refl (x : Token B A) : x.Same x := ⟨.refl _,⟨.refl _⟩⟩

lemma Same.symm (h : x.Same y) : y.Same x := ⟨h.1.symm,h.2.map Iso.symm⟩

lemma Same.trans (h : x.Same y) (k : y.Same x') : x.Same x' :=
  ⟨h.1.trans k.1,h.2.map2 Iso.trans k.2⟩

lemma Same.mul (h : x.Same x') (k : y.Same y') :
    (x.mul y).Same (x'.mul y') := ⟨h.1.tensor k.1,h.2.map2 (· ⊗ᵢ ·) k.2⟩

lemma Same.act (h : x.Same y) (hc : cnt A = cnt D) :
    ∃ e : A ≅ D, e ◃ x.dir = y.dir := by
  obtain ⟨p,hp⟩ := x.spec
  obtain ⟨q,hq⟩ := y.spec
  obtain ⟨e⟩ := h.1.iso (by rw [← x.count,hc,y.count])
  obtain ⟨l⟩ := h.2
  have hl : B.F.mapIso l ◃ heat B x.lab = heat B y.lab :=
    B.act_c none (Set.mem_Ici.mpr zero_le_one) l
  exact ⟨p.symm ≪≫ (e ⊗ᵢ B.F.mapIso l) ≪≫ q, by simp [← hp,hl,hq]⟩

def Arrow (x : Token B A) (y : Token B D) (f : A ⟶ D) : Prop :=
  Raw.Carry x.dir f y.dir ∧ (x.Same y ∨ f = 0)

lemma Same.iso (h : x.Same y) (e : A ≅ D) (he : e ◃ x.dir = y.dir) :
    x.Arrow y e.hom ∧ y.Arrow x e.inv := by
  have t := Raw.trans e x.dir
  rw [he] at t
  exact ⟨⟨t.hom,.inl h⟩,⟨t.inv,.inl h.symm⟩⟩

end Token
open Token

def tags : Tags G.Ob where
  fiber := Token B
  mul := mul
  unit := neutral B _
  ok := Arrow
  id x := ⟨.id _,.inl (.refl x)⟩
  zero _ _ := ⟨Raw.carry_zero ..,.inr rfl⟩
  comp h k := by
    refine ⟨h.1.comp k.1,?_⟩
    rcases h.2 with h|rfl
    · rcases k.2 with k|rfl
      · exact .inl (h.trans k)
      · simp
    · simp
  add h k := ⟨h.1.add k.1,by rcases h.2 with h|rfl; exact .inl h; simpa using k.2⟩
  neg h := ⟨h.1.neg,h.2.imp_right (fun e => by simp [e])⟩
  tensor h k := by
    refine ⟨h.1.tensor k.1,?_⟩
    rcases h.2 with h|rfl
    · rcases k.2 with k|rfl
      · exact .inl (h.mul k)
      · simp
    · simp
  assoc _ _ _ := Same.iso ⟨gd_iso (α_ _ _ _),⟨α_ _ _ _⟩⟩ _ (Device.act_assoc ..)
  left _ := Same.iso ⟨gd_iso (λ_ _),⟨λ_ _⟩⟩ _ (Raw.act_leftUnitor _)
  right _ := Same.iso ⟨gd_iso (ρ_ _),⟨ρ_ _⟩⟩ _ (Raw.act_rightUnitor _)
  braid x y := (Same.iso (x := x.mul y) (y := y.mul x) ⟨gd_iso (β_ _ _),⟨β_ _ _⟩⟩ _ (Device.act_braid ..)).1

def liftOld : Tagged.Lift (tags B) (𝟭 G.Ob) where
  tag := neutral B
  map_ok f := by
    refine ⟨Raw.carry_origin ..,?_⟩
    by_cases h : f = 0
    · exact .inr h
    · exact .inl ⟨gd_of_ne_zero h,⟨.refl _⟩⟩

def liftLabel : Tagged.Lift (tags B) B.F where
  tag := label B
  map_ok {a b} f := (Same.iso (x := label B a) (y := label B b) ⟨.refl _,⟨asIso f⟩⟩
    (B.F.mapIso (asIso f)) (B.act_c none (Set.mem_Ici.mpr zero_le_one) (asIso f))).1

instance : (liftOld B).Strong where
  μ a b := Same.iso (x := (neutral B a).mul (neutral B b)) (y := neutral B (a ⊗ b))
    ⟨.refl _,⟨λ_ _⟩⟩ (Iso.refl _)
    ((Device.act_refl ..).trans (B.gen.ten_zero_zero ..))
  ε := Same.iso (.refl _) (Iso.refl _) (Device.act_refl ..)

instance : (liftLabel B).Strong where
  μ a b := Same.iso (x := (label B a).mul (label B b)) (y := label B (a ⊗ b))
    ⟨gd_iso (λ_ _),⟨.refl _⟩⟩ (μIso B.F a b) (mu_heat a b)
  ε := Same.iso (x := neutral B (𝟙_ _)) (y := label B (𝟙_ _))
    ⟨.refl _,⟨.refl _⟩⟩ (εIso B.F) ((B.gen.act_zero _).trans (heat_unit B).symm)

abbrev Reg := Tagged (tags B)

/-- Padded label as functor of pad. -/
abbrev pack (a : Label σ) : G ⥤ Reg B :=
  (liftOld B).lift ⋙ tensorRight ((liftLabel B).lift.obj a)

variable {B}

lemma pack_cnt (a : Label σ) (p : G) :
    cnt ((pack B a).obj p).obj = cnt p := by
  change cnt (p ⊗ B.F.obj a) = _
  simp

abbrev token (x : Reg B) : Token B x.obj := x.tag

abbrev grade (x y : Reg B) := (token x).Same (token y)

lemma grade_pack (x : Reg B) {a : Label σ} {p : G}
    (hp : Gd (token x).pad p) (e : (token x).lab ≅ a) :
    grade x ((pack B a).obj p) :=
  ⟨hp.trans (gd_iso (ρ_ _).symm),⟨e ≪≫ (λ_ _).symm⟩⟩

lemma has_iso {x y : Reg B} (h : grade x y) (hc : cnt x.obj = cnt y.obj) :
    Nonempty (x ≅ y) :=
  let ⟨e,he⟩ := Same.act h hc
  ⟨Tagged.mkIso e (Same.iso h e he)⟩

private def legChange {C : Type} [Category C] [Preadditive C]
    {X Y T X' Y' : C} (s : SumFrame X Y T) (e : X' ≅ X) (f : Y' ≅ Y) :
    SumFrame X' Y' T where
  fst := s.fst ≫ e.inv
  snd := s.snd ≫ f.inv
  inl := e.hom ≫ s.inl
  inr := f.hom ≫ s.inr
  inl_fst := by simp
  inl_snd := by simp
  inr_fst := by simp
  inr_snd := by simp
  total := by simp

lemma has_sum {x y : Reg B} (h : grade x y) : ∃ z, Nonempty (SumFrame x y z) := by
  obtain ⟨_,⟨s⟩⟩ := h.1.sum
  obtain ⟨e⟩ := has_iso (grade_pack x (.refl _) h.2.some)
    ((token x).count.trans (pack_cnt ..).symm)
  obtain ⟨f⟩ := has_iso (grade_pack y (.refl _) (.refl _))
    ((token y).count.trans (pack_cnt ..).symm)
  exact ⟨_,⟨legChange (s.image (pack B (token y).lab)) e f⟩⟩

variable (B)

/-- Rig for recentering. -/
def rig : Rig where
  Ob := Reg B
  count x := cnt x.obj
  pos' x := cnt_pos x.obj
  mul' x y := cnt_tensor x.obj y.obj
  unit' := cnt_unit G
  iso' e := cnt_iso ((Tagged.forget _).mapIso e)
  rel := grade
  equiv' := ⟨fun _ => Same.refl _,Same.symm,Same.trans⟩
  single' x :=
    let ⟨_,hp,h⟩ := gd_bare (token x).pad
    ⟨_,grade_pack x hp (.refl _),(pack_cnt ..).trans h⟩
  sum' h :=
    let ⟨z,⟨s⟩⟩ := has_sum h
    ⟨z,(s.image (Tagged.forget _)).cnt_eq,⟨s⟩⟩
  has_iso' := has_iso
  nz' x h := rig_id_ne_zero x.obj (congrArg Subtype.val h)
  sparse' f h := f.2.2.resolve_right (fun e => h (Subtype.ext e))

def forget : rig B ⥤ G := Tagged.forget _

instance : (forget B).Additive :=
  inferInstanceAs (Tagged.forget (tags B)).Additive

instance : (forget B).Braided :=
  inferInstanceAs (Tagged.forget (tags B)).Braided

def old : G ⥤ rig B := (liftOld B).lift
instance : (old B).Additive := inferInstanceAs (liftOld B).lift.Additive
instance : (old B).Braided := inferInstanceAs (liftOld B).lift.Braided

def assign : Assignment (rig B) σ where
  F := (liftLabel B).lift
  braided := inferInstanceAs (liftLabel B).lift.Braided
  count a := B.count a

def d (x : rig B) : B.gen.pt ((forget B).obj x) := (token x).dir

lemma carries {x y : rig B} (f : x ⟶ y) :
    Raw.Carry (d B x) ((forget B).map f) (d B y) := f.2.1

lemma d_act {x y : rig B} (e : x ≅ y) :
    (forget B).mapIso e ◃ d B x = d B y :=
  (Raw.trans ..).unique ⟨carries B _,carries B _⟩

lemma d_blk {x y z : rig B} (s : SumFrame x y z) :
    (s.image (forget B))⟬d B x,d B y⟭ = d B z :=
  (Raw.split ..).unique ⟨carries B _, carries B _, carries B _, carries B _⟩

lemma d_free (x : rig B) : B.h (d B x) = 0 := by
  obtain ⟨e,he⟩ := (token x).spec
  change B.h (token x).dir = 0
  rw [← he, B.h_act, B.h_ten, B.h_zero, heat, B.h_c (Set.mem_Ici.mpr zero_le_one),add_zero]

lemma d_centered (x : rig B) : Centered (d B x) := by
  obtain ⟨e,he⟩ := (token x).spec
  change Centered (token x).dir
  rw [← he, centered_iff, Raw.vol_act, Raw.vol_ten, vol_zero, zero_add, ← centered_iff]
  exact B.centered_c _ (Set.mem_Ici.mpr zero_le_one) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter.Pin
