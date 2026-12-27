module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.CoreRaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.PredBasic

/-!
# Carry between states via shear

States in a raw geometry on homogeneous arrays satisfy predicate calculus.
Carry is defined by fixedness of a block under shear (`Raw.carry_iff`).
Identity carry detects order, by the raw axiom for "if" and factoring
a signed swap for "only if". The block sum itself realizes predicate direct sum.
Block hull laws give universal properties for grading a predicate, hence also sorting.
No boundedness requirements.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.SumFrame

variable {L : Type*} [Category L] [Preadditive L]
  {A B C A' B' T T' D E : L}

lemma mapIso_shearIso (s : SumFrame A B T) (t : SumFrame A' B' T')
    (a : A ≅ A') (b : B ≅ B') {f : A ⟶ B} {f' : A' ⟶ B'}
    (h : f ≫ b.hom = a.hom ≫ f') :
    s.mapIso t a b ≪≫ t.shearIso f' = s.shearIso f ≪≫ s.mapIso t a b := by
  apply Iso.ext
  apply s.hom_ext'
  · simpa using congrArg (fun g => a.hom ≫ t.inl + g ≫ t.inr) h.symm
  · simp

variable (s : SumFrame D C T) (l : SumFrame A B D) (r : SumFrame B C E)

lemma assoc_shearIso (f : A ⟶ B) :
    (s.assoc l r).shearIso (f ≫ r.inl) =
    s.mapIso s (l.shearIso f) (.refl _) := by
  symm
  apply s.mapIso_eq
  · simp [shearIso_hom, assoc_fst, assoc_inr]
  · simp [shearIso_hom, assoc_fst]

lemma shearIso_assoc (g : B ⟶ C) :
    s.shearIso (l.snd ≫ g) =
    (s.assoc l r).mapIso (s.assoc l r) (.refl _) (r.shearIso g) := by
  symm
  apply mapIso_eq
  · simp [assoc_inl]
  · apply r.hom_ext' <;> simp [assoc_inr]

lemma signed_swap (s : SumFrame A A T) :
    ∃ e : A ≅ A, s.mapIso s.swap (.refl _) e =
      s.shearIso (𝟙 _) ≪≫ (s.swap.shearIso (𝟙 _)).symm ≪≫ s.shearIso (𝟙 _) := by
  refine ⟨⟨-𝟙 _, -𝟙 _, by simp, by simp⟩, ?_⟩
  apply s.mapIso_eq <;> simp [swap_inl, swap_inr]

end BSD.SumFrame

namespace BSD.H2.Raw

open MonoidalCategory

variable {G : Rig} {A B C A' B' T T' D E : G} {X : Raw G}

/-- The shear preserves block sum. Can test at one sum frame by `carry_iff`. -/
def Carry (x : X.pt A) (f : A ⟶ B) (y : X.pt B) : Prop :=
  ∀ ⦃T⦄ (s : SumFrame A B T), s.shearIso f ◃ s⟬x, y⟭ = s⟬x, y⟭

variable {x : X.pt A} {f : A ⟶ B} {y : X.pt B}

private lemma fixes_transfer (s : SumFrame A B T) (t : SumFrame A' B' T')
    (a : A ≅ A') (b : B ≅ B') {f' : A' ⟶ B'}
    (h : f ≫ b.hom = a.hom ≫ f')
    (hf : s.shearIso f ◃ s⟬x, y⟭ = s⟬x, y⟭) :
    t.shearIso f' ◃ t⟬a ◃ x, b ◃ y⟭ = t⟬a ◃ x, b ◃ y⟭ := by
  rw [← X.act_mapIso_blk s, ← Device.act_trans, s.mapIso_shearIso t a b h, Device.act_trans, hf]

lemma carry_iff (s : SumFrame A B T) :
    Carry x f y ↔ s.shearIso f ◃ s⟬x, y⟭ = s⟬x, y⟭ := by
  refine ⟨fun hf => hf s, fun hf _ t => ?_⟩
  simpa using fixes_transfer s t (.refl _) (.refl _) (f' := f) (by simp) hf

lemma Carry.transfer (hf : Carry x f y)
    (a : A ≅ A') (b : B ≅ B') {f' : A' ⟶ B'}
    (h : f ≫ b.hom = a.hom ≫ f') :
    Carry (a ◃ x) f' (b ◃ y) := by
  intro _ t
  obtain ⟨_, ⟨s⟩⟩ := ((gd_iso a).trans (t.gd.trans (gd_iso b).symm)).sum
  exact fixes_transfer s t a b h (hf s)

@[simp]
lemma carry_zero (x : X.pt A) (y : X.pt B) : Carry x 0 y := by
  intro _ s
  simp

lemma Carry.add (hf : Carry x f y) {g} (hg : Carry x g y) : Carry x (f + g) y := by
  intro _ s
  rw [s.shearIso_add, Device.act_trans, hf s, hg s]

lemma Carry.neg (hf : Carry x f y) : Carry x (-f) y := by
  intro _ s
  rw [s.shearIso_neg, Device.act_eq_iff]
  exact (hf s).symm

lemma Carry.sub (hf : Carry x f y) {g} (hg : Carry x g y) : Carry x (f - g) y :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

lemma Carry.sup (hf : Carry x f y) {x' y'} (hg : Carry x' f y') :
    Carry (x ⊔ x') f (y ⊔ y') := by
  intro _ s
  rw [blk_sup, act_sup, hf s, hg s]

lemma Carry.inf (hf : Carry x f y) {x' y'} (hg : Carry x' f y') :
    Carry (x ⊓ x') f (y ⊓ y') := by
  intro _ s
  rw [blk_inf, act_inf, hf s, hg s]

lemma Carry.of_le {y : X.pt A} (h : x ≤ y) : Carry x (𝟙 _) y :=
  fun _ s => X.shear_id s h

lemma Carry.id (x : X.pt A) : Carry x (𝟙 _) x := .of_le le_rfl

private lemma carry_antisymm {y : X.pt A} (h : Carry x (𝟙 _) y) (h' : Carry y (𝟙 _) x) :
    x = y := by
  obtain ⟨_, ⟨s⟩⟩ := (Gd.refl A).sum
  obtain ⟨e, he⟩ := s.signed_swap
  have hswap : (s.swap.shearIso (𝟙 _)).symm ◃ s⟬x, y⟭ = s⟬x, y⟭ := by
    rw [← X.blk_swap, Device.act_eq_iff]
    exact (h' _).symm
  have hw := X.act_mapIso_blk s s.swap (.refl _) e x y
  rw [he, Device.act_trans, Device.act_trans, h s, hswap, h s, Device.act_refl,
    blk_swap, blk_inj] at hw
  exact hw.2.symm

@[simp]
lemma carry_id {y : X.pt A} : Carry x (𝟙 _) y ↔ x ≤ y := by
  refine ⟨fun h => sup_eq_right.mp (carry_antisymm ?_ (.of_le le_sup_right)), Carry.of_le⟩
  simpa using h.sup (.id y)

/-! ## Block extension and composition -/

lemma carry_comp_inl (r : SumFrame B C E) (z : X.pt C) :
    Carry x (f ≫ r.inl) r⟬y, z⟭ ↔ Carry x f y := by
  by_cases h : f = 0
  · simp [h]
  obtain ⟨_, ⟨l⟩⟩ := (gd_of_ne_zero h).sum
  obtain ⟨_, ⟨s⟩⟩ := (l.gd₂.symm.trans r.gd).sum
  rw [carry_iff (s.assoc l r), carry_iff l, s.assoc_shearIso, blk_assoc,
    act_mapIso_blk, Device.act_refl, blk_inj, and_iff_left rfl]

lemma carry_comp_inr (r : SumFrame C B E) (z : X.pt C) :
    Carry x (f ≫ r.inr) r⟬z, y⟭ ↔ Carry x f y := by
  rw [← X.blk_swap]
  exact carry_comp_inl r.swap z

lemma carry_snd_comp (l : SumFrame C A D) (z : X.pt C) :
    Carry l⟬z, x⟭ (l.snd ≫ f) y ↔ Carry x f y := by
  by_cases h : f = 0
  · simp [h]
  obtain ⟨_, ⟨r⟩⟩ := (gd_of_ne_zero h).sum
  obtain ⟨_, ⟨s⟩⟩ := (l.gd₂.symm.trans r.gd).sum
  rw [carry_iff s, carry_iff r, s.shearIso_assoc l r, ← X.blk_assoc s l r,
    act_mapIso_blk, Device.act_refl, blk_inj, and_iff_right rfl]

lemma carry_fst_comp (l : SumFrame A C D) (z : X.pt C) :
    Carry l⟬x, z⟭ (l.fst ≫ f) y ↔ Carry x f y := by
  rw [← X.blk_swap]
  exact carry_snd_comp l.swap z

lemma Carry.post (hf : Carry x f y) (e : B ≅ B') :
    Carry x (f ≫ e.hom) (e ◃ y) := by
  simpa using hf.transfer (.refl _) e (f' := f ≫ e.hom) (by simp)

lemma Carry.comp (hf : Carry x f y) {z : X.pt C} {g} (hg : Carry y g z) :
    Carry x (f ≫ g) z := by
  by_cases h : g = 0
  · simp [h]
  obtain ⟨_, ⟨r⟩⟩ := (gd_of_ne_zero h).sum
  have h₁ := (carry_comp_inl r z).mpr hf
  have h₂ := h₁.post (r.shearIso g)
  rw [hg r, Category.assoc, r.inl_shearIso_hom, Preadditive.comp_add,
    ← Category.assoc] at h₂
  rw [← carry_comp_inr r y]
  simpa using h₂.sub h₁

/-- Predicate structure on all states. -/
abbrev pred (X : Raw G) : Pred X.pt where
  carry := Carry
  carry_id := carry_id
  comp h k := Carry.comp h k
  zero := carry_zero
  add h k := Carry.add h k
  neg := Carry.neg

lemma trans (e : A ≅ B) (x : X.pt A) : X.pred.Trans x e (e ◃ x) where
  hom := by simpa using (Carry.id x).post e
  inv := by simpa using (Carry.id (e ◃ x)).post e.symm

lemma split (s : SumFrame A B T) (x : X.pt A) (y : X.pt B) :
    X.pred.Split s x y s⟬x, y⟭ where
  fst := by simpa using (carry_fst_comp s y).mpr (.id x)
  snd := by simpa using (carry_snd_comp s x).mpr (.id y)
  inl := by simpa using (carry_comp_inl s y).mpr (.id x)
  inr := by simpa using (carry_comp_inr s x).mpr (.id y)

lemma Carry.left (hf : Carry x f y) {x'} (h : x' ≤ x) : Carry x' f y :=
  X.pred.left h hf

lemma Carry.right (hf : Carry x f y) {y'} (h : y ≤ y') : Carry x f y' :=
  X.pred.right hf h

lemma carry_sup_left {x' : X.pt A} :
    Carry (x ⊔ x') f y ↔ Carry x f y ∧ Carry x' f y :=
  ⟨fun h => ⟨h.left le_sup_left, h.left le_sup_right⟩, fun h => by simpa using h.1.sup h.2⟩

lemma carry_inf_right {y' : X.pt B} :
    Carry x f (y ⊓ y') ↔ Carry x f y ∧ Carry x f y' :=
  ⟨fun h => ⟨h.right inf_le_left, h.right inf_le_right⟩, fun h => by simpa using h.1.inf h.2⟩

lemma grade (s : SumFrame A B T) (z : X.pt T) :
    X.pred.Grade s z (prj s z) (rst s z) where
  push := by
    intro _ g t
    change Carry _ _ _ ↔ Carry _ _ _
    rw [← carry_fst_comp s (prj s.swap z)]
    refine ⟨fun h => h.left (X.le_upper s z), fun h => ?_⟩
    -- bootstrap from lower block
    refine Carry.left ?_ (X.upper_le s z (rst s.swap z))
    rw [carry_sup_left, carry_fst_comp, ← carry_fst_comp s (rst s z)]
    exact ⟨h, h.left (X.lower_le s z)⟩
  pull := by
    intro _ g t
    change Carry _ _ _ ↔ Carry _ _ _
    rw [← carry_comp_inr s (rst s.swap z)]
    refine ⟨fun h => h.right (X.lower_le s z), fun h => ?_⟩
    refine Carry.right ?_ (X.le_lower s z (prj s.swap z))
    rw [carry_inf_right, carry_comp_inr, ← carry_comp_inr s (prj s z)]
    exact ⟨h, h.right (X.le_upper s z)⟩

/-! ## Sorting -/

lemma shear_sorts (s : SumFrame A B T) (x : X.pt A) (f : A ⟶ B) (y : X.pt B) :
    X.pred.Sorts x f y
      (rst s.swap (s.shearIso f ◃ s⟬x, y⟭))
      (prj s.swap (s.shearIso f ◃ s⟬x, y⟭)) :=
  Pred.sorts_of_grade (split s x y).swap (trans (s.shearIso f) _) (grade s.swap _)

lemma wt_vol_blk (s : SumFrame A B T) (x : X.pt A) (y : X.pt B) :
    wt T * vol s⟬x, y⟭ = wt A * vol x + wt B * vol y := by
  rw [vol_blk, mul_add, ← mul_assoc, s.wt_share, ← mul_assoc, s.swap.wt_share]

lemma wt_vol_grade (s : SumFrame A B T) (z : X.pt T) :
    wt A * vol (prj s z) + wt B * vol (rst s z) = wt T * vol z := by
  rw [← vol_grade s z, mul_add, ← mul_assoc, s.wt_share, ← mul_assoc, s.swap.wt_share]

lemma exists_sorts (x : X.pt A) (f : A ⟶ B) (y : X.pt B) :
    ∃ k i, X.pred.Sorts x f y k i ∧
      wt A * vol k + wt B * vol i = wt A * vol x + wt B * vol y := by
  by_cases hf : f = 0
  · subst f
    exact ⟨x, y, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨_, ⟨s⟩⟩ := (gd_of_ne_zero hf).sum
  refine ⟨_, _, shear_sorts s x f y, ?_⟩
  rw [add_comm, wt_vol_grade, vol_act, wt_vol_blk]

lemma wt_vol_sorts {k i} (h : X.pred.Sorts x f y k i) :
    wt A * vol k + wt B * vol i = wt A * vol x + wt B * vol y := by
  obtain ⟨_, _, h', hv⟩ := exists_sorts x f y
  obtain ⟨rfl, rfl⟩ := h.unique h'
  exact hv

lemma sorts_id (x y : X.pt A) : X.pred.Sorts x (𝟙 _) y (x ⊓ y) (x ⊔ y) where
  ker := by intros; rw [Category.comp_id]; exact carry_inf_right
  im := by intros; rw [Category.id_comp, and_comm]; exact carry_sup_left

lemma shear_id_grade (s : SumFrame A A T) (x y : X.pt A) :
    rst s.swap (s.shearIso (𝟙 _) ◃ s⟬x, y⟭) = x ⊓ y ∧
    prj s.swap (s.shearIso (𝟙 _) ◃ s⟬x, y⟭) = x ⊔ y :=
  (shear_sorts s x _ y).unique (sorts_id x y)

/-! ## Naturality -/

lemma Carry.map {G' : Rig} {Y : Raw G'} (h : Carry x f y) (F : G ⥤ G') [F.Additive]
    (g : ∀ {A}, X.pt A → Y.pt (F.obj A))
    (ha : ∀ {A B} (e : A ≅ B) (x), g (e ◃ x) = F.mapIso e ◃ g x)
    (hb : ∀ {A B T} (s : SumFrame A B T) (x y), g s⟬x, y⟭ = (s.image F)⟬g x, g y⟭) :
    Carry (g x) (F.map f) (g y) := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨_, ⟨s⟩⟩ := (gd_of_ne_zero hf).sum
  rw [carry_iff (s.image F), ← hb, ← s.map_shearIso, ← ha, h s]

lemma carry_map_iff {G' : Rig} {Y : Raw G'} (F : G ⥤ G') [F.Additive]
    (g : ∀ {A}, X.pt A → Y.pt (F.obj A))
    (ha : ∀ {A B} (e : A ≅ B) (x), g (e ◃ x) = F.mapIso e ◃ g x)
    (hb : ∀ {A B T} (s : SumFrame A B T) (x y), g s⟬x, y⟭ = (s.image F)⟬g x, g y⟭)
    (hi : ∀ A, Function.Injective (g (A := A))) :
    Carry (g x) (F.map f) (g y) ↔ Carry x f y := by
  refine ⟨fun h T s => hi T ?_, fun h => h.map F g ha hb⟩
  rw [ha, hb, s.map_shearIso, h _]

lemma Carry.mapSame {Y : Raw G} (h : Carry x f y)
    (g : ∀ {A}, X.pt A → Y.pt A)
    (ha : ∀ {A B} (e : A ≅ B) (x), g (e ◃ x) = e ◃ g x)
    (hb : ∀ {A B T} (s : SumFrame A B T) (x y), g s⟬x, y⟭ = s⟬g x, g y⟭) :
    Carry (g x) f (g y) :=
  h.map (𝟭 _) g ha hb

lemma monotone_of_blk {Y : Raw G} (g : ∀ {A}, X.pt A → Y.pt A)
    (ha : ∀ {A B} (e : A ≅ B) (x), g (e ◃ x) = e ◃ g x)
    (hb : ∀ {A B T} (s : SumFrame A B T) (x y), g s⟬x, y⟭ = s⟬g x, g y⟭)
    (A) : Monotone (g (A := A)) :=
  fun _ _ h => carry_id.mp ((Carry.of_le h).mapSame g ha hb)

lemma Carry.shift (h : Carry x f y) (t : ℝ) : Carry (shift t x) f (shift t y) :=
  h.mapSame (H2.shift t) (fun _ _ => (act_shift ..).symm)
    (fun _ _ _ => (blk_shift ..).symm)

@[simp]
lemma carry_shift (t : ℝ) : Carry (shift t x) f (shift t y) ↔ Carry x f y :=
  ⟨fun h => by simpa using h.shift (-t), fun h => h.shift t⟩

@[simp]
lemma carry_whiskerLeft (z : X.pt C) :
    Carry (z ⊗ₛ x) (C ◁ f) (z ⊗ₛ y) ↔ Carry x f y :=
  carry_map_iff (tensorLeft C) (z ⊗ₛ ·)
    (fun e _ => (Device.act_whiskerLeft e _ _).symm)
    (fun s _ _ => ten_blk s z ..)
    (fun _ _ _ => (Device.ten_left_inj z _ _).mp)

@[simp]
lemma carry_whiskerRight (z : X.pt C) :
    Carry (x ⊗ₛ z) (f ▷ C) (y ⊗ₛ z) ↔ Carry x f y :=
  carry_map_iff (tensorRight C) (· ⊗ₛ z)
    (fun e _ => (Device.act_whiskerRight e _ _).symm)
    (fun s _ _ => blk_ten X s _ _ z)
    (fun _ _ _ => (Device.ten_right_inj ..).mp)

lemma Carry.tensor {z : X.pt C} {w : X.pt D} {g}
    (h : Carry x f y) (h' : Carry z g w) :
    Carry (x ⊗ₛ z) (f ⊗ₘ g) (y ⊗ₛ w) := by
  rw [tensorHom_def]
  exact ((carry_whiskerRight z).mpr h).comp ((carry_whiskerLeft y).mpr h')

@[simp]
lemma carry_origin (X : Raw G) (f : A ⟶ B) : Carry (0 : X.pt A) f 0 := by
  intro _ s
  simp

lemma isClosed_carry (X : Raw G) (f : A ⟶ B) :
    IsClosed {p : X.pt A × X.pt B | Carry p.1 f p.2} := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨_, ⟨s⟩⟩ := (gd_of_ne_zero hf).sum
  simp only [carry_iff s]
  exact isClosed_eq ((X.continuous_act _).comp (X.continuous_blk s)) (X.continuous_blk s)

end BSD.H2.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
