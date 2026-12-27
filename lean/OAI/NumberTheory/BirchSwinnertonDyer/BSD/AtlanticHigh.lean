module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.AtlanticSplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Enlarge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth
open Filter
namespace BSD.P4.Wide.Splitting
variable {C : Type*} [Category* C] [Preadditive C] {A B D X : C} {i : A ⟶ B} {p : B ⟶ D}
    (t : Splitting i p)

def changeSource (e : X ≅ A) {f : X ⟶ B} (hf : f = e.hom ≫ i) : Splitting f p where
  r := t.r ≫ e.inv
  s := t.s
  zero := by simp [hf,t.zero]
  i_r := by simp [hf,t.i_r_assoc]
  s_p := t.s_p
  total := by simp [hf,t.total]

def changeTarget (e : D ≅ X) {g : B ⟶ X} (hg : g = p ≫ e.hom) : Splitting i g where
  r := t.r
  s := e.inv ≫ t.s
  zero := by simp [hg,t.zero_assoc]
  i_r := t.i_r
  s_p := by simp [hg,t.s_p_assoc]
  total := by simp [hg,t.total]

end BSD.P4.Wide.Splitting

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C] [RankCat C] {V : Type}



namespace BSD.Depth.RCat
variable {T : TameSys C} [T.Law] [T.RankComplete] {r : Regime}
    {I : Type} [Finite I] (X : I → RCat T r) (i : I)

@[reassoc] lemma σπ_πCore (y) :
    σπ X i ≫ (X i).πCore y = (sigma X).πCore ⟨i,y⟩ :=
  byLiteral (DSeq.σπ_πCore (fun j => (X j).seq) i y)

@[reassoc] lemma ιCore_σι (x) :
    (X i).ιCore x ≫ σι X i = (sigma X).ιCore ⟨i,x⟩ :=
  byLiteral (DSeq.ιCore_σι (fun j => (X j).seq) i x)

@[reassoc] lemma mask_σπ (p : (sigma X).ι → Prop) :
    (sigma X).mask p ≫ σπ X i = σπ X i ≫ (X i).mask (fun x => p ⟨i,x⟩) :=
  πCore_ext fun y => by
    rw [Category.assoc,Category.assoc,σπ_πCore]
    by_cases h : p ⟨i,y⟩ <;> simp [h,σπ_πCore]

@[reassoc] lemma σι_mask (p : (sigma X).ι → Prop) :
    σι X i ≫ (sigma X).mask p = (X i).mask (fun x => p ⟨i,x⟩) ≫ σι X i :=
  ιCore_ext fun x => by
    rw [← Category.assoc,ιCore_σι,← Category.assoc]
    by_cases h : p ⟨i,x⟩ <;> simp [h,ιCore_σι]

variable (e : ∀ j, j = i) (p : (sigma X).ι → Prop)
include e

@[reassoc] lemma σπ_ι_single : σπ X i ≫ σι X i = 𝟙 _ :=
  σι_ext fun j => by rw [e j]; simp

def sigmaSingle (e : ∀ j, j = i) : sigma X ≅ X i where
  hom := σπ X i
  inv := σι X i
  hom_inv_id := σπ_ι_single X i e
  inv_hom_id := by simp


def restrSingle (e : ∀ j, j = i) (p : (sigma X).ι → Prop) :
    (sigma X).restr p ≅ (X i).restr (fun x => p ⟨i,x⟩) where
  hom := (sigma X).incl p ≫ σπ X i ≫ (X i).proj _
  inv := (X i).incl _ ≫ σι X i ≫ (sigma X).proj p
  hom_inv_id := by
    rw [Category.assoc,Category.assoc,proj_incl_assoc,
      ← σι_mask_assoc,σπ_ι_single_assoc X i e,mask_proj,incl_proj]
  inv_hom_id := by
    rw [Category.assoc,Category.assoc,proj_incl_assoc,mask_σπ_assoc,
      σι_σπ_assoc,mask_proj,incl_proj]

@[reassoc] lemma proj_restrSingle :
    (sigma X).proj p ≫ (restrSingle X i e p).hom = σπ X i ≫ (X i).proj _ := by
  simp [restrSingle,mask_σπ_assoc]

end BSD.Depth.RCat
namespace BSD.P4.Atlantic
open Wide Laurent

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Splitting.LiteralTame.both
    {T : TameSys C} [T.Law] [T.RankComplete]
    {I : Type} {u : I → ℝ} {X Y Z : I → DSeq C}
    {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i} {r : ∀ i, Splitting (f i) (g i)}
    (hr : Splitting.LiteralTame T u r) : Splitting.HasLiteral T u r :=
  ⟨hr.r, hr.s⟩

variable {o : V} {h : V → ℝ} {T : TameSys C} [T.Law] [T.RankComplete]
    {P : Pack C} [T.Packs P]
    {A B D : Atlantic o h T P} {s : Finset V} {a b c : Pole V}

/-! ## Enlarging the Laurent sum -/

variable (A) {t : Finset V}
section
variable (e : s ⊆ t)

def keep : A.locals s ⟶ A.locals t :=
  RCat.σdesc fun v => RCat.σι (fun v : t => A.LA v) ⟨v,e v.2⟩

def forget : A.locals t ⟶ A.locals s :=
  RCat.σlift fun v => RCat.σπ (fun v : t => A.LA v) ⟨v,e v.2⟩

@[reassoc (attr := simp)] lemma σι_keep (v : s) :
    RCat.σι _ v ≫ A.keep e = RCat.σι (fun v : t => A.LA v) ⟨v,e v.2⟩ :=
  RCat.σι_desc ..

@[reassoc (attr := simp)] lemma forget_σπ (v : s) :
    A.forget e ≫ RCat.σπ _ v = RCat.σπ (fun v : t => A.LA v) ⟨v,e v.2⟩ :=
  RCat.lift_σπ ..

@[reassoc (attr := simp)] lemma keep_forget :
    A.keep e ≫ A.forget e = 𝟙 _ :=
  byLiteral (Laurent.keep_forget A.wide e)

end

variable (hs : o ∈ s)

/-! ## Enlarging Γ -/

section
variable (e : Enlargement s t a b)

lemma enlarge_rmap :
    IsRMap T .L ((A.model s a hs).enlarge (A.model t b (e.sub hs)) e).mat := by
  obtain ⟨n,hn⟩ := (t.finite_toSet.image a).bddAbove
  exact ((A.tame_model s a hs).enlarge (A.tame_model t b (e.sub hs)) (fun _ => e)).isRMap ()
    ((A.model s a hs).enlarge_fringe _ e (le_max_left _ ⌈n⌉)
      (fun v hv _ => (hn ⟨v,hv,rfl⟩).trans ((Int.le_ceil n).trans
        (Int.cast_le.mpr (le_max_right ..))))).drop

def enlarge : A.Γ s a hs ⟶ A.Γ t b (e.sub hs) :=
  (A.enlarge_rmap hs e).toHom

lemma enlarge_mat :
    (A.enlarge hs e).mat =
      ((A.model s a hs).enlarge (A.model t b (e.sub hs)) e).mat := rfl

@[reassoc (attr := simp)] lemma enlarge_exp (v : V) :
    A.enlarge hs e ≫ A.exp t b (e.sub hs) v = A.exp s a hs v :=
  byLiteral ((A.model s a hs).enlarge_exp (A.model t b (e.sub hs)) e v)

@[reassoc (attr := simp)] lemma enlarge_forget :
    A.enlarge hs e ≫ A.incl t b (e.sub hs) ≫ A.forget e.sub = A.incl s a hs :=
  byLiteral ((A.model s a hs).enlarge_forget (A.model t b (e.sub hs)) e)

def enlargeSplit : SplitMono (A.enlarge hs e) :=
  ⟨A.incl t b _ ≫ A.forget e.sub ≫ A.ret s a _, by simp⟩

instance : Mono (A.enlarge hs e) := (A.enlargeSplit hs e).mono

@[reassoc] lemma enlarge_trans {u} (g : Enlargement t u b c) :
    A.enlarge hs e ≫ A.enlarge (e.sub hs) g = A.enlarge hs (e.trans g) :=
  byLiteral ((A.model s a hs).enlarge_trans (A.model t b _)
    (A.model u c (g.sub (e.sub hs))) e g)

lemma enlarge_same (p : Enlargement s s a b) :
    A.enlarge hs p = Hom.actΓ (𝟙 A) s a b hs := by
  rw [Hom.actΓ,Hom.locals_id,Category.id_comp]
  have h : A.forget p.sub = 𝟙 _ := RCat.σπ_ext (by simp)
  rw [← A.enlarge_forget hs p, h]
  simp

@[simp] lemma enlarge_refl (a : Pole V) : A.enlarge hs (.refl s a) = 𝟙 _ := by
  simp [enlarge_same]

variable [T.AllObj] [T.AllMap]

@[reassoc (attr := simp)] lemma embed_enlarge (hc : A.wide.High c) (g : Covers s a c) :
    A.embed s a hs hc g ≫ A.enlarge hs e = A.embed t b _ hc (e.covers g) :=
  byLiteral ((A.model s a hs).embed_enlarge (A.model t b (e.sub hs)) e hc g)

@[reassoc (attr := simp)] lemma enlarge_read {v : V} (hv : v ∉ t)
    {k} (l : ℝ) (hk : k ≤ -b v) :
    A.enlarge hs e ≫ A.read t b _ hv l hk =
      A.read s a hs (fun x => hv (e.sub x)) l (hk.trans (neg_le_neg (e.le hv))) :=
  byLiteral ((A.model s a hs).enlarge_read (A.model t b (e.sub hs)) e hv l hk)

end

/-! ## High pole SES -/

variable [T.AllObj] [T.AllMap]

def before {s : Finset V} (k : s → ℤ) (x : (A.locals s).ι) : Prop := x.2 < k x.1
def after {s : Finset V} (k : s → ℤ) (x : (A.locals s).ι) : Prop := k x.1 ≤ x.2

def frontSplit {k : s → ℤ} (e : (A.model s a hs).Edge b k) :
    Splitting (A.embed s a hs e.high e.covers)
      (A.incl s a hs ≫ (A.locals s).proj (A.before k)) :=
  let M := A.model s a hs
  (M.frontSplit A.frame e).liftLiteral
    ((A.tame_model s a hs).frontSplit A.tame (.const ..) (fun _ => e)).both
    (M.frontSplit_r_drop A.frame e) (M.frontSplit_s_fringe A.frame e).drop rfl rfl

def tailSplit {k : s → ℤ} (e : (A.model s a hs).Edge b k) :
    Splitting (A.expandAll s e.high ≫ (A.locals s).proj (A.after k))
      ((A.locals s).incl (A.after k) ≫ A.proj s a hs) :=
  let M := A.model s a hs
  (M.tailSplit A.frame e).liftLiteral
    ((A.tame_model s a hs).tailSplit A.tame (.const ..) (fun _ => e)).both
    (M.tailSplit_r_fringe A.frame e).drop (M.tailSplit_s_fringe A.frame e).drop rfl rfl

def highSingle (e : ∀ v ∈ s, v = o) (hb : A.wide.High b)
    (eq : ∀ v ∉ s, b v = a v) {k : ℤ} (hk : (k:ℝ) = -b o) :
    Splitting (A.embed s a hs hb (fun v hv => (eq v hv).le))
      (A.exp s a hs o ≫ (A.LA o).proj ((A.LA o).lt k)) :=
  have edge : (A.model s a hs).Edge b (fun _ => k) :=
    ⟨hb, eq, fun v => by rw [hk,e v v.2]⟩
  (A.frontSplit hs edge).changeTarget
    (RCat.restrSingle _ (⟨o,hs⟩ : s) (fun v => Subtype.ext (e v v.2)) _)
    (by rw [Category.assoc,RCat.proj_restrSingle,incl_σπ_assoc]; rfl)

end BSD.P4.Atlantic

end OAI.NumberTheory.BirchSwinnertonDyer
