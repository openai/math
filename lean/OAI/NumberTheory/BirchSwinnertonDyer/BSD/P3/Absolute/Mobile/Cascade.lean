module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mobile.Slide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Mobile.Wallpaper
import OAI.NumberTheory.BirchSwinnertonDyer.MapIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.HomologyLimit.Homology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.BaseChange
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# Varying thickness, limits and change of category
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open SharedCat

namespace Mobile
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {J K R : Finset ℝ}

attribute [local instance] Abelian.hasFiniteBiproducts


variable {X : Diagram J C} {A : C} {τ : Prop} {m n : ℤ}

structure Rich (τ : Prop) (a : Legs X A) (p : Fee C) : Prop where
  root : Rooted X
  expect : Expect τ (reach J) a p

variable {p : Fee C}

/-- Thickness knobs. -/
def Wind (I : Type) := I → ℕ

namespace Wind

variable {I : Type}

def ofFn (f : I → ℕ) : Wind I := f

instance : CoeFun (Wind I) (fun _ => I → ℕ) := ⟨fun d => d⟩

@[simp] lemma apply_ofFn (f : I → ℕ) (i) : ofFn f i = f i := rfl

instance : SemilatticeSup (Wind I) := inferInstanceAs (SemilatticeSup (I → ℕ))

instance : OrderBot (Wind I) := inferInstanceAs (OrderBot (I → ℕ))

lemma le_def {d e : Wind I} : d ≤ e ↔ ∀ i, d i ≤ e i := Iff.rfl

@[simp] lemma bot_apply (i : I) : (⊥ : Wind I) i = 0 := rfl

variable (D : (Wind I)ᵒᵖ ⥤ Diagram J C)

def Local (e : ℝ → I) : Prop :=
  ∀ ⦃d d' : Wind I⦄ (h : d ≤ d') (s : Faces J), (∀ i ∈ s.val, d (e i) = d' (e i)) →
    IsIso ((D.map (homOfLE h).op).app s)

private lemma step_all {e : ℝ → I} (inj : Set.InjOn e J)
    (l : Local D e) (rh : ∀ d, Rooted (D.obj d))
    {d d' : Wind I} (h : d ≤ d') :
    Q (reach J) (map (D.map (homOfLE h).op)) := by
  classical
  suffices ∀ (U : Finset ℝ), U ⊆ J → (∀ i ∈ J, i ∉ U → d (e i) = d' (e i)) →
      Q (reach J) (map (D.map (homOfLE h).op)) from this J le_rfl (fun _ hi k => (k hi).elim)
  intro U
  induction U using Finset.induction generalizing d' with
  | empty =>
    exact fun _ k => Q.of_app _ _ (fun s => l h s
      (fun j hj => k j (s.property.1 hj) (Finset.notMem_empty _)))
  | @insert i U _ ih =>
    intro sub k
    rw [Finset.insert_subset_iff] at sub
    let c : Wind I := ofFn (Function.update d' (e i) (d (e i)))
    have dc : d ≤ c := le_def.mpr (fun j => by
      by_cases a : j = e i
      · simp [c,a]
      · simpa [c,a] using le_def.mp h j)
    have cd : c ≤ d' := le_def.mpr (fun j => by
      by_cases a : j = e i
      · simpa [c,a] using le_def.mp h (e i)
      · simp [c,a])
    rw [show homOfLE h = homOfLE dc ≫ homOfLE cd by rfl, op_comp, D.map_comp]
    refine (step (i := i) (rh _) (rh _) _ ?_).comp (ih dc sub.2 ?_)
    · intro s off
      refine l cd s (fun j hj => ?_)
      have : e j ≠ e i := fun a => off (inj (s.property.1 hj) sub.1 a ▸ hj)
      simp [c,this]
    · intro j hj u
      by_cases a : e j = e i
      · simp [c,a]
      · simpa [c,a] using k j hj (by simp [ne_of_apply_ne e a,u])
end Wind

open _root_.HomologicalComplex HomologicalComplex

theorem part_not_new {κ : Type} [SmallCategory κ]
    [HasLimitsOfShape κ C] [HasExactLimitsOfShape κ C]
    {D : κ ⥤ Core J R ⥤ C} {c : Cone D} (h : IsLimit c)
    (g : ∀ i, ((zone J R).cochain (D.obj i)).ExactAt n) :
    ((zone J R).cochain c.pt).ExactAt n := by
  have := HomologyLimit.preserves_of_exact (C := C) (J := κ) (c := ComplexShape.up ℤ) n
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  exact (isLimitOfPreserves ((zone J R).cochainFunctor ⋙ homologyFunctor _ _ n) h).hom_ext
    (fun i => (g i).isZero_homology.eq_of_tgt _ _)

theorem rich_of_wind {I : Type} {e : ℝ → I} (inj : Set.InjOn e J)
    [HasLimitsOfShape (Wind I)ᵒᵖ C] [HasExactLimitsOfShape (Wind I)ᵒᵖ C]
    (size : 4 ≤ J.card)
    {D : (Wind I)ᵒᵖ ⥤ Diagram J C} (l : Wind.Local D e)
    {c : Cone D} (h : IsLimit c)
    {a : Legs c.pt A} {b : ∀ d, Legs (D.obj d) A}
    (eq : ∀ s, a.app s ≫ (c.π.app (.op ⊥)).app s = (b (.op ⊥)).app s)
    (good : ∀ d, Rich τ (b d) p) :
    Rich τ a p := by
  have rh d := (good d).root
  constructor
  · intro R ne sub n k
    let w := (Functor.whiskeringLeft _ _ C).obj (toFaces J R)
    exact part_not_new (n := n) (c := w.mapCone c)
      (isLimitOfPreserves w h)
      (fun i => rh i ne sub n k)
  · have pos := reach_pos size
    have z (d) : IsZero ((chain (D.obj d)).homology (reach J)) :=
      (good d).expect.vanish _ (by omega) le_rfl (by omega)
    refine (expect_iff (b := b (.op ⊥)) pos (c.π.app (.op ⊥)) (Iso.refl _) (fun s =>
      (eq s).trans (Category.id_comp _).symm) ?_).mpr (good _).expect
    intro n k
    have := HomologyLimit.preserves_of_exact (C := C) (J := (Wind I)ᵒᵖ) (c := ComplexShape.up ℤ) n
    let H := (F J).cochainFunctor (C := C) ⋙ homologyFunctor _ _ n
    have he : (D ⋙ H).IsEventuallyConstantTo (.op ⊥) := by
      intro d f
      rcases k.eq_or_lt with rfl|k
      · exact ⟨0,(z d).eq_of_src _ _, (z (.op ⊥)).eq_of_src _ _⟩
      exact (Wind.step_all _ inj l rh (leOfHom f.unop)).iso n k
    exact he.isIso_π_of_isLimit (isLimitOfPreserves H h)

/-! ## Transport along a fully faithful exact functor -/

variable {B : Type*} [Category* B] [Abelian B] (P : C ⥤ B)

def Fee.post (p : Fee C) : Fee B where
  test U V := ∃ X Y, p.test X Y ∧ Nonempty (U ≅ P.obj X) ∧ Nonempty (V ≅ P.obj Y)
  iso i j := by
    rintro ⟨_,_,h,⟨e⟩,⟨f⟩⟩
    exact ⟨_,_,h,⟨i.symm ≪≫ e⟩,⟨j.symm ≪≫ f⟩⟩

omit [Abelian C] [Abelian B] in
theorem Fee.Upgrade.post [P.Full] [P.Faithful] (h : p.Upgrade) : (p.post P).Upgrade := by
  rintro U V ⟨_,_,t,⟨i⟩,⟨j⟩⟩ g hg
  obtain ⟨f,mf⟩ := P.map_surjective (i.inv ≫ g ≫ j.hom)
  have hf : Mono (P.map f) := by rw [mf]; infer_instance
  have := h t f (P.mono_of_mono_map hf)
  have : IsIso (i.inv ≫ g ≫ j.hom) := by rw [← mf]; infer_instance
  have := IsIso.of_isIso_comp_left i.inv (g ≫ j.hom)
  exact IsIso.of_isIso_comp_right _ j.hom

variable [P.Additive]

def Legs.post (a : Legs X A) : Legs (X ⋙ P) (P.obj A) where
  app s := P.map (a.app s)
  along f := (P.map_comp _ _).symm.trans (congrArg P.map (a.along f))

variable [PreservesFiniteLimits P] [PreservesFiniteColimits P]

@[no_expose] def baseH {κ : Type} [Preorder κ] [Finite κ] (c : Cell κ)
    (X : κ ⥤ C) (n : ℤ) :
    (c.cochain (X ⋙ P)).homology n ≅ P.obj ((c.cochain X).homology n) :=
  ((homologyFunctor _ _ n).mapIso (c.cochainIso P X).symm) ≪≫
    (c.cochain X).mapHomologyIso P n

lemma Rooted.post (h : Rooted X) : Rooted (X ⋙ P) := by
  intro R ne sub n k
  rw [exactAt_iff_isZero_homology]
  exact (P.map_isZero (h ne sub n k).isZero_homology).of_iso
    (baseH P (zone J R) (toFaces J R ⋙ X) n)

private lemma base_aug (a : Legs X A) :
    P.map (aug a) ≫ ((chain X).mapCyclesIso P 0).inv ≫
      cyclesMap ((F J).cochainComparison P X) 0 = aug (a.post P) := by
  rw [← cancel_mono ((chain (X ⋙ P)).iCycles 0),
    aug_i, Category.assoc, Category.assoc, cyclesMap_i,
    mapCyclesIso_inv_iCycles_assoc]
  apply point_ext
  intro i hi
  rw [Category.assoc,Category.assoc, Cell.cochainComparison_π,
    start_point]
  change P.map (aug a) ≫ P.map ((chain X).iCycles 0) ≫ P.map ((F J).π X 0 (point hi)) =
    P.map (a.app _)
  rw [← P.map_comp,← P.map_comp,aug_i_assoc, start_point]

theorem Expect.post {a : Legs X A} (h : Expect τ m a p) :
    Expect τ m (a.post P) (p.post P) := by
  constructor
  · have := h.degree_zero
    rw [← base_aug]
    have : IsIso (cyclesMap ((F J).cochainComparison P X) 0) := by
      change IsIso ((cyclesFunctor _ _ 0).map _)
      infer_instance
    infer_instance
  · intro n hn hn' ht
    exact (P.map_isZero (h.vanish n hn hn' ht)).of_iso (baseH P (F J) X n)
  · exact fun ht => ⟨_,_,h.price ht,⟨Iso.refl _⟩,⟨baseH P (F J) X 1⟩⟩

theorem Rich.post {a : Legs X A} (h : Rich τ a p) : Rich τ (a.post P) (p.post P) :=
  ⟨h.root.post P,h.expect.post P⟩


/-- The exterior analogue of `Rich`. -/
structure Quiet (X : Diagram J C) : Prop where
  root : Rooted X
  vanish (n : ℤ) (hn : n ≤ reach J) : IsZero ((chain X).homology n)

theorem Quiet.post (h : Quiet X) : Quiet (X ⋙ P) :=
  ⟨h.root.post P,fun n k => (P.map_isZero (h.vanish n k)).of_iso (baseH P (F J) X n)⟩

/-! ## Tiles -/

lemma Rooted.iso {Y : Diagram J C} (h : Rooted X) (e : Y ≅ X) : Rooted Y := by
  intro R ne sub n k
  rw [exactAt_iff_isZero_homology]
  exact (h ne sub n k).isZero_homology.of_iso
    (((Functor.whiskeringLeft _ _ C).obj (toFaces J R) ⋙
      (zone J R).cochainFunctor ⋙ homologyFunctor _ _ n).mapIso e)

lemma Quiet.iso {Y : Diagram J C} (h : Quiet X) (e : Y ≅ X) : Quiet Y :=
  ⟨h.root.iso e,fun n k => (h.vanish n k).of_iso
    (((F J).cochainFunctor ⋙ homologyFunctor _ _ n).mapIso e)⟩


theorem Rich.iso {Y : Diagram J C} {a : Legs X A} {b : Legs Y A}
    (size : 4 ≤ J.card)
    (h : Rich τ b p) (f : X ⟶ Y) (iso : ∀ s, IsIso (f.app s))
    (ok : ∀ s, a.app s ≫ f.app s = b.app s) :
    Rich τ a p := by
  have := (NatTrans.isIso_iff_isIso_app f).mpr iso
  constructor
  · exact h.root.iso (asIso f)
  · exact h.expect.mapped (reach_pos size) _ ok (Q.of_app _ _ iso)

namespace Wallpaper
variable [HasLimitsOfSize.{0,0} C]
variable {T : Type} (W : Wallpaper J T A)
variable {i : ℝ}

section
variable (i) {S : Set (ℝ → T)} (U : T → Set (ℝ → T))
    (part : ∀ x a, a ∈ U x ↔ a ∈ S ∧ a i = x)
include part

private lemma factors [HasExactLimitsOfShape (Discrete T) C]
    (hi : i ∈ R)
    (g : ∀ x, (focus (W.paper (U x)) R).ExactAt n) :
    (focus (W.paper S) R).ExactAt n := by
  let sub (x) : U x ⊆ S := fun _ h => ((part _ _).mp h).1
  let w := (Functor.whiskeringLeft _ _ C).obj (toFaces J R)
  let c : Fan (fun x => w.obj (W.paper (U x))) := Fan.mk (w.obj (W.paper S))
    (fun x => w.map (W.res (sub x)))
  refine part_not_new (n := n) (c := c) (evaluationJointlyReflectsLimits c ?_) (fun x => g x.as)
  intro s
  apply IsLimit.ofExistsUnique
  intro d
  let f (x : T) : d.pt ⟶ W.board (U x) s.val := d.π.app (.mk x)
  change ∃! l : d.pt ⟶ W.board S s.val, ∀ x : Discrete T,
    l ≫ (W.res (sub x.as)).app s.val = f x.as
  have at_self (a) (ha : a ∈ S) : a ∈ U (a i) := (part _ _).mpr ⟨ha,rfl⟩
  let e (a) (ha : a ∈ S) := f (a i) ≫ W.π s.val a (at_self a ha)
  have at_e (x a) (ha : a ∈ U x) :
      e a (sub x ha) = f x ≫ W.π s.val a ha := by
    obtain rfl := ((part _ _).mp ha).2
    rfl
  let l := W.lift e (by
    intro a b k ha hb
    have eq := k i (s.root hi)
    rw [at_e (a i) a (at_self _ ha),
        at_e (a i) b ((part _ _).mpr ⟨hb,eq.symm⟩),Category.assoc,change_to])
  refine ⟨l, fun x => W.ext_board (fun a ha => ?_), fun m hm => W.ext_board (fun a ha => ?_)⟩
  · unfold l
    rw [Category.assoc,res_π,lift_π,at_e _ _ ha]
  · unfold l
    specialize hm (.mk (a i))
    dsimp only at hm
    rw [lift_π,at_e _ _ (at_self _ ha),← hm,Category.assoc,res_π]
end


private lemma empty_focus {S : Set (ℝ → T)} (h : ¬S.Nonempty) :
    (focus (W.paper S) R).ExactAt n := by
  let H := (zone J R).cochainFunctor (C := C) ⋙ homologyFunctor _ _ n
  rw [exactAt_iff_isZero_homology]
  exact H.map_isZero (X := toFaces J R ⋙ W.paper S)
    (IsZero.iff_id_eq_zero _ |>.mpr (NatTrans.ext (funext fun _ =>
      W.ext_board (fun a ha => (h ⟨a,ha⟩).elim))))

/-- A nonempty rectangular family of tile choices on J. E.g. a product
of nonempty collections of lifted tiles, one per vertex. -/
structure Suites (J : Finset ℝ) (S : Set (ℝ → T)) : Prop where
  nonempty : S.Nonempty
  update : ∀ ⦃i⦄, i ∈ J → ∀ ⦃a b⦄, a ∈ S → b ∈ S → Function.update a i (b i) ∈ S

lemma suites_all [Nonempty T] : Suites J (Set.univ : Set (ℝ → T)) :=
  ⟨Set.univ_nonempty,fun _ _ _ _ _ _ => trivial⟩

theorem rich [HasExactLimitsOfShape (Discrete T) C] {S : Set (ℝ → T)}
    (size : 4 ≤ J.card)
    (one : ∀ a, Rich τ (W.single a) p) (suite : Suites J S) :
    Rich τ (W.hang S) p := by
  suffices ∀ U : Finset ℝ, U ⊆ J →
      (∀ i ∈ J, i ∉ U → ∀ a ∈ S, ∀ b ∈ S, a i = b i) → Rich τ (W.hang S) p from
    this J le_rfl (fun i h k => (k h).elim)
  intro U
  induction U using Finset.induction generalizing S with
  | empty =>
    intro _ c
    obtain ⟨b,hb⟩ := suite.nonempty
    exact Rich.iso size (one b) (W.pick hb)
      (fun s => W.iso_π hb (fun _ ha i hi => c i (s.property.1 hi) (by simp) b hb _ ha))
      (fun _ => W.app_π ..)
  | @insert i U hi ih =>
    intro sub c
    rw [Finset.insert_subset_iff] at sub
    let V (x) := {a ∈ S | a i = x}
    have each x (h : (V x).Nonempty) : Rich τ (W.hang (V x)) p := by
      refine ih ⟨h,?_⟩ sub.2 ?_
      · intro j hj a b ha hb
        refine ⟨suite.update hj ha.1 hb.1,?_⟩
        by_cases e : i = j
        · subst j; simpa using hb.2
        · simpa [e] using ha.2
      · intro j hj hu a ha b hb
        by_cases e : j = i
        · subst j; exact ha.2.trans hb.2.symm
        · exact c j hj (by simp [e,hu]) _ ha.1 _ hb.1
    obtain ⟨b,hb⟩ := suite.nonempty
    have base := each (b i) ⟨b,hb,rfl⟩
    have k : V (b i) ⊆ S := fun _ h => h.1
    have off : Off i (W.res k) := by
      intro s d
      apply W.iso_res_app
      intro a h
      refine ⟨_, ⟨suite.update sub.1 h hb, by simp⟩, ?_⟩
      intro j hj
      exact Function.update_of_ne (ne_of_mem_of_not_mem hj d) _ _
    have rooted : Rooted (W.paper S) := by
      intro R ne subR n hn
      refine step_focus _ off ?_ (base.root ne subR n hn)
      refine W.factors i V (fun _ _ => Iff.rfl) (Finset.mem_insert_self ..) (fun x => ?_)
      by_cases h : (V x).Nonempty
      · exact (each x h).root (Finset.insert_nonempty ..)
          (Finset.insert_subset_iff.mpr ⟨sub.1,subR⟩) n hn
      · exact W.empty_focus h
    exact ⟨rooted, base.expect.mapped (reach_pos size) (W.res k)
      (W.hang_res k) (step rooted base.root _ off)⟩

end Wallpaper
end Mobile
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
