import OAI.CategoryTheory.DG.DerivedDiagrams

/-!
A functorial factorization of the initial arrow gives a cofibrant replacement and its augmentation.
-/

/-! ## Roofs, resolutions and derived adjunctions -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor

universe v v' v'' u u' u''

set_option backward.isDefEq.respectTransparency false

open Limits MorphismProperty

variable {C : Type u} [Category.{v} C] [Relative C]
    {D : Type u'} [Category.{v'} D] [Relative D]

structure CofibrationAxioms (M : MorphismProperty C) : Prop where
  [mult : M.IsMultiplicative]
  [push : M.IsStableUnderCobaseChange]
  [trivial : (M ⊓ equivs C).IsStableUnderCobaseChange]
  [factor : HasFactorization M (equivs C)]

section
variable [HasCofFactorization C] [CofCategory C]

theorem cofibrationAxioms : CofibrationAxioms (cof C) where
  trivial := CofCategory.push
  factor := by
    let d := (functorialFactorizationData (cof C) (trivialFib C)).ofLE le_rfl CofCategory.trivial
    exact ⟨fun f => ⟨d.factorizationData f⟩⟩

end

namespace CofibrationAxioms
variable [HasInitial C] [HasPushouts C] {M : MorphismProperty C} (h : CofibrationAxioms M)
include h

-- Mapping cylinder variant.
theorem joint {x y z : C} (a : x ⟶ z) (b : y ⟶ z) :
    ∃ (t : C) (i : x ⟶ t) (j : y ⟶ t) (p : t ⟶ z),
      i ≫ p = a ∧ j ≫ p = b ∧ WeakEq p ∧
      (M (initial.to x) → M j) ∧ (M (initial.to y) → M i) := by
  rcases h with ⟨_, _, _, _⟩
  obtain ⟨t, c, p, e, hc, hp⟩ := factorizationData M (equivs C)
    (pushout.desc (f := initial.to x) (g := initial.to y) a b (initial.hom_ext ..))
  exact ⟨t, pushout.inl _ _ ≫ c, pushout.inr _ _ ≫ c, p, by simp [e], by simp [e], hp,
    fun hx => M.comp_mem _ _ (M.pushout_inr _ _ hx) hc,
    fun hy => M.comp_mem _ _ (M.pushout_inl _ _ hy) hc⟩

theorem brown (L : C ⥤ D)
    (hL : ∀ ⦃x y : C⦄, M (initial.to x) → ∀ ⦃f : x ⟶ y⦄, M f → WeakEq f → WeakEq (L.map f))
    {x y : C} (hx : M (initial.to x)) (hy : M (initial.to y)) {f : x ⟶ y}
    (hf : WeakEq f) : WeakEq (L.map f) := by
  obtain ⟨_, i, j, p, a, b, hp, mj, mi⟩ := h.joint f (𝟙 y)
  have wi := hL hx (mi hy) (hp.left.mp (a.symm ▸ hf))
  have wj := hL hy (mj hx) (hp.left.mp (b.symm ▸ WeakEq.id _))
  rw [← a, L.map_comp, wi.right, ← wj.right, ← L.map_comp, b, L.map_id]
  exact WeakEq.id _

theorem roof {x y : C} (hx : M (initial.to x)) (f : DerivedHom x y) :
    ∃ (z : C) (g : x ⟶ z) (i : y ⟶ z), M i ∧ WeakEq i ∧ f ≫ ho i = ho g := by
  let R {y} (f : DerivedHom x y) := ∃ (z : C) (g : x ⟶ z) (i : y ⟶ z),
    M i ∧ WeakEq i ∧ f ≫ ho i = ho g
  suffices ∀ {u v : C} (a : DerivedHom u v) (b : DerivedHom x u), R b → R (b ≫ a) by
    have a := h.mult
    have r := this f (𝟙 _) ⟨x, 𝟙 x, 𝟙 x, M.id_mem x, WeakEq.id x, id_comp _⟩
    rwa [id_comp] at r
  intro u v a
  induction a using DerivedHom.induct with
  | arr a =>
    rintro b ⟨z, g, i, mi, wi, e⟩
    have := h.trivial
    have m := (M ⊓ equivs C).pushout_inl a i ⟨mi, wi⟩
    exact ⟨_, g ≫ pushout.inr a i, pushout.inl a i, m.1, m.2, by
      rw [assoc, ← ho_comp, pushout.condition, ho_comp, ← assoc, e, ho_comp]⟩
  | @rev _ _ a wa =>
    rintro b ⟨z, g, i, mi, wi, e⟩
    obtain ⟨t, g', i', p, c, d, wp, mi', -⟩ := h.joint g (a ≫ i)
    have := wp.isIso
    exact ⟨t, g', i', mi' hx, wp.left.mp (by rw [d]; exact wa.comp wi), by
      rw [← cancel_mono (ho p), assoc, ← ho_comp, ← ho_comp, c, d, ho_comp,
        assoc, ← wa.isoHo_hom, Iso.inv_hom_id_assoc, e]⟩
  | comp a a' ih ih' =>
    intro b hb
    rw [← assoc]
    exact ih' _ (ih b hb)

theorem zig {x y : C} (f : DerivedHom x y) :
    ∃ (x' : C) (p : x' ⟶ x) (z : C) (g : x' ⟶ z) (i : y ⟶ z),
      WeakEq p ∧ WeakEq i ∧ ho p ≫ f ≫ ho i = ho g := by
  have := h.factor
  obtain ⟨x', j, p, -, hj, wp⟩ := factorizationData M (equivs C) (initial.to x)
  obtain ⟨z, g, i, -, wi, e⟩ := h.roof (by rwa [initial.hom_ext (initial.to _) j]) (ho p ≫ f)
  exact ⟨x', p, z, g, i, wp, wi, by rwa [← assoc]⟩

theorem reflect {I : Sort u''} {A : I → Type u'} [∀ i, Category.{v'} (A i)]
    (T : ∀ i, Ho C ⥤ A i)
    (det : ∀ ⦃x y : C⦄ (g : x ⟶ y), (∀ i, IsIso ((T i).map (ho g))) → WeakEq g)
    {x y : C} (f : DerivedHom x y) (hf : ∀ i, IsIso ((T i).map f)) : IsIso f := by
  obtain ⟨_, p, _, g, i, wp, wi, e⟩ := h.zig f
  have := wp.isIso
  have := wi.isIso
  have := (det g (fun i => by rw [← e, map_comp, map_comp]; infer_instance)).isIso
  have : f = inv (ho p) ≫ ho g ≫ inv (ho i) := by rw [← e]; simp
  rw [this]
  infer_instance

end CofibrationAxioms

section
variable {A : Type u} [Category.{v} A] [HasInitial A]

def initialArrow : A ⥤ Arrow A where
  obj x := Arrow.mk (initial.to x)
  map f := Arrow.homMk (𝟙 _) f (initial.hom_ext ..)
  map_id x := rfl
  map_comp f g := by ext <;> simp

namespace CofibrantReplacement
variable {M N : MorphismProperty A} (d : FunctorialFactorizationData M N)

def withFact (d : FunctorialFactorizationData M N) : A ⥤ A :=
  initialArrow ⋙ d.Z

def toId (d : FunctorialFactorizationData M N) : withFact d ⟶ 𝟭 A :=
  whiskerLeft initialArrow d.p

theorem good (x : A) : M (initial.to ((withFact d).obj x)) := by
  erw [initial.hom_ext (initial.to _) (d.i.app (initialArrow.obj x))]
  exact d.hi _

theorem aug (x : A) : N ((toId d).app x) :=
  d.hp (initialArrow.obj x)

end CofibrantReplacement

variable [HasCofFactorization A]

def cofibrantReplacement (A : Type u) [Category.{v} A] [HasInitial A] [HasCofFactorization A] :
    A ⥤ A :=
  CofibrantReplacement.withFact (functorialFactorizationData (cof A) (trivialFib A))

def augment : cofibrantReplacement A ⟶ 𝟭 A :=
  CofibrantReplacement.toId _

theorem cofibrant_replacement (x : A) : Cofibrant ((cofibrantReplacement A).obj x) :=
  CofibrantReplacement.good _ _

theorem trivialFib_augment (x : A) : trivialFib A (augment.app x) :=
  CofibrantReplacement.aug _ _

variable [Relative A] [CofCategory A]

theorem weakEq_augment (x : A) : WeakEq (augment.app x) :=
  trivialFib_weakEq (trivialFib_augment x)

instance (x : A) : IsIso (ho (augment.app x)) :=
  (weakEq_augment x).isIso

end

theorem homotopical_of_nat {F G : C ⥤ D} (t : F ⟶ G) (w : WeakEq t) :
    Homotopical F ↔ Homotopical G := by
  constructor
  · intro d x y f wf
    rw [← (w x).right, ← t.naturality, (w y).left]
    exact d wf
  · intro d x y f wf
    rw [← (w y).left, t.naturality, (w x).right]
    exact d wf

theorem homotopical_id : Homotopical (𝟭 C) := fun _ _ _ wf => wf

variable {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)

theorem universalArrow_unit (r : Homotopical R) {Q : C ⥤ C} (q : Q ⟶ 𝟭 C)
    (w : WeakEq q) (l : Homotopical (Q ⋙ L))
    {x : C} (hx : WeakEq (L.map (q.app x))) :
    UniversalArrow r.hoAction (ho (adj.unit.app x)) := by
  have := hx.isIso
  let e (z : D) := L.map (q.app (R.obj z)) ≫ adj.counit.app z
  constructor
  · intro z f
    let g := inv (ho (L.map (q.app x))) ≫ l.hoAction f ≫ ho (e z)
    refine ⟨g, ?_⟩
    let d : Homotopical Q := (homotopical_of_nat q w).mpr homotopical_id
    have h₁ : d.hoAction f ≫ ho (q.app _) = ho (q.app x) ≫ f :=
      HoAction.natural d.hoAction .refl (fun y => ho (q.app y))
        (by intros; simp [← ho_comp, q.naturality]) f

    have h₂ : d.hoAction f ≫ ho (adj.unit.app _) =
        ho (adj.unit.app _) ≫ r.hoAction (l.hoAction f) :=
      HoAction.natural d.hoAction (l.hoAction.trans r.hoAction) (fun y => ho (adj.unit.app (Q.obj y)))
        (by intros; simp [← ho_comp]) f
    have h₃ : ho (q.app x) ≫ ho (adj.unit.app x) =
        ho (adj.unit.app _) ≫ r.hoAction (ho (L.map (q.app x))) := by
      rw [Homotopical.hoAction_apply, Homotopical.map_ho, ← ho_comp, ← ho_comp]
      exact congrArg ho (adj.unit.naturality _)
    have := (w x).isIso
    erw [← cancel_epi (ho (q.app x)), ← assoc, h₃, assoc, ← r.hoAction.comp,
      IsIso.hom_inv_id_assoc, HoAction.comp, ← assoc, ← h₂, assoc, ← h₁,
      Homotopical.hoAction_apply r, Homotopical.map_ho, ← ho_comp]
    rw [show adj.unit.app _ ≫ R.map (e z) = q.app (R.obj z) by
      dsimp only [e]
      erw [R.map_comp, ← assoc, ← show q.app (R.obj z) ≫ adj.unit.app _ =
        adj.unit.app _ ≫ R.map (L.map (q.app (R.obj z))) from adj.unit.naturality _,
        assoc, adj.right_triangle_components, comp_id]]
  · have εnat {y z : D} (g : DerivedHom y z) :
        l.hoAction (r.hoAction g) ≫ ho (e z) = ho (e y) ≫ g :=
      HoAction.natural (r.hoAction.trans l.hoAction) .refl (fun z => ho (e z)) (by
        intro _ _ f
        simp only [HoAction.trans_apply, Homotopical.hoAction_apply, Homotopical.map_ho,
            HoAction.refl_apply,
          ← ho_comp, CategoryTheory.Functor.comp_map, e]
        erw [← assoc, ← map_comp, q.naturality, map_comp, assoc, assoc,
          show L.map (R.map f) ≫ _ = _ from adj.counit.naturality f]
        rfl) g
    have triangle :
        l.hoAction (ho (adj.unit.app x)) ≫ ho (e (L.obj x)) = ho (L.map (q.app x)) := by
      rw [Homotopical.hoAction_apply, Homotopical.map_ho, CategoryTheory.Functor.comp_map,
          ← ho_comp]
      dsimp only [e]
      erw [← assoc, ← map_comp, q.naturality, map_comp, assoc,
        adj.left_triangle_components, comp_id]
      rfl
    intro z a b hab
    rw [← cancel_epi (ho (L.map (q.app x))), ← triangle, assoc, assoc,
      ← εnat, ← εnat, ← assoc, ← assoc, ← HoAction.comp, ← HoAction.comp, hab]

theorem universalArrow_unit_homotopical (l : Homotopical L) (r : Homotopical R) (x : C) :
    UniversalArrow r.hoAction (ho (adj.unit.app x)) :=
  universalArrow_unit adj r (𝟙 (𝟭 C)) (WeakEq.id _) l (WeakEq.iso _)

theorem Cofibrant.universalArrow [HasCofFactorization C] [CofCategory C] [HasInitial C]
    [HasPushouts C]
    (r : Homotopical R)
    (hL : ∀ ⦃x y : C⦄, Cofibrant x → ∀ ⦃f : x ⟶ y⦄, cof C f → WeakEq f → WeakEq (L.map f))
    {x : C} (hx : Cofibrant x) :
    UniversalArrow r.hoAction (ho (adj.unit.app x)) := by
  have w : WeakEq (augment (A := C)) := weakEq_augment
  apply universalArrow_unit adj r augment w
  · exact fun _ _ _ wf => cofibrationAxioms.brown L hL (cofibrant_replacement _)
      (cofibrant_replacement _)
      ((homotopical_of_nat augment w).mpr homotopical_id wf)
  · exact cofibrationAxioms.brown L hL (cofibrant_replacement _) hx (w x)

end

end OAI.CategoryTheory.DG
