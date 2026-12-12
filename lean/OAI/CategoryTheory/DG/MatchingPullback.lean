import OAI.CategoryTheory.DG.SplitColimits
import OAI.CategoryTheory.DG.SubsetDiagram.Factorization

/-!
The right adjoint to postcomposition on subset diagrams is computed recursively by pullbacks over
matching objects.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor Limits MonoidalCategory
universe v w u s

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type s} [Category.{w} D] [MonoidalCategory D] [SymmetricCategory D]
  {I : Type}

namespace SubsetDiagram
open OplaxMonoidal

variable (L : C ⥤ D) [L.Braided]
  {X X' : SubsetDiagram I C} {Y Y' : SubsetDiagram I D} {x a b : Set I}

def postObj (X : SubsetDiagram I C) : SubsetDiagram I D where
  obj x := L.obj (X.obj x)
  unit := asIso (L.map X.unit.hom ≫ η L)
  split p := L.map (X.split p) ≫ δ L _ _
  flip p := by rw [X.flip p, L.map_comp_assoc, SplitExtension.Unnormalized.preservesBraiding L _ _, assoc]
  coassoc p q r s := by
    rw [comp_whiskerRight, assoc, assoc,
      δ_natural_left_assoc, associativity, MonoidalCategory.whiskerLeft_comp,
      assoc, δ_natural_right_assoc]
    simp only [← L.map_comp_assoc]
    rw [X.coassoc p q r s]

variable (I) in
def post : SubsetDiagram I C ⥤ SubsetDiagram I D where
  obj := postObj L
  map f := {
    app := fun x => L.map (f.app x)
    unit := by
      change L.map _ ≫ L.map _ ≫ _ = _
      rw [← L.map_comp_assoc, f.unit]
      rfl
    split := fun p => by
      change L.map _ ≫ L.map _ ≫ _ = (L.map _ ≫ _) ≫ _
      rw [← L.map_comp_assoc, f.split p, L.map_comp_assoc, assoc]
      erw [δ_natural]
  }
  map_id _ := hom_app_ext (fun _ => L.map_id _)
  map_comp _ _ := hom_app_ext (fun _ => L.map_comp _ _)

@[reassoc]
lemma post_split (X : SubsetDiagram I C) (p : ProperSplit x a b) :
    ((post I L).obj X).split p = L.map (X.split p) ≫ δ L _ _ := rfl

lemma post_map_app (f : X ⟶ X') (x : Set I) :
    ((post I L).map f).app x = L.map (f.app x) := rfl

def postIndex (X : SubsetDiagram I C) (x : Set I) :
    (X.index x).multicospan ⋙ L ⟶ (((post I L).obj X).index x).multicospan where
  app
    | .left _ => δ L _ _
    | .right (.inl _) => δ L _ _
    | .right (.inr _) => δ L _ _ ≫ _ ◁ δ L _ _
  naturality := by
    intro a b f
    cases f with
    | id =>
      change L.map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
      rw [L.map_id, id_comp, comp_id]
    | fst t =>
      rcases t with t|t
      · change L.map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
        rw [L.map_id, id_comp, comp_id]
        rfl
      change L.map ((X.split t.r) ▷ _ ≫ _) ≫ δ L _ _ ≫ _ ◁ δ L _ _ =
        δ L _ _ ≫ (((post I L).obj X).split t.r) ▷ _ ≫ _
      erw [post_split, comp_whiskerRight, assoc, δ_natural_left_assoc, associativity,
        L.map_comp_assoc]
    | snd t =>
      rcases t with t|t
      · exact SplitExtension.Unnormalized.preservesBraiding L _ _
      change L.map (_ ◁ X.split t.s) ≫ δ L _ _ ≫ _ ◁ δ L _ _ =
        δ L _ _ ≫ _ ◁ (((post I L).obj X).split t.s)
      rw [post_split, MonoidalCategory.whiskerLeft_comp, δ_natural_right_assoc]

instance (X : SubsetDiagram I C) (x : Set I) : IsIso (postIndex L X x) := by
  have inst : ∀ t, IsIso ((postIndex L X x).app t) := by
    rintro (t|t)
    · exact inferInstanceAs (IsIso (δ L (X.obj t.a) (X.obj t.b)))
    rcases t with t|t
    · exact inferInstanceAs (IsIso (δ L (X.obj t.b) (X.obj t.a)))
    exact inferInstanceAs (IsIso (δ L (X.obj t.a) _ ≫ _ ◁ δ L (X.obj t.b) (X.obj t.c)))
  exact NatIso.isIso_of_isIso_app (postIndex L X x)

variable [HasLimitsOfSize.{0, 0} C] [HasLimitsOfSize.{0, 0} D]

/-- Comparison map on matching objects. -/
def postMatching (X : SubsetDiagram I C) (x : Set I) :
    L.obj (X.matching x) ⟶ ((post I L).obj X).matching x :=
  limit.post (X.index x).multicospan L ≫ lim.map (postIndex L X x)

instance [Finite I] [PreservesFiniteLimits L] (X : SubsetDiagram I C) (x : Set I) :
    IsIso (postMatching L X x) := by
  let := index_small x
  exact inferInstanceAs (IsIso (limit.post _ L ≫ lim.map (postIndex L X x)))

@[reassoc]
theorem postMatching_leg (X : SubsetDiagram I C) (p : ProperSplit x a b) :
    postMatching L X x ≫ (((post I L).obj X).leg p) =
      L.map (X.leg p) ≫ δ L _ _ := by
  change (limit.post _ L ≫ limMap (postIndex L X x)) ≫ limit.π _ (.left ⟨a, b, p⟩) = _
  rw [assoc, limMap_π, limit.post_π_assoc]
  rfl

@[reassoc]
theorem postMatching_toMatching (X : SubsetDiagram I C) (x : Set I) :
    L.map (X.toMatching x) ≫ postMatching L X x =
      ((post I L).obj X).toMatching x := by
  apply hom_ext
  intro a b p
  erw [assoc, postMatching_leg, ← L.map_comp_assoc, toMatching_leg, toMatching_leg, post_split]

@[reassoc]
theorem postMatching_natural (f : X ⟶ X') (x : Set I) :
    L.map (f.matching x) ≫ postMatching L X' x =
      postMatching L X x ≫ ((post I L).map f).matching x := by
  apply hom_ext
  intro a b p
  erw [assoc, postMatching_leg, ← L.map_comp_assoc, Hom.matching_leg, L.map_comp_assoc,
    assoc, Hom.matching_leg, postMatching_leg_assoc,
    post_map_app, post_map_app, δ_natural L]

variable {L} {R : D ⥤ C} (ad : L ⊣ R)

/-- Comparison under a map from post, transposed. -/
def matchingAdjoint (e : (post I L).obj X ⟶ Y) (x : Set I) :
    X.matching x ⟶ R.obj (Y.matching x) :=
  ad.homEquiv _ _ (postMatching L X x ≫ e.matching x)

@[reassoc]
theorem toMatching_matchingAdjoint (e : (post I L).obj X ⟶ Y) (x : Set I) :
    X.toMatching x ≫ matchingAdjoint ad e x =
      ad.homEquiv _ _ (e.app x) ≫ R.map (Y.toMatching x) := by
  unfold matchingAdjoint
  erw [← ad.homEquiv_naturality_left, postMatching_toMatching_assoc, e.toMatching_naturality,
    ad.homEquiv_naturality_right]

@[reassoc]
theorem matchingAdjoint_natural {e : (post I L).obj X ⟶ Y} {e' : (post I L).obj X' ⟶ Y'}
    (i : X ⟶ X') (j : Y ⟶ Y') (w : (post I L).map i ≫ e' = e ≫ j) (x : Set I) :
    i.matching x ≫ matchingAdjoint ad e' x = matchingAdjoint ad e x ≫ R.map (j.matching x) := by
  rw [matchingAdjoint, matchingAdjoint, ← ad.homEquiv_naturality_left,
      ← ad.homEquiv_naturality_right,
    postMatching_natural_assoc, ← comp_matching, w, comp_matching, assoc]

@[reassoc]
theorem matchingAdjoint_comp {e : (post I L).obj X ⟶ Y} {e' : (post I L).obj X' ⟶ Y}
    (i : X ⟶ X') (w : (post I L).map i ≫ e' = e) (x : Set I) :
    i.matching x ≫ matchingAdjoint ad e' x = matchingAdjoint ad e x := by
  rw [matchingAdjoint, matchingAdjoint, ← ad.homEquiv_naturality_left,
    postMatching_natural_assoc, ← comp_matching, w]

def MatchingPullback (e : (post I L).obj X ⟶ Y) : Prop :=
  ∀ x : Set I, x.Nonempty →
    IsPullback (X.toMatching x) (ad.homEquiv _ _ (e.app x)) (matchingAdjoint ad e x)
      (R.map (Y.toMatching x))

private lemma partial_matchingAdjoint (e : (post I L).obj X ⟶ Y) (e' : (post I L).obj X' ⟶ Y)
    (f : LocalMap X X' (properPieces x))
    (h : ∀ y hy, L.map (f.app y hy) ≫ e'.app y = e.app y) :
    f.matching ≫ matchingAdjoint ad e' x = matchingAdjoint ad e x := by
  rw [matchingAdjoint, matchingAdjoint, ← ad.homEquiv_naturality_left]
  congr 1
  apply hom_ext
  intro a b p
  rw [assoc, assoc, assoc]
  erw [e'.matching_leg, e.matching_leg, postMatching_leg_assoc,
    postMatching_leg_assoc, ← L.map_comp_assoc, f.matching_leg, L.map_comp_assoc,
    ← δ_natural_assoc L, tensorHom_comp_tensorHom, h, h]

section
variable {ad} {e : (post I L).obj X ⟶ Y} [Finite I]

theorem MatchingPullback.ext (h : MatchingPullback ad e) {f g : X' ⟶ X}
    (w : (post I L).map f ≫ e = (post I L).map g ≫ e) : f = g := by
  apply hom_app_ext
  intro x
  induction x using (wellFounded_lt (α := Set I)).induction with
  | h x ih =>
    rcases x.eq_empty_or_nonempty with rfl|hx
    · rw [← cancel_mono X.unit.hom, f.unit, g.unit]
    apply (h x hx).hom_ext
    · apply hom_ext
      intro a b p
      rw [assoc, assoc, toMatching_leg, f.split, g.split, ih a p.left_ssub, ih b p.right_ssub]
    · erw [← ad.homEquiv_naturality_left, ← ad.homEquiv_naturality_left]
      exact congrArg (fun e₁ => ad.homEquiv _ _ (e₁.app x)) w

theorem MatchingPullback.factor (h : MatchingPullback ad e) (e' : (post I L).obj X' ⟶ Y) :
    ∃ f, (post I L).map f ≫ e = e' := by
  let app₀ := X'.unit.hom ≫ X.unit.inv
  let req (x) (m : X'.obj x ⟶ X.obj x) :=
    (x.Nonempty → L.map m ≫ e.app x = e'.app x) ∧
      (∀ e : x = ∅, m = e ▸ app₀)
  have build : ∃ f : LocalMap X' X Set.univ, ∀ x hx, req x (f.app x hx) := by
    refine LocalMap.fill _ (fun _ _ => Set.subset_univ _) req ?_
    intro x _ f hf
    rcases x.eq_empty_or_nonempty with rfl|hx
    · refine ⟨app₀, ⟨fun h => (h.ne_empty rfl).elim, fun _ => rfl⟩, ?_⟩
      exact hom_ext _ fun p => (p.nonempty.ne_empty rfl).elim
    obtain ⟨g, hg, hw⟩ := (h x hx).exists_lift (X'.toMatching x ≫ f.matching)
      (ad.homEquiv _ _ (e'.app x)) (by
        rw [assoc, partial_matchingAdjoint ad e' e f (fun _ hi => (hf _ hi).1 hi.2), toMatching_matchingAdjoint])
    refine ⟨g, ⟨fun _ => ?_, fun k => (hx.ne_empty k).elim⟩, hg⟩
    rw [← ad.homEquiv_naturality_left] at hw
    exact (ad.homEquiv _ _).injective hw

  obtain ⟨f, hf⟩ := build
  let F : X' ⟶ X := {
    app := fun x => f.app x trivial
    unit := by rw [(hf ∅ trivial).2 rfl]; simp [app₀]
    split := fun p => f.split p trivial trivial trivial
  }
  refine ⟨F, hom_app_ext fun x => ?_⟩
  rcases x.eq_empty_or_nonempty with rfl|hx
  · rw [← cancel_mono Y.unit.hom, Hom.unit, Hom.unit]
  exact (hf x trivial).1 hx

def MatchingPullback.terminal (h : MatchingPullback ad e) :
    IsTerminal (CostructuredArrow.mk e) := by
  refine IsTerminal.ofUniqueHom
    (fun a => CostructuredArrow.homMk _ (h.factor a.hom).choose_spec) ?_
  intro a f
  exact CostructuredArrow.hom_ext _ _ (h.ext
    ((CostructuredArrow.w f).trans (CostructuredArrow.w _).symm))

end

private structure Piece (e : (post I L).obj X ⟶ Y) (x : Set I) where
  obj : C
  i : X.obj x ⟶ obj
  via : obj ⟶ X.matching x
  new : L.obj obj ⟶ Y.obj x
  i_via : i ≫ via = X.toMatching x
  i_new : L.map i ≫ new = e.app x
  empty : x = ∅ → IsIso i
  prop : x.Nonempty →
    IsPullback via (ad.homEquiv _ _ new) (matchingAdjoint ad e x) (R.map (Y.toMatching x))

private def piece (e : (post I L).obj X ⟶ Y) (x : Set I) : Piece ad e x := by
  classical
  by_cases hx : x.Nonempty
  · refine ⟨pullback (matchingAdjoint ad e x) _, pullback.lift _ _
        (toMatching_matchingAdjoint ad e x),
      pullback.fst _ _, (ad.homEquiv _ _).symm (pullback.snd _ _),
      pullback.lift_fst .., ?_, fun h => (hx.ne_empty h).elim, fun _ => ?_⟩
    · rw [← ad.homEquiv_naturality_left_symm, pullback.lift_snd, Equiv.symm_apply_apply]
    · rw [Equiv.apply_symm_apply]
      exact IsPullback.of_hasPullback _ _
  · exact ⟨X.obj x, 𝟙 _, X.toMatching x, e.app x,
      id_comp _, by erw [L.map_id, id_comp], fun _ => by infer_instance, fun h => (hx h).elim⟩

section
variable {ad} {e : (post I L).obj X ⟶ Y}

@[reassoc]
private lemma piece_leg (p : ProperSplit x a b) (q : Piece ad e x) :
    q.new ≫ Y.split p =
      L.map q.via ≫ L.map (X.leg p) ≫ δ L _ _ ≫ (e.app a ⊗ₘ e.app b) := by
  have w := (q.prop p.nonempty).w
  rw [matchingAdjoint, ← ad.homEquiv_naturality_left, ← ad.homEquiv_naturality_right] at w
  have w' := (ad.homEquiv _ _).injective w
  rw [← Y.toMatching_leg p, ← assoc, ← w', assoc, assoc,
    Hom.matching_leg, postMatching_leg_assoc]

private lemma assemble (q : ∀ x, Piece ad e x) :
    ∃ (Z : SubsetDiagram I C) (i : X ⟶ Z) (e' : (post I L).obj Z ⟶ Y),
      (post I L).map i ≫ e' = e ∧
      ∀ x : Set I, x.Nonempty → ∃ via : Z.obj x ⟶ X.matching x,
        i.app x ≫ via = X.toMatching x ∧ via ≫ i.matching x = Z.toMatching x ∧
        IsPullback via (ad.homEquiv _ _ (e'.app x)) (matchingAdjoint ad e x)
          (R.map (Y.toMatching x)) := by
  let k : Discrete Unit := ⟨()⟩
  let A := (CategoryTheory.Functor.const (Discrete Unit)).obj X

  let r (x : Set I) : LocalReplacement A x := {
    core := (CategoryTheory.Functor.const _).obj (q x).obj
    incl := fun _ => (q x).i
    via := fun _ => (q x).via
    fac := fun _ => (q x).i_via
    empty := fun h _ => (q x).empty h
    incl_natural := fun _ => (id_comp _).trans (comp_id _).symm
    via_natural := fun _ => by
      change 𝟙 _ ≫ (q x).via = (q x).via ≫ (𝟙 X : X ⟶ X).matching x
      rw [id_matching, id_comp, comp_id]
  }
  let Z := (replace r).obj k
  let i : X ⟶ Z := (replaceIncl r).app k
  let j := (post I L).map i
  have : IsIso (j.app ∅) := by
    have := (q ∅).empty rfl
    exact inferInstanceAs (IsIso (L.map (q ∅).i))
  let e' : (post I L).obj Z ⟶ Y := {
    app := fun x => (q x).new
    unit := by
      erw [← cancel_epi (j.app ∅), j.unit, ← assoc]
      change (L.map (q ∅).i ≫ _) ≫ _ = _
      erw [(q ∅).i_new, e.unit]
    split := by
      intro x a b p
      erw [post_split, piece_leg p]
      change _ = (L.map ((q x).via ≫ X.leg p ≫ ((q a).i ⊗ₘ (q b).i)) ≫ _) ≫ _
      erw [assoc, L.map_comp_assoc, L.map_comp_assoc, ← δ_natural_assoc L,
        tensorHom_comp_tensorHom, (q a).i_new, (q b).i_new]
  }

  exact ⟨Z, i, e', hom_app_ext (fun x => (q x).i_new),
    fun x hx => ⟨(q x).via, (q x).i_via, replace_toMatching r k x, (q x).prop hx⟩⟩

end

section
omit [HasLimitsOfSize.{0,0} C] [HasLimitsOfSize.{0,0} D]

@[reassoc]
theorem post_square {e : (post I L).obj X ⟶ Y} {e' : (post I L).obj X' ⟶ Y'}
    (i : X ⟶ X') (j : Y ⟶ Y') (w : (post I L).map i ≫ e' = e ≫ j) (x : Set I) :
    i.app x ≫ ad.homEquiv _ _ (e'.app x) = ad.homEquiv _ _ (e.app x) ≫ R.map (j.app x) := by
  rw [← ad.homEquiv_naturality_left, ← ad.homEquiv_naturality_right]
  exact congrArg (fun a => ad.homEquiv _ _ (Hom.app a x)) w

@[reassoc]
private theorem square {e : (post I L).obj X ⟶ Y} {e' : (post I L).obj X' ⟶ Y}
    (i : X ⟶ X') (w : (post I L).map i ≫ e' = e) (x : Set I) :
    i.app x ≫ ad.homEquiv _ _ (e'.app x) = ad.homEquiv _ _ (e.app x) := by
  rw [← ad.homEquiv_naturality_left]
  exact congrArg (fun a => ad.homEquiv _ _ (Hom.app a x)) w

include ad in
private lemma base [HasInitial C] (Y : SubsetDiagram I D) :
    Nonempty (CostructuredArrow (post I L) Y) := by
  classical
  have := ad.isLeftAdjoint
  let A (x : Set I) := if x = ∅ then 𝟙_ C else ⊥_ C
  let hA {x : Set I} (hx : x.Nonempty) : IsInitial (A x) := by
    unfold A
    rw [ite_eq_right hx.ne_empty]
    exact initialIsInitial
  let X : SubsetDiagram I C := {
    obj := A
    unit := eqToIso (ite_eq_left rfl)
    split := fun p => (hA p.nonempty).to _
    flip := fun p => (hA p.nonempty).hom_ext ..
    coassoc := fun p _ _ _ => (hA p.nonempty).hom_ext ..
  }
  let Z := (post I L).obj X
  let hZ {x : Set I} (hx : x.Nonempty) : IsInitial (Z.obj x) :=
    IsInitial.isInitialObj L (A x) (hA hx)
  let g : Z.obj ∅ ⟶ Y.obj ∅ := Z.unit.hom ≫ Y.unit.inv
  let e : Z ⟶ Y := {
    app := fun x => if hx : x = ∅ then hx ▸ g else (hZ (Set.nonempty_iff_ne_empty.mpr hx)).to _
    unit := by simp [g]
    split := fun p => (hZ p.nonempty).hom_ext ..
  }
  exact ⟨CostructuredArrow.mk (Y := X) e⟩

end

variable [Finite I] [HasInitial C]

theorem exists_matchingPullback (Y : SubsetDiagram I D) :
    ∃ (X : SubsetDiagram I C) (e : (post I L).obj X ⟶ Y), MatchingPullback ad e := by
  have stage (n : ℕ) : ∃ (X : SubsetDiagram I C) (e : (post I L).obj X ⟶ Y),
      ∀ x : Set I, x.Nonempty → x.ncard ≤ n →
        IsPullback (X.toMatching x) (ad.homEquiv _ _ (e.app x)) (matchingAdjoint ad e x) (R.map (Y.toMatching x)) := by
    induction n with
    | zero =>
      obtain ⟨z⟩ := base ad Y
      exact ⟨_, z.hom, fun _ hx h => False.elim (((Set.ncard_pos (Set.toFinite _)).mpr hx).not_ge
            h)⟩
    | succ n ih =>
      obtain ⟨X, e, h⟩ := ih
      obtain ⟨Z, i, e', w, m⟩ := assemble (piece ad e)
      refine ⟨Z, e', fun x hx xn => ?_⟩
      have : IsIso (i.matching x) := by
        refine i.isIso_matching (fun y hy => ?_)
        obtain ⟨via, fac, _, pb⟩ := m y hy.2
        have py := h y hy.2 (Nat.lt_succ_iff.mp ((properPieces.lt_ncard hy).trans_le xn))
        have hi : i.app y = (IsPullback.isoIsPullback _ _ py pb).hom := by
          apply pb.hom_ext
          · rw [fac, IsPullback.isoIsPullback_hom_fst]
          · rw [square ad i w, IsPullback.isoIsPullback_hom_snd]
        rw [hi]
        infer_instance

      obtain ⟨via, _, fac, pb⟩ := m x hx
      refine pb.of_iso (Iso.refl _) (asIso (i.matching x)) (Iso.refl _) (Iso.refl _) ?_
        (by simp) ?_ (by simp)
      · simpa using fac
      · simpa using (matchingAdjoint_comp ad i w x).symm
  obtain ⟨X, e, h⟩ := stage (Set.univ : Set I).ncard
  exact ⟨X, e, fun x hx => h x hx (Set.ncard_le_ncard (Set.subset_univ _))⟩

theorem matchingPullback_of_terminal {e : (post I L).obj X ⟶ Y}
    (ht : IsTerminal (CostructuredArrow.mk e)) :
    MatchingPullback ad e := by
  obtain ⟨Z, z, hz⟩ := exists_matchingPullback ad Y
  let a := hz.terminal.uniqueUpToIso ht
  let i : Z ≅ X := (CostructuredArrow.proj _ _).mapIso a
  have w : (post I L).map i.hom ≫ e = z := CostructuredArrow.w a.hom
  intro x hx
  refine (hz x hx).of_iso ((ev x).mapIso i) ((matchingFunctor x).mapIso i)
    (Iso.refl _) (Iso.refl _) (i.hom.toMatching_naturality x) ?_ ?_ (by simp)
  · rw [Iso.refl_hom, comp_id]
    exact (square ad i.hom w x).symm
  · rw [Iso.refl_hom, comp_id]
    exact (matchingAdjoint_comp ad i.hom w x).symm

instance [L.IsLeftAdjoint] : (post I L).IsLeftAdjoint := by
  refine isLeftAdjoint_iff_hasTerminal_costructuredArrow.mpr (fun Y => ?_)
  obtain ⟨_, _, h⟩ := exists_matchingPullback (Adjunction.ofIsLeftAdjoint L) Y
  exact h.terminal.hasTerminal

end SubsetDiagram

/-! We transfer `MatchingAcyclicity` along L ⊣ R, with L left exact strong braided, counit an
isomorphism, and both directions preserving `trivialFib`. -/

variable [HasLimitsOfSize.{0, 0} C] [HasLimitsOfSize.{0, 0} D]
  {L : C ⥤ D} [L.Braided] {R : D ⥤ C}

namespace SubsetDiagram
variable {X X' : SubsetDiagram I C} {Y Y' : SubsetDiagram I D} {ad : L ⊣ R}
  {e : (post I L).obj X ⟶ Y} {e' : (post I L).obj X' ⟶ Y'}

theorem MatchingPullback.relMatching (h : MatchingPullback ad e) (h' : MatchingPullback ad e')
    (i : X ⟶ X') (j : Y ⟶ Y') (w : (post I L).map i ≫ e' = e ≫ j)
    (x : Set I) (hx : x.Nonempty) :
    ∃ a, IsPullback (ad.homEquiv _ _ (e.app x)) (i.relMatching x) (R.map (j.relMatching x)) a := by
  have := ad.isRightAdjoint
  have pi := IsPullback.of_hasPullback (i.matching x) (X'.toMatching x)
  have pj := (IsPullback.of_hasPullback (j.matching x) (Y'.toMatching x)).map R
  obtain ⟨a, s, r⟩ := pj.exists_lift
    (pullback.fst (i.matching x) (X'.toMatching x) ≫ matchingAdjoint ad e x)
    (pullback.snd _ _ ≫ ad.homEquiv _ _ (e'.app x))
    (by rw [assoc, assoc, ← matchingAdjoint_natural ad i j w, ← toMatching_matchingAdjoint, pullback.condition_assoc])
  have p : IsPullback a (pullback.fst _ _) (R.map (pullback.fst _ _)) (matchingAdjoint ad e x) := by
    refine IsPullback.of_right ?_ s pj.flip
    rw [r, ← matchingAdjoint_natural ad i j w]
    exact pi.flip.paste_horiz (h' x hx).flip

  refine ⟨a, IsPullback.of_bot ?_ ?_ p⟩
  · rw [Hom.relMatching_fst, ← R.map_comp, Hom.relMatching_fst]
    exact (h x hx).flip
  · apply pj.hom_ext
    · rw [assoc, ← R.map_comp, Hom.relMatching_fst, assoc, s, Hom.relMatching_fst_assoc,
          toMatching_matchingAdjoint]
    · rw [assoc, ← R.map_comp, Hom.relMatching_snd, assoc, r, Hom.relMatching_snd_assoc,
        post_square ad i j w]

def matching_terminal (X : SubsetDiagram I C) {x : Set I} (hx : ¬ x.Nontrivial) :
    IsTerminal (X.matching x) :=
  IsTerminal.ofUniqueHom
    (fun _ => X.lift {
      val := fun p => (hx p.nontrivial).elim
      flip := fun p => (hx p.nontrivial).elim
      coassoc := fun p _ _ _ => (hx p.nontrivial).elim
    })
    (fun _ _ => hom_ext _ (fun p => (hx p.nontrivial).elim))

theorem MatchingPullback.singleton [Finite I] (h : MatchingPullback ad e) {x : Set I}
    (hx : x.ncard = 1) :
    IsIso (ad.homEquiv _ _ (e.app x)) := by
  have hx' : x.Nonempty := by
    by_contra hy
    rw [Set.not_nonempty_iff_eq_empty.mp hy, Set.ncard_empty] at hx
    contradiction
  suffices IsIso (matchingAdjoint ad e x) from (h x hx').isIso_snd_of_isIso
  have hx'' : ¬ x.Nontrivial :=
    fun k => ((Set.one_lt_ncard (Set.toFinite _)).mpr k).ne hx.symm
  have := ad.isRightAdjoint
  let z := X.matching_terminal hx''
  let y := IsTerminal.isTerminalObj R _ (Y.matching_terminal hx'')
  exact ⟨z.from _, z.hom_ext _ _, y.hom_ext _ _⟩

variable [Finite I] [PreservesFiniteLimits L] [IsIso ad.counit]

/-- If L is a left exact reflector, rolling counits are isomorphisms at every block. -/
theorem MatchingPullback.iso_app (h : MatchingPullback ad e) (x : Set I) : IsIso (e.app x) := by
  induction x using (wellFounded_lt (α := Set I)).induction with
  | h x ih =>
    rcases x.eq_empty_or_nonempty with rfl|hx
    · have : IsIso (e.app ∅ ≫ Y.unit.hom) := by rw [e.unit]; infer_instance
      exact IsIso.of_isIso_comp_right _ Y.unit.hom
    have : IsIso (e.matching x) := e.isIso_matching (fun y hy => ih y hy.1)
    have : IsIso (L.map (matchingAdjoint ad e x) ≫ ad.counit.app _) := by
      erw [← ad.homEquiv_counit, matchingAdjoint, Equiv.symm_apply_apply]
      infer_instance
    have : IsIso (L.map (matchingAdjoint ad e x)) := IsIso.of_isIso_comp_right _ (ad.counit.app _)
    have := ((h x hx).map L).isIso_snd_of_isIso (by infer_instance)
    rw [← (ad.homEquiv _ _).symm_apply_apply (e.app x), ad.homEquiv_counit]
    infer_instance

theorem MatchingPullback.iso_matching (h : MatchingPullback ad e) (x : Set I) :
    IsIso (e.matching x) :=
  e.isIso_matching (fun y _ => h.iso_app y)

end SubsetDiagram

open SubsetDiagram
attribute [local instance] SubsetDiagram.trivialFib_base

theorem MatchingAcyclicity.reflect [HasCofFactorization C] [HasCofFactorization D]
    [MatchingAcyclicity C] [HasInitial C]
    [PreservesFiniteLimits L] (ad : L ⊣ R) [IsIso ad.counit]
    (l : trivialFib C ≤ (trivialFib D).inverseImage L)
    (r : trivialFib D ≤ (trivialFib C).inverseImage R) :
    MatchingAcyclicity D where
  trivialFib_matching {I} _ {Y Y'} j x h := by
    obtain ⟨X, e, he⟩ := exists_matchingPullback ad Y
    obtain ⟨X', e', he'⟩ := exists_matchingPullback ad Y'
    obtain ⟨i, w⟩ := he'.factor (e ≫ j)
    have hi : trivialFib D (L.map (i.matching x)) := by
      refine l _ (MatchingAcyclicity.trivialFib_matching _ _ (fun y hy hx => ?_))
      obtain ⟨_, p⟩ := he.relMatching he' i j w y hx
      exact MorphismProperty.of_isPullback p (r _ (h y hy hx))
    have := he.iso_matching x
    have := he'.iso_matching x
    rw [← (trivialFib D).cancel_left_of_respectsIso (e.matching x),
      ← comp_matching, ← w, comp_matching, (trivialFib D).cancel_right_of_respectsIso,
      ← (trivialFib D).cancel_left_of_respectsIso (postMatching L X x),
      ← postMatching_natural, (trivialFib D).cancel_right_of_respectsIso]
    exact hi

end

end OAI.CategoryTheory.DG
