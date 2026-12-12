import OAI.CategoryTheory.DG.RelativeMatching

/-!
Factoring the relative matching map one subset at a time factors a morphism of subset diagrams.
-/

/-! ## Surgery -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits MonoidalCategory
universe v u

variable {I : Type} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [SymmetricCategory C]
variable {x a b : Set I}

namespace SubsetDiagram

universe w t
set_option backward.isDefEq.respectTransparency false
variable [HasLimitsOfSize.{0, 0} C]
variable {K : Type w} [Category.{t} K]

structure LocalReplacement (A : K ⥤ SubsetDiagram I C) (x : Set I) where
  core : K ⥤ C
  incl (k : K) : (A.obj k).obj x ⟶ core.obj k
  via (k : K) : core.obj k ⟶ (A.obj k).matching x
  fac (k : K) : incl k ≫ via k = (A.obj k).toMatching x
  incl_natural {k l} (f : k ⟶ l) :
    (A.map f).app x ≫ incl l = incl k ≫ core.map f
  via_natural {k l} (f : k ⟶ l) :
    core.map f ≫ via l = via k ≫ (A.map f).matching x
  empty : x = ∅ → ∀ k, IsIso (incl k)

attribute [reassoc] LocalReplacement.fac LocalReplacement.incl_natural LocalReplacement.via_natural

def LocalReplacement.unchanged (A : K ⥤ SubsetDiagram I C) (x : Set I) : LocalReplacement A x where
  core := A ⋙ ev x
  incl k := 𝟙 _
  via k := (A.obj k).toMatching x
  fac k := id_comp _
  incl_natural f := by dsimp; rw [comp_id, id_comp]; rfl
  via_natural f := ((A.map f).toMatching_naturality x).symm
  empty _ k := inferInstanceAs (IsIso (𝟙 ((A.obj k).obj x)))

variable {A : K ⥤ SubsetDiagram I C}
section
variable (r : ∀ x, LocalReplacement A x) (k : K)

namespace Replace

def split (p : ProperSplit x a b) :
    (r x).core.obj k ⟶ (r a).core.obj k ⊗ (r b).core.obj k :=
  (r x).via k ≫ (A.obj k).leg p ≫ ((r a).incl k ⊗ₘ (r b).incl k)

@[reassoc]
lemma incl_split (p : ProperSplit x a b) :
    (r x).incl k ≫ split r k p =
      (A.obj k).split p ≫ ((r a).incl k ⊗ₘ (r b).incl k) := by
  rw [split, LocalReplacement.fac_assoc, toMatching_leg_assoc]

lemma coassoc {c ab bc : Set I} (p : ProperSplit x ab c) (q : ProperSplit x a bc)
    (s : ProperSplit ab a b) (t : ProperSplit bc b c) :
    split r k p ≫ split r k s ▷ _ ≫ (α_ _ _ _).hom =
      split r k q ≫ _ ◁ split r k t := by
  rw [split.eq_def r k p, split.eq_def r k q]
  simp only [assoc]
  rw [tensorHom_comp_whiskerRight_assoc, tensorHom_comp_whiskerLeft, incl_split, incl_split,
    ← whiskerRight_comp_tensorHom_assoc, associator_naturality,
    (A.obj k).leg_assoc_assoc p q s t, whiskerLeft_comp_tensorHom]

def unit : (r ∅).core.obj k ≅ 𝟙_ C :=
  letI := (r ∅).empty rfl k
  (asIso ((r ∅).incl k)).symm ≪≫ (A.obj k).unit

lemma incl_unit :
    (r ∅).incl k ≫ (unit r k).hom = (A.obj k).unit.hom := by
  have := (r ∅).empty rfl k
  exact IsIso.hom_inv_id_assoc _ _

lemma unit_natural {k l} (f : k ⟶ l) :
    (r ∅).core.map f ≫ (unit r l).hom = (unit r k).hom := by
  have := (r ∅).empty rfl k
  rw [← cancel_epi ((r ∅).incl k), ← LocalReplacement.incl_natural_assoc,
    incl_unit, incl_unit, (A.map f).unit]

lemma split_natural {k l} (f : k ⟶ l) (p : ProperSplit x a b) :
    (r x).core.map f ≫ split r l p =
      split r k p ≫ ((r a).core.map f ⊗ₘ (r b).core.map f) := by
  simp only [split, LocalReplacement.via_natural_assoc, Hom.matching_leg_assoc, assoc,
    tensorHom_comp_tensorHom, LocalReplacement.incl_natural]

lemma split_flip (p : ProperSplit x a b) :
    split r k p.flip = split r k p ≫ (β_ _ _).hom := by
  rw [split, split, (A.obj k).leg_flip p]
  simp only [assoc, BraidedCategory.braiding_naturality]

end Replace

def replace : K ⥤ SubsetDiagram I C where
  obj k := {
    obj := fun x => (r x).core.obj k
    unit := Replace.unit r k
    split := Replace.split r k
    flip := Replace.split_flip r k
    coassoc := Replace.coassoc r k
  }
  map f := {
    app := fun x => (r x).core.map f
    unit := Replace.unit_natural r f
    split := Replace.split_natural r f
  }
  map_id _ := hom_app_ext fun x => (r x).core.map_id _
  map_comp _ _ := hom_app_ext fun x => (r x).core.map_comp _ _

def replaceIncl : A ⟶ replace r where
  app k := {
    app := fun x => (r x).incl k
    unit := Replace.incl_unit r k
    split := Replace.incl_split r k
  }
  naturality _ _ f := hom_app_ext fun x => (r x).incl_natural f

@[reassoc]
lemma replace_toMatching (x : Set I) :
    (r x).via k ≫ ((replaceIncl r).app k).matching x =
      ((replace r).obj k).toMatching x := by
  apply SubsetDiagram.hom_ext
  intro a b q
  rw [toMatching_leg, assoc, Hom.matching_leg]
  rfl

end

-- Graft a single block (no functoriality needed).

lemma replaceOneSubset (R : SubsetDiagram I C) (x : Set I) (hx : x.Nonempty)
    (Y : C) (f : R.obj x ⟶ Y) (g : Y ⟶ R.matching x)
    (w : f ≫ g = R.toMatching x) :
    ∃ (S : SubsetDiagram I C) (a : R ⟶ S) (e : Y ≅ S.obj x),
      f ≫ e.hom = a.app x ∧
      e.hom ≫ S.toMatching x = g ≫ a.matching x ∧
      ∀ y : Set I, y ≠ x → IsIso (a.app y) := by
  classical
  let k : Discrete Unit := ⟨()⟩
  let A := (Functor.const (Discrete Unit)).obj R
  let repair : LocalReplacement A x := {
    core := (Functor.const _).obj Y
    incl := fun _ => f
    via := fun _ => g
    fac := fun _ => w
    incl_natural := by
      intros
      change 𝟙 _ ≫ f = f ≫ 𝟙 _
      rw [id_comp, comp_id]
    via_natural := by
      intros
      change 𝟙 _ ≫ g = g ≫ (𝟙 R : R ⟶ R).matching x
      rw [id_comp, id_matching, comp_id]
    empty := fun h => (hx.ne_empty h).elim
  }
  have top : ∃ e : Y ≅ repair.core.obj k,
      f ≫ e.hom = repair.incl k ∧ e.hom ≫ repair.via k = g :=
    ⟨Iso.refl Y, comp_id _, id_comp _⟩

  let r (y : Set I) : LocalReplacement A y :=
    if h : y = x then h.symm ▸ repair else .unchanged A y
  have rx : r x = repair := dite_eq_left rfl
  rw [← rx] at top
  obtain ⟨e, u, v⟩ := top
  refine ⟨(replace r).obj k, (replaceIncl r).app k, e, u, ?_, ?_⟩
  · rw [← replace_toMatching, ← assoc, v]
  · intro y hy
    change IsIso ((r y).incl k)
    have ry : r y = LocalReplacement.unchanged A y := dite_eq_right hy
    rw [ry]
    exact inferInstanceAs (IsIso (𝟙 ((A.obj k).obj y)))

/-!
## Relative surgery

Given a natural family of cell factorizations of the gap maps of a K-diagram of arrows,
surgery yields a natural factorization of the diagram.
-/

namespace Factor

variable {B : K ⥤ SubsetDiagram I C} (p : A ⟶ B)

/-- Squares in the given diagram. -/
def commSquare {k l} (f : k ⟶ l) :
    Arrow.mk (p.app k) ⟶ Arrow.mk (p.app l) :=
  Arrow.homMk _ _ (p.naturality f)

structure Cell (x : Set I) where
  core : K ⥤ C
  inclusion (k : K) : (A.obj k).obj x ⟶ core.obj k
  toPullback (k : K) : core.obj k ⟶ pullback ((p.app k).matching x) ((B.obj k).toMatching x)
  fac (k : K) : inclusion k ≫ toPullback k = (p.app k).relMatching x
  inclusion_natural {k l} (f : k ⟶ l) :
    (A.map f).app x ≫ inclusion l = inclusion k ≫ core.map f
  toPullback_natural {k l} (f : k ⟶ l) :
    core.map f ≫ toPullback l = toPullback k ≫ gapArrowMap x (commSquare p f)
  empty : x = ∅ → ∀ k, IsIso (inclusion k)

attribute [reassoc] Cell.fac Cell.inclusion_natural Cell.toPullback_natural

def Cell.unchanged (x : Set I) : Cell p x where
  core := A ⋙ ev x
  inclusion k := 𝟙 _
  toPullback k := (p.app k).relMatching x
  fac k := id_comp _
  inclusion_natural f := by dsimp; rw [comp_id, id_comp]; rfl
  toPullback_natural f := gapArrowMap_w x (commSquare p f)
  empty _ k := inferInstanceAs (IsIso (𝟙 ((A.obj k).obj x)))

variable {p}

namespace Cell
variable (c : Cell p x) (k : K)

def localReplacement : LocalReplacement A x where
  core := c.core
  incl := c.inclusion
  via k := c.toPullback k ≫ pullback.fst _ _
  fac k := by rw [c.fac_assoc, Hom.relMatching_fst]
  incl_natural := c.inclusion_natural
  via_natural f := by erw [c.toPullback_natural_assoc, gapArrowMap_fst, assoc]; rfl
  empty := c.empty

def targetMap (k : K) : c.core.obj k ⟶ (B.obj k).obj x :=
  c.toPullback k ≫ pullback.snd _ _

@[reassoc]
lemma inclusion_targetMap : c.localReplacement.incl k ≫ c.targetMap k = (p.app k).app x :=
  (c.fac_assoc k _).trans ((p.app k).relMatching_snd x)

@[reassoc]
lemma targetMap_toMatching :
    c.targetMap k ≫ (B.obj k).toMatching x = c.localReplacement.via k ≫ (p.app k).matching x := by
  dsimp [targetMap, localReplacement]
  rw [assoc, assoc, pullback.condition]

lemma targetMap_natural {k l} (f : k ⟶ l) :
    c.core.map f ≫ c.targetMap l = c.targetMap k ≫ (B.map f).app x := by
  unfold targetMap
  erw [c.toPullback_natural_assoc, gapArrowMap_snd, assoc]
  rfl

end Cell

variable (c : ∀ x, Cell p x)
local notation "r" => fun x => Cell.localReplacement (c x)

lemma secondMap_unit (k : K) :
    (c ∅).targetMap k ≫ (B.obj k).unit.hom = ((replace r).obj k).unit.hom := by
  have := (c ∅).localReplacement.empty rfl k
  rw [← cancel_epi ((c ∅).localReplacement.incl k), Cell.inclusion_targetMap_assoc, (p.app k).unit]
  exact (Replace.incl_unit r k).symm

lemma secondMap_split (k : K) (q : ProperSplit x a b) :
    (c x).targetMap k ≫ (B.obj k).split q =
      Replace.split r k q ≫ ((c a).targetMap k ⊗ₘ (c b).targetMap k) := by
  rw [← toMatching_leg, Cell.targetMap_toMatching_assoc, Hom.matching_leg]
  rw [Replace.split, assoc, assoc, tensorHom_comp_tensorHom,
    Cell.inclusion_targetMap, Cell.inclusion_targetMap]

def secondMap : replace r ⟶ B where
  app k := {
    app := fun x => (c x).targetMap k
    unit := secondMap_unit c k
    split := secondMap_split c k
  }
  naturality _ _ f := hom_app_ext fun x => (c x).targetMap_natural f

lemma fac (k : K) : (replaceIncl r).app k ≫ (secondMap c).app k = p.app k :=
  hom_app_ext fun x => (c x).inclusion_targetMap k

def edge (k : K) : Arrow.mk (p.app k) ⟶ Arrow.mk ((secondMap c).app k) :=
  Arrow.homMk ((replaceIncl r).app k) (𝟙 _) (by
    change (replaceIncl r).app k ≫ (secondMap c).app k = p.app k ≫ 𝟙 _
    rw [comp_id, fac])

lemma secondMap_relMatching (k : K) (x : Set I) :
    ((secondMap c).app k).relMatching x = (c x).toPullback k ≫ gapArrowMap x (edge c k) := by
  apply pullback.hom_ext
  · erw [Hom.relMatching_fst, assoc, gapArrowMap_fst, ← assoc]
    exact (replace_toMatching r k x).symm
  · erw [Hom.relMatching_snd, assoc, gapArrowMap_snd]
    change (c x).toPullback k ≫ pullback.snd _ _ =
      (c x).toPullback k ≫ pullback.snd _ _ ≫ 𝟙 _
    rw [comp_id]

variable [HasCofFactorization C]

lemma trivialFib_secondMap_relMatching (k : K) (x : Set I)
    (lower : ∀ y ∈ properPieces x, IsIso ((c y).inclusion k))
    (thinExit : trivialFib C ((c x).toPullback k)) :
    trivialFib C (((secondMap c).app k).relMatching x) := by
  have : IsIso (gapArrowMap x (edge c k)) := by
    apply gapArrowMap_iso
    · exact ((edge c k).left).isIso_matching fun y hy => lower y hy
    · change IsIso ((𝟙 (B.obj k) : _ ⟶ _).matching x)
      rw [id_matching]
      infer_instance
    · exact inferInstanceAs (IsIso (𝟙 ((B.obj k).obj x)))
  rw [secondMap_relMatching]
  exact MorphismProperty.RespectsIso.postcomp _ _ _ thinExit

variable (p)

def arr : K ⥤ Arrow (SubsetDiagram I C) where
  obj k := Arrow.mk (p.app k)
  map f := commSquare p f
  map_id := by
    intro k
    ext
    · exact A.map_id _
    · exact B.map_id _
  map_comp := by
    intro a b c f g
    ext
    · exact A.map_comp _ _
    · exact B.map_comp _ _

lemma exists_factorization (x : Set I) (hne : x.Nonempty) :
    ∃ c : Cell p x, ∀ k, cof C (c.inclusion k) ∧ trivialFib C (c.toPullback k) := by
  let t := MorphismProperty.functorialFactorizationData (cof C) (trivialFib C)
  let start := arr p ⋙ gapArrow x
  exact ⟨{
    core := start ⋙ t.Z
    inclusion := fun k => t.i.app (start.obj k)
    toPullback := fun k => t.p.app (start.obj k)
    fac := fun k => t.fac_app (f := start.obj k)
    inclusion_natural := fun f => t.i.naturality (start.map f)
    toPullback_natural := fun f => t.p.naturality (start.map f)
    empty := fun h => (hne.ne_empty h).elim
  }, fun k => ⟨t.hi (start.obj k), t.hp (start.obj k)⟩⟩

omit [HasCofFactorization C] in
lemma empty_iso {X Y : SubsetDiagram I C} (f : X ⟶ Y) : IsIso (f.relMatching ∅) := by
  have : IsIso (f.app ∅) := IsIso.of_isIso_fac_right f.unit
  have : IsIso (f.matching ∅) := by
    apply f.isIso_matching
    intro y hy
    obtain ⟨i, hi⟩ := hy.2
    exact (hy.1.1 hi).elim
  exact IsIso.of_isIso_fac_right (f.relMatching_snd ∅)

attribute [local instance] trivialFib_mul

lemma stage [Finite I] (n : ℕ) :
    ∃ (Z : K ⥤ SubsetDiagram I C) (i : A ⟶ Z) (q : Z ⟶ B),
      i ≫ q = p ∧
      (∀ k x, cof C ((i.app k).app x)) ∧
      ∀ k (x : Set I), x.ncard ≤ n → trivialFib C ((q.app k).relMatching x) := by
  induction n with
  | zero =>
    refine ⟨A, 𝟙 A, p, id_comp _, fun k x => ?_, ?_⟩
    · exact (cof C).id_mem ((A.obj k).obj x)
    · intro k x hx
      have := (Set.ncard_eq_zero x.toFinite).mp (Nat.eq_zero_of_le_zero hx)
      subst x
      have := empty_iso (p.app k)
      exact (trivialFib C).of_isIso _
  | succ n ih =>
    obtain ⟨S, i, q, w, hi, hq⟩ := ih
    have one (x : Set I) : ∃ c : Cell q x,
        (∀ k, cof C (c.inclusion k)) ∧
        (∀ k, x.ncard ≤ n → IsIso (c.inclusion k)) ∧
        (∀ k, x.ncard ≤ n+1 → trivialFib C (c.toPullback k)) := by

      by_cases h : x.ncard ≤ n
      · exact ⟨Cell.unchanged q x, fun k => (cof C).id_mem ((S.obj k).obj x),
          fun k _ => inferInstanceAs (IsIso (𝟙 ((S.obj k).obj x))),
          fun k _ => hq k x h⟩
      · rcases Set.eq_empty_or_nonempty x with e | hx
        · exact (h (by simp [e])).elim
        obtain ⟨c, hc⟩ := exists_factorization q x hx
        exact ⟨c, fun k => (hc k).1, fun _ hy => (h hy).elim, fun k _ => (hc k).2⟩
    choose patches hincl hiso hexit using one
    refine ⟨replace _, i ≫ replaceIncl _, secondMap patches, ?_, ?_, ?_⟩
    · rw [assoc, ← w]
      congr 1
      ext k
      exact fac patches k
    · intro k x
      exact (cof C).comp_mem _ _ (hi k x) (hincl x k)
    · intro k x hx
      apply trivialFib_secondMap_relMatching patches k x _ (hexit x k hx)
      intro y hy
      exact hiso y k (Nat.lt_succ_iff.mp ((properPieces.lt_ncard hy).trans_le hx))

end Factor

instance [HasCofFactorization C] [Finite I] :
    MorphismProperty.HasFunctorialFactorization (pointwiseCof I C) (matchingTrivialFib I C) := by
  obtain ⟨Z, i, p, w, hi, hp⟩ := Factor.stage
    (Arrow.leftToRight (C := SubsetDiagram I C)) (Nat.card I)
  exact ⟨⟨⟨Z, i, p, w, hi, fun f x => hp f x x.ncard_le_card⟩⟩⟩

omit [HasLimitsOfSize.{0, 0} C] in
instance [HasCofFactorization C] : (pointwiseCof I C).IsStableUnderRetracts where
  of_retract h hg x :=
    MorphismProperty.of_retract (P := cof C) (h.map (ev x)) (hg x)

instance [HasCofFactorization C] [Finite I] :
    MorphismProperty.IsWeakFactorizationSystem (pointwiseCof I C) (matchingTrivialFib I C) :=
  .mk' _ _ (fun _ _ hi hp => pointwiseCof_matchingTrivialFib hi hp)

end SubsetDiagram

end

end OAI.CategoryTheory.DG
