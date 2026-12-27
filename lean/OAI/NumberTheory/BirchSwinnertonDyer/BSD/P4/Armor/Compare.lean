module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.ArchUnique
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Rigidity.Tests

/-!
# Comparing tapes of two shields

At every prime-power precision we compare Laurent tapes (`lc`)
by the unique isomorphism of chronicles. We show coherence
(the enlargement of the finite chart does not matter), then
compatibility with operations including reduction. And we
estimate the loss of depth. These tape arrows canonically
induce comparisons (`yc`) on Y at primes in S, with similar
properties. In particular any two bridges are equal.

There are no restrictions on either cutoff here: the subtlety
is not to get these tape comparisons but, under favorable
conditions, to lift to *literal* comparison matrices.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor

open _root_.CategoryTheory CategoryTheory Limits BSDSpec Laurent Ports Thermo

variable {P : Plaza} {L : Alphabet P} {C : Chamber L} {D : Dock C.Z}
    {K : Sky L} {M : Menu} {S : Finset Nat.Primes} {s : Scene M S}
    (A B E : Shield D K s)

section

open Chronicle
variable (I : Finset ℝ) (h : ↑I ⊆ K.axes)

private lemma unique : ∃! f : Maps (A.c I h) (B.c I h), Compares f :=
  P3.Spec.Rigidity.actual (A.merlin ..) (B.merlin ..)

def cmp : Maps (A.c I h) (B.c I h) :=
  (unique A B I h).exists.choose

lemma compares : Compares (cmp A B I h) :=
  (unique A B I h).exists.choose_spec

lemma cmp_unique (f : Maps (A.c I h) (B.c I h)) (hf : Compares f) :
    f = cmp A B I h :=
  (unique A B I h).unique hf (compares ..)

lemma cmp_refl :
    cmp A A I h = fun _ _ _ _ => 𝟙 _ :=
  (cmp_unique A A I h (fun _ _ _ _ => 𝟙 _) {
    iso := by intros; infer_instance
    move := by intros; simp
    map := by intros; simp
    act := by intros; simp
    tap := by intros; simp
    depth := by intros; exact Subobject.pull_id _
  }).symm

@[reassoc]
lemma cmp_trans (m d a U) :
    cmp A B I h m d a U ≫ cmp B E I h m d a U = cmp A E I h m d a U := by
  have h₁ := compares A B I h
  have h₂ := compares B E I h
  rw [← cmp_unique A E I h (fun m d a U => cmp A B I h m d a U ≫ cmp B E I h m d a U)]
  exact {
    iso m d a U := by
      have := h₁.iso m d a U
      have := h₂.iso m d a U
      infer_instance
    move := by intros; rw [Category.assoc, h₂.move, ← Category.assoc, h₁.move, Category.assoc]
    map := by intros; rw [Category.assoc, h₂.map, ← Category.assoc, h₁.map, Category.assoc]
    act _ _ _ _ _ _ hg := by
      rw [Category.assoc, h₂.act, ← Category.assoc, h₁.act, Category.assoc] <;> exact hg
    tap := by intros; rw [← Category.assoc, h₁.tap, h₂.tap]
    depth := by
      intros
      change Subobject.pull _ _ = _
      rw [Subobject.pull_comp]
      change pre _ (pre _ _) = _
      rw [h₂.depth, h₁.depth]
  }

end

/-! ### Change of finite axes

We restrict a comparing iso along an inclusion I ⊆ J. By literal
agreement of the two A chronicles (respectively B) on matching
charts and shapes, all the axioms of a comparing iso transport.
Then use uniqueness. -/

section Enlargement

open Chronicle

variable {I J : Finset ℝ} (i : I ⊆ J)

private def star (a : Shape I) : Shape J :=
  { a with sub := a.sub.trans i }

private lemma star_mono : Monotone (star i) := fun _ _ h => h

private lemma star_ok {m : Mode s.W} {a : Shape I} (ha : m.Ok a) :
    m.Ok (star i a) := by cases m <;> exact ha

private def widen (K : Sky L) (J : Finset ℝ) (d : Chart K.w I) : Chart K.w J :=
  ⟨fun t => pad K d t.val, fun t => by
    dsimp
    rw [pad]
    split
    · exact d.2 _
    · simpa [K.w.width_H] using K.pos⟩

private lemma widen_mono {d e : Chart K.w I} (h : d ≤ e) :
    widen K J d ≤ widen K J e := by
  intro t
  simp only [widen, pad]
  split
  · exact h _
  · exact le_rfl

private lemma matched (d : Chart K.w I) (a) :
    Match K d a (widen K J d) (star i a) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  funext t
  by_cases ht : t ∈ J
  · symm; rw [pad, _root_.dite_eq_left ht]; rfl
  · rw [pad, pad, _root_.dite_eq_right ht, _root_.dite_eq_right (mt (@i t) ht)]

variable (h : ↑I ⊆ K.axes) (g : ↑J ⊆ K.axes)

private lemma widen_base :
    widen K J (K.look I h).base = (K.look J g).base := by
  apply Subtype.ext
  funext t
  simp only [widen, pad]
  split <;> rfl

private lemma shape_ext {a b : Shape I}
    (hf : a.face = b.face) (hr : a.root = b.root)
    (hw : ∀ i g t, a.wind i g t = b.wind i g t) : a = b := by
  have hs : a.seam = b.seam := by
    funext i
    apply Subtype.ext
    funext x
    exact hw i x.2 x.1
  cases a
  cases b
  cases hf; cases hr; cases hs; rfl

private lemma star_shape (a ha ha') :
    star i ((K.look I h).shape a ha) = (K.look J g).shape a ha' :=
  shape_ext
    ((K.spine.face a I ha).trans (K.spine.face a J ha').symm)
    ((K.spine.root a I ha).trans (K.spine.root a J ha').symm)
    fun x u t => by
      by_cases hx : x ∈ Set.range K.axis
      · obtain ⟨n, rfl⟩ := hx
        exact (K.spine.wind a I ha n u t).trans (K.spine.wind a J ha' n u t).symm
      · exact (K.spine.wind_off a I ha hx u t).trans (K.spine.wind_off a J ha' hx u t).symm

-- Bookkeeping for transport along object equalities
section

variable {X Y Z X' Y' Z' : P.Δ}
variable (ex : X = X') (ey : Y = Y')

include ex ey

private lemma take_back (f : X' ⟶ Y') : ∃ g : X ⟶ Y, g ≍ f := by
  subst X' Y'; exact ⟨_, HEq.rfl⟩

private lemma comp_heq (ez : Z = Z')
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (h : f ≍ f') (k : g ≍ g') :
    f ≫ g ≍ f' ≫ g' := by
  subst X' Y' Z'; cases h; cases k; rfl

private lemma isIso_of_heq {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : f ≍ f') (e : IsIso f') : IsIso f := by
  subst X' Y'; cases h; exact e

private lemma pre_heq {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {g : Subobject Y} {g' : Subobject Y'}
    (h : f ≍ f') (k : g ≍ g') :
    pre f g ≍ pre f' g' := by
  subst X' Y'; cases h; cases k; rfl

universe u
omit ex ey in
private lemma carry {T T' : Sort u} {f g : T} {f' g' : T'}
    (h : f ≍ f') (k : g ≍ g') (e : f' = g') : f = g := by
  subst g'
  exact eq_of_heq (h.trans k.symm)

end

private lemma cmp_widen :
    ∀ m d a U, cmp A B I h m d a U ≍ cmp A B J g m (widen K J d) (star i a) U := by
  have h₁ := A.agree I h J g
  have h₂ := B.agree I h J g
  have a d x := h₁.value _ _ _ _ (matched i d x)
  have b d x := h₂.value _ _ _ _ (matched i d x)
  choose f hf using fun m d x U =>
    take_back (a d x m U) (b d x m U) (cmp A B J g m _ _ U)
  have c := compares A B J g
  rw [← cmp_unique A B I h f]
  · exact hf
  constructor
  · intro m d x U
    exact isIso_of_heq (a ..) (b ..) (hf ..) (c.iso ..)
  · intro m n d e x y g₁ g₂ g₃ U
    exact carry
      (comp_heq (a ..) (b ..) (b ..) (hf ..) (h₂.move _ _ _ _ _ _ _ _
        (matched ..) (matched ..) g₁ g₂ g₃ (widen_mono g₂) (star_mono i g₃) U))
      (comp_heq (a ..) (a ..) (b ..) (h₁.move _ _ _ _ _ _ _ _
        (matched ..) (matched ..) g₁ g₂ g₃ (widen_mono g₂) (star_mono i g₃) U) (hf ..))
      (c.move ..)
  · intro m d x U V u
    have e := matched (K := K) i d x
    exact carry
      (comp_heq (a ..) (b ..) (b ..) (hf ..) (h₂.map _ _ _ _ e m U V u))
      (comp_heq (a ..) (a ..) (b ..) (h₁.map _ _ _ _ e m U V u) (hf ..))
      (c.map ..)
  · intro m d x U V u hu
    have e := matched (K := K) i d x.val
    have ho := star_ok i x.prop
    exact carry
      (comp_heq (a ..) (b ..) (b ..) (hf ..) (h₂.act _ _ _ _ e m x.prop ho U V u))
      (comp_heq (a ..) (a ..) (b ..) (h₁.act _ _ _ _ e m x.prop ho U V u) (hf ..))
      (c.act m _ ⟨_, ho⟩ U V u hu)
  · intro m d x U
    have e := matched (K := K) i d x
    have z := congrArg (fun f => f.obj U.obj) (h₁.wire _ _ e.1).1
    exact carry
      (comp_heq z (a ..) (b ..) (h₁.tap _ _ _ _ e m U) (hf ..))
      (h₂.tap _ _ _ _ e m U)
      (c.tap ..)
  · intro v d x U k
    have e := matched (K := K) i d x
    exact carry
      (pre_heq (a ..) (b ..) (hf ..) (h₂.depth _ _ _ _ e v U k))
      (h₁.depth _ _ _ _ e v U k)
      (c.depth ..)

-- Transport an enter square.
include i in
private lemma square (X a ha ha' r t v p n)
    (f : (A.i.L X a r v).tape p n ⟶ (B.i.L X a t v).tape p n)
    (e : (A.e I h).enter X a ha r v p n ≫ f =
      cmp A B I h _ _ _ _ ≫ (B.e I h).enter X a ha t v p n) :
    (A.e J g).enter X a ha' r v p n ≫ f =
      cmp A B J g _ _ _ _ ≫ (B.e J g).enter X a ha' t v p n := by
  have m := matched (K := K) i (K.look I h).base ((K.look I h).shape a ha)
  have c := cmp_widen A B i h g (.laur v) (K.look I h).base ((K.look I h).shape a ha)
    (snow X p n)
  rw [widen_base h g, star_shape i h g a ha ha'] at m c
  have h₁ := A.agree I h J g
  have h₂ := B.agree I h J g
  have x := h₁.value _ _ _ _ m (.laur v) (snow X p n)
  have y := h₂.value _ _ _ _ m (.laur v) (snow X p n)
  exact carry
    (comp_heq x rfl rfl (h₁.enter ..) HEq.rfl).symm
    (comp_heq x y rfl c (h₂.enter ..)).symm
    e

end Enlargement

/-! ### Laurent tapes -/

private lemma lives (K : Sky L) (a : Test) :
    ↑(a.face.map K.axis) ⊆ K.axes := fun _ hi => by
  obtain ⟨n, _, rfl⟩ := Finset.mem_map.mp hi
  exact K.live n

lemma some_look (K : Sky L) (a : Test) : ∃ I h, (K.look I h).fits a :=
  ⟨_, lives K a, Finset.Subset.refl _⟩

lemma enter_iso (I h X a ha r v p n) :
    IsIso ((A.e I h).enter X a ha r v p n) :=
  (A.calibrated I h).iso ..

attribute [local instance] enter_iso

private lemma exists_lc (X a r t v p n) :
    ∃ f : (A.i.L X a r v).tape p n ⟶ (B.i.L X a t v).tape p n, ∀ I h ha,
      (A.e I h).enter X a ha r v p n ≫ f =
        cmp A B I h _ _ _ _ ≫ (B.e I h).enter X a ha t v p n := by
  have ha : (K.look _ (lives K a)).fits a := Finset.Subset.refl _
  refine ⟨inv ((A.e _ (lives K a)).enter X a ha r v p n) ≫
    cmp A B _ (lives K a) _ _ _ _ ≫ (B.e _ (lives K a)).enter X a ha t v p n, ?_⟩
  intro I h hi
  exact square A B hi _ h X a ha hi r t v p n _ (IsIso.hom_inv_id_assoc ..)

/-- Canonical Laurent comparison, for all cutoffs and precisions. -/
def lc (X a r t v p n) := (exists_lc A B X a r t v p n).choose

@[reassoc]
lemma enter_lc (I h X a ha r t v p n) :
    (A.e I h).enter X a ha r v p n ≫ lc A B X a r t v p n =
      cmp A B I h _ _ _ _ ≫ (B.e I h).enter X a ha t v p n :=
  (exists_lc A B X a r t v p n).choose_spec ..

lemma lc_arch (I h X a ha r t p n) :
    lc A B X a r t s.arch p n =
      Arch.compare (A.calibrated I h) (B.e I h) (cmp A B I h) X a ha r t p n := by
  rw [← cancel_epi ((A.e I h).enter X a ha r s.arch p n), enter_lc]
  exact (IsIso.hom_inv_id_assoc ..).symm

@[reassoc]
lemma lcTrans (X a r t u v p n) :
    lc A B X a r t v p n ≫ lc B E X a t u v p n = lc A E X a r u v p n := by
  obtain ⟨I, h, ha⟩ := some_look K a
  rw [← cancel_epi ((A.e I h).enter X a ha r v p n), enter_lc_assoc, enter_lc,
    cmp_trans_assoc, enter_lc]

@[reassoc]
lemma lc_reduce (X a r t v p) {m n} (h : m ≤ n) :
    lc A B X a r t v p n ≫ (B.i.L X a t v).reduce p h =
      (A.i.L X a r v).reduce p h ≫ lc A B X a r t v p m := by
  obtain ⟨I, g, ha⟩ := some_look K a
  rw [← cancel_epi ((A.e I g).enter X a ha r v p n), enter_lc_assoc, (B.calibrated ..).reduce,
    reassoc_of% (A.calibrated I g).reduce, enter_lc, reassoc_of% (compares A B I g).map]

@[reassoc]
lemma lc_coeff {X Y} (f : X ⟶ Y) (a r t v p n) :
    lc A B X a r t v p n ≫ (B.i.lcoeff f a t v).map p n =
      (A.i.lcoeff f a r v).map p n ≫ lc A B Y a r t v p n := by
  obtain ⟨I, h, ha⟩ := some_look K a
  rw [← cancel_epi ((A.e I h).enter X a ha r v p n), enter_lc_assoc, (B.calibrated ..).coeff,
    reassoc_of% (A.calibrated I h).coeff, enter_lc, reassoc_of% (compares A B I h).map]

@[reassoc]
lemma lc_move (X) {a b : Test} (h : a ≤ b) {r t r' t'}
    (g₁ : a.Fits b r r') (g₂ : a.Fits b t t') (v p n) :
    lc A B X a r t v p n ≫ (B.i.lmove X h g₂ v).map p n =
      (A.i.lmove X h g₁ v).map p n ≫ lc A B X b r' t' v p n := by
  obtain ⟨I, i, hb⟩ := some_look K b
  have ha : (K.look I i).fits a := (Finset.map_subset_map.mpr h.1).trans hb
  have h₁ := (A.calibrated I i).move X ha hb h g₁ v p n
  have h₂ := (B.calibrated I i).move X ha hb h g₂ v p n
  rw [← cancel_epi ((A.e I i).enter X a ha r v p n), enter_lc_assoc, h₂.2,
    reassoc_of% h₁.2, enter_lc,
    reassoc_of% (compares A B I i).move, ← reassoc_of% (compares A B I i).act]
  exact h₁.1

lemma lc_refl (X a r v p n) :
    lc A A X a r r v p n = 𝟙 _ := by
  obtain ⟨I, h, ha⟩ := some_look K a
  rw [← cancel_epi ((A.e I h).enter X a ha r v p n), enter_lc, cmp_refl,
    Category.id_comp, Category.comp_id]

private lemma turn_self {I} (a : Shape I) (X : Profile) (p n) :
    turn a a X p n = fun _ => 𝟙 _ := by
  funext x
  rw [turn, mul_inv_cancel]
  ext y
  obtain ⟨z, rfl⟩ := X.vector_surj p n y
  rw [X.spin_vector, map_one, Matrix.one_mulVec]
  rfl

lemma lc_self_rise (X a) {r t} (h : r ≤ t) (v p n) :
    lc A A X a r t v p n = (A.i.lrise X a h v).map p n := by
  obtain ⟨I, i, ha⟩ := some_look K a
  rw [← cancel_epi ((A.e I i).enter X a ha r v p n), enter_lc, cmp_refl, Category.id_comp,
    Inventory.lrise,
    ((A.calibrated I i).move X ha ha le_rfl (a.fits_self h) v p n).2,
    turn_self, (A.merlin I i).actions.const,
    (A.merlin I i).functorial.move_refl, (A.merlin I i).functorial.map_id,
    Category.id_comp, Category.id_comp]

@[reassoc]
lemma lc_rise (X a r) {t u} (h : t ≤ u) (v p n) :
    lc A B X a r t v p n ≫ (B.i.lrise X a h v).map p n = lc A B X a r u v p n := by
  rw [← lc_self_rise, lcTrans]

/-- Source reserve (independent of the finite axes). -/
def reserve := (A.e ∅ (by simp)).reserve

lemma sends_lc (X a r t v p) (n : ℕ) {k l : ℤ} (hle : l ≤ k)
    (h : s.range v p → l + Real.exp r * (n * (reserve A X p : ℝ)) ≤ k) :
    Sends (lc A B X a r t v p n) k l := by
  obtain ⟨I, i, ha⟩ := some_look K a
  rw [sends_iff, ← Subobject.pull_le_pull_iff ((A.e I i).enter X a ha r v p n),
    ← Subobject.pull_comp, enter_lc, Subobject.pull_comp]
  have hr : (A.e I i).reserve = reserve A := (A.agree ..).reserve
  rw [← hr] at h
  refine (((A.calibrated I i).depth X p n a ha r v k).2 l (Int.cast_le.mpr hle) h).trans ?_
  rw [← (compares A B I i).depth]
  exact Subobject.pull_mono _ ((B.calibrated I i).depth X p n a ha t v l).1

lemma tidy_lc (X a r t v p n) : Tidy (lc A B X a r t v p n) := by
  intro l
  obtain ⟨k, hk⟩ := exists_int_ge (l + Real.exp r * (n * (reserve A X p : ℝ)))
  exact ⟨max l k, sends_lc A B X a r t v p n (le_max_left ..)
    (fun _ => hk.trans (Int.cast_le.mpr (le_max_right ..)))⟩

/-! ### Quotient tapes -/

open Preadditive

lemma π_ext {X a r p n U} {f g : (A.i.Y X a r).tape p n ⟶ U}
    (h : ∀ v, (A.i.π X a r v).map p n ≫ f = (A.i.π X a r v).map p n ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← A.rules.split]
  simp only [sum_comp, Category.assoc, h]

/-- Canonical Y comparison, for p ∈ S (the formula makes sense for all p). -/
def yc (X a r t p n) : (A.i.Y X a r).tape p n ⟶ (B.i.Y X a t).tape p n :=
  ∑ v, (A.i.σ X a r v).map p n ≫ lc A B X a r t v p n ≫ (B.i.π X a t v).map p n

@[reassoc]
lemma π_yc (X a r t v p n) (hp : p ∈ S) :
    (A.i.π X a r v).map p n ≫ yc A B X a r t p n =
      lc A B X a r t v p n ≫ (B.i.π X a t v).map p n := by
  obtain ⟨I, h, ha⟩ := some_look K a
  obtain ⟨g, hg, -⟩ := ((A.calibrated I h).quotient X a ha r p n hp).2
    (fun w => lc A B X a r t w p n ≫ (B.i.π X a t w).map p n) (by
      have hq := ((B.calibrated I h).quotient X a ha t p n hp).1
      simp only [Category.assoc, Chronicle.expand] at hq
      simp only [Category.assoc, enter_lc_assoc, Chronicle.expand]
      simp_rw [← reassoc_of% (compares A B I h).move]
      rw [← comp_sum, hq, comp_zero])
  have he : yc A B X a r t p n = g := by
    unfold yc
    simp only [← hg, ← Category.assoc, ← sum_comp, A.rules.split, Category.id_comp]
  rw [he, hg]

@[reassoc]
lemma ycTrans (X a r t u p n) (hp : p ∈ S) :
    yc A B X a r t p n ≫ yc B E X a t u p n = yc A E X a r u p n := by
  apply π_ext A
  intro v
  rw [π_yc_assoc, π_yc, lcTrans_assoc, π_yc] <;> exact hp

@[reassoc]
lemma yc_reduce (X a r t p) {m n} (h : m ≤ n) :
    yc A B X a r t p n ≫ (B.i.Y X a t).reduce p h =
      (A.i.Y X a r).reduce p h ≫ yc A B X a r t p m := by
  simp only [yc, sum_comp, comp_sum, Category.assoc, Roll.reduce,
    lc_reduce_assoc, Roll.reduce_assoc]

@[reassoc]
lemma yc_coeff {X Y} (f : X ⟶ Y) (a r t p n) (hp : p ∈ S) :
    yc A B X a r t p n ≫ (B.i.ycoeff f a t).map p n =
      (A.i.ycoeff f a r).map p n ≫ yc A B Y a r t p n := by
  apply π_ext A
  intro v
  rw [π_yc_assoc, ← B.rules.coeff, lc_coeff_assoc, ← reassoc_of% A.rules.coeff, π_yc] <;>
    exact hp

@[reassoc]
lemma yc_move (X) {a b : Test} (h : a ≤ b) {r t r' t'}
    (g₁ : a.Fits b r r') (g₂ : a.Fits b t t') (p n) (hp : p ∈ S) :
    yc A B X a r t p n ≫ (B.i.ymove X h g₂).map p n =
      (A.i.ymove X h g₁).map p n ≫ yc A B X b r' t' p n := by
  apply π_ext A
  intro v
  rw [π_yc_assoc, ← B.rules.move, lc_move_assoc A B X h g₁,
    ← reassoc_of% A.rules.move, π_yc] <;> exact hp

lemma yc_refl (X a r p n) :
    yc A A X a r r p n = 𝟙 _ := by
  simp only [yc, lc_refl, Category.id_comp, A.rules.split]

lemma yc_self_rise (X a) {r t} (h : r ≤ t) (p n) :
    yc A A X a r t p n = (A.i.yrise X a h).map p n := by
  simp only [yc, lc_self_rise A X a h, Inventory.lrise, A.rules.move,
    ← Category.assoc, ← sum_comp, A.rules.split, Category.id_comp]

section

variable {X Y : Reel C D} {p : Nat.Primes} {n : ℕ} {k l : ℤ}
    {ι : Type*} [Fintype ι] {f : ι → (X.tape p n ⟶ Y.tape p n)}

private lemma sends_sum (h : ∀ i, Sends (f i) k l) : Sends (∑ i, f i) k l := by
  intro _ x hx j hj
  rw [comp_sum, sum_comp]
  exact Finset.sum_eq_zero fun i _ => h i hx j hj

private lemma tidy_sum (h : ∀ i, Tidy (f i)) : Tidy (∑ i, f i) := by
  intro l
  choose k hk using fun i => h i l
  obtain ⟨k', hk'⟩ := Finite.exists_le k
  exact ⟨k', sends_sum fun i => (hk i).mono (hk' i) le_rfl⟩

end

lemma tidy_yc (X a r t p n) : Tidy (yc A B X a r t p n) :=
  tidy_sum fun v => (Roll.tidy _ p n).comp ((tidy_lc A B X a r t v p n).comp (Roll.tidy _ p n))

lemma sends_yc (X a r t p n) {k l}
    (hσ : ∀ v, Sends ((A.i.σ X a r v).map p n) k k)
    (hπ : ∀ v, Sends ((B.i.π X a t v).map p n) l l)
    (h : ∀ v, Sends (lc A B X a r t v p n) k l) :
    Sends (yc A B X a r t p n) k l :=
  sends_sum fun v => (hσ v).comp ((h v).comp (hπ v))

/-! ### Bridges -/

variable {A B} {X : M.Entries S} {a : Test} {r t : ℝ} (f : A.Bridge B X a r t)

lemma bridge_l (v p n) (hp : p ∈ S) :
    (f.l v).map p n = lc A B X a r t v p n := by
  obtain ⟨I, h, ha⟩ := some_look K a
  rw [← cancel_epi ((A.e I h).enter X a ha r v p n), enter_lc]
  exact f.sync I h _ (compares ..) ha v p n hp

lemma bridge_y (p n) (hp : p ∈ S) :
    f.y.map p n = yc A B X a r t p n := by
  apply π_ext A
  intro v
  rw [f.projects v p n hp, bridge_l f v p n hp, π_yc]
  exact hp

lemma bridge_unique (A B : Shield D K s) (X a r t) :
    Subsingleton (A.Bridge B X a r t) := by
  have h := two_mem A.guarded
  refine ⟨fun f g => Shield.Bridge.ext ?_ ?_⟩
  · funext v
    exact roll_ext two fun n => (bridge_l f v _ n h).trans (bridge_l g v _ n h).symm
  · exact roll_ext two fun n => (bridge_y f _ n h).trans (bridge_y g _ n h).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor
