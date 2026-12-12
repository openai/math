import OAI.CategoryTheory.DG.DerivedBimodule.MarkedClass
import OAI.CategoryTheory.HorizontalBar.BarAlgebra
import OAI.Geometry.ExoticSphere.JetBounds.Handle

/-!
Horizontal truncation of a bar algebra is compatible with the splittings of words. We compare the
induced maps in the forward and reversed orientations.
-/

namespace OAI.CategoryTheory.BigradedDG.HorizontalTruncation

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

/-! A `Operations` has all the structure of a `SegalData`, not necessarily Segal. -/

section
open _root_.CategoryTheory Category MonoidalCategory DG HorizontalBar
open BigradedDG OAI.Algebra.BigradedComplex

open OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra (chainMap)

structure Operations (x : ℕ → Morita.DGAlgebra) (eps : x 0 ≅ 𝟙_ Morita.DGAlgebra) where
  act {i j : ℕ} (f : ActiveMap i j) : x i ⟶ x j
  split {n : ℕ} (i j : ℕ) (h : i + j = n) : x n ⟶ x i ⊗ x j
  act_id (i : ℕ) : act (.id i) = 𝟙 _
  act_seq {i j k : ℕ} (f : ActiveMap i j) (g : ActiveMap j k) :
    act (f.seq g) = act f ≫ act g
  act_split {i j k l n m : ℕ} {f : ActiveMap n m} {p : ActiveMap i k} {q : ActiveMap j l}
    (h : i + j = n) (e : k + l = m)
    (s : f.toSimplexMap.Splits p.toSimplexMap q.toSimplexMap) :
    act f ≫ split k l e = split i j h ≫ (act p ⊗ₘ act q)
  split_zero (i : ℕ) :
    split i 0 rfl = (ρ_ _).inv ≫ _ ◁ eps.inv
  zero_split (i : ℕ) :
    split 0 i (Nat.zero_add i) = (λ_ _).inv ≫ eps.inv ▷ _
  twice {n : ℕ} (i j k a b : ℕ)
    (p : i + j = a) (q : j + k = b) (h : a + k = n) (e : i + b = n) :
    split a k h ≫ split i j p ▷ _ ≫ (α_ _ _ _).hom =
      split i b e ≫ _ ◁ split j k q

variable {x : ℕ → Morita.DGAlgebra} {eps : x 0 ≅ 𝟙_ Morita.DGAlgebra}

def operations (b : SegalData x eps) : Operations x eps where
  __ := b
  twice := b.coassoc

abbrev mulP (A : Morita.DGAlgebra) : Pairing A.complex A.complex A.complex := A.compPair () () ()

abbrev tensorElem {A B : Morita.DGAlgebra} (a : A.complex) (b : B.complex) : (A ⊗ B).complex :=
  (product A.complex B.complex).e a b

section

variable {A B C : Morita.DGAlgebra}

lemma tandem (a : A.complex) (b : B.complex) :
    (mulP (A ⊗ B)).e (tensorElem a (B.id ())) (tensorElem (A.id ()) b) = tensorElem a b := by
  change (Tensor.pair (A.compPair () () ()) (B.compPair () () ())).e
    ((product _ _).e a (B.id ())) ((product _ _).e (A.id ()) b) = _
  rw [Tensor.pair_eq _ _ (B.id_degree _) (A.id_degree _), zero_koszulSign, one_smul, A.comp_id,
      B.id_comp]

lemma tensorElem_right (g : 𝟙_ Morita.DGAlgebra ⟶ B) (a : A.complex) :
    chainMap ((ρ_ A).inv ≫ _ ◁ g) a = tensorElem a (B.id ()) := by
  have e : chainMap (ρ_ A).inv a = tensorElem a ((𝟙_ Morita.DGAlgebra).id ()) :=
    DGCat.TensorUnit.rightUnitor_inv ..
  change chainMap (A ◁ g) (chainMap (ρ_ A).inv a) = _
  rw [e]
  change tensorElem a (chainMap g ((𝟙_ Morita.DGAlgebra).id ())) = _
  rw [show chainMap g _ = _ from g.map_unit ()]

lemma tensorElem_left (f : 𝟙_ Morita.DGAlgebra ⟶ A) (b : B.complex) :
    chainMap ((λ_ B).inv ≫ f ▷ _) b = tensorElem (A.id ()) b := by
  change tensorElem (chainMap f ((𝟙_ Morita.DGAlgebra).id ())) b = _
  rw [show chainMap f _ = _ from f.map_unit ()]

lemma tensorElem_ext {X : Cochain} {f g : Hom (A ⊗ B).complex X}
    (h : ∀ a b, f (tensorElem a b) = g (tensorElem a b)) : f = g := by
  apply CochainMap.eq_of_apply_eq
  exact Tensor.induction _ _ _ (by rw [CochainMap.map_zero, CochainMap.map_zero]) h
    (fun _ _ a b => by rw [CochainMap.map_add, CochainMap.map_add, a, b])

def multiplyTensor (f : A ⟶ C) (g : B ⟶ C) : Hom (A ⊗ B).complex C.complex :=
  Tensor.lift <| ((mulP C).arg₁ (chainMap f)).arg₂ (chainMap g)

lemma multiplyTensor_tensorElem (f : A ⟶ C) (g : B ⟶ C) (a b) :
    multiplyTensor f g (tensorElem a b) = (mulP C).e (chainMap f a) (chainMap g b) := rfl

lemma onCh_comp (f : A ⟶ B) (g : B ⟶ C) (a) :
    chainMap (f ≫ g) a = chainMap g (chainMap f a) := rfl

variable {D E : Morita.DGAlgebra}

lemma multiplyTensor_factor (f : A ⟶ C) (g : B ⟶ C) (p : C ⟶ D)
    (a : A ⟶ E) (b : E ⟶ D) (h : f ≫ p = a ≫ b) (z) :
    chainMap p (multiplyTensor f g z) = multiplyTensor b (g ≫ p) (chainMap (a ▷ B) z) := by
  have e : (chainMap p).comp (multiplyTensor f g) =
      (multiplyTensor b (g ≫ p)).comp (chainMap (a ▷ B)) := by
    apply tensorElem_ext
    intro x y
    change chainMap p (multiplyTensor f g (tensorElem x y)) =
      multiplyTensor b (g ≫ p) (tensorElem (chainMap a x) y)
    rw [multiplyTensor_tensorElem, multiplyTensor_tensorElem, ←onCh_comp, ←h]
    exact p.map_comp _ _
  change (chainMap p).comp (multiplyTensor f g) z = _
  rw [e]; rfl

lemma multiplyTensor_section (f : A ⟶ C) (g : B ⟶ C) (p : C ⟶ A ⊗ B)
    (a : 𝟙_ Morita.DGAlgebra ⟶ A) (b : 𝟙_ Morita.DGAlgebra ⟶ B)
    (hf : f ≫ p = (ρ_ _).inv ≫ _ ◁ b)
    (hg : g ≫ p = (λ_ _).inv ≫ a ▷ _)
    (z) : chainMap p (multiplyTensor f g z) = z := by
  have e : (chainMap p).comp (multiplyTensor f g) = (A ⊗ B).complex.id := by
    apply tensorElem_ext
    intro x y
    change chainMap p (multiplyTensor f g (tensorElem x y)) = tensorElem x y
    rw [multiplyTensor_tensorElem]
    refine (p.map_comp _ _).trans ?_
    change (mulP _).e (chainMap (f ≫ p) x) (chainMap (g ≫ p) y) = _
    rw [hf, hg, tensorElem_right, tensorElem_left, tandem]
  change (chainMap p).comp (multiplyTensor f g) z = _
  rw [e]; rfl

end

variable {n i j : ℕ}

def start (h : i ≤ n) : ActiveMap i n where
  cut a := min a i
  mono := fun _ _ e => min_le_min e le_rfl
  le _ := min_le_right ..
  top _ _ := by omega
  first := by omega
  last := by omega

def last (h : i ≤ n) : ActiveMap i n where
  cut a := min (a - (n - i)) i
  mono := fun _ _ e => min_le_min (Nat.sub_le_sub_right e _) le_rfl
  le _ := min_le_right ..
  top _ _ := by omega
  first := by omega
  last := by omega

def empty (n) := start (Nat.zero_le n)

/-- A word splits over each output cut. -/
lemma split_word {k m : ℕ} (f : ActiveMap k m) (e : i + j = m) :
    ∃ a b, a + b = k ∧
      ∃ (p : ActiveMap a i) (q : ActiveMap b j),
        f.toSimplexMap.Splits p.toSimplexMap q.toSimplexMap := by
  let p : ActiveMap (f i) i := {
    cut x := f (min x i)
    mono := fun _ _ h => f.mono (min_le_min h le_rfl)
    le _ := f.mono (min_le_right ..)
    top _ h := by rw [min_eq_right h, min_self]
    first := by rw [min_eq_left (Nat.zero_le _), f.first]
    last := by rw [min_self] }
  let q : ActiveMap (k - f i) j := {
    cut x := f (i + x) - f i
    mono := fun _ _ h => Nat.sub_le_sub_right (f.mono (by omega)) _
    le _ := Nat.sub_le_sub_right (f.le _) _
    top _ _ := by rw [e, f.top _ (by omega)]
    first := by rw [Nat.add_zero, Nat.sub_self]
    last := by rw [e,f.last] }
  refine ⟨_, _, Nat.add_sub_of_le (f.le i), p, q,
    fun x hx => (congrArg _ (min_eq_left hx)).symm,
    fun x _ => (Nat.add_sub_of_le (f.mono (Nat.le_add_right i x))).symm⟩

namespace Operations

variable (d : Operations x eps)

def sectionOfSplit (i j : ℕ) (h : i + j = n) :
    Hom (x i ⊗ x j).complex (x n).complex :=
  multiplyTensor (d.act (start (by omega))) (d.act (last (by omega)))

lemma split_sew (h : i + j = n) (z) :
    chainMap (d.split i j h) (d.sectionOfSplit i j h z) = z := by
  apply multiplyTensor_section _ _ _ (eps.inv ≫ d.act (empty i))
    (eps.inv ≫ d.act (empty j))
  · rw [d.act_split (p := .id i) (q := empty j) (Nat.add_zero i) h, d.act_id, d.split_zero,
      assoc, id_tensorHom, MonoidalCategory.whiskerLeft_comp]
    rfl
    exact ⟨fun _ _ => rfl,
      fun t _ => show min (i + t) i = i + min t 0 by omega⟩
  · rw [d.act_split (p := empty i) (q := .id j) (Nat.zero_add j) h, d.act_id,
      d.zero_split, assoc, tensorHom_id, ←comp_whiskerRight]
    exact ⟨fun t ht => show min (t - (n - j)) j = min t 0 by omega,
      fun t _ => show min (i + t - (n - j)) j = 0 + min t j by omega⟩

lemma triangular (h : i + j = n) {a b : ℕ} (e : a + b = n) (hai : a ≤ i)
    {z} (hz : chainMap (d.split a b e) z = 0) :
    chainMap (d.split a b e) (d.sectionOfSplit i j h (chainMap (d.split i j h) z)) = 0 := by
  obtain ⟨k, s⟩ : ∃ k, a + k = i := ⟨i - a, by omega⟩
  let t : k + j = b := by omega
  let v := start (show k ≤ b by omega)
  have m : d.split i j h ≫ (d.split a k s ▷ _) =
      d.split a b e ≫ _ ◁ d.split k j t ≫ (α_ _ _ _).inv := by
    rw [←cancel_mono (α_ _ _ _).hom, assoc, d.twice a k j i b s t h e,
      assoc, assoc, Iso.inv_hom_id, comp_id]
  rw [sectionOfSplit, multiplyTensor_factor _ _ _ (d.split a k s) (d.act (.id a) ⊗ₘ d.act v),
    ←onCh_comp, m, onCh_comp, hz, CochainMap.map_zero, CochainMap.map_zero]
  refine d.act_split s e ⟨fun x hx => ?_, fun x hx => ?_⟩
  · show min x i = min x a; omega
  · show min (a + x) i = a + min x k; omega

end Operations

end

/-! A criterion for the Segal condition in terms of primitive cycles. -/

section
open _root_.CategoryTheory Category MonoidalCategory DG HorizontalBar
open BigradedDG OAI.Algebra.BigradedComplex

open OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra (chainMap)
open Function (Bijective)

namespace Operations

variable {x : ℕ → Morita.DGAlgebra} {eps : x 0 ≅ 𝟙_ Morita.DGAlgebra}
  (d : Operations x eps) {n i j : ℕ}

def Primitive (z : (x n).complex) : Prop :=
  ∀ (i j : ℕ) (h : i + j = n), 0 < i → 0 < j →
    chainMap (d.split i j h) z = 0

lemma correct {P : (x n).complex → Prop} (t : ∃ z, P z)
    (fix : ∀ z, P z → ∀ (i j : ℕ) (h : i + j = n), 0 < i → 0 < j →
      P (z - d.sectionOfSplit i j h (chainMap (d.split i j h) z))) :
    ∃ z, P z ∧ d.Primitive z := by
  have step (k : ℕ) : ∃ z, P z ∧
      ∀ i j (h : i + j = n), 0 < i → 0 < j → i ≤ k → chainMap (d.split i j h) z = 0 := by
    induction k with
    | zero =>
      obtain ⟨z, t⟩ := t
      exact ⟨z, t, fun _ _ _ _ _ _ => by omega⟩
    | succ k ih =>
      obtain ⟨z, p, e⟩ := ih
      rcases lt_or_ge (k+1) n with hk | hk
      · obtain ⟨l, g, gl⟩ : ∃ l, (k+1)+l = n ∧ 0 < l :=
          ⟨n-(k+1), by omega, by omega⟩
        refine ⟨_, fix z p _ _ g (by omega) gl, ?_⟩
        intro i j h pi pj le
        rw [CochainMap.map_sub]
        rcases le.eq_or_lt with rfl|lt
        · have : j = l := by omega
          subst j; rw [split_sew, sub_self]
        · have u := e i j h pi pj (by omega)
          rw [d.triangular g h le u, u, sub_zero]
      · exact ⟨z, p, fun i j h pi pj _ => e i j h pi pj (by omega)⟩
  obtain ⟨z, p, e⟩ := step n
  exact ⟨z, p, fun i j h pi pj => e i j h pi pj (by omega)⟩

abbrev hc {A B : Morita.DGAlgebra} (f : A ⟶ B) : Morita.CohomologyMap A.complex B.complex :=
  Morita.CohomologyMap.ofMap (chainMap f)

lemma we_hc {A B : Morita.DGAlgebra} (f : A ⟶ B) :
    WeakEq f ↔ Bijective (hc f) := quasi_iff_total _

private lemma van_combo {A B C : Morita.DGAlgebra} (f : A ⟶ B) {g : B ⟶ C}
    (w : WeakEq g) (u) : hc (f ≫ g) u = 0 ↔ hc f u = 0 := by
  obtain ⟨z, h, rfl⟩ := A.complex.surj u
  change hc g (hc f (A.complex.cl z h)) = 0 ↔ _
  exact map_eq_zero_iff _ ((we_hc _).mp w).injective

/-- Primitive representative criterion. -/
lemma primitive_exists (u : Morita.Cohomology (x n).complex)
    (e : ∀ i j (h : i + j = n), 0 < i → 0 < j →
      hc (d.split i j h) u = 0) :
    ∃ z c, (x n).complex.cl z c = u ∧ d.Primitive z := by
  suffices ∃ z, (∃ c, (x n).complex.cl z c = u) ∧ d.Primitive z by
    obtain ⟨z, ⟨c, h⟩, k⟩ := this
    exact ⟨z, c, h, k⟩
  apply d.correct ((x n).complex.surj u)
  rintro z ⟨c, rfl⟩ i j h pi pj
  obtain ⟨y, ey⟩ := ((x i ⊗ x j).complex.cl_eq0 _).mp (e i j h pi pj)
  have r : d.sectionOfSplit i j h (chainMap (d.split i j h) z) =
      (x n).complex.d (d.sectionOfSplit i j h y) := by
    change _ = chainMap (d.split i j h) z at ey
    rw [←ey]; exact (d.sectionOfSplit i j h).comm y
  rw [r]
  exact ⟨by rw [map_sub,Cochain.dd,c,sub_self],
    ((x n).complex.cl_eq c _).mpr ⟨_, (sub_sub_cancel _ _).symm⟩ |>.symm⟩

def SplitEquivalence (n : ℕ) : Prop :=
  ∀ i j (h : i + j = n), WeakEq (d.split i j h)

private lemma van_same (r : ∀ m, m < n → d.SplitEquivalence m) (u)
    {a b : ℕ} (h : i + j = n) (e : a + b = n)
    (l : a < n) (r' : j < n) (p : i ≤ a) :
    hc (d.split i j h) u = 0 ↔ hc (d.split a b e) u = 0 := by
  obtain ⟨k, v⟩ : ∃ k, i + k = a := ⟨a-i, by omega⟩
  have w : k + b = j := by omega
  have m := ((r a l i k v).whiskerRight (x b)).comp
    (WeakEq.iso (α_ _ _ _).hom)
  rw [←van_combo _ ((r j r' k b w).whiskerLeft (x i)),
    ←d.twice i k b a j v w e h]
  exact van_combo _ m u

def IsSegal : Prop := ∀ n, d.SplitEquivalence n

def VanishesAboveOne : Prop :=
  ∀ n, 1 < n → ∀ z c, d.Primitive z → (x n).complex.cl z c = 0

lemma ready_iff : d.IsSegal ↔ d.VanishesAboveOne := by
  constructor
  · intro r n l z c k
    have h : 1 + (n-1) = n := by omega
    apply ((we_hc _).mp (r n _ _ h)).injective
    rw [map_zero]
    exact (Cochain.cl_eq0 _ _).mpr ⟨0,
      (map_zero _).trans (k _ _ h (by omega) (by omega)).symm⟩
  intro dr n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i j h
    by_cases hi : i = 0
    · subst i; have e : n = j := by omega
      subst j
      rw [d.zero_split]
      exact WeakEq.iso _
    by_cases hj : j = 0
    · subst j; subst n
      rw [d.split_zero]
      exact WeakEq.iso _
    rw [we_hc]
    constructor
    · rw [injective_iff_map_eq_zero]
      intro u hu
      have e : ∀ a b (g : a + b = n), 0 < a → 0 < b →
          hc (d.split a b g) u = 0 := by
        intro a b g pa pb
        rcases le_total i a with p|p
        · exact (d.van_same ih u h g (by omega) (by omega) p).mp hu
        · exact (d.van_same ih u g h (by omega) (by omega) p).mpr hu
      obtain ⟨z, c, rfl, k⟩ := d.primitive_exists u e
      exact dr n (by omega) z c k
    · intro u
      refine ⟨Morita.CohomologyMap.ofMap (d.sectionOfSplit i j h) u, ?_⟩
      obtain ⟨z, c, rfl⟩ := (x i ⊗ x j).complex.surj u
      exact Cochain.cl_congr _ (d.split_sew h z)

def diagram (r : d.IsSegal) : SegalData x eps where
  __ := d
  coassoc := d.twice
  weakEq {n} := r n

lemma ready_operations (b : SegalData x eps) : (operations b).IsSegal :=
  fun _ => b.weakEq

end Operations

end

/-! Injective DGA maps and range factorizations. -/

section
open _root_.CategoryTheory Category MonoidalCategory DG HorizontalBar
open BigradedDG OAI.Algebra.BigradedComplex

open OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra (chainMap)
open Function (Injective)

variable {A B C D : Morita.DGAlgebra}

def Injective (f : A ⟶ B) : Prop := _root_.Function.Injective (chainMap f)

lemma Injective.cancel {f : B ⟶ C} (s : Injective f) {g h : A ⟶ B}
    (e : g ≫ f = h ≫ f) : g = h :=
  Morita.DGAlgebra.hom_ext fun x => s (congrArg (fun p => chainMap p x) e)

lemma Injective.tensor {f : A ⟶ B} {g : C ⟶ D} (s : Injective f) (t : Injective g) :
    Injective (f ⊗ₘ g) := by
  obtain ⟨a, ea⟩ := (chainMap f).map.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr s)
  obtain ⟨b, eb⟩ := (chainMap g).map.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr t)
  suffices Function.LeftInverse (TensorProduct.map a b) (chainMap (f ⊗ₘ g)) from this.injective
  intro x
  change ((TensorProduct.map a b).comp
    (TensorProduct.map (chainMap f).map (chainMap g).map)) x = x
  rw [←TensorProduct.map_comp, ea, eb, TensorProduct.map_id]
  rfl

lemma onCh_diff (f : A ⟶ B) (x) :
    chainMap f (A.complex.d x) = B.complex.d (chainMap f x) := (chainMap f).comm _

lemma onCh_proj (f : A ⟶ B) (i x) :
    chainMap f (A.complex.cx.proj i x) = B.complex.cx.proj i (chainMap f x) :=
  Grading.map_proj _ _ (chainMap f).map (fun _ _ h => (chainMap f).preservesDegree h) i x

lemma onCh_mul (f : A ⟶ B) (x y) :
    chainMap f ((mulP A).e x y) = (mulP B).e (chainMap f x) (chainMap f y) := f.map_comp ..

lemma onCh_one (f : A ⟶ B) : chainMap f (A.id ()) = B.id () := f.map_unit ()

def Factors (f : B ⟶ C) (g : A ⟶ C) : Prop :=
  ∃ p : A ⟶ B, p ≫ f = g

lemma Factors.mem {f : B ⟶ C} {g : A ⟶ C} (h : Factors f g) (x) :
    ∃ y, chainMap f y = chainMap g x := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨chainMap p x, rfl⟩

lemma Injective.factors {f : B ⟶ C} (s : Injective f) (g : A ⟶ C)
    (h : ∀ x, ∃ y, chainMap f y = chainMap g x) : Factors f g := by
  choose q eqn using h
  let l : Hom A.complex B.complex :=
    ⟨{ toFun := q
       map_add' := fun x y => s (by rw [eqn, CochainMap.map_add, CochainMap.map_add, eqn, eqn])
       map_smul' := fun c x => s (by rw [eqn,CochainMap.map_smul,CochainMap.map_smul,eqn]; rfl) },
    fun i x hx => B.complex.cx.mem_component.mpr (show B.complex.cx.proj i (q x) = q x from
      s (by rw [onCh_proj,eqn,←onCh_proj,A.complex.cx.mem_component.mp hx])),
    fun x => show q (A.complex.d x) = B.complex.d (q x) from
      s (by rw [eqn,onCh_diff,onCh_diff,eqn])⟩
  have m (x y) : q ((mulP A).e x y) = (mulP B).e (q x) (q y) :=
    s (by rw [eqn, onCh_mul, onCh_mul, eqn, eqn])
  have o : q (A.id ()) = B.id () :=
    s (by rw [eqn, onCh_one, onCh_one])
  exact ⟨⟨id, fun _ _ => l, fun x y => m x y, fun _ => o⟩, Morita.DGAlgebra.hom_ext eqn⟩

structure DgSubalgebra (A : Morita.DGAlgebra) extends Morita.Subcomplex A.complex where
  mul : ∀ ⦃x y⦄, x ∈ sub → y ∈ sub → (mulP A).e x y ∈ sub
  one : A.id () ∈ sub

namespace DgSubalgebra

variable (s : DgSubalgebra A)

def alg : Morita.DGAlgebra where
  homComplex _ _ := s.c
  compPair _ _ _ := s.liftPair (((mulP A).arg₁ s.inc).arg₂ s.inc)
    (fun x y => s.mul (Subtype.property x) (Subtype.property y))
  assoc _ _ _ := Subtype.ext (A.assoc ..)
  id _ := ⟨_, s.one⟩
  id_degree _ := s.graded.mpr (A.id_degree _)
  id_closed _ := Subtype.ext (A.id_closed _)
  id_comp _ _ _ := Subtype.ext (A.id_comp ..)
  comp_id _ _ _ := Subtype.ext (A.comp_id ..)

def arrow : s.alg ⟶ A where
  obj := id
  map _ _ := s.inc
  map_comp _ _ := rfl
  map_unit _ := rfl

lemma injective : Injective s.arrow := fun _ _ e => Subtype.ext e

lemma own (x : s.alg.complex) : chainMap s.arrow x ∈ s.sub :=
  Subtype.property x

lemma factors (f : B ⟶ A) (h : ∀ x, chainMap f x ∈ s.sub) :
    Factors s.arrow f :=
  s.injective.factors f (fun x => ⟨⟨_, h x⟩, rfl⟩)

/-- Image subobject. -/
def image (f : A ⟶ B) : DgSubalgebra B where
  sub := (chainMap f).map.range
  stable := by
    rintro i _ ⟨x, rfl⟩
    exact ⟨_, onCh_proj f i x⟩
  diff := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, onCh_diff f x⟩
  mul := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨_, onCh_mul f x y⟩
  one := ⟨_, onCh_one f⟩

def pull (f : B ⟶ A) : DgSubalgebra B where
  sub := s.sub.comap (chainMap f).map
  stable i x hx := by
    change chainMap f (B.complex.cx.proj i x) ∈ s.sub
    rw [onCh_proj]
    exact s.stable _ _ hx
  diff x hx := by
    change chainMap f (B.complex.d x) ∈ s.sub
    rw [onCh_diff]
    exact s.diff hx
  mul _ _ hx hy := by
    change chainMap f _ ∈ s.sub
    rw [onCh_mul]
    exact s.mul hx hy
  one := by
    change chainMap f _ ∈ s.sub
    rw [onCh_one]
    exact s.one

def meet (t : DgSubalgebra A) : DgSubalgebra A where
  sub := s.sub ⊓ t.sub
  stable i _ h := ⟨s.stable i _ h.1, t.stable i _ h.2⟩
  diff _ h := ⟨s.diff h.1, t.diff h.2⟩
  mul _ _ h k := ⟨s.mul h.1 k.1, t.mul h.2 k.2⟩
  one := ⟨s.one, t.one⟩

def all {I : Type} (b : I → DgSubalgebra A) : DgSubalgebra A where
  sub := {
    carrier := { x | ∀ i, x ∈ (b i).sub }
    add_mem' := fun h k i => (b i).sub.add_mem (h i) (k i)
    zero_mem' := fun i => (b i).sub.zero_mem
    smul_mem' := fun _ _ h i => (b i).sub.smul_mem _ (h i) }
  stable d _ h i := (b i).stable d _ (h i)
  diff _ h i := (b i).diff (h i)
  mul _ _ h k i := (b i).mul (h i) (k i)
  one i := (b i).one

def cut (h : Height) (A : Morita.DGAlgebra) : DgSubalgebra A where
  toSubcomplex := h.cut 0 A.complex
  mul _ _ := h.cut_pair (k := 0) (l := 0) (mulP A)
  one := h.mem_cut (A.id_degree _) (A.id_closed _) h.zero.le

end DgSubalgebra

end

section
open _root_.CategoryTheory Category MonoidalCategory DG HorizontalBar
open BigradedDG OAI.Algebra.BigradedComplex

open OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra (chainMap)

variable {x : ℕ → Morita.DGAlgebra} {eps : x 0 ≅ 𝟙_ Morita.DGAlgebra}
variable {m n i j : ℕ}

structure ProperSplit (n : ℕ) where
  i : ℕ
  j : ℕ
  e : i + j = n
  smallL : i < n
  smallR : j < n

def ProperSplit.swap (c : ProperSplit n) : ProperSplit n :=
  ⟨c.j, c.i, (Nat.add_comm ..).trans c.e, c.smallR, c.smallL⟩

lemma ProperSplit.long (c : ProperSplit n) : 1 < n := by cases c; omega

def ClosedUnderSplitting (d : Operations x eps) (s : ∀ n, DgSubalgebra (x n)) (z : (x n).complex) :
    Prop :=
  ∀ c : ProperSplit n, ∃ w, chainMap ((s c.i).arrow ⊗ₘ (s c.j).arrow) w =
    chainMap (d.split c.i c.j c.e) z

structure CompatibleTruncation (h : Height) (d : Operations x eps) (s : ∀ n, DgSubalgebra (x n)) :
    Prop where
  mem {n : ℕ} (z : (x n).complex) :
    z ∈ (s n).sub ↔ z ∈ (h.cut 0 (x n).complex).sub ∧ ClosedUnderSplitting d s z

def truncate (h : Height) (d : Operations x eps) (n : ℕ) : DgSubalgebra (x n) :=
  (DgSubalgebra.cut h (x n)).meet (DgSubalgebra.all fun c : ProperSplit n =>
    (DgSubalgebra.image ((truncate h d c.i).arrow ⊗ₘ (truncate h d c.j).arrow)).pull
      (d.split c.i c.j c.e))
termination_by n
decreasing_by
  · exact c.smallL
  · exact c.smallR

lemma compatibleTruncation_truncate (h : Height) (d : Operations x eps) :
    CompatibleTruncation h d (truncate h d) := by
  constructor
  intro n z
  rw [truncate]
  rfl

lemma rotate_closedUnderSplitting {d d' : Operations x eps} (s : ∀ n, DgSubalgebra (x n))
    (e : ∀ c : ProperSplit n, d'.split c.i c.j c.e =
      d.split c.j c.i c.swap.e ≫ (β_ _ _).hom)
    {z} (t : ClosedUnderSplitting (n := n) d s z) :
    ClosedUnderSplitting d' s z := by
  intro c
  obtain ⟨w, ew⟩ := t c.swap
  change chainMap ((s c.j).arrow ⊗ₘ (s c.i).arrow) w =
    chainMap (d.split c.j c.i c.swap.e) z at ew
  exact ⟨chainMap (β_ _ _).hom w,
    by rw [←onCh_comp, ←BraidedCategory.braiding_naturality,
      e, onCh_comp, onCh_comp, ew]⟩

namespace CompatibleTruncation

variable {h : Height}

lemma back {A : BarAlgebra} {s : ∀ n, DgSubalgebra (A.obj n)}
    (F : CompatibleTruncation h (operations A.forward) s) : CompatibleTruncation h
      (operations A.backward) s := by
  constructor
  intro n z
  rw [F.mem]
  exact and_congr_right' ⟨rotate_closedUnderSplitting s (fun _ => A.backward_split ..),
    rotate_closedUnderSplitting s (fun _ => A.rev.backward_split ..)⟩

variable {d : Operations x eps} {s : ∀ n, DgSubalgebra (x n)} (F : CompatibleTruncation h d s)
include F

lemma cut (z : (s n).alg.complex) :
    chainMap (s n).arrow z ∈ (h.cut 0 (x n).complex).sub :=
  ((F.mem _).mp ((s n).own z)).1

lemma catch_map {B : Morita.DGAlgebra} (f : B ⟶ x n)
    (cut : ∀ z, chainMap f z ∈ (h.cut 0 (x n).complex).sub)
    (fac : ∀ c : ProperSplit n, Factors ((s c.i).arrow ⊗ₘ (s c.j).arrow)
      (f ≫ d.split c.i c.j c.e)) :
    Factors (s n).arrow f :=
  (s n).factors f (fun z => (F.mem _).mpr ⟨cut z, fun c => (fac c).mem z⟩)

lemma iso0 : IsIso (s 0).arrow := by
  obtain ⟨g, eg⟩ := F.catch_map eps.inv
    (fun z => h.cut_onto (chainMap eps.inv) (h.ground_mem_cut z))
    (fun c => False.elim (by have := c.long; omega))
  exact ⟨eps.hom ≫ g,
    (s 0).injective.cancel (by rw [assoc, assoc, eg, Iso.hom_inv_id, comp_id, id_comp]),
    by rw [assoc,eg,Iso.hom_inv_id]⟩

def unitIso : (s 0).alg ≅ 𝟙_ Morita.DGAlgebra :=
  letI := F.iso0
  asIso (s 0).arrow ≪≫ eps

lemma unitIso_inv_comp_arrow : F.unitIso.inv ≫ (s 0).arrow = eps.inv := by
  have := F.iso0
  change (eps.inv ≫ inv _) ≫ _ = _
  rw [assoc, IsIso.inv_hom_id, comp_id]

lemma right (i : ℕ) :
    ((ρ_ (s i).alg).inv ≫ _ ◁ F.unitIso.inv) ≫
        ((s i).arrow ⊗ₘ (s 0).arrow) =
      (s i).arrow ≫ d.split i 0 rfl := by
  rw [assoc, whiskerLeft_comp_tensorHom, F.unitIso_inv_comp_arrow, d.split_zero]
  simp only [Nat.add_zero]
  rw [rightUnitor_inv_naturality_assoc, tensorHom_def]

lemma left (j : ℕ) :
    ((λ_ (s j).alg).inv ≫ F.unitIso.inv ▷ _) ≫
        ((s 0).arrow ⊗ₘ (s j).arrow) =
      (s j).arrow ≫ d.split 0 j (Nat.zero_add j) := by
  rw [assoc, whiskerRight_comp_tensorHom, F.unitIso_inv_comp_arrow, d.zero_split,
    leftUnitor_inv_naturality_assoc, tensorHom_def']

lemma factor_split (e : i + j = n) :
    Factors ((s i).arrow ⊗ₘ (s j).arrow)
      ((s n).arrow ≫ d.split i j e) := by
  by_cases t : j = 0
  · subst j n
    exact ⟨_, F.right i⟩
  by_cases t' : i = 0
  · subst i
    have l : n = j := by omega
    subst j
    exact ⟨_, F.left n⟩
  let c : ProperSplit n := ⟨i, j, e, by omega, by omega⟩
  exact ((s i).injective.tensor (s j).injective).factors _
    (fun z => ((F.mem _).mp ((s n).own z)).2 c)

lemma factor_act (f : ActiveMap m n) :
    Factors (s n).arrow ((s m).arrow ≫ d.act f) := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    apply F.catch_map
    · exact fun z => h.cut_onto (chainMap (d.act f)) (F.cut z)
    intro c
    obtain ⟨a, b, e, p, q, t⟩ := split_word f c.e
    obtain ⟨k, g⟩ := F.factor_split e
    obtain ⟨u, eu⟩ := ih _ c.smallL p
    obtain ⟨v, ev⟩ := ih _ c.smallR q
    refine ⟨k ≫ (u ⊗ₘ v), ?_⟩
    rw [assoc, tensorHom_comp_tensorHom, eu, ev,
      ←tensorHom_comp_tensorHom, ←assoc, g, assoc,
      ←d.act_split e c.e t, assoc]

def split (i j : ℕ) (e : i + j = n) :
    (s n).alg ⟶ (s i).alg ⊗ (s j).alg :=
  (F.factor_split e).choose

def act (f : ActiveMap m n) : (s m).alg ⟶ (s n).alg :=
  (F.factor_act f).choose

@[reassoc] lemma split_arrow (e : i + j = n) :
    F.split i j e ≫ ((s i).arrow ⊗ₘ (s j).arrow) =
      (s n).arrow ≫ d.split i j e :=
  (F.factor_split e).choose_spec

@[reassoc] lemma act_arrow (f : ActiveMap m n) :
    F.act f ≫ (s n).arrow = (s m).arrow ≫ d.act f :=
  (F.factor_act f).choose_spec

def restrictedOperations : Operations (fun n => (s n).alg) F.unitIso where
  split := F.split
  act := F.act
  split_zero i := ((s i).injective.tensor (s 0).injective).cancel
    ((F.split_arrow _).trans (F.right i).symm)
  zero_split j := ((s 0).injective.tensor (s j).injective).cancel
    ((F.split_arrow _).trans (F.left j).symm)
  act_id i := (s i).injective.cancel <| by
    rw [act_arrow, d.act_id, id_comp, comp_id]
  act_seq {_ _ k} f g := (s k).injective.cancel <| by
    rw [act_arrow, d.act_seq, assoc, act_arrow, act_arrow_assoc]
  act_split {_ _ k l _ _ _ _ _} e g t := ((s k).injective.tensor (s l).injective).cancel <| by
    rw [assoc, assoc, split_arrow, act_arrow_assoc, tensorHom_comp_tensorHom,
      act_arrow, act_arrow, ←tensorHom_comp_tensorHom, split_arrow_assoc]
    rw [d.act_split e g t]
  twice i j k a b p q e g :=
    ((s i).injective.tensor ((s j).injective.tensor (s k).injective)).cancel <| by
      rw [assoc, assoc, ←associator_naturality, ←assoc ((F.split _ _ p) ▷ _),
        whiskerRight_comp_tensorHom, split_arrow, ←tensorHom_comp_whiskerRight,
        assoc, split_arrow_assoc,
        assoc, whiskerLeft_comp_tensorHom, split_arrow, ←tensorHom_comp_whiskerLeft,
        split_arrow_assoc, d.twice i j k a b p q e g]

lemma primitive_arrow {z} (k : F.restrictedOperations.Primitive (n := n) z) :
    d.Primitive (chainMap (s n).arrow z) := by
  intro i j e pi pj
  rw [←onCh_comp, ←F.split_arrow, onCh_comp]
  have hz : chainMap (F.split i j e) z = 0 := k i j e pi pj
  rw [hz, CochainMap.map_zero]

lemma mem_subalgebra {z} (k : d.Primitive (n := n) z)
    (w : z ∈ (h.cut 0 (x n).complex).sub) : z ∈ (s n).sub := by
  refine (F.mem _).mpr ⟨w, fun c => ?_⟩
  rcases c with ⟨i, j, e, l, r⟩
  exact ⟨0, (CochainMap.map_zero _).trans
    (k i j e (by omega) (by omega)).symm⟩

/-- Primitive boundaries in the full `Operations` already bound in the cutback. -/
lemma bounds {z : (x n).complex} (c : (x n).complex.d z = 0) (k : d.Primitive z)
    (sml : z ∈ (h.cut 0 (x n).complex).sub)
    (w : (x n).complex.cl z c = 0) :
    ∃ y ∈ (s n).sub, (x n).complex.d y = z := by
  let T := h.cut 0 (x n).complex
  let z₀ := T.elem z sml
  have c₀ : T.c.d z₀ = 0 := Subtype.ext c
  have w₀ : T.c.cl z₀ c₀ = 0 := by
    apply h.class_injective
    rw [map_zero]
    exact w
  suffices ∃ y, (y ∈ T.sub ∧ (x n).complex.d y = z) ∧ d.Primitive y by
    obtain ⟨y, ⟨t, r⟩, m⟩ := this
    exact ⟨y, F.mem_subalgebra m t, r⟩
  obtain ⟨u, eu⟩ := (T.c.cl_eq0 c₀).mp w₀
  apply d.correct ⟨Subtype.val u, Subtype.property u, congrArg Subtype.val eu⟩
  rintro y ⟨hy, ey⟩ i j e pi pj
  let g := (d.sectionOfSplit i j e).comp (chainMap (d.split i j e))
  change y - g y ∈ T.sub ∧ (x n).complex.d (y - g y) = z
  refine ⟨T.sub.sub_mem hy (h.cut_onto g hy), ?_⟩
  have r : g ((x n).complex.d y) = (x n).complex.d (g y) := g.comm y
  have r₀ : g z = 0 := by
    change d.sectionOfSplit i j e (chainMap (d.split i j e) z) = _
    rw [k i j e pi pj, CochainMap.map_zero]
  rw [map_sub, ←r, ey, r₀, sub_zero]

lemma isSegal (r : d.IsSegal) : F.restrictedOperations.IsSegal := by
  rw [Operations.ready_iff] at r ⊢
  intro n l z c k
  have g : (x n).complex.d (chainMap (s n).arrow z) = 0 := by
    rw [←onCh_diff]
    exact congrArg Subtype.val c
  have m := F.primitive_arrow k
  obtain ⟨y, a, e⟩ := F.bounds g m (F.cut z) (r n l _ g m)
  exact (Cochain.cl_eq0 _ _).mpr ⟨⟨y, a⟩, Subtype.ext e⟩

end CompatibleTruncation
end

section
open _root_.CategoryTheory Category MonoidalCategory DG HorizontalBar
open BigradedDG OAI.Algebra.BigradedComplex

open OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra (chainMap)
variable {A B : BarAlgebra}

namespace CompatibleTruncation

variable {h : Height} {s : ∀ n, DgSubalgebra (A.obj n)}
  (F : CompatibleTruncation h (operations A.forward) s)
include F

def barAlgebra : BarAlgebra where
  obj n := (s n).alg
  unitIso := F.unitIso
  forward := F.restrictedOperations.diagram (F.isSegal (Operations.ready_operations _))
  backward := F.back.restrictedOperations.diagram (F.back.isSegal (Operations.ready_operations _))
  backward_act {i j} f := by
    change F.back.act f = F.act f.rev
    apply (s j).injective.cancel
    rw [act_arrow, act_arrow]
    change _ ≫ A.backward.act f = _ ≫ A.forward.act f.rev
    rw [A.backward_act]
  backward_split {n} i j e g := by
    change F.back.split i j e = F.split j i g ≫ _
    apply ((s i).injective.tensor (s j).injective).cancel
    rw [assoc, ←BraidedCategory.braiding_naturality, split_arrow, split_arrow_assoc]
    change _ ≫ A.backward.split i j e = _ ≫ A.forward.split j i g ≫ _
    rw [A.backward_split i j e g]

def insert : F.barAlgebra ⟶ A where
  app n := (s n).arrow
  act := F.act_arrow
  split _ _ e := (F.split_arrow e).symm

lemma cancel {f g : B ⟶ F.barAlgebra} (e : f ≫ F.insert = g ≫ F.insert) : f = g :=
  BarAlgebra.Map.ext (fun n => (s n).injective.cancel
    (congrArg (fun p => p.app n) e))

lemma catches (f : B ⟶ A)
    (w : ∀ n z, chainMap (f.app n) z ∈ (h.cut 0 (A.obj n).complex).sub) :
    ∃ g, g ≫ F.insert = f := by
  have fac (n) : ∃ u, u ≫ (s n).arrow = f.app n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      apply F.catch_map _ (w n)
      intro c
      obtain ⟨u, p⟩ := ih c.i c.smallL
      obtain ⟨v, q⟩ := ih c.j c.smallR
      exact ⟨B.forward.split _ _ c.e ≫ (u ⊗ₘ v),
        by rw [assoc,tensorHom_comp_tensorHom,p,q]; exact (f.split ..).symm⟩
  choose u hu using fac
  refine ⟨⟨u, ?_, ?_⟩, BarAlgebra.Map.ext hu⟩
  · intro i j p
    change B.forward.act p ≫ u j = u i ≫ F.act p
    apply (s j).injective.cancel
    rw [assoc, assoc, act_arrow, ←assoc (u i), hu, hu]
    exact f.act p
  · intro n i j e
    change u n ≫ F.split i j e = B.forward.split _ _ e ≫ (u i ⊗ₘ u j)
    apply ((s i).injective.tensor (s j).injective).cancel
    rw [assoc, assoc, tensorHom_comp_tensorHom, split_arrow, ←assoc (u n), hu, hu, hu]
    exact f.split ..

lemma unaryIso : ∃ e : F.barAlgebra.obj 1 ≅ h.reduced (A.obj 1),
    e.hom ≫ h.truncationIncl _ = F.insert.app 1 := by
  obtain ⟨p, ep⟩ := (DgSubalgebra.cut h (A.obj 1)).factors _ (fun z => F.cut (n := 1) z)
  obtain ⟨q, eq⟩ := F.catch_map (n := 1) (DgSubalgebra.cut h (A.obj 1)).arrow
    (DgSubalgebra.cut h (A.obj 1)).own (fun c => False.elim (by have := c.long; omega))
  exact ⟨⟨p, q,
    (s 1).injective.cancel (by rw [assoc, eq, ep, id_comp]),
    (DgSubalgebra.cut h (A.obj 1)).injective.cancel (by rw [assoc,ep,eq,id_comp])⟩,ep⟩

end CompatibleTruncation

namespace Truncation

variable (h : Height)

abbrev compatibleTruncation (A : BarAlgebra) :=
  compatibleTruncation_truncate h (operations A.forward)

def obj (A : BarAlgebra) := (compatibleTruncation h A).barAlgebra

def inclusion (A : BarAlgebra) : obj h A ⟶ A := (compatibleTruncation h A).insert

lemma carries (f : A ⟶ B) :
    ∃ g : obj h A ⟶ obj h B, g ≫ inclusion h B = inclusion h A ≫ f :=
  (compatibleTruncation h B).catches _ (fun n z => h.cut_onto (chainMap (f.app n))
      ((compatibleTruncation h A).cut z))

def unaryIso (A : BarAlgebra) : (obj h A).obj 1 ≅ h.reduced (A.obj 1) :=
  (compatibleTruncation h A).unaryIso.choose

lemma unaryIso_hom (A : BarAlgebra) :
    (unaryIso h A).hom ≫ h.truncationIncl _ = (inclusion h A).app 1 :=
  (compatibleTruncation h A).unaryIso.choose_spec

lemma cancel {f g : B ⟶ obj h A} (e : f ≫ inclusion h A = g ≫ inclusion h A) :
    f = g := (compatibleTruncation h A).cancel e

def map (f : A ⟶ B) : obj h A ⟶ obj h B :=
  (carries h f).choose

lemma natural (f : A ⟶ B) :
    map h f ≫ inclusion h B = inclusion h A ≫ f :=
  (carries h f).choose_spec

def functorOfHeight : BarAlgebra ⥤ BarAlgebra where
  obj := obj h
  map := map h
  map_id _ := cancel h (by rw [natural, id_comp, comp_id])
  map_comp _ _ := cancel h (by rw [natural, assoc, natural, ←assoc (map ..), natural, assoc])

lemma unaryIso_natural (f : A ⟶ B) :
    (map h f).app 1 ≫ (unaryIso h B).hom =
      (unaryIso h A).hom ≫ h.truncationFunctor.map (f.app 1) := by
  have s : Injective (h.truncationIncl (B.obj 1)) := (DgSubalgebra.cut h (B.obj 1)).injective
  apply s.cancel
  rw [assoc, unaryIso_hom, assoc, h.truncationIncl_natural, ←assoc, unaryIso_hom]
  exact congrArg (fun p => p.app 1) (natural h f)

lemma derives : Homotopical (functorOfHeight h) := by
  intro A B f w
  change WeakEq ((map h f).app 1)
  rw [←(WeakEq.iso (unaryIso h B).hom).left, unaryIso_natural]
  exact (WeakEq.iso _).comp (h.truncationFunctor_derives w)

end Truncation

end

section
open _root_.CategoryTheory Category MonoidalCategory DG HorizontalBar
open BigradedDG OAI.Algebra.BigradedComplex

open DG.DerivedBimodule
open Function (Injective Bijective)

variable {A B C : Morita.DGAlgebra}

def GapOne (f : DerivedHom A B) := Morita.ConeBound 1 (mapAlgebraH f)

namespace GapOne

lemma comp {f : DerivedHom A B} {g : DerivedHom B C} (p : GapOne f) (q : GapOne g) :
    GapOne (f ≫ g) :=
  Morita.ConeBound.post p q (fun _ => (mapAlgebraH_comp ..).symm)

lemma iso (f : DerivedHom A B) [IsIso f] : GapOne f :=
  Morita.ConeBound.of_bij (mapAlgebraH_bij f)

lemma bare {f : DerivedHom A B} {F : Morita.AlgebraMorphism A B}
    (d : Represents f F) (s : Morita.LeftStrict F) (u : Morita.VanishesBelow A.complex 0) :
      GapOne f := by
  rw [GapOne, mapAlgebraH, ←d.hmap]
  exact s.action_bound u

lemma injective {f : DerivedHom A B}
    (p : GapOne f) (u : EvenSource.deltaHeight.BoundedCohomologyAbove A.complex) :
      Function.Injective (mapAlgebraH f) := by
  rw [injective_iff_map_eq_zero]
  intro x e
  let L := A.complex.coh.cx.toGrading
  refine L.induction_proj (· = 0) rfl (by simp) x (fun d => ?_)
  have g : Morita.Homogeneous d (L.proj d x) := L.mem_component.mpr (L.proj_idempotent ..)
  rcases lt_or_ge (totalDegree d) 1 with b|b
  · exact p.inj b.le g <|
      (L.map_proj _ _ (fun _ _ h => (mapAlgebraH f).map_degree h) d x).trans
        ((congrArg (B.complex.coh.cx.proj d) e).trans (map_zero _))
  · exact u d (by show 0 < totalDegree d; omega) _ g

lemma bijective {f : DerivedHom A B} (p : GapOne f)
    (u : EvenSource.deltaHeight.BoundedCohomologyAbove A.complex)
      (v : EvenSource.deltaHeight.BoundedCohomologyAbove B.complex) :
    Bijective (mapAlgebraH f) := by
  refine ⟨p.injective u, ?_⟩
  intro x
  induction x using B.complex.coh.cx.toGrading.induction with
  | A x y a b =>
    obtain ⟨m, rfl⟩ := a
    obtain ⟨n, rfl⟩ := b
    exact ⟨m+n, map_add ..⟩
  | H d x g =>
    rcases lt_or_ge (totalDegree d) 1 with b|b
    · obtain ⟨z, _, e⟩ := p.surj b g
      exact ⟨z, e⟩
    · rw [v d (by show 0 < totalDegree d; omega) _ g]
      exact ⟨0, map_zero _⟩

lemma fore (A : Morita.DGAlgebra) : GapOne (ho (EvenSource.deltaHeight.truncationIncl A)) where
  inj _ _ _ _ e := EvenSource.deltaHeight.truncationIncl_inj (e.trans (map_zero _).symm)
  surj := by
    intro d b y g
    rw [mapAlgebraH_ho]
    exact EvenSource.deltaHeight.class_lift g (show totalDegree d ≤ 0 by omega)

lemma of_post {f : DerivedHom A B} {g : DerivedHom B C}
    (p : GapOne (f ≫ g)) (q : _root_.Function.Injective (mapAlgebraH g)) :
    GapOne f where
  inj _ b _ h e := p.inj b h (by rw [mapAlgebraH_comp, e, map_zero])
  surj := by
    intro d b y t
    obtain ⟨x, u, r⟩ := p.surj b ((mapAlgebraH g).map_degree t)
    rw [mapAlgebraH_comp] at r
    exact ⟨x, u, q r⟩

lemma lower {f : DerivedHom A B} (p : GapOne f) (a : Morita.VanishesBelow A.complex 0) :
    Morita.VanishesBelow B.complex 0 :=
  (p.mono (show (0 : ℤ) ≤ 1 by omega)).vanishesBelow a

lemma cap {f : DerivedHom A B}
    (p : GapOne f) (a : EvenSource.deltaHeight.BoundedCohomologyAbove A.complex)
      (b : Morita.VanishesBelow A.complex 0) :
    ∃ g : DerivedHom A (EvenSource.deltaHeight.reduced B), IsIso g ∧ g ≫
      ho (EvenSource.deltaHeight.truncationIncl B) = f := by
  have := a.truncationIncl_we.isIso
  let g :=
    inv (ho (EvenSource.deltaHeight.truncationIncl A)) ≫ EvenSource.deltaHeight.truncateLocalizedMap
      f
  have e : g ≫ ho (EvenSource.deltaHeight.truncationIncl B) = f := by
    rw [show g = _ ≫ _ from rfl, assoc, EvenSource.deltaHeight.truncationIncl_naturalLocalizedMap,
      IsIso.inv_hom_id_assoc]
  have q : GapOne g := of_post (by rw [e]; exact p) EvenSource.deltaHeight.truncationIncl_inj
  exact ⟨g, Height.isIso_localizedMap a (q.lower b) _
    (q.bijective a (EvenSource.deltaHeight.reduced_small.upper)), e⟩

end GapOne

lemma unaryMap_derives : Homotopical (BarAlgebra.eval 1) := fun _ _ _ w => w

lemma reverse_derives : Homotopical BarAlgebra.reverse := fun _ _ _ w => w

variable {X Y Z : BarAlgebra}

def unaryMap (f : DerivedHom X Y) : DerivedHom (X.obj 1) (Y.obj 1) := unaryMap_derives.map f

def reverse (f : DerivedHom X Y) : DerivedHom X.rev Y.rev := reverse_derives.map f

instance unaryMap_iso (f : DerivedHom X Y) [IsIso f] : IsIso (unaryMap f) :=
  inferInstanceAs (IsIso (unaryMap_derives.lift.map f))

instance reverse_iso (f : DerivedHom X Y) [IsIso f] : IsIso (HorizontalTruncation.reverse f) :=
  inferInstanceAs (IsIso (reverse_derives.lift.map f))

lemma unaryMap_comp (f : DerivedHom X Y) (g : DerivedHom Y Z) :
    unaryMap (f ≫ g) = unaryMap f ≫ unaryMap g :=
  unaryMap_derives.map_comp ..

lemma unaryMap_ho (f : X ⟶ Y) : unaryMap (ho f) = ho (f.app 1) :=
  unaryMap_derives.map_ho ..

def RepresentedUpToIso (f : DerivedHom X Y) : Prop :=
  ∃ (Z : BarAlgebra) (g : X ⟶ Z) (h : DerivedHom Z Y), IsIso h ∧ ho g ≫ h = f

namespace Truncation

abbrev horizontalPart := obj EvenSource.deltaHeight

def derivedInclusion (X : BarAlgebra) : DerivedHom (horizontalPart X) X :=
  ho (inclusion EvenSource.deltaHeight X)

def derivedMap (f : DerivedHom X Y) : DerivedHom (horizontalPart X) (horizontalPart Y) :=
  (derives EvenSource.deltaHeight).map f

instance derivedMap_iso (f : DerivedHom X Y) [IsIso f] : IsIso (derivedMap f) :=
  inferInstanceAs (IsIso ((derives EvenSource.deltaHeight).lift.map f))

lemma derivedMap_comp (f : DerivedHom X Y) (g : DerivedHom Y Z) :
    derivedMap (f ≫ g) = derivedMap f ≫ derivedMap g :=
  (derives EvenSource.deltaHeight).map_comp ..

lemma derivedMap_ho (f : X ⟶ Y) : derivedMap (ho f) = ho (map EvenSource.deltaHeight f) :=
  (derives EvenSource.deltaHeight).map_ho ..

lemma derivedMap_derivedInclusion (f : DerivedHom X Y) :
    derivedMap f ≫ derivedInclusion Y = derivedInclusion X ≫ f := by
  apply Ho.naturality ((derives EvenSource.deltaHeight).lift) (𝟭 _) derivedInclusion _ f
  intro X Y g
  change derivedMap (ho g) ≫ derivedInclusion Y = derivedInclusion X ≫ ho g
  rw [derivedMap_ho, derivedInclusion, derivedInclusion, ←ho_comp, natural, ho_comp]

def derivedUnaryIso (X : BarAlgebra) :
    DerivedHom ((horizontalPart X).obj 1) (EvenSource.deltaHeight.reduced (X.obj 1)) :=
  ho (unaryIso EvenSource.deltaHeight X).hom

instance derivedUnaryIso_iso (X : BarAlgebra) : IsIso (derivedUnaryIso X) := (WeakEq.iso _).isIso

lemma unaryMap_derivedInclusion (X : BarAlgebra) :
    unaryMap (derivedInclusion X) = derivedUnaryIso X ≫
      ho (EvenSource.deltaHeight.truncationIncl _) := by
  rw [derivedInclusion, unaryMap_ho, derivedUnaryIso, ←ho_comp, unaryIso_hom]

lemma upper (X : BarAlgebra) :
    EvenSource.deltaHeight.BoundedCohomologyAbove ((horizontalPart X).obj 1).complex :=
  EvenSource.deltaHeight.reduced_small.upper.of_injective (mapAlgebraH_bij
      (derivedUnaryIso X)).injective

lemma gapOne_derivedInclusion (X : BarAlgebra) : GapOne (unaryMap (derivedInclusion X)) := by
  rw [unaryMap_derivedInclusion]
  exact (GapOne.iso _).comp (GapOne.fore _)

lemma derivedMap_bij {f : DerivedHom X Y} (p : GapOne (unaryMap f)) :
    Bijective (mapAlgebraH (unaryMap (derivedMap f))) := by
  have q : GapOne (unaryMap (derivedMap f)) := by
    apply GapOne.of_post _ ((gapOne_derivedInclusion Y).injective (upper Y))
    rw [←unaryMap_comp, derivedMap_derivedInclusion, unaryMap_comp]
    exact (gapOne_derivedInclusion X).comp p
  exact q.bijective (upper X) (upper Y)

lemma derivedMap_representedUpToIso {f : DerivedHom X Y} (p : GapOne (unaryMap f))
    (s : RepresentedUpToIso f) :
    IsIso (derivedMap f) := by
  obtain ⟨Z, g, h, w, rfl⟩ := s
  have pg : GapOne (unaryMap (ho g)) := by
    rw [unaryMap_comp] at p
    exact p.of_post (mapAlgebraH_bij (unaryMap h)).injective
  have bg := derivedMap_bij pg
  rw [derivedMap_ho, unaryMap_ho, mapAlgebraH_ho] at bg
  have wg : WeakEq (map EvenSource.deltaHeight g) :=
    (quasi_iff_total _).mpr bg
  have := wg.isIso
  rw [derivedMap_comp, derivedMap_ho]
  infer_instance

end Truncation
end

/-! Parameters across the horizontal junction. -/

open _root_.CategoryTheory Category MonoidalCategory DG HorizontalBar
open BigradedDG OAI.Algebra.BigradedComplex

open OAI.Geometry.ExoticSphere.JetBounds DG.DerivedBimodule Truncation

variable {X Y Z : BarAlgebra}

variable {E : Morita.DGAlgebra}

lemma exists_iso_realizing_inclusion (r : SlotEstimate E) (x : DerivedHom (X.obj 1) r.classical)
    [IsIso x] :
    ∃ m : Ho.of ((horizontalPart X).obj 1) ≅ Ho.of r.parameters,
      Represents (m.inv ≫ unaryMap (derivedInclusion X) ≫ x) r.holonomy := by
  obtain ⟨a, h⟩ := Height.denotes_exists r.mild.upper
    (r.exteriorBasis.strict.vanishesBelow r.mild.vanishesBelow) r.holonomy
  have p := GapOne.bare h r.exteriorBasis.strict r.mild.vanishesBelow
  obtain ⟨g, w, e⟩ := (p.comp (GapOne.iso (inv x))).cap r.mild.upper r.mild.vanishesBelow
  let b := g ≫ inv (derivedUnaryIso X)
  refine ⟨(asIso b).symm, ?_⟩
  change Represents ((g ≫ inv (derivedUnaryIso X)) ≫ _) _
  rw [unaryMap_derivedInclusion, assoc, assoc, IsIso.inv_hom_id_assoc, ←assoc, e, assoc,
    IsIso.inv_hom_id, comp_id]
  exact h

namespace InclusionComparison

lemma erase {S T : Morita.DGAlgebra}
    (a : EvenSource.deltaHeight.BoundedCohomologyAbove S.complex)
      (d : Morita.VanishesBelow S.complex 0)
    (g : DerivedHom S T) (p : GapOne g)
    (v : DerivedHom S S) (e : v ≫ g = g) : v = 𝟙 _ := by
  apply Height.localizedMap_ext a d
  intro x
  apply p.injective a
  rw [←mapAlgebraH_comp, e, mapAlgebraH_id]; rfl

end InclusionComparison

end

end OAI.CategoryTheory.BigradedDG.HorizontalTruncation
