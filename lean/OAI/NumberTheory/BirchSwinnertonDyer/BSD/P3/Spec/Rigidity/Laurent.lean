module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Rigidity.Meromorphic

/-!
# Laurent comparison

Use completion. We give the extension principle for
stage-preserving maps and the uniqueness for continuous maps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Rigidity

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSDSpec SAC Laurent Chronicle
open _root_.CategoryTheory CategoryTheory Limits

variable {P : Plaza} {w : Weights} {I : Finset ℝ} {S : Finset Nat.Primes}
    {R : Rig P w I} {W : World S} {A B : Chronicle R W}
    {a b : Shape I} {t : Set W.V} {d e : Chart w I} {r : ℝ}

section Completion

variable {X Y Z T : P.Δ} {J : ℝ → Subobject X} {K : ℝ → Subobject Y}
    {D : ℝ → Subobject Z}

def Cont (J : ℝ → Subobject X) (K : ℝ → Subobject Y) (f : X ⟶ Y) :=
  ∀ l, ∃ k, J k ≤ (K l).pull f

lemma Cont.id (J : ℝ → Subobject X) : Cont J J (𝟙 _) :=
  fun l => ⟨l, by rw [Subobject.pull_id]⟩

lemma Cont.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Cont J K f) (hg : Cont K D g) : Cont J D (f ≫ g) := by
  intro l
  obtain ⟨k,hk⟩ := hg l
  obtain ⟨j,hj⟩ := hf k
  refine ⟨j,?_⟩
  rw [Subobject.pull_comp]
  exact hj.trans (Subobject.pull_mono _ hk)

lemma separate (c : Complete J) {f g : Z ⟶ X}
    (h : ∀ k, f ≫ (J k).proj = g ≫ (J k).proj) : f = g :=
  (c.unique_lift (fun n => g ≫ (J n).proj)
    (fun _ _ _ _ hp => by rw [Category.assoc]; exact congrArg _ hp)).unique
      (fun _ => h _) (fun _ => rfl)

lemma lift_all (c : Complete J) (q : ∀ k, Z ⟶ (J k).quot)
    (h : ∀ k l, k ≤ l → ∀ p, (J l).proj ≫ p = (J k).proj → q l ≫ p = q k) :
    ∃ f : Z ⟶ X, ∀ k, f ≫ (J k).proj = q k := by
  obtain ⟨f,hf,_⟩ := c.unique_lift (fun n => q n)
    (fun i j le => h i j (Nat.cast_le.mpr le))
  change ∀ n : ℕ, f ≫ (J n).proj = q n at hf
  refine ⟨f,fun k => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt k
  obtain ⟨p,hp⟩ := descend (J n).proj (J k).proj (by
    simpa only [← Subobject.pull_bot,Subobject.pull_proj_bot] using c.anti hn.le)
  rw [← hp, ← Category.assoc, hf, h k n hn.le p hp]

def Thick (J : ℝ → Subobject X) (i : T ⟶ X) : Prop :=
  ∀ k, Epi (i ≫ (J k).proj)

lemma desc_stage {f : X ⟶ Y} {U : Subobject X} (h : U ≤ Subobject.pull f ⊥) :
    ∃ g, U.proj ≫ g = f := by
  apply descend
  rw [← Subobject.pull_bot, ← Subobject.pull_bot, Subobject.pull_proj_bot]
  exact h

variable {i : T ⟶ X}

lemma thick_ext (hi : Thick J i) (k) {f g : X ⟶ Y}
    (hf : J k ≤ Subobject.pull f ⊥) (hg : J k ≤ Subobject.pull g ⊥)
    (eq : i ≫ f = i ≫ g) : f = g := by
  have := hi k
  obtain ⟨f',rfl⟩ := desc_stage hf
  obtain ⟨g',rfl⟩ := desc_stage hg
  rw [← Category.assoc, ← Category.assoc, cancel_epi] at eq
  rw [eq]

lemma cont_ext (cx : Complete J) (cy : Complete K) (hi : Thick J i)
    {f g : X ⟶ Y} (hf : Cont J K f) (hg : Cont J K g)
    (eq : i ≫ f = i ≫ g) : f = g := by
  apply separate cy
  intro l
  obtain ⟨j,hj⟩ := hf l
  obtain ⟨k,hk⟩ := hg l
  apply thick_ext hi (max j k)
  · rw [Subobject.pull_comp, Subobject.pull_proj_bot]
    exact (cx.anti (le_max_left _ _)).trans hj
  · rw [Subobject.pull_comp, Subobject.pull_proj_bot]
    exact (cx.anti (le_max_right _ _)).trans hk
  · rw [← Category.assoc, ← Category.assoc, eq]

lemma extend (cx : Complete J) (cy : Complete K) (hi : Thick J i)
    (f : T ⟶ Y) (hf : ∀ k, (J k).pull i ≤ (K k).pull f) :
    ∃ g : X ⟶ Y, i ≫ g = f ∧ ∀ k, J k ≤ (K k).pull g := by
  have stage (k) : ∃ p : X ⟶ (K k).quot, i ≫ p = f ≫ (K k).proj ∧
      J k ≤ Subobject.pull p ⊥ := by
    have := hi k
    obtain ⟨u,hu⟩ := descend (i ≫ (J k).proj) (f ≫ (K k).proj) (by
      simpa only [← Subobject.pull_bot, Subobject.pull_comp,
        Subobject.pull_proj_bot] using hf k)
    rw [Category.assoc] at hu
    refine ⟨_,hu,?_⟩
    rw [Subobject.pull_comp]
    exact (Subobject.pull_proj_bot _).symm.le.trans (Subobject.pull_mono _ bot_le)
  choose p eq bound using stage
  obtain ⟨g,hg⟩ := lift_all cy p (by
    intro k l le u hu
    refine thick_ext hi l ?_ ((cx.anti le).trans (bound k)) ?_
    · rw [Subobject.pull_comp]
      exact (bound l).trans (Subobject.pull_mono _ bot_le)
    · rw [← Category.assoc, eq, eq, Category.assoc, hu])
  refine ⟨g, separate cy (fun k => by rw [Category.assoc, hg, eq]), fun k => ?_⟩
  rw [← Subobject.pull_proj_bot (K k), ← Subobject.pull_comp, hg]
  exact bound k

end Completion

variable (ha : A.Rules) (hb : B.Rules) (v : W.V)

include ha in
lemma thick (d a U) : Thick (A.depth v d a U) (A.expand v d a U) :=
  ha.completion.dense v d a U

lemma extension (d a U) :
    ∃ f : A.L v d a U ⟶ B.L v d a U,
      A.expand v d a U ≫ f = mer ha hb d a U ≫ B.expand v d a U ∧
      ∀ k, A.depth v d a U k ≤ (B.depth v d a U k).pull f := by
  apply extend (ha.completion.complete ..) (hb.completion.complete ..) (thick ha v d a U)
  intro k
  rw [Subobject.pull_comp]
  exact ge_of_eq (at_all ha hb v a U d k)

/-- Comparing map on Laurent. -/
def lau (d a U) : A.L v d a U ⟶ B.L v d a U :=
  (extension ha hb v d a U).choose

@[reassoc]
lemma expand_lau (d a U) :
    A.expand v d a U ≫ lau ha hb v d a U = mer ha hb d a U ≫ B.expand v d a U :=
  (extension ha hb v d a U).choose_spec.1

lemma lau_preserves (d a U k) :
    A.depth v d a U k ≤ (B.depth v d a U k).pull (lau ha hb v d a U) :=
  (extension ha hb v d a U).choose_spec.2 k

lemma lau_cont (d a U) :
    Cont (A.depth v d a U) (B.depth v d a U) (lau ha hb v d a U) :=
  fun k => ⟨k,lau_preserves ..⟩

include ha hb in
lemma lau_ext {U V} {f g : A.L v d a U ⟶ B.L v e b V}
    (hf : Cont (A.depth v d a U) (B.depth v e b V) f)
    (hg : Cont (A.depth v d a U) (B.depth v e b V) g)
    (eq : A.expand v d a U ≫ f = A.expand v d a U ≫ g) : f = g :=
  cont_ext (ha.completion.complete ..) (hb.completion.complete ..)
    (thick ha v d a U) hf hg eq

lemma lau_inv (d a U) :
    lau ha hb v d a U ≫ lau hb ha v d a U = 𝟙 _ := by
  apply lau_ext ha ha v ((lau_cont ha hb v d a U).comp (lau_cont hb ha v d a U)) (.id _)
  rw [expand_lau_assoc, expand_lau, ← Category.assoc, mer_inv,
      Category.id_comp, Category.comp_id]

lemma lau_depth (d a U k) :
    (B.depth v d a U k).pull (lau ha hb v d a U) = A.depth v d a U k := by
  apply le_antisymm _ (lau_preserves ..)
  apply le_trans (Subobject.pull_mono _ (lau_preserves hb ha ..))
  rw [← Subobject.pull_comp, lau_inv, Subobject.pull_id]

section
include ha

lemma cont_move (h : d ≤ e) (l : a ≤ b) (U) :
    Cont (A.depth v d a U) (A.depth v e b U) (A.move le_rfl h l U) :=
  ha.completion.continuous_move v h l U

@[reassoc]
lemma expand_move (h : d ≤ e) (l : a ≤ b) (U) :
    A.expand v d a U ≫ A.move le_rfl h l U =
      A.move le_rfl h l U ≫ A.expand v e b U := by
  unfold expand
  rw [ha.functorial.move_trans, ha.functorial.move_trans]

lemma cont_map (d a U V f) :
    Cont (A.depth v d a U) (A.depth v d a V) (A.map (.laur v) d a U V f) :=
  fun k => ⟨k,ha.completion.continuous_map ..⟩

@[reassoc]
lemma expand_map (d a U V f) :
    A.expand v d a U ≫ A.map (.laur v) d a U V f =
      A.map .glob d a U V f ≫ A.expand v d a V :=
  (ha.functorial.map_move ..).symm

lemma tap_expand (d a U) :
    A.tap .glob d a U ≫ A.expand v d a U = A.tap (.laur v) d a U := by
  unfold expand
  rw [ha.functorial.tap_move, R.inc_refl, NatTrans.id_app, Category.id_comp]

end

@[reassoc]
lemma lau_move (h : d ≤ e) (l : a ≤ b) (U) :
    lau ha hb v d a U ≫ B.move le_rfl h l U =
      A.move le_rfl h l U ≫ lau ha hb v e b U := by
  apply lau_ext ha hb v
    ((lau_cont ha hb v d a U).comp (cont_move hb v h l U))
    ((cont_move ha v h l U).comp (lau_cont ha hb v e b U))
  rw [expand_lau_assoc, expand_move hb, mer_move_assoc,
      expand_move_assoc ha, expand_lau]

@[reassoc]
lemma lau_map (d a U V f) :
    lau ha hb v d a U ≫ B.map (.laur v) d a U V f =
      A.map (.laur v) d a U V f ≫ lau ha hb v d a V := by
  apply lau_ext ha hb v
    ((lau_cont ha hb v d a U).comp (cont_map hb v d a U V f))
    ((cont_map ha v d a U V f).comp (lau_cont ha hb v d a V))
  rw [expand_lau_assoc, expand_map hb, mer_map_assoc,
      expand_map_assoc ha, expand_lau]

lemma tap_lau (d a U) :
    A.tap (.laur v) d a U ≫ lau ha hb v d a U = B.tap (.laur v) d a U := by
  rw [← tap_expand ha, Category.assoc, expand_lau,
      ← Category.assoc, tap_mer, tap_expand hb]

lemma lau_unique (f : Maps A B) (hf : Compares f) (d a U) :
    f (.laur v) d a U = lau ha hb v d a U := by
  refine lau_ext ha hb v
    (fun k => ⟨k,ge_of_eq (hf.depth v d a U k)⟩)
    (lau_cont ha hb v d a U) ?_
  rw [expand_lau, ← mer_unique ha hb f hf]
  exact (hf.move ..).symm

/-! ## Combined -/

def both : Maps A B
  | .glob => mer ha hb
  | .laur v => lau ha hb v

lemma both_unique (f : Maps A B) (hf : Compares f) : f = both ha hb := by
  funext m d a U
  cases m with
  | glob => exact mer_unique ha hb f hf d a U
  | laur v => exact lau_unique ha hb v f hf d a U

lemma both_inv (m d a U) :
    both ha hb m d a U ≫ both hb ha m d a U = 𝟙 _ := by
  cases m with
  | glob => exact mer_inv ..
  | laur => exact lau_inv ..

lemma both_iso (m d a U) : IsIso (both ha hb m d a U) :=
  ⟨_,both_inv ..,both_inv ..⟩

lemma both_map (m d a U V f) :
    both ha hb m d a U ≫ B.map m d a U V f =
      A.map m d a U V f ≫ both ha hb m d a V := by
  cases m with
  | glob => exact mer_map ..
  | laur => exact lau_map ..

lemma both_tap (m d a U) :
    A.tap m d a U ≫ both ha hb m d a U = B.tap m d a U := by
  cases m with
  | glob => exact tap_mer ..
  | laur => exact tap_lau ..

lemma both_move {m n} (i : m ≤ n) (h : d ≤ e) (l : a ≤ b) (U) :
    both ha hb m d a U ≫ B.move i h l U =
      A.move i h l U ≫ both ha hb n e b U := by
  rcases show m = .glob ∨ m = n from i with rfl|rfl
  · cases n with
    | glob => exact mer_move ..
    | laur v =>
      have sq (C : Chronicle R W) (hc : C.Rules) :
          C.move le_rfl h l U ≫ C.expand v e b U = C.move i h l U :=
        hc.functorial.move_trans ..
      rw [both, both, ← sq A ha, ← sq B hb, mer_move_assoc,
          Category.assoc, expand_lau]
  · cases m with
    | glob => exact mer_move ..
    | laur => exact lau_move ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Rigidity
