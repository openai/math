module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Rigidity.Cover

/-!
# Comparison on meromorphic

Use AB5 to glue from any directed covering family. Our fed taps
give such a family.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Rigidity

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSDSpec SAC Laurent Chronicle
open _root_.CategoryTheory CategoryTheory Limits

variable {P : Plaza} {w : Weights} {I : Finset ℝ} {S : Finset Nat.Primes}
    {R : Rig P w I} {W : World S} {A B : Chronicle R W}
    {a b : Shape I} {t : Set W.V} {d e : Chart w I} {r : ℝ}

universe v u

lemma descend {C : Type u} [Category.{v} C] [Abelian C] {Z X Y : C}
    (p : Z ⟶ X) (q : Z ⟶ Y) [Epi p]
    (h : kernelSubobject p ≤ kernelSubobject q) : ∃ f, p ≫ f = q := by
  have eq : kernel.ι p ≫ q = 0 := by
    rw [← cancel_epi (kernelSubobjectIso p).hom, ← Category.assoc,
      kernelSubobject_arrow, comp_zero]
    exact Subobject.le_kernel_iff.mp h
  exact ⟨Abelian.epiDesc p q eq, by simp⟩

lemma glue {J : Type} [Preorder J] [IsFiltered J] {Z : J → P.Δ} {X Y : P.Δ}
    (p : ∀ j, Z j ⟶ X) (q : ∀ j, Z j ⟶ Y)
    (ker : ∀ j, kernelSubobject (p j) ≤ kernelSubobject (q j))
    (cov : ⨆ j, imageSubobject (p j) = ⊤)
    (step : ∀ {i j}, i ≤ j → ∃ a, p i = a ≫ p j ∧ q i = a ≫ q j) :
    ∃ f, ∀ j, p j ≫ f = q j := by
  let B j := imageSubobject (p j)
  let s (j) : Z j ⟶ B j := factorThruImageSubobject (p j)
  have epis : ∀ j, Epi (s j) := fun j => inferInstanceAs (Epi (factorThruImageSubobject (p j)))
  have eq (j) : s j ≫ (B j).arrow = p j := by simp [s,B]
  have mono : Monotone B := by
    intro i j hij
    obtain ⟨a,hp,_⟩ := step hij
    unfold B
    rw [← Subobject.push_top (p i), hp, Subobject.push_comp]
    exact Subobject.push_le_image _ _
  have localize (j) : ∃ g, s j ≫ g = q j := by
    apply descend
    apply le_trans _ (ker j)
    rw [← Subobject.pull_bot (p j), ← eq, Subobject.pull_comp]
    exact Subobject.kernel_le_pull ..
  choose g hg using localize
  have compat : ∀ {i j} (h : i ≤ j), (B i).ofLE _ (mono h) ≫ g j = g i := by
    intro i j h
    obtain ⟨a,hp,hq⟩ := step h
    have sq : s i ≫ (B i).ofLE _ (mono h) = a ≫ s j := by
      rw [← cancel_mono (B j).arrow, Category.assoc, Category.assoc,
        Subobject.ofLE_arrow, eq, eq, hp]
    rw [← cancel_epi (s i), hg, ← Category.assoc, sq, Category.assoc, hg, hq]
  obtain ⟨f,hf⟩ := Subobject.glue_exists mono cov g compat
  exact ⟨f, fun j => by rw [← eq, Category.assoc, hf, hg]⟩

variable (ha : A.Rules) (hb : B.Rules)

lemma glue_fed (d : Chart w I) (a : Shape I) (U : FiniteAb) :
    ∃ f : A.M d a U ⟶ B.M d a U,
      ∀ e (k : Rise a Set.univ d e), fed ha k U ≫ f = fed hb k U := by
  let J := {e // Rise a (Set.univ : Set W.V) d e}
  have : Nonempty J := ⟨d,.refl _⟩
  have : IsDirectedOrder J := by
    constructor
    intro i j
    obtain ⟨g,k,le⟩ := i.prop.lift ha le_rfl j.val j.prop.le
    exact ⟨⟨g,j.prop.trans k⟩,le,k.le⟩
  let p := fun j : J => fed ha j.prop U
  let q := fun j : J => fed hb j.prop U
  have cov : ⨆ j, imageSubobject (p j) = ⊤ := by
    obtain ⟨r,hr,_⟩ := common ha hb a
    apply covered (ha := ha) hr
    intro e k _
    rw [Subobject.push_top]
    exact le_iSup (fun j => imageSubobject (p j)) ⟨e,k⟩
  obtain ⟨f,hf⟩ := glue p q (fun _ => (fed_ker_eq _ _ _ _).le) cov (by
    intro i j h
    change i.val ≤ j.val at h
    exact ⟨_,fed_inc ha i.prop j.prop h U, fed_inc hb i.prop j.prop h U⟩)
  exact ⟨f, fun e k => hf ⟨e,k⟩⟩

/-- Comparing map on meromorphic. -/
def mer (d a U) : A.M d a U ⟶ B.M d a U := (glue_fed ha hb d a U).choose

@[reassoc]
lemma fed_mer (k : Rise a t d e) (U) :
    fed ha k U ≫ mer ha hb d a U = fed hb k U :=
  (glue_fed ha hb d a U).choose_spec e (k.subset (Set.subset_univ t))

lemma tap_mer (d a U) :
    A.tap .glob d a U ≫ mer ha hb d a U = B.tap .glob d a U := by
  rw [← fed_refl ha a Set.univ, fed_mer, fed_refl]

lemma mer_inv (d a U) :
    mer ha hb d a U ≫ mer hb ha d a U = 𝟙 _ :=
  fed_ext ha fun _ _ => by rw [fed_mer_assoc, fed_mer, Category.comp_id]

@[reassoc]
lemma mer_move (h : d ≤ e) (l : a ≤ b) (U) :
    mer ha hb d a U ≫ B.move le_rfl h l U =
      A.move le_rfl h l U ≫ mer ha hb e b U := by
  apply fed_ext ha
  intro _ k
  obtain ⟨_,j,le⟩ := k.lift ha l e h
  rw [fed_mer_assoc, fed_move hb k j _ _ le, fed_move_assoc ha k j _ _ le, fed_mer]

@[reassoc]
lemma mer_map (d a U V f) :
    mer ha hb d a U ≫ B.map .glob d a U V f =
      A.map .glob d a U V f ≫ mer ha hb d a V :=
  fed_ext ha fun _ _ => by rw [fed_mer_assoc, fed_map, fed_map_assoc, fed_mer]

lemma mer_unique (f : Maps A B) (hf : Compares f) (d a U) :
    f .glob d a U = mer ha hb d a U := by
  apply fed_ext ha
  intro e k
  have := k.iso hb U
  have sq : f .glob d a U ≫ B.rise .glob k.le a U =
      A.rise .glob k.le a U ≫ f .glob e a U := hf.move ..
  rw [fed_mer, ← cancel_mono (B.rise .glob k.le a U), Category.assoc,
      sq, fed_rise_assoc, fed_rise, hf.tap]

/-- Exact depth-k preservation by the comparing map on M. -/
def At (v : W.V) (a : Shape I) (U : FiniteAb) (d : Chart w I) (k : ℝ) : Prop :=
  (F B d a U v k).pull (mer ha hb d a U) = F A d a U v k

variable (v : W.V) (a : Shape I) (U : FiniteAb)

lemma at_zero (d) : At ha hb v a U d 0 := by
  obtain ⟨r,hA,hB⟩ := common ha hb a
  have eq : (F A d a U v 0).push (mer ha hb d a U) = F B d a U v 0 := by
    apply eq_of_forall_ge_iff
    intro X
    rw [Subobject.push_le_iff_le_pull, F_zero ha v hA, F_zero hb v hB]
    simp only [Upper, ← Subobject.push_le_iff_le_pull, ← Subobject.push_comp, fed_mer]
  have : IsIso (mer ha hb d a U) := ⟨_,mer_inv ..,mer_inv ..⟩
  rw [At, ← eq, Subobject.pull_push_of_mono]

lemma at_transfer (h : Rise a t d e) (k l)
    (fa : (F A e a U v l).pull (A.rise .glob h.le a U) = F A d a U v k)
    (fb : (F B e a U v l).pull (B.rise .glob h.le a U) = F B d a U v k) :
    At ha hb v a U d k ↔ At ha hb v a U e l := by
  have := h.iso ha U
  have sq : mer ha hb d a U ≫ B.rise .glob h.le a U =
      A.rise .glob h.le a U ≫ mer ha hb e a U := mer_move ..
  unfold At
  rw [← fa, ← fb, ← Subobject.pull_comp, sq, Subobject.pull_comp,
    (Subobject.pull_injective _).eq_iff]

lemma at_root {s} (hs : 0 ≤ s) (pin : Shift d e a.root (s • W.pin v ⊤)) (k) :
    At ha hb v a U d k ↔ At ha hb v a U e (k+s) :=
  at_transfer ha hb v a U (t := Set.univ) (.pin a.root_mem trivial hs pin) _ _
    (F_root ha hs pin U k) (F_root hb hs pin U k)

lemma at_all (d k) : At ha hb v a U d k := by
  rcases le_total k 0 with h|h
  · have hn := neg_nonneg.mpr h
    obtain ⟨e,pin⟩ := exists_pin ha d a.root v ⊤ hn
    rw [at_root ha hb v a U hn pin k, add_neg_cancel]
    exact at_zero ..
  · obtain ⟨r,hr⟩ := exists_gt k
    obtain ⟨e,j,broad⟩ := exists_broad ha a (away_ne ha v) r d
    obtain ⟨g,pin⟩ := exists_lower_pin ha e a.root v
      (fun i hi => hr.trans_le (broad i (hi.symm ▸ a.root_mem)))
    have low := (at_root ha hb v a U h pin 0).mp (at_zero ..)
    rw [zero_add] at low
    have out : v ∉ {u | u ≠ v} := fun ne => ne rfl
    exact (at_transfer ha hb v a U j k k (j.away ha out U k) (j.away hb out U k)).mpr low

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Rigidity
