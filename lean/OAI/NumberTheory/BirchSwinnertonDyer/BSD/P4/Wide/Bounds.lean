module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Directed
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-!
# High and low pole bounds in the wide realization

The intrinsic cap (intersection of pole conditions in the total expansion
object) is precisely E at high poles, and zero at low poles. Also M(S) for
nonempty S is the directed union over high poles supported in S.

We use Freyd–Mitchell calculations for **finite** steps. Infinite meets,
directed joins and their interaction are handled intrinsically, not on
module elements.
-/

public section
noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
namespace BSD.P4.Wide

variable {V : Type}

private lemma bump_induction (a : Pole V) (P : Pole V → Prop) (base : P a)
    (step : ∀ {v b c}, a ≤ b → Bump v b c → P b → P c)
    (b : Pole V) (hab : a ≤ b) : P b := by
  classical
  suffices ∀ (F : Finset V) (x : Pole V), a ≤ x →
      (∀ v ∉ F, x v = a v) → P x from
    this (a.support ∪ b.support) b hab (by
      intro v hv
      rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff,
          Finsupp.notMem_support_iff] at hv
      exact hv.2.trans hv.1.symm)
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro x _ hx
    rwa [show x = a from Finsupp.ext fun v => hx v (Finset.notMem_empty _)]
  | @insert v F hv ih =>
    intro x h hx
    let y := x.update v (a v)
    have hay : a ≤ y := le_update h le_rfl
    apply step hay (Bump.of_update (h v))
    apply ih y hay
    intro w hw
    by_cases h' : w = v
    · subst w
      exact update_self_apply _ _ _
    · exact (update_of_ne _ _ h').trans (hx w (by simp [hw,h']))

variable {C : Type u} [Category.{v} C] [Abelian C]
    [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
    [SubobjectComplete C]
    (X : Wide V C)

open Subobject

lemma cap_le (a : Pole V) (v : V) :
    X.cap a ≤ ((X.band v).depth (-a v)).pull (X.expand v) :=
  iInf_le _ v

lemma mero_le {S : Set V} {v : V} (hv : v ∉ S) :
    X.mero S ≤ ((X.band v).depth 0).pull (X.expand v) :=
  iInf₂_le v hv

lemma cap_mono : Monotone X.cap :=
  fun _ _ h => iInf_mono fun v =>
    pull_mono _ ((X.band v).depth_anti (neg_le_neg (h v)))

lemma cap_le_mero {a : Pole V} {S : Set V} (hs : Allowed S a) :
    X.cap a ≤ X.mero S :=
  le_iInf fun v => le_iInf fun hv => (X.cap_le a v).trans
    (pull_mono _ ((X.band v).depth_anti (neg_nonneg.mpr (hs v hv))))

variable [AB5OfSize.{0,0} C]

open FM

private lemma killed_by_read {a b : Pole V} (hb : X.High b)
    (v : V) (z : El (X.E b))
    (hz : ap (X.intoTotal hb) z ∈ X.cap a) :
    ap (X.read v (-a v) hb le_rfl) z = 0 := by
  have hv := mem_of_le (X.cap_le a v) hz
  rw [mem_pull, ← ap_comp, X.intoTotal_expand v hb le_rfl, ap_comp,
    ← mem_pull, Band.pull_depth, mem_kernelSubobject, ← ap_comp,
    jetRead_π] at hv
  exact hv

omit [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
    [SubobjectComplete C] [AB5OfSize.{0,0} C] in
private lemma bump_exact {a b : Pole V} {v : V}
    (ha : X.High a) (h : Bump v a b)
    (z : El (X.E b)) (hz : ap (X.read v (-a v) (ha.mono h.le) le_rfl) z = 0) :
    ∃ y, ap (X.inc ha h.le) y = z := by
  obtain ⟨k, rfl⟩ := (kernel_iff ..).mp hz
  obtain ⟨f, hf⟩ := (X.exact.bump ha h).kernel _ (kernel.condition _)
  exact ⟨ap f k, by rw [← ap_comp, hf]⟩

private lemma cap_inter_bump {a b : Pole V} {v : V}
    (ha : X.High a) (h : Bump v a b) :
    X.cap a ⊓ imageSubobject (X.intoTotal (ha.mono h.le)) ≤
      imageSubobject (X.intoTotal ha) := by
  rw [le_iff]
  intro x hx
  rw [mem_inf, mem_imageSubobject] at hx
  obtain ⟨hx, z, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := X.bump_exact ha h z (X.killed_by_read _ v z hx)
  rw [← ap_comp, X.inc_intoTotal, mem_imageSubobject]
  exact ⟨y, rfl⟩

private lemma cap_inter {a b : Pole V} (ha : X.High a) (h : a ≤ b) :
    X.cap a ⊓ imageSubobject (X.intoTotal (ha.mono h)) ≤
      imageSubobject (X.intoTotal ha) := by
  refine bump_induction a (fun c => ∀ h : a ≤ c, X.cap a ⊓
    imageSubobject (X.intoTotal (ha.mono h)) ≤ imageSubobject (X.intoTotal ha))
    (fun _ => _root_.inf_le_right) ?_ b h h
  intro v b c hab hbc ih hac
  exact le_trans (le_inf _root_.inf_le_left
    ((inf_le_inf_right _ (X.cap_mono hab)).trans
      (X.cap_inter_bump (ha.mono hab) hbc))) (ih hab)

lemma cap_high [Nonempty V] {a : Pole V} (ha : X.High a) :
    X.cap a = imageSubobject (X.intoTotal ha) := by
  apply le_antisymm _ (X.intoTotal_le_cap ha)
  rw [← inf_top_eq (X.cap a), ← X.iSup_image_intoTotal,
    inf_iSup_of_monotone X.monotone_image_intoTotal]
  apply iSup_le
  intro b
  obtain ⟨c, hac, hbc⟩ := exists_ge_ge (⟨a,ha⟩ : X.HighPole) b
  exact (inf_le_inf_left _ (X.monotone_image_intoTotal hbc)).trans
    (X.cap_inter ha hac)

lemma cap_low [Nonempty V] {a : Pole V} (ha : X.Low a) :
    X.cap a = ⊥ := by
  let v : V := Classical.arbitrary _
  obtain ⟨b,hb,h⟩ := X.raise a v
  apply bot_unique
  rw [le_iff]
  intro x hx
  have hx' := mem_of_le (X.cap_mono h.le) hx
  rw [X.cap_high hb, mem_imageSubobject] at hx'
  obtain ⟨z,rfl⟩ := hx'
  have := X.exact.detect ha hb h
  have hz : z = 0 := injective_ap (X.read v (-a v) hb le_rfl)
    ((X.killed_by_read hb v z hx).trans (map_zero _).symm)
  simp [hz]

/-- High pole bounds supported on a chosen open set. -/
abbrev OpenPole (S : Set V) := {a : Pole V // X.High a ∧ Supported S a}

section
omit [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
    [SubobjectComplete C] [AB5OfSize.{0,0} C]

lemma Supported.bump {S : Set V} {a b : Pole V} {v : V}
    (ha : Supported S a) (hv : v ∈ S) (h : Bump v a b) :
    Supported S b := by
  intro w hw
  rw [← h.away (show w ≠ v from fun h => hw (h.symm ▸ hv))]
  exact ha w hw

lemma exists_open_pole {S : Set V} [Nonempty S] (a : Pole V) :
    ∃ b : X.OpenPole S, ∀ v ∈ S, a v ≤ b.val v := by
  classical
  let v : S := Classical.arbitrary _
  obtain ⟨b,hb,h⟩ := X.raise (a.filter (· ∈ S)) v.val
  have hs : Supported S (a.filter (· ∈ S)) := fun w hw => by simp [hw]
  refine ⟨⟨b, hb, hs.bump v.property h⟩, fun w hw => ?_⟩
  simpa [hw] using h.le w

instance (S : Set V) [Nonempty S] : Nonempty (X.OpenPole S) := by
  obtain ⟨b,_⟩ := X.exists_open_pole (S := S) 0
  exact ⟨b⟩

lemma Supported.sup {S : Set V} {a b : Pole V} (ha : Supported S a)
    (hb : Supported S b) : Supported S (a ⊔ b) :=
  fun w hw => by simp [ha w hw, hb w hw]

instance (S : Set V) : IsDirectedOrder (X.OpenPole S) where
  directed a b :=
    ⟨⟨a.val ⊔ b.val, a.property.1.mono le_sup_left,
      a.property.2.sup b.property.2⟩,
      show a.val ≤ a.val ⊔ b.val from le_sup_left,
      show b.val ≤ a.val ⊔ b.val from le_sup_right⟩

end

lemma mero_iSup (S : Set V) [Nonempty S] :
    X.mero S = ⨆ a : X.OpenPole S, imageSubobject (X.intoTotal a.property.1) := by
  have : Nonempty V := ⟨(Classical.arbitrary S).val⟩
  apply le_antisymm _ (iSup_le fun a =>
    X.intoTotal_le_mero _ a.property.2.allowed)
  rw [← inf_top_eq (X.mero S), ← X.iSup_image_intoTotal,
    inf_iSup_of_monotone X.monotone_image_intoTotal]
  apply iSup_le
  intro a
  obtain ⟨b, hb⟩ := X.exists_open_pole (S := S) a.val
  apply le_iSup_of_le b
  rw [← X.cap_high b.property.1]
  apply le_iInf
  intro v
  by_cases hv : v ∈ S
  · exact _root_.inf_le_right.trans
      (X.intoTotal_le_depth v a.property (neg_le_neg (hb v hv)))
  · rw [b.property.2 v hv, neg_zero]
    exact _root_.inf_le_left.trans (X.mero_le hv)

abbrev openι (S : Set V) (a : X.OpenPole S) : X.E a.val ⟶ X.M S :=
  X.ofE S a.property.1 a.property.2.allowed

lemma iSup_image_openι (S : Set V) [Nonempty S] :
    ⨆ a, imageSubobject (X.openι S a) = ⊤ := by
  apply push_injective (X.mero S).arrow
  rw [push_iSup, push_arrow_top]
  refine Eq.trans ?_ (X.mero_iSup S).symm
  refine iSup_congr fun a => ?_
  rw [← image_comp, openι, ofE_arrow]

@[expose] def openSystem (S : Set V) : X.OpenPole S ⥤ C where
  obj a := X.E a.val
  map {a _} f := X.inc a.property.1 (leOfHom f)
  map_id _ := X.inc_refl _
  map_comp {a _ _} _ _ := (X.inc_inc a.property.1 ..).symm

@[expose] def openCocone (S : Set V) : Cocone (X.openSystem S) where
  pt := X.M S
  ι := {
    app := X.openι S
    naturality a b f := (X.inc_ofE a.property.1 (leOfHom f) b.property.2.allowed).trans
      (Category.comp_id _).symm
  }

def openIsColimit (S : Set V) [Nonempty S] : IsColimit (X.openCocone S) := by
  have : Nonempty V := ⟨(Classical.arbitrary S).val⟩
  have := IsFiltered.isConnected (X.OpenPole S)
  exact IsColimit.of_mono_iSup_image
    (fun a => inferInstanceAs (Mono (X.openι S a))) (X.iSup_image_openι S)

lemma mero_ext {S : Set V} [Nonempty S] {Z : C} {f g : X.M S ⟶ Z}
    (h : ∀ (a : Pole V) (ha : X.High a) (hs : Supported S a),
      X.ofE S ha hs.allowed ≫ f = X.ofE S ha hs.allowed ≫ g) :
    f = g := (X.openIsColimit S).hom_ext fun a => h _ _ a.property.2

/-! ### Windows of poles -/

/-- Sections meromorphic in S, satisfying given depth bounds on T. -/
@[expose] def window (S T : Set V) (d : T → ℝ) : Subobject (X.M S) :=
  ⨅ v : T, ((X.band v.val).depth (d v)).pull (X.loc S v.val)

variable {S T : Set V}

section
omit [AB5OfSize.{0,0} C]

lemma window_le (d : T → ℝ) (v : T) :
    X.window S T d ≤ ((X.band v.val).depth (d v)).pull (X.loc S v.val) :=
  iInf_le _ v

lemma window_anti : Antitone (X.window S T) :=
  fun _ _ h => iInf_mono fun v => pull_mono _ ((X.band _).depth_anti (h v))

lemma image_ofE_le_window {a : Pole V} (ha : X.High a) (hs : Allowed S a)
    (d : T → ℝ) (hd : d ≤ depths T a) :
    imageSubobject (X.ofE S ha hs) ≤ X.window S T d := by
  apply le_iInf
  intro v
  rw [loc, pull_comp, ← push_le_iff_le_pull, ← image_comp, ofE_arrow]
  exact X.intoTotal_le_depth v.val ha (hd v)

lemma window_full_cap {a : Pole V} (hs : Supported S a) :
    X.window S S (depths S a) = pull (X.mero S).arrow (X.cap a) := by
  apply le_antisymm
  · rw [← push_le_iff_le_pull]
    apply le_iInf
    intro v
    by_cases hv : v ∈ S
    · rw [push_le_iff_le_pull, ← pull_comp]
      exact X.window_le _ (⟨v,hv⟩ : S)
    · rw [hs v hv, neg_zero]
      exact (push_mono _ le_top).trans ((push_arrow_top _).trans_le (X.mero_le hv))
  · apply le_iInf
    intro v
    rw [loc, pull_comp]
    exact pull_mono _ (X.cap_le a v.val)

lemma monotone_image_openι :
    Monotone (fun a => imageSubobject (X.openι S a)) := by
  intro a b h
  rw [← push_le_push_iff (X.mero S).arrow]
  change push _ (imageSubobject (X.openι S a)) ≤ push _ (imageSubobject (X.openι S b))
  rw [← image_comp, ← image_comp, openι, openι, ofE_arrow, ofE_arrow]
  exact X.monotone_image_intoTotal
    (show (⟨a.val,a.property.1⟩ : X.HighPole) ≤ ⟨b.val,b.property.1⟩ from h)

end

lemma window_high [Nonempty V] {a : Pole V} (ha : X.High a) (hs : Supported S a) :
    X.window S S (depths S a) = imageSubobject (X.ofE S ha hs.allowed) := by
  rw [window_full_cap _ hs, cap_high _ ha, ← X.ofE_arrow _ _ hs.allowed,
    image_comp, pull_push_of_mono]

lemma window_low [Nonempty V] {a : Pole V} (ha : X.Low a) (hs : Supported S a) :
    X.window S S (depths S a) = ⊥ := by
  rw [window_full_cap _ hs, cap_low _ ha, pull_bot, kernel_eq_bot_iff]
  infer_instance

section
omit [HasLimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} C]
    [SubobjectComplete C] [AB5OfSize.{0,0} C]

lemma anchored_ge (a c : X.OpenPole S) (T : Set V) :
    ∃ b : X.OpenPole S, depths T b.val = depths T a.val ∧
      ∀ v ∉ T, c.val v ≤ b.val v := by
  classical
  let b := a.val + (((a.val ⊔ c.val) - a.val).filter (· ∉ T))
  have b₁ (v : V) (h : v ∈ T) : b v = a.val v := by simp [b, h]
  have b₂ (v : V) (h : v ∉ T) : b v = a.val v ⊔ c.val v := by simp [b, h]
  have hab : a.val ≤ b := by
    intro v
    by_cases h : v ∈ T
    · exact (b₁ v h).ge
    · rw [b₂ v h]; exact le_sup_left
  have hs : Supported S b := by
    intro v hv
    by_cases h : v ∈ T
    · rw [b₁ v h, a.property.2 v hv]
    · rw [b₂ v h, a.property.2 v hv, c.property.2 v hv, sup_idem]
  refine ⟨⟨b, a.property.1.mono hab, hs⟩, funext (fun v => ?_), fun v hv => ?_⟩
  · exact congrArg Neg.neg (b₁ v.val v.property)
  · exact le_trans le_sup_right (b₂ v hv).ge

lemma exists_supported_depth [Finite T] (d : T → ℝ) :
    ∃ a : Pole V, Supported T a ∧ depths T a = d := by
  classical
  let f (v : V) := if hv : v ∈ T then -d ⟨v,hv⟩ else 0
  have h (v : V) (hv : v ∉ T) : f v = 0 := by simp [f, hv]
  have hf : (Function.support f).Finite :=
    (Set.toFinite T).subset (fun _ hx => by_contra fun hv => hx (h _ hv))
  refine ⟨Finsupp.ofSupportFinite f hf, h, funext fun v => ?_⟩
  change -f v.val = _
  simp [f, v.property]

lemma exists_anchor [Finite T] (h : T ⊂ S) (d : T → ℝ) :
    ∃ a : X.OpenPole S, depths T a.val = d := by
  obtain ⟨v,hv,hv'⟩ := Set.exists_of_ssubset h
  obtain ⟨a,hs,rfl⟩ := exists_supported_depth d
  have hs' : Supported S a := fun w hw => hs w fun hw' => hw (h.1 hw')
  obtain ⟨b,hb,hbum⟩ := X.raise a v
  refine ⟨⟨b,hb,hs'.bump hv hbum⟩, funext fun w => ?_⟩
  exact congrArg Neg.neg (hbum.away (show w.val ≠ v by
    intro hw
    exact hv' (hw ▸ w.property))).symm

end

lemma window_iSup [Nonempty S] (d : T → ℝ)
    (h : ∃ a : X.OpenPole S, depths T a.val = d) :
    X.window S T d = ⨆ a : X.OpenPole S, ⨆ (_ : depths T a.val = d),
      imageSubobject (X.openι S a) := by
  have : Nonempty V := ⟨(Classical.arbitrary S).val⟩
  apply le_antisymm _ (iSup_le fun a => iSup_le fun ha =>
    X.image_ofE_le_window _ _ d ha.ge)
  rw [← inf_top_eq (X.window S T d), ← X.iSup_image_openι S,
    inf_iSup_of_monotone X.monotone_image_openι]
  apply iSup_le
  intro c
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb,hbc⟩ := X.anchored_ge a c T
  have hb' := hb.trans ha
  apply le_iSup_of_le b
  apply le_iSup_of_le hb'
  apply le_trans _ (X.window_high b.property.1 b.property.2).le
  apply le_iInf
  intro v
  by_cases hv : v.val ∈ T
  · apply le_trans _root_.inf_le_left
    have := X.window_le (S := S) d (⟨v.val,hv⟩ : T)
    rwa [← hb'] at this ⊢
  · apply le_trans _root_.inf_le_right
    apply le_trans _ (pull_mono _ ((X.band v.val).depth_anti
      (neg_le_neg (hbc v.val hv))))
    exact (X.window_high c.property.1 c.property.2).ge.trans (X.window_le _ v)

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
