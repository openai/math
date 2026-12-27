module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerDefs
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Directed
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Basic exactness, monomorphisms and coverage in the wide realization
-/

public section
noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite BSD.SharedCat
namespace BSD.P4.Wide

variable {C : Type u} [Category.{v} C] [Abelian C] [HasLimitsOfSize.{0,0} C]

namespace Band

variable (X : Band C)

instance {d d' : ℝ} (h : d' ≤ d) : Mono (X.jetInc h) where
  right_cancellation f g fg := by
    apply X.jet_ext
    intro e
    have := X.mono_tr h e
    rw [← cancel_mono (X.tr h (le_refl e)),
      Category.assoc, Category.assoc, ← jetInc_π, ← Category.assoc, fg, Category.assoc]

def jetTowerLimit (d : ℝ) {f : ℕ → ℝ} (hf : Monotone f)
    (h : ∀ x, ∃ n, x ≤ f n) :
    IsLimit ((X.jetTowerCone d).whisker hf.functor.op) := by
  have := hf.final_functor_iff.mpr h
  exact (Functor.Initial.isLimitWhiskerEquiv _ _).symm (X.jetIsLimit d)

omit [Abelian C] in
private lemma cone_epi {F : ℕᵒᵖ ⥤ C} {c : Cone F} (hc : IsLimit c) (i)
    (h : Epi (limit.π F i)) : Epi (c.π.app i) := by
  have : Epi (hc.lift (limit.cone F) ≫ c.π.app i) := by
    rw [hc.fac]
    exact h
  exact epi_of_epi (hc.lift (limit.cone F)) _

instance [Replete C] (d e : ℝ) : Epi (X.jetπ d e) := by
  have hn : Monotone (fun n : ℕ => (n : ℝ)) := fun _ _ h => Nat.cast_le.mpr h
  obtain ⟨n, h⟩ := exists_nat_ge e
  have : Epi (X.jetπ d n) :=
    cone_epi (X.jetTowerLimit d hn (fun x => exists_nat_ge x)) (op n)
      (Replete.epi_π (fun i => X.epi_tr d (hn (Nat.le_succ i))) _)
  have := X.epi_tr d h
  rw [← jetπ_tr X d h]
  infer_instance

lemma jetInc_π_zero {d e : ℝ} (h : d ≤ e) :
    X.jetInc h ≫ X.jetπ d e = 0 := by
  rw [jetInc_π, (X.empty le_rfl).eq_of_tgt (X.jetπ e e) 0, zero_comp]

private lemma jet_kernel {d e : ℝ} (h : d ≤ e) {Z : C} (f : Z ⟶ X.J d)
    (hf : f ≫ X.jetπ d e = 0) :
    ∃ g : Z ⟶ X.J e, g ≫ X.jetInc h = f := by
  have one (i : ℝ) :
      ∃ g : Z ⟶ X.B e i, g ≫ X.tr h le_rfl = f ≫ X.jetπ d i := by
    rcases le_total e i with hi | hi
    · apply (X.concat h hi).kernel
      rw [Category.assoc, jetπ_tr, hf]
    · refine ⟨0, ?_⟩
      rw [zero_comp, ← jetπ_tr _ _ hi, ← Category.assoc, hf, zero_comp]
  choose g hg using one
  have nat {i j} (hij : i ≤ j) : g j ≫ X.tr le_rfl hij = g i := by
    have := X.mono_tr h i
    rw [← cancel_mono (X.tr h (le_refl i)), hg,
      ← jetπ_tr X _ hij, ← Category.assoc f, ← hg]
    simp
  refine ⟨X.jetLift g nat, ?_⟩
  apply X.jet_ext
  simp [hg]

open BSD.SharedCat.FM
lemma jet_exact {d e : ℝ} (h : d ≤ e) :
    (ShortComplex.mk _ _ (X.jetInc_π_zero h)).Exact := by
  obtain ⟨f, hf⟩ := X.jet_kernel h _ (kernel.condition _)
  rw [exact_mk_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := (kernel_iff ..).mp hx
  exact ⟨ap f y, by rw [← ap_comp, hf]⟩

lemma jet_shortExact [Replete C] {d e : ℝ} (h : d ≤ e) :
    (ShortComplex.mk _ _ (X.jetInc_π_zero h)).ShortExact :=
  ShortComplex.ShortExact.mk' (X.jet_exact h)
    (inferInstanceAs (Mono (X.jetInc h))) (inferInstanceAs (Epi (X.jetπ d e)))

variable [HasColimitsOfSize.{0,0} C]

instance [AB5OfSize.{0,0} C] (d : ℝ) : Mono (X.jetι d) := by
  have : ∀ i j (f : i ⟶ j), Mono (X.laurSystem.map f) :=
    fun _ _ f => inferInstanceAs (Mono (X.jetInc (leOfHom f.unop)))
  exact X.laurIsColimit.mono_ι_app_of_isFiltered (op d)

open Subobject

lemma iSup_depth [SubobjectComplete C] : ⨆ d, X.depth d = ⊤ :=
  top_unique (X.laurIsColimit.iSup_image_eq_top ▸
    iSup_le fun i : ℝᵒᵖ => le_iSup X.depth i.unop)

lemma depth_eq_image (d : ℝ) : X.depth d = imageSubobject (X.jetι d) := rfl

lemma depth_push {d e : ℝ} (h : d ≤ e) :
    X.depth e = push (X.jetι d) (imageSubobject (X.jetInc h)) := by
  rw [← image_comp, jetInc_ι, depth_eq_image]

lemma depth_anti : Antitone X.depth := by
  intro d e h
  rw [X.depth_push h]
  exact push_le_image _ _

variable [AB5OfSize.{0,0} C]

lemma pull_depth (d e : ℝ) :
    (X.depth e).pull (X.jetι d) = kernelSubobject (X.jetπ d e) := by
  rcases le_total d e with h | h
  · rw [X.depth_push h, pull_push_of_mono]
    rw [FM.ext_iff]
    intro x
    rw [mem_imageSubobject, mem_kernelSubobject]
    exact ((exact_iff_function_exact _).mp (X.jet_exact h) x).symm
  · rw [kernel_eq_top_iff.mpr ((X.empty h).eq_of_tgt _ _)]
    exact pull_eq_top_iff.mpr (X.depth_anti h)

lemma iInf_depth [SubobjectComplete C] : ⨅ d, X.depth d = ⊥ := by
  let T := ⨅ d, X.depth d
  have ht (e : ℝ) : T ≤ X.depth e := iInf_le _ _
  have h : T.pull (X.jetι 0) = ⊥ := by
    let U := T.pull (X.jetι 0)
    have hu (e : ℝ) : U ≤ kernelSubobject (X.jetπ 0 e) :=
      (pull_mono _ (ht e)).trans_eq (X.pull_depth 0 e)
    have z : U.arrow = 0 := X.jet_ext (fun e => by rw [zero_comp, le_kernel_iff.mp (hu e)])
    change U = ⊥
    rw [← push_arrow_top U, z, push_zero]
  exact (push_pull_of_le (ht 0)).symm.trans (by rw [h, push_bot])

end Band

variable {V : Type} (X : Wide V C)

instance (v : V) {a : Pole V} (ha : X.High a)
    {d : ℝ} (hd : d ≤ -a v) : Mono (X.jetRead v ha hd) := by
  obtain ⟨e, he⟩ := X.exists_detect ha v
  have m : Mono (X.jetRead v ha le_rfl ≫ (X.band v).jetπ _ e) := by
    rw [jetRead_π]; exact he
  have : Mono (X.jetRead v ha le_rfl) := mono_of_mono _ ((X.band v).jetπ _ e)
  rw [← jetRead_inc _ _ _ le_rfl hd]
  infer_instance

instance [Nonempty V] : IsDirectedOrder X.HighPole where
  directed a b := by
    let c := a.val ⊔ b.val
    have hc : X.High c := a.property.mono le_sup_left
    exact ⟨⟨c,hc⟩, show a.val ≤ c from le_sup_left, show b.val ≤ c from le_sup_right⟩

instance [Nonempty V] : Nonempty X.HighPole := by
  obtain ⟨b,hb,_⟩ := X.exists_high_ge 0
  exact ⟨⟨b,hb⟩⟩

variable [HasColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]

lemma mono_expansion (v : V) {a : Pole V} (ha : X.High a) :
    Mono (X.intoTotal ha ≫ X.expand v) := by
  rw [X.intoTotal_expand v ha le_rfl]
  infer_instance

attribute [local instance] IsFiltered.isConnected

instance (v : V) : Mono (X.expand v) := by
  let : Nonempty V := ⟨v⟩
  exact X.totalIsColimit.mono_of_mono_comp (X.expand v) fun a =>
    X.mono_expansion v a.property

instance [Nonempty V] {a : Pole V} (ha : X.High a) : Mono (X.intoTotal ha) :=
  have := X.mono_expansion (Classical.arbitrary _) ha
  mono_of_mono _ (X.expand (Classical.arbitrary _))

variable [SubobjectComplete C]

instance (S : Set V) (v : V) : Mono (X.loc S v) := by
  unfold loc; infer_instance

instance [Nonempty V] (S : Set V) {a : Pole V} (ha : X.High a)
    (hs : Allowed S a) : Mono (X.ofE S ha hs) := by
  have : Mono (X.ofE S ha hs ≫ (X.mero S).arrow) := by
    rw [ofE_arrow]; infer_instance
  exact mono_of_mono _ (X.mero S).arrow

instance {S T : Set V} (h : S ⊆ T) : Mono (X.enlarge h) := by
  have : Mono (X.enlarge h ≫ (X.mero T).arrow) := by
    rw [enlarge_arrow]; infer_instance
  exact mono_of_mono _ (X.mero T).arrow

instance (S : Set V) [Nonempty S] : Mono (X.diag S) := by
  let v : S := Classical.arbitrary _
  have : Mono (X.diag S ≫ Pi.π _ v) := by
    rw [diag_π]; infer_instance
  exact mono_of_mono _ (Pi.π _ v)

section
omit [AB5OfSize.{0,0} C]

omit [HasLimitsOfSize.{0,0} C] in
lemma iSup_image_intoTotal :
    ⨆ a : X.HighPole, imageSubobject (X.intoTotal a.property) = ⊤ :=
  X.totalIsColimit.iSup_image_eq_top

omit [HasLimitsOfSize.{0,0} C] [SubobjectComplete C] in
lemma monotone_image_intoTotal :
    Monotone (fun a : X.HighPole => imageSubobject (X.intoTotal a.property)) := by
  intro a b hab
  change imageSubobject (X.intoTotal a.property) ≤ _
  rw [← X.inc_intoTotal a.property hab, Subobject.image_comp]
  exact Subobject.push_le_image _ _

lemma loc_image_le {S : Set V} {v : V} (hv : v ∉ S) :
    imageSubobject (X.loc S v) ≤ (X.band v).depth 0 :=
  Subobject.push_le_iff_le_pull.mpr (iInf₂_le v hv)

lemma Allowed.mono {S T : Set V} {a : Pole V} (hs : Allowed S a)
    (h : S ⊆ T) : Allowed T a :=
  fun v hv => hs v (fun hv' => hv (h hv'))

@[reassoc] lemma ofE_enlarge {S T : Set V} {a : Pole V}
    (ha : X.High a) (hs : Allowed S a) (h : S ⊆ T) :
    X.ofE S ha hs ≫ X.enlarge h = X.ofE T ha (hs.mono h) := by
  rw [← cancel_mono (X.mero T).arrow]
  simp

@[reassoc] lemma inc_ofE {S : Set V} {a b : Pole V}
    (ha : X.High a) (hab : a ≤ b) (hs : Allowed S b) :
    X.inc ha hab ≫ X.ofE S (ha.mono hab) hs =
      X.ofE S ha (fun v hv => (hab v).trans (hs v hv)) := by
  rw [← cancel_mono (X.mero S).arrow]
  simp

end

private lemma locJetExists {S : Set V} {v : V} (hv : v ∉ S) :
    ∃ f : X.M S ⟶ (X.band v).J 0, f ≫ (X.band v).jetι 0 = X.loc S v := by
  have h := X.loc_image_le hv
  rw [Band.depth_eq_image, imageSubobject_mono ((X.band v).jetι 0), Subobject.image_le_iff] at h
  exact (Subobject.mk_factors_iff ..).mp h

/-- Localization to a closed-place tail. -/
def locJet {S : Set V} {v : V} (hv : v ∉ S) :
    X.M S ⟶ (X.band v).J 0 := (X.locJetExists hv).choose

@[reassoc (attr := simp)] lemma locJet_ι {S : Set V} {v : V} (hv : v ∉ S) :
    X.locJet hv ≫ (X.band v).jetι 0 = X.loc S v :=
  (X.locJetExists hv).choose_spec

instance {S : Set V} {v : V} (hv : v ∉ S) : Mono (X.locJet hv) := by
  have : Mono (X.locJet hv ≫ (X.band v).jetι 0) := by
    rw [locJet_ι]; infer_instance
  exact mono_of_mono _ ((X.band v).jetι 0)

lemma ofE_locJet {S : Set V} {a : Pole V}
    (ha : X.High a) (hs : Allowed S a) {v : V} (hv : v ∉ S) :
    X.ofE S ha hs ≫ X.locJet hv = X.jetRead v ha (neg_nonneg.mpr (hs v hv)) := by
  rw [← cancel_mono ((X.band v).jetι 0), Category.assoc, locJet_ι,
    ofE_loc _ _ _ _ _ (neg_nonneg.mpr (hs v hv))]

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
