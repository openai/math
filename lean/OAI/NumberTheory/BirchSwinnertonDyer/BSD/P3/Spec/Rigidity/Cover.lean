module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Rigidity.Rise
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Directed

/-!
# Caps cover meromorphic

In fact even allowing rises at only some places, we can recover the
local regularity conditions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Rigidity

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSDSpec SAC Laurent Chronicle
open _root_.CategoryTheory CategoryTheory Limits

variable {P : Plaza} {w : Weights} {I : Finset ℝ} {S : Finset Nat.Primes}
    {R : Rig P w I} {W : World S} {A B : Chronicle R W}
    {a b : Shape I} {t : Set W.V} {d e : Chart w I} {r : ℝ}

def SufficesAt (A : Chronicle R W) (a : Shape I) (r : ℝ) :=
  ∀ d, Broad a r d → ∀ U, A.Presents d a U

variable (ha : A.Rules) (hb : B.Rules) {U : FiniteAb}

include ha

include hb in
lemma common (a : Shape I) : ∃ r, SufficesAt A a r ∧ SufficesAt B a r := by
  obtain ⟨r,hr⟩ := ha.presentation a
  obtain ⟨s,hs⟩ := hb.presentation a
  exact ⟨max r s, fun d h => hr d (h.weaken (le_max_left _ _)),
    fun d h => hs d (h.weaken (le_max_right _ _))⟩

/-- Y contains caps from all broad allowed rises. -/
def Upper (a : Shape I) (t : Set W.V) (r : ℝ)
    (Y : Subobject (A.M d a U)) :=
  ∀ e (k : Rise a t d e), Broad a r e → Subobject.push (fed ha k U) ⊤ ≤ Y

variable {ha}

lemma Upper.transport {Y} (hy : Upper ha a t r Y) (k : Rise a t d e) :
    Upper ha a t r (Y.push (A.rise .glob k.le a U)) := by
  intro g l broad
  rw [← fed_trans ha k l, Subobject.push_comp]
  exact Subobject.push_mono _ (hy g _ broad)

variable (ha)

lemma exhaustInf (X Y : Subobject (A.M d a U)) (v : W.V)
    (h : ∀ k, k ≤ 0 → X ⊓ F A d a U v k ≤ Y) : X ≤ Y := by
  let c := ha.completion.complete v d a U
  let J : ℝ → Subobject (A.L v d a U) := fun k => A.depth v d a U (min (-k) 0)
  have hJ : Monotone J :=
    fun _ _ h => c.anti (min_le_min_right _ (neg_le_neg h))
  have ex : ⨆ k, J k = ⊤ := by
    refine c.exhaust _ (fun k => le_iSup_of_le (-k) (c.anti ?_))
    rw [neg_neg]
    exact min_le_left _ _
  let i := A.expand v d a U
  have hi : Monotone (fun k => (J k).pull i) :=
    fun _ _ h => Subobject.pull_mono _ (hJ h)
  calc
    X = X ⊓ (⨆ k, J k).pull i := by rw [ex, Subobject.pull_top, inf_top_eq]
    _ = ⨆ k, X ⊓ (J k).pull i := by
      rw [Subobject.pull_iSup_of_monotone hJ, Subobject.inf_iSup_of_monotone hi]
    _ ≤ Y := iSup_le fun _ => h _ (min_le_right _ _)

lemma Rise.reflect (k : Rise a t d e) {X Y : Subobject (A.M d a U)}
    (h : X.push (A.rise .glob k.le a U) ≤ Y.push (A.rise .glob k.le a U)) : X ≤ Y := by
  have := k.iso ha U
  rwa [Subobject.push_le_iff_le_pull, Subobject.pull_push_of_mono] at h

variable {ha}

lemma cover_broad (hr : SufficesAt A a r)
    (s : Finset W.V) (hs : ∀ v ∈ s, v ∈ t) (broad : Broad a r d)
    (X Y : Subobject (A.M d a U))
    (hx : ∀ v ∉ s, X ≤ F A d a U v 0) (hy : Upper ha a t r Y) : X ≤ Y := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty =>
    apply le_trans _ (hy d (.refl _) broad)
    rw [fed_refl, Subobject.push_top]
    exact ((hr d broad U).image X).mpr fun v => hx v (Finset.notMem_empty v)
  | @insert v s _ ih =>
    apply exhaustInf ha _ _ v
    intro l hl
    have hp := neg_nonneg.mpr hl
    obtain ⟨e,he⟩ := exists_pin ha d a.root v ⊤ hp
    have k' : Rise a {v} d e := .pin a.root_mem rfl hp he
    have k : Rise a t d e := .pin a.root_mem (hs v (Finset.mem_insert_self ..)) hp he
    apply k.reflect ha
    refine ih (fun w hw => hs w (Finset.mem_insert_of_mem hw)) (k.broad ha broad) _ _
      (fun w hw => ?_) (hy.transport k)
    rw [Subobject.push_le_iff_le_pull]
    by_cases eq : w = v
    · subst w
      have ht := F_root ha hp he U l
      rw [add_neg_cancel] at ht
      rw [ht]
      exact inf_le_right
    · rw [k'.away ha eq]
      exact inf_le_left.trans (hx w (fun h => (Finset.mem_insert.mp h).elim eq hw))

/-- Off t, impose depth-zero conditions. Then covered by broad taps
feeding from rises through t. -/
lemma cover (hr : SufficesAt A a r) (ht : t.Nonempty)
    (X Y : Subobject (A.M d a U))
    (hx : ∀ v ∉ t, X ≤ F A d a U v 0) (hy : Upper ha a t r Y) : X ≤ Y := by
  obtain ⟨e,k,broad⟩ := exists_broad ha a ht r d
  apply k.reflect ha
  let fin := Set.toFinite t
  refine cover_broad hr fin.toFinset (fun _ => fin.mem_toFinset.mp) broad _ _
    (fun v hv => ?_) (hy.transport k)
  rw [fin.mem_toFinset] at hv
  rw [Subobject.push_le_iff_le_pull, k.away ha hv]
  exact hx v hv

lemma covered {Y : Subobject (A.M d a U)}
    (hr : SufficesAt A a r) (hy : Upper ha a Set.univ r Y) : Y = ⊤ :=
  top_unique (cover hr (univ_ne ha) _ _ (fun _ hv => (hv trivial).elim) hy)

variable (ha)

lemma fed_ext {Z} {f g : A.M d a U ⟶ Z}
    (h : ∀ e (k : Rise a Set.univ d e), fed ha k U ≫ f = fed ha k U ≫ g) :
    f = g := by
  obtain ⟨r,hr,_⟩ := common ha ha a
  rw [← sub_eq_zero, ← Subobject.kernel_eq_top_iff]
  apply covered (ha := ha) hr
  intro e k _
  rw [Subobject.push_top, Subobject.image_le_kernel_iff, Preadditive.comp_sub,
    sub_eq_zero]
  exact h e k

lemma F_zero (v : W.V) (hr : SufficesAt A a r) (Y : Subobject (A.M d a U)) :
    F A d a U v 0 ≤ Y ↔ Upper ha a {u | u ≠ v} r Y := by
  constructor
  · intro h e k broad
    apply le_trans _ h
    rw [← k.away ha (show v ∉ {u | u ≠ v} from fun h => h rfl),
      ← Subobject.push_le_iff_le_pull, ← Subobject.push_comp,
      fed_rise, Subobject.push_top]
    exact ((hr e broad U).image _).mp le_rfl v
  · refine cover hr (away_ne ha v) _ _ (fun u hu => ?_)
    rw [not_ne_iff.mp hu]

lemma fed_ker (k : Rise a t d e) (U) :
    Subobject.pull (fed ha k U) ⊥ = Subobject.pull (A.tap .glob e a U) ⊥ := by
  have := k.iso ha U
  have h : Subobject.pull (A.rise .glob k.le a U) ⊥ = ⊥ := by
    rw [Subobject.pull_bot, Subobject.kernel_eq_bot_iff]
    infer_instance
  rw [← fed_rise ha k, Subobject.pull_comp, h]

include hb

lemma tap_ker (d a U) :
    Subobject.pull (A.tap .glob d a U) ⊥ = Subobject.pull (B.tap .glob d a U) ⊥ := by
  obtain ⟨r,hA,hB⟩ := common ha hb a
  obtain ⟨e,k,broad⟩ := exists_broad ha a (univ_ne ha) r d
  have ker : Subobject.pull (A.tap .glob e a U) ⊥ = Subobject.pull (B.tap .glob e a U) ⊥ := by
    rw [Subobject.pull_bot, Subobject.pull_bot]
    apply eq_of_forall_ge_iff
    intro X
    rw [(hA e broad U).kernel, (hB e broad U).kernel]
  have lower (C : Chronicle R W) (hc : C.Rules) :
      Subobject.pull (C.tap .glob d a U) ⊥ =
        (Subobject.pull (C.tap .glob e a U) ⊥).pull ((R.inc k.le).app U.obj) := by
    rw [← fed_refl hc a Set.univ d, fed_inc hc _ k k.le,
      Subobject.pull_comp, fed_ker]
  rw [lower A ha, lower B hb, ker]

lemma fed_ker_eq (k : Rise a t d e) (U) :
    kernelSubobject (fed ha k U) = kernelSubobject (fed hb k U) := by
  rw [← Subobject.pull_bot, ← Subobject.pull_bot, fed_ker, fed_ker, tap_ker ha hb]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Rigidity
