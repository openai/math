module

public import OAI.Geometry.PlaneColoring.Pipes.Interpolation.CriticalCut
public import OAI.Geometry.PlaneColoring.Fan.Phase
import Mathlib.Analysis.Real.Cardinality

/-!
# Interpolating generic shifts

A coordinated choice of generic infinitesimal offsets at each phase,
separately on each side of zero. This supplies jumps between parts of
any dense-open reading partition.
-/

@[expose] public section

noncomputable section

open Set Filter _root_.Topology Cardinal TopologicalSpace

namespace OAI.Geometry.PlaneColoring.Pipes.Interpolation

/-! ## Cardinality and distinct representatives -/

private lemma select_distinct {A B : Type} (s : A → Set B) (hs : ∀ a, #A ≤ #(s a)) :
    ∃ f : A → B, Function.Injective f ∧ ∀ a, f a ∈ s a := by
  obtain ⟨_,wf,h⟩ := exists_ord_eq_type_lt A
  have step (a : A) (g : ∀ i : A, i < a → B) : ∃ x ∈ s a, ∀ i hi, g i hi ≠ x := by
    let F (i : Iio a) := g i i.2
    by_contra! no
    have sub : s a ⊆ range F := by
      intro x hx
      obtain ⟨i,hi,e⟩ := no x hx
      exact ⟨⟨i,hi⟩,e⟩
    exact (mk_Iio_lt a h).not_ge ((hs a).trans ((mk_le_mk_of_subset sub).trans mk_range_le))

  choose pick hpick using step
  let f := wf.fix pick
  have hf (a : A) : f a ∈ s a ∧ ∀ i < a, f i ≠ f a := by
    have e : f a = pick a (fun i _ => f i) := wf.fix_eq _ _
    rw [e]
    exact hpick _ _
  refine ⟨f, ?_, fun a => (hf a).1⟩
  intro a b e
  rcases lt_trichotomy a b with l|e|l
  · exact ((hf b).2 a l e).elim
  · exact e
  · exact ((hf a).2 b l e.symm).elim

private lemma few_requests : #(Opens ℝ × ℝ × ℝ) ≤ 𝔠 := by
  simp only [mk_prod, lift_id, mk_real, continuum_mul_self]
  refine Cardinal.mul_le_of_le aleph0_lt_continuum.le ?_ le_rfl
  let B := countableBasis ℝ
  choose f sub eq using fun u : Opens ℝ => (isBasis_countableBasis ℝ).open_eq_sUnion u.isOpen
  let g (u : Opens ℝ) : 𝒫 B := ⟨f u,sub u⟩
  have inj : Function.Injective g := by
    intro u v e
    have : f u = f v := congrArg Subtype.val e
    exact Opens.ext ((eq u).trans (by rw [this, ← eq v]))
  have : Countable B := countable_countableBasis ℝ
  refine (mk_le_of_injective inj).trans ?_
  rw [mk_powerset, ← two_power_aleph0]
  exact power_le_power_left two_ne_zero mk_le_aleph0

/-! ## Generic offsets -/

abbrev Seed := {v : Ultrafilter ℝ // Fan.Generic v}

def Seed.Mark (v : Seed) (u : Set ℝ) (x : ℝ) (b : Bool) : Prop :=
  ∀ᶠ e in (v.1 : Filter ℝ), Fan.shift x b e ∈ u

private lemma prescribe {u : Set ℝ} (hu : IsOpen u) {x : ℝ} {b : Bool}
    (h : ∃ᶠ e in 𝓝[>] 0, Fan.shift x b e ∈ u) : ∃ v : Seed, v.Mark u x b := by
  obtain ⟨v,hv,m⟩ := Fan.exists_generic (fun (_ : Unit) e => Fan.shift x b e ∈ u)
    univ (fun _ => hu.preimage (Fan.continuous_shift x b))
    (fun _ _ _ => h.mono fun _ h _ _ => h)
  exact ⟨⟨v,hv⟩,m () trivial⟩

private lemma left_iff {u : Set ℝ} {x : ℝ} :
    Left u x ↔ ∃ᶠ e in 𝓝[>] 0, Fan.shift x false e ∈ u := by
  change Left u x ↔ ∃ᶠ e in 𝓝[>] 0, x + -e ∈ u
  constructor
  · intro l n
    obtain ⟨d,hd,n⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp n
    obtain ⟨y,⟨ly,yx⟩,hy⟩ := l (x-d) (sub_lt_self _ hd)
    have ne : x + -(x-y) ∉ u := n (show x-y ∈ Ioo 0 d from
      ⟨sub_pos.mpr yx, by linarith⟩)
    exact ne (by simpa)
  · intro h c cx
    obtain ⟨e,he,l,r⟩ := (h.and_eventually (Ioo_mem_nhdsGT (sub_pos.mpr cx))).exists
    exact ⟨_,⟨by linarith, by linarith⟩,he⟩

private lemma right_iff {u : Set ℝ} {x : ℝ} :
    Right u x ↔ ∃ᶠ e in 𝓝[>] 0, Fan.shift x true e ∈ u := by
  change Right u x ↔ ∃ᶠ e in 𝓝[>] 0, x + e ∈ u
  constructor
  · intro r n
    obtain ⟨d,hd,n⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp n
    obtain ⟨y,⟨xy,yd⟩,hy⟩ := r (x+d) (lt_add_of_pos_right _ hd)
    have ne : x + (y-x) ∉ u := n (show y-x ∈ Ioo 0 d from
      ⟨sub_pos.mpr xy, by linarith⟩)
    exact ne (by simpa)
  · intro h c xc
    obtain ⟨e,he,l,r⟩ := (h.and_eventually (Ioo_mem_nhdsGT (sub_pos.mpr xc))).exists
    exact ⟨_,⟨by linarith, by linarith⟩,he⟩

private lemma Seed.opposite {u : Set ℝ} {x : ℝ} {b : Bool} {v : Seed} (hu : IsOpen u) :
    ¬ v.Mark u x b ↔ v.Mark (other u) x b := by
  have ho : IsOpen (u ∪ other u) := hu.union isOpen_interior
  have hd : Dense (u ∪ other u) := by
    intro y
    by_cases h : y ∈ closure u
    · exact closure_mono subset_union_left h
    · exact subset_closure (.inr (by simpa [other,interior_compl] using h))
  have split : ∀ᶠ e in (v.1 : Filter ℝ), Fan.shift x b e ∈ u ∨ Fan.shift x b e ∈ other u :=
    v.2.2 _ (ho.preimage (Fan.continuous_shift x b)) (hd.preimage (Fan.isOpenMap_shift x b))
  unfold Seed.Mark
  rw [not_eventually, Ultrafilter.frequently_iff_eventually]
  exact eventually_congr (split.mono fun _ he =>
    ⟨he.resolve_left, fun h => interior_subset h⟩)

private lemma Seed.side {u : Set ℝ} {x : ℝ} {b : Bool} {v : Seed}
    (h : v.Mark u x b) : ∃ᶠ e in 𝓝[>] 0, Fan.shift x b e ∈ u :=
  (show ∀ᶠ _e in (v.1 : Filter ℝ), _ from h).frequently.filter_mono v.2.1

/-! ## Assign distinct phases -/

abbrev System := Phase → Bool → Seed

def Mark (s : System) (u : Set ℝ) (x : ℝ) (b : Bool) : Prop :=
  (s (x : Phase) b).Mark u x b

def Cut (s : System) : Prop :=
  ∀ (u : Set ℝ), IsOpen u → ∀ a b : ℝ, a < b → Mark s u a true → ¬ Mark s u b false →
    ∃ x ∈ Ioo a b, Mark s u x false ∧ ¬ Mark s u x true

private lemma service {u : Set ℝ} (hu : IsOpen u) {a b : ℝ} {p : Phase} (hp : p ∈ phases u a b) :
    ∃ v : Bool → Seed, ∃ x ∈ Ioo a b, (x : Phase) = p ∧
      (v false).Mark u x false ∧ ¬ (v true).Mark u x true := by
  obtain ⟨x,⟨hx,l,r⟩,rfl⟩ := hp
  obtain ⟨v,hv⟩ := prescribe hu (left_iff.mp l)
  obtain ⟨w,hw⟩ := prescribe (u := other u) isOpen_interior (right_iff.mp r)
  exact ⟨fun b => if b then w else v, x, hx, rfl, hv, (Seed.opposite hu).mpr hw⟩

theorem exists_cut : ∃ s, Cut s := by
  let Request := {r : Opens ℝ × ℝ × ℝ // 𝔠 ≤ #(phases r.1 r.2.1 r.2.2)}
  have hR : #Request ≤ 𝔠 := (mk_subtype_le _).trans few_requests
  obtain ⟨f,inj,hf⟩ := select_distinct (fun r : Request => phases r.1.1 r.1.2.1 r.1.2.2)
    (fun r => hR.trans r.2)
  choose v hv using fun r => service r.1.1.isOpen (hf r)

  obtain ⟨w,-⟩ := prescribe isOpen_univ (x := 0) (b := true) (Eventually.of_forall (fun _ => trivial)).frequently
  let s : System := Function.extend f v (fun _ _ => w)
  refine ⟨s, ?_⟩
  intro u hu a b ab ha hb
  have eb := (Seed.opposite hu).mp hb
  by_contra! no
  have large : 𝔠 ≤ #(phases u a b) := phases_large hu ab
    (right_iff.mpr (Seed.side ha)) (left_iff.mpr (Seed.side eb)) (by
      intro x hx
      by_cases h : Mark s u x false
      · exact .inr (right_iff.mpr (Seed.side (no x hx h)))
      · exact .inl (left_iff.mpr (Seed.side ((Seed.opposite hu).mp h))))
  let r : Request := ⟨(⟨u,hu⟩,a,b),large⟩
  obtain ⟨x,hx,e,l,n⟩ := hv r
  have m := no x hx
  unfold Mark at m
  rw [e, show s (f r) = v r by exact inj.extend_apply ..] at m
  exact n (m l)

end OAI.Geometry.PlaneColoring.Pipes.Interpolation
