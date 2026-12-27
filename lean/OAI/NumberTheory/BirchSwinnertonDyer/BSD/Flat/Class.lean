module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Convex

/-! Closed classes and their midpoint property. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

open Set _root_.Filter Filter Topology

/-- Class of tensor functionals, stable under pullback and closed. -/
structure ClassTF (K : Type) [Field K] where
  has : {P : Type} → TF P K → Prop
  pull {P Q : Type} {F : TF P K} : has F → ∀ f : Q → P, has (F.pull f)
  closed (P : Type) : IsClosed {F : TF P K | has F}

variable [Field K]

instance : CoeFun (ClassTF K) (fun _ => {P : Type} → TF P K → Prop) :=
  ⟨@ClassTF.has K _⟩

namespace ClassTF

variable (C : ClassTF K)

def all (K : Type) [Field K] : ClassTF K where
  has _ := True
  pull _ _ := trivial
  closed _ := isClosed_univ

@[simp] theorem all_has (F : TF P K) : all K F := trivial

/-- An extension of F adding one midpoint in the class. -/
def HasMid (F : TF P K) (x y : P) : Prop :=
  ∃ G : TF (Option P) K, C G ∧ G.pull some = F ∧
    G.dist (some x) none ≤ F.dist x y / 2 ∧
    G.dist none (some y) ≤ F.dist x y / 2

/-- The finite midpoint property. -/
def Midpoint : Prop :=
  ∀ {P : Type} [Finite P] {F : TF P K}, C F → ∀ x y, C.HasMid F x y

theorem hasMid_iff (F : TF P K) (x y : P) :
    C.HasMid F x y ↔ ∃ G : TF (Option P) K, C G ∧ G.pull some = F ∧
      G.Between (1/2) (some x) (some y) none := by
  constructor <;> rintro ⟨G,hG,rfl,h⟩ <;>
    exact ⟨G,hG,rfl,by simpa only [TF.between_half,TF.pull_dist] using h⟩

theorem hasMid_of_zero {F : TF P K} (hF : C F) {x y} (h : F.dist x y = 0) :
    C.HasMid F x y := by
  let f : Option P → P := fun p => p.getD x
  refine ⟨_,C.pull hF f, ?_, ?_⟩
  · rw [TF.pull_pull]; exact F.pull_id
  · simp [f,h]

/-- To show the midpoint property of a trivial-valuation, scale-stable
class, it suffices to test normalized F. -/
theorem midpoint_of_normalized
    (htriv : ∀ {P : Type} [Finite P] {F : TF P K}, C F → F.Triv)
    (hscale : ∀ {P : Type} [Finite P] {F : TF P K}, C F → ∀ r h, C (F.scale r h))
    (hmid : ∀ {P : Type} [Finite P] {F : TF P K}, C F → F.Normalized →
      ∀ x y, C.HasMid F x y) :
    C.Midpoint := by
  intro P _ F hF x y
  rcases (F.dist_nonneg x y).eq_or_lt with h|h
  · exact C.hasMid_of_zero hF h.symm
  have hw := h.trans_le (F.dist_le_full ..)
  obtain ⟨G,hG,he,hm⟩ := (C.hasMid_iff ..).mp (hmid (F := F.normalize hw)
    (hscale hF _ _) (F.normalized_normalize (htriv hF) _) x y)
  exact (C.hasMid_iff ..).mpr ⟨_, hscale hG _ hw,
    by rw [TF.pull_scale,he,F.scale_normalize], (G.scale_between ..).mpr hm⟩

namespace Midpoint

/-- Free syntax for midpoint requests. -/
inductive Tree (P : Type) where
  | base (x : P)
  | mid (x y : Tree P)

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.ClassTF.Midpoint.Tree

def Tree.depth : Tree P → ℕ
  | base _ => 0
  | mid x y => max x.depth y.depth + 1

def Tree.leftmost : Tree P → P
  | base x => x
  | mid x _ => x.leftmost

variable {C}

private theorem finite_step (hmid : C.Midpoint)
    [Finite Q] {F : TF Q K} (hF : C F) (f : P → Q)
    (s : Finset (Tree P × Tree P)) :
    ∃ (R : Type) (_ : Finite R) (G : TF R K) (g : Tree P → R), C G ∧
      (G.pull g).pull base = F.pull f ∧
      ∀ x y, (x,y) ∈ s → G.Between (1/2) (g x) (g y) (g (mid x y)) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · exact ⟨Q, inferInstance, F, fun x => f x.leftmost, hF, by rw [TF.pull_pull]; rfl, by simp⟩
    obtain ⟨⟨a,b⟩,hab,max⟩ := Finset.exists_max_image s
      (fun z => (mid z.1 z.2).depth) hne
    obtain ⟨R,_,G,g,hG,e,m⟩ := ih _ (Finset.erase_ssubset hab)
    obtain ⟨H,hH,he,hm⟩ := (C.hasMid_iff ..).mp (hmid hG (g a) (g b))
    let k := fun t => if t = mid a b then none else some (g t)
    refine ⟨Option R, inferInstance,H,k,hH,?_,?_⟩
    · rw [← e,← he]
      simp [k]
    intro x y hxy
    have hd := max _ hxy
    dsimp only at hd
    rw [Tree.depth] at hd
    have hx : x ≠ mid a b := by rintro rfl; omega
    have hy : y ≠ mid a b := by rintro rfl; omega
    simp only [k,_root_.ite_eq_right hx,_root_.ite_eq_right hy]
    split
    · rename_i h; cases h; exact hm
    · rename_i h
      rw [← H.pull_between,he]
      exact m _ _ (Finset.mem_erase.mpr ⟨by rintro e; cases e; contradiction,hxy⟩)

private theorem finite_approx (hmid : C.Midpoint) {F : TF P K} (hF : C F)
    (s : Finset P) (r : Finset (Tree P × Tree P)) :
    ∃ (G : TF (Tree P) K) (f : P → P), C G ∧
      (∀ x ∈ s, f x = x) ∧ G.pull base = F.pull f ∧
      ∀ x y, (x,y) ∈ r → G.Between (1/2) x y (mid x y) := by
  classical
  obtain ⟨t,g,hg⟩ : ∃ (t : Finset P) (g : P → t), ∀ x ∈ s, (g x : P) = x := by
    cases isEmpty_or_nonempty P
    · exact ⟨∅,isEmptyElim,isEmptyElim⟩
    let a : P := Classical.ofNonempty
    exact ⟨insert a s, fun x => if h : x ∈ s then ⟨x, by simp [h]⟩ else ⟨a,by simp⟩,
      fun x hx => by simp [hx]⟩
  obtain ⟨_,_,G,k,hG,e,m⟩ := hmid.finite_step (C.pull hF (Subtype.val (p := (· ∈ t)))) g r
  exact ⟨G.pull k,fun x => g x,C.pull hG k,hg,e.trans (F.pull_pull ..),
    fun x y h => (G.pull_between ..).mpr (m x y h)⟩

private theorem compact_tree {α : Type*} (u : Ultrafilter α) (g : α → TF (Tree P) K)
    (F : TF P K) (hC : ∀ i, C (g i))
    (hp : Tendsto (fun i => (g i).pull base) ↑u (𝓝 F))
    (hm : ∀ x y, ∀ᶠ i in (u : Filter α), (g i).Between (1/2) x y (mid x y)) :
    ∃ G : TF (Tree P) K, C G ∧ G.pull base = F ∧
      ∀ x y, G.Between (1/2) x y (mid x y) := by
  have bounded (p : P) (x : Tree P) :
      ∃ B, ∀ᶠ i in (u : Filter α), (g i).dist (base p) x ≤ B := by
    induction x with
    | base q =>
      obtain ⟨B,hB⟩ := exists_gt (F.dist p q)
      refine ⟨B,?_⟩
      have h := ((TF.continuous_dist p q).tendsto F).comp hp
      simpa only [Function.comp_def,TF.pull_dist] using h.eventually (ge_mem_nhds hB)
    | mid x y hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      refine ⟨(a+b)/2, ?_⟩
      filter_upwards [ha,hb,hm x y] with i hi hj e
      linarith only [hi,hj,(g i).dist_convex CAT.in_half ((g i).between_self _ (base p)) e]
  have hv (a : K) : ∃ B, ∀ᶠ i in (u : Filter α), (g i).logVal a ≤ B := by
    obtain ⟨B,hB⟩ := exists_gt (F.logVal a)
    exact ⟨B,((LogVal.tendsto_iff.mp ((TF.continuous_logVal.tendsto F).comp hp)) a).eventually
      (ge_mem_nhds hB)⟩
  obtain ⟨G,hG⟩ := TF.ultralimit u g hv (fun x y => by
    let p := x.leftmost
    obtain ⟨a,ha⟩ := bounded p x
    obtain ⟨b,hb⟩ := bounded p y
    refine ⟨a+b,?_⟩
    filter_upwards [ha,hb] with i hx hy
    rw [(g i).dist_comm] at hx
    exact ((g i).dist_triangle ..).trans (add_le_add hx hy))
  exact ⟨G,(C.closed _).mem_of_tendsto hG (Eventually.of_forall hC),
    tendsto_nhds_unique (((TF.continuous_pull base).tendsto G).comp hG) hp,
    fun x y => (TF.isClosed_between ..).mem_of_tendsto hG (hm x y)⟩

/-- Simultaneous free midpoint extension (arbitrarily many iterations). -/
theorem tree (hmid : C.Midpoint) {F : TF P K} (hF : C F) :
    ∃ G : TF (Tree P) K, C G ∧ G.pull base = F ∧
      ∀ x y, G.Between (1/2) x y (mid x y) := by
  classical
  let α := Finset P × Finset (Tree P × Tree P)
  choose g f hg hf e hm using fun i : α => hmid.finite_approx hF i.1 i.2
  apply compact_tree (Ultrafilter.of atTop) g F hg
  · simp only [e]
    have hd (p) : Tendsto (fun i => F.dist (f i p) (id p)) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (({p},∅) : α)] with i hi
      rw [hf i p (hi.1 (by simp))]
      simp
    simpa using (TF.tendsto_pull tendsto_const_nhds hd).mono_left (Ultrafilter.of_le _)
  intro x y
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_ge_atTop ((∅,{(x,y)}) : α)] with i hi
  exact hm i x y (hi.2 (by simp))

end Midpoint
end ClassTF
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
