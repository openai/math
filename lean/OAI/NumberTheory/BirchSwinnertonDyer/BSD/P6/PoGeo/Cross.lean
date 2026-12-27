module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Leaf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ExtQ.ExtQ

/-!
# Crossing two pipes

Hits of a tensor flag are exactly the tensor flag of the hits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
open Plate Module Filter ExtQ
open scoped TensorProduct Topology

/-- A subspace in a filtered space admits a filtration-preserving
retract. Extend the subspace at the smallest filtration step
not contained in it, and induct. -/
private theorem retract {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {F : ℤ → Submodule ℂ M} (hF : Antitone F) (D : Submodule ℂ M) :
    ∃ r : M →ₗ[ℂ] M, (∀ x, r x ∈ D) ∧ (∀ x ∈ D, r x = x) ∧ ∀ i, ∀ x ∈ F i, r x ∈ F i := by
  have wf : WellFounded ((· > ·) : Submodule ℂ M → Submodule ℂ M → Prop) := wellFounded_gt
  induction D using WellFounded.induction wf with | _ D ih =>
  by_cases h : ∀ i, F i ≤ D
  · obtain ⟨p, hp⟩ := D.subtype.exists_leftInverse_of_injective (by simp)
    have e (x) (hx : x ∈ D) : D.subtype (p x) = x :=
      congrArg D.subtype (LinearMap.congr_fun hp ⟨x, hx⟩)
    exact ⟨D.subtype ∘ₗ p, fun x => (p x).property, e,
      fun i x hx => by rwa [LinearMap.comp_apply, e x (h i hx)]⟩
  rcases not_forall.mp h with ⟨i, hi⟩
  obtain ⟨_, ⟨j, hj, rfl⟩, min⟩ := wellFounded_lt.has_min
    (F '' {i | ¬F i ≤ D}) ⟨_, i, hi, rfl⟩
  obtain ⟨x, hx, hxd⟩ := Set.not_subset.mp hj
  obtain ⟨p, hp, hid, hfil⟩ := ih (D ⊔ ℂ ∙ x) (lt_of_le_not_ge le_sup_left fun e =>
    hxd ((le_sup_right.trans e) (Submodule.mem_span_singleton_self _)))
  obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one ℂ (show D.mkQ x ≠ 0 by simpa)
  let t := (LinearMap.id - (f ∘ₗ D.mkQ).smulRight x) ∘ₗ p
  have eq (y) (hy : y ∈ D) : t y = y := by
    change p y - f (D.mkQ (p y)) • x = y
    rw [hid y (Submodule.mem_sup_left hy), show D.mkQ y = 0 by simpa, map_zero, zero_smul, sub_zero]
  refine ⟨t, ?_, eq, ?_⟩
  · intro y
    obtain ⟨z, hz, w, hw, e⟩ := Submodule.mem_sup.mp (hp y)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    change p y - f (D.mkQ (p y)) • x ∈ D
    rwa [←e, map_add, show D.mkQ z = 0 by simpa, zero_add, map_smul, map_smul, hf, smul_eq_mul,
      mul_one, add_sub_cancel_right]
  · intro k y hy
    by_cases h : F k ≤ D
    · rwa [eq _ (h hy)]
    have hjk : F j ≤ F k := by
      rcases le_total k j with h'|h'
      · exact hF h'
      · exact of_not_not fun e => min _ ⟨k, h, rfl⟩ (lt_of_le_not_ge (hF h') e)
    exact (F k).sub_mem (hfil k _ hy) ((F k).smul_mem _ (hjk hx))

variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {W : Type} [AddCommGroup W] [Module ℚ W]
  {S : Type} [AddCommGroup S] [Module ℚ S]
  {T : Type} [AddCommGroup T] [Module ℚ T]
variable {K : Type} [Field K] [CharZero K]

/-- Two operators over the new field induce one on the extended tensor. -/
def weave (r : End K (K ⊗[ℚ] V)) (s : End K (K ⊗[ℚ] W)) :
    End K (K ⊗[ℚ] (V ⊗[ℚ] W)) :=
  (cross K V W).conj (TensorProduct.map r s)

lemma weave_pair (r : End K (K ⊗[ℚ] V)) (s : End K (K ⊗[ℚ] W)) (x y) :
    weave r s (pair K x y) = pair K (r x) (s y) := by simp [weave]

def Leaf.tensor (X : Leaf V) (Y : Leaf W) : Leaf (V ⊗[ℚ] W) where
  mono := TensorProduct.map X.mono Y.mono
  gal g := weave (X.gal g) (Y.gal g)

lemma Leaf.tensor_gal (X : Leaf V) (Y : Leaf W) (g x y) :
    (X.tensor Y).gal g (pair ℚ_[2] x y) = pair ℚ_[2] (X.gal g x) (Y.gal g y) :=
  weave_pair ..

/-- Tensor domain. -/
def swatch (A : Submodule ℚ V) (B : Submodule ℚ W) : Submodule ℚ (V ⊗[ℚ] W) :=
  (TensorProduct.map A.subtype B.subtype).range

section
variable {A : Submodule ℚ V} {B : Submodule ℚ W}

lemma swatch_mem {x y} (hx : x ∈ A) (hy : y ∈ B) : x ⊗ₜ[ℚ] y ∈ swatch A B :=
  ⟨(⟨x, hx⟩ : A) ⊗ₜ (⟨y, hy⟩ : B), by simp⟩

lemma swatch_pair {x y} (hx : x ∈ A.baseChange K) (hy : y ∈ B.baseChange K) :
    pair K x y ∈ (swatch A B).baseChange K := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  rw [swatch, BC.bc_range]
  exact ⟨_, map_pair ..⟩

@[elab_as_elim] lemma swatch_ind {motive : K ⊗[ℚ] (V ⊗[ℚ] W) → Prop}
    {z} (hz : z ∈ (swatch A B).baseChange K)
    (pair : ∀ x ∈ A.baseChange K, ∀ y ∈ B.baseChange K, motive (pair K x y))
    (add : ∀ u v, motive u → motive v → motive (u + v)) : motive z := by
  rw [swatch, BC.bc_range] at hz
  obtain ⟨z, rfl⟩ := hz
  induction z using induction_pair with
  | pair => rw [map_pair]; exact pair _ ⟨_, rfl⟩ _ ⟨_, rfl⟩
  | add => rw [map_add]; apply add <;> assumption

end

variable {X : Leaf V} {Y : Leaf W} {U : Leaf S} {Z : Leaf T}
variable (p : Pipe X U) (q : Pipe Y Z)

def Pipe.tensor : Pipe (X.tensor Y) (U.tensor Z) where
  dom := swatch p.dom q.dom
  send := TensorProduct.map p.send q.send
  mono := by
    rintro _ ⟨z, rfl⟩
    induction z with
    | tmul x y =>
      obtain ⟨hx, hx'⟩ := p.mono _ x.property
      obtain ⟨hy, hy'⟩ := q.mono _ y.property
      simpa [Leaf.tensor, hx', hy'] using swatch_mem hx hy
    | add x y hx hy =>
      simp only [map_add, hx.2, hy.2]
      exact ⟨Submodule.add_mem _ hx.1 hy.1, trivial⟩
  gal := by
    filter_upwards [p.gal, q.gal] with g hp hq z hz
    refine swatch_ind hz ?_ ?_
    · intro x hx y hy
      rw [Leaf.tensor_gal, map_pair, map_pair, Leaf.tensor_gal, (hp x hx).2, (hq y hy).2]
      exact ⟨swatch_pair (hp x hx).1 (hq y hy).1, rfl⟩
    · intro x y hx hy
      simp only [map_add, hx.2, hy.2]
      exact ⟨Submodule.add_mem _ hx.1 hy.1, trivial⟩

/-- Indexed complex subspaces. -/
abbrev Scroll (V : Type) [AddCommGroup V] [Module ℚ V] :=
  ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)

/-- Convolution of two scrolls. -/
def overlay (F : Scroll V) (G : Scroll W) : Scroll (V ⊗[ℚ] W) :=
  fun n => Submodule.span ℂ {z | ∃ i j, i + j = n ∧ ∃ x ∈ F i, ∃ y ∈ G j, pair ℂ x y = z}

variable {F : Scroll V} {G : Scroll W}

lemma overlay_mem {i j x y} (hx : x ∈ F i) (hy : y ∈ G j) :
    pair ℂ x y ∈ overlay F G (i+j) :=
  Submodule.subset_span ⟨_, _, rfl, _, hx, _, hy, rfl⟩

lemma overlay_le {n P}
    (h : ∀ i j, i+j = n → ∀ x ∈ F i, ∀ y ∈ G j, pair ℂ x y ∈ P) : overlay F G n ≤ P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, j, rfl, x, hx, y, hy, rfl⟩
  exact h i j rfl x hx y hy

lemma Pipe.hits_tensor [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]
    (hF : Antitone F) (hG : Antitone G) (n : ℤ) :
    (p.tensor q).hits (overlay F G n) = overlay (p.hits ∘ F) (q.hits ∘ G) n := by
  apply le_antisymm
  · obtain ⟨r, hr, hrid, hrF⟩ := retract hF (p.dom.baseChange ℂ)
    obtain ⟨s, hs, hsid, hsG⟩ := retract hG (q.dom.baseChange ℂ)
    rintro _ ⟨z, ⟨hz, hd⟩, rfl⟩
    have he : weave r s z = z := by
      refine swatch_ind hd ?_ ?_
      · intro x hx y hy; rw [weave_pair, hrid _ hx, hsid _ hy]
      · intro x y hx hy; rw [map_add, hx, hy]
    rw [← he]
    refine overlay_le (P := (overlay (p.hits ∘ F) (q.hits ∘ G) n).comap
      ((TensorProduct.map p.send q.send).baseChange ℂ ∘ₗ weave r s)) ?_ hz
    rintro i j rfl x hx y hy
    rw [Submodule.mem_comap, LinearMap.comp_apply, weave_pair, map_pair]
    exact overlay_mem ⟨_, ⟨hrF _ _ hx, hr _⟩, rfl⟩ ⟨_, ⟨hsG _ _ hy, hs _⟩, rfl⟩
  · apply overlay_le
    rintro i j rfl _ ⟨x, ⟨hx, hx'⟩, rfl⟩ _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    exact ⟨_, ⟨overlay_mem hx hy, swatch_pair hx' hy'⟩, map_pair ..⟩

lemma overlay_join {I J : Type} (A : I → Scroll V) (B : J → Scroll W) (n : ℤ) :
    overlay (fun i => ⨆ k, A k i) (fun i => ⨆ l, B l i) n =
      ⨆ t : I × J, overlay (A t.1) (B t.2) n := by
  apply le_antisymm
  · set P := ⨆ t : I × J, overlay (A t.1) (B t.2) n
    apply overlay_le
    rintro i j rfl x hx y hy
    refine iSup_le (a := P.comap ((pair ℂ).flip y)) ?_ hx
    intro k x hx
    refine iSup_le (a := P.comap (pair ℂ x)) ?_ hy
    intro l y hy
    exact (le_iSup (fun t : I × J => overlay (A t.1) (B t.2) _) (k, l)) (overlay_mem hx hy)
  · refine iSup_le fun t => overlay_le ?_
    rintro i j rfl x hx y hy
    exact overlay_mem (le_iSup (A · i) _ hx) (le_iSup (B · j) _ hy)

lemma overlay_top {i j} (hi : F i = ⊤) (hj : G j = ⊤) :
    overlay F G (i+j) = ⊤ := by
  refine top_unique fun z _ => ?_
  induction z using induction_pair with
  | pair => exact overlay_mem (hi.ge trivial) (hj.ge trivial)
  | add => apply Submodule.add_mem <;> simp [*]

lemma overlay_bot (hF : Antitone F) (hG : Antitone G) {i j}
    (hi : F (i+1) = ⊥) (hj : G (j+1) = ⊥) :
    overlay F G (i+j+1) = ⊥ := by
  refine bot_unique (overlay_le ?_)
  intro k l h x hx y hy
  rcases (show i+1 ≤ k ∨ j+1 ≤ l by omega) with e|e
  · simp [show x = 0 from hi.le (hF e hx)]
  · simp [show y = 0 from hj.le (hG e hy)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
