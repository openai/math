module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Product
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Net
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistControl

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Binary laws in families

Box projectives satisfy the multi-axis rectangular law pointwise,
over the specified support, and in VP families.
-/

namespace BSD.P2.Box

open Log

variable {I ι κ : Type} {b : Budget ι} {Ω : ι → Set I}
variable {P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] {r : P}


attribute [local instance 2000] Preorder.smallCategory

variable {J : Type*} [Finite J]

/-- Evaluation box family corresponding to a finite-axis net pole vector. -/
def see [Controls P] (k : ι → J ↪ I) (p : J → Ctrl b.u P) (i : ι) : Box I r :=
  window r (k i) (fun j => p j i)

section
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable [Controls P] [ControlsMass P]

omit [Mass P ℝ] [ControlsMass P] in
lemma see_mono (k : ι → J ↪ I) : Monotone (see (r := r) (b := b) k) :=
  fun _ _ h i => window_mono _ (fun j => h j i)

lemma fits_see {k : ι → J ↪ I} (hk : ∀ i, Set.range (k i) ⊆ Ω i) (p : J → Ctrl b.u P) :
    Fits b Ω (see (r := r) k p) := by
  refine ⟨⟨?_,?_⟩, fun i => (window_live ..).trans (hk i)⟩
  · refine (Poly.const _ (Nat.card J)).of_le' fun i => ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_le, ← Set.ncard_range_of_injective (k i).injective]
    exact Set.ncard_le_ncard (window_live ..) (Set.finite_range _)
  · let := Fintype.ofFinite J
    have hf (j : J) : ScaledModerate b.v b.T (fun i => |(mass (p j i) : ℝ)|) :=
      (b.scaledModerate_of_expLin (mass (p j)).expLin).abs
    refine ⟨_, (ScaledModerate.finiteSum Finset.univ _ (fun j _ => hf j)).max (.const _ _ (mass r)),
      fun i a => ?_⟩
    rw [see]
    by_cases ha : a ∈ Set.range (k i)
    · obtain ⟨j,rfl⟩ := ha
      rw [window_hit]
      exact (le_abs_self _).trans (le_max_of_le_left
        (Finset.single_le_sum (f := fun j => |(mass (p j i) : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))
    · rw [window_miss _ _ ha]; exact le_max_right ..

end

variable [IsOrderedAddMonoid P] [Fresh P] [Positive r]
variable {C : Type*} [Category C] [Preadditive C] {V : Box I r ⥤ C} [Binary V]
variable {A : Type*} [Ring A] {ρ : Rep V A} {L : Plot A} {M : Support I A}

namespace Rep.Cert

variable (c : ρ.Cert L M)

variable [Controls P] [ControlsMass P] {k : ι → J ↪ I}

@[instance_reducible]
def win (b : Budget ι) (hk : ∀ i, Set.range (k i) ⊆ Ω i) :
    Rect.Net (J → Ctrl b.u P) (VP L b (fun i => M (Ω i))) where
  obj p := c.obj (fits_see hk p)
  map f := c.map (fits_see hk _) (fits_see hk _) (see_mono k f.le)
  map_id _ := c.map_id _
  map_comp f g := (c.map_map _ _ _ (see_mono k f.le) (see_mono k g.le)).symm

variable [ControlsLattice P]

lemma win_law (b : Budget ι) (hk : ∀ i, Set.range (k i) ⊆ Ω i) :
    Rect.BoxLaw (0 : J → Ctrl b.u ℝ) (c.win b hk) := by
  intro j w
  let d (q : Ctrl b.u P) := fits_see (r := r) hk (Rect.put j w q)
  have h (i : ι) : Vary (k i j) (fun q : Ctrl b.u P => q i)
      (fun q => see (r := r) k (Rect.put j w q) i) := vary_window ..
  constructor
  · intro p hp
    change mass p + 0 ≤ 0 at hp
    rw [add_zero] at hp
    exact c.vanishes (d p) (fun i => ⟨_, by rw [(h i).hit p]; exact hp i⟩)
  · intro _ p q z t hm
    have mh : mass (p ⊓ q) = 0 := by rw [t.inf_eq]; simpa using hm
    exact c.split (d z) (d p) (d q)
      (fun i => (h i).split ⟨congrArg (fun x => x.val i) t.sup_eq,
        congrArg (fun x => x.val i) mh⟩) (fun i => hk i ⟨_,rfl⟩)
  · intro p q e hm
    have me : (mass p)⁺ = (mass q)⁺ := by simpa using hm
    exact c.iso (d p) (d q) (fun i => (h i).le (e i))
      (fun i => iso_vary ρ.rect (h i) (e i) (congrArg (fun x => x.val i) me))

end Rep.Cert

namespace Rep.Supported

variable (p : ρ.Supported M) {s : Set I} {D E F : Box I r}

def returnMap (d : On s D) (e : On s E) (h : D ≤ E) :
    p.here e ⟶ p.here d :=
  RawOver.liftHom _ (p.back h d e)

@[reassoc]
lemma move_return (d : On s D) (e : On s E) (h : D ≤ E) :
    p.move d e h ≫ p.returnMap d e h = 𝟙 _ :=
  Proj.Hom.raw_ext (inc_back ρ.rect h)

instance (d : On s D) (e : On s E) (h : D ≤ E) : IsSplitMono (p.move d e h) :=
  .mk' ⟨_,p.move_return d e h⟩

lemma iso_move (d : On s D) (e : On s E) (h : D ≤ E) (i : IsIso (inc ρ.rect h)) :
    IsIso (p.move d e h) := by
  refine ⟨_,p.move_return d e h,Proj.Hom.raw_ext ?_⟩
  change Box.back ρ.rect h ≫ inc ρ.rect h = 𝟙 _
  rw [← cancel_epi (inc ρ.rect h), ← Category.assoc, inc_back, Category.id_comp, Category.comp_id]

lemma vanishes (d : On s D) (i : I) (h : mass (D i) ≤ (0:ℝ)) :
    IsZero (p.here d) :=
  (IsZero.iff_id_eq_zero _).mpr (Proj.Hom.raw_ext
    ((Binary.vanishes (V := ρ.rect) D i h).eq_of_src _ _))

def projection (d : On s D) (e : On s E) {i} (h : Split i D E F) (hi : i ∈ s) :
    p.here d ⟶ p.here e :=
  RawOver.liftHom _ (p.proj h d hi)

lemma split (d : On s D) (e : On s E) (f : On s F) {i}
    (h : Split i D E F) (hi : i ∈ s) :
    Rect.Duo (p.move e d h.left) (p.move f d h.right) :=
  ⟨p.projection d e h hi,p.projection d f h.symm hi,
    Proj.Hom.raw_ext (h.left_proj ρ.rect),
    Proj.Hom.raw_ext (h.symm.right_proj ρ.rect),
    Proj.Hom.raw_ext (h.right_proj ρ.rect),
    Proj.Hom.raw_ext (h.symm.left_proj ρ.rect),
    Proj.Hom.raw_ext (h.add_proj ρ.rect)⟩

variable {k : J ↪ I}

@[instance_reducible]
def win (hk : Set.range k ⊆ s) : Rect.Net (J → P) (RawOver (M s)) where
  obj w := p.here ((window_live k w).trans hk)
  map f := p.move _ _ (window_mono k f.le)
  map_id _ := p.move_id _
  map_comp f g := (p.move_move _ _ _ (window_mono k f.le) (window_mono k g.le)).symm

lemma win_law (hk : Set.range k ⊆ s) : Rect.BoxLaw (0 : J → ℝ) (p.win hk) := by
  intro j w
  let d (q : P) := (window_live (r := r) k (Rect.put j w q)).trans hk
  have h := vary_window (r := r) (v := id) k j w
  constructor
  · intro q hq
    exact p.vanishes (d q) (k j) (by simpa using hq)
  · intro _ x y z t hm
    exact p.split (d z) (d x) (d y) (h.split ⟨t.sup_eq, by simpa [t.inf_eq] using hm⟩)
      (hk ⟨_,rfl⟩)
  · intro x y e hm
    exact p.iso_move (d x) (d y) (h.le e) (iso_vary ρ.rect h e (by simpa using hm))

end Rep.Supported
end BSD.P2.Box

end OAI.NumberTheory.BirchSwinnertonDyer
