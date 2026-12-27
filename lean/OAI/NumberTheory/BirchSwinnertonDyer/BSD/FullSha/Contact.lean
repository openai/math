module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.PinPlace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.LogDiff

/-!
# Contact orbits

At finite horizontal place `u`, inertia of the current seed field
`K` groups branches over the base field `K₀` into orbits. At
infinity we simply use a single orbit. We allow `u` in any layer
`L` containing `K`.

This file collects helper API on the orbits. Also a uniform bound
`resource K u` governing contacts per branch:
the log different at finite places; one at infinity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open P2

variable {K₀ K L : Level} {b : Place ℚ} {p : Nat.Primes}
variable {h : K₀ ≤ K} {h' : K ≤ L} {u : Place L} {σ τ φ : Branch h}

noncomputable def inertiaK (v : Place K) : Subgroup K.G :=
  match v with
  | .finite w => w.inertiaOver ℚ
  | .infinite _ => ⊤

/-- Same contact orbit. -/
def Linked (h' : K ≤ L) (u : Place L) (σ τ : Branch h) : Prop :=
  σ.1 * τ.1⁻¹ ∈ inertiaK (Level.below h' u)

/-- Every orbit has at most two branches. -/
def OrbitSmall (h : K₀ ≤ K) (h' : K ≤ L) (u : Place L) : Prop :=
  ∀ σ : Branch h, Nat.card {τ // Linked h' u σ τ} ≤ 2

@[refl] lemma Linked.refl (h' : K ≤ L) (u : Place L) (σ : Branch h) :
    Linked h' u σ σ := by simp [Linked]

@[symm] lemma Linked.symm (he : Linked h' u σ τ) : Linked h' u τ σ := by
  unfold Linked at *
  simpa using Subgroup.inv_mem _ he

lemma Linked.trans (he : Linked h' u σ τ) (hf : Linked h' u τ φ) :
    Linked h' u σ φ := by
  unfold Linked at *
  simpa [mul_assoc] using Subgroup.mul_mem _ he hf

/-- Contact at a finite pin. -/
lemma linked_iff (u : Pins L p) :
    Linked h' u.val σ τ ↔ σ.1 * τ.1⁻¹ ∈ (u.down h').finite.inertiaOver ℚ := by
  rw [Linked, ← Fiber.val_down, ← Fiber.finite_mk (u.down h')]
  exact Iff.rfl

lemma Linked.target (u : Pins L p) (he : Linked h' u.val σ τ) :
    σ.target (u.down h') = τ.target (u.down h') := by
  rw [linked_iff u] at he
  have hd := FPlace.inertiaOver_le ℚ _ he
  rw [FPlace.mem_decompOver, mul_smul] at hd
  apply Subtype.ext
  rw [Branch.target_val, Branch.target_val, ← Fiber.finite_mk (u.down h')]
  exact congrArg Place.finite (inv_smul_eq_iff.mpr hd.symm)

lemma orbitSmall (u : Pins L p) (hle : (u.down h').finite.ramificationIdx ℚ ≤ 2) :
    OrbitSmall h h' u.val := by
  intro σ
  rw [← FPlace.card_inertiaOver] at hle
  refine (Nat.card_le_card_of_injective (fun τ => ⟨_,(linked_iff u).mp τ.property⟩) ?_).trans hle
  intro τ φ he
  exact Subtype.ext <| Subtype.ext <| inv_injective <| mul_left_cancel (congrArg Subtype.val he)

lemma linked_infinite (u : IPlace L) :
    Linked h' (.infinite u) σ τ := by
  exact Subgroup.mem_top _

open Classical

/-- Orbits as finite sets of branches for direct sums, etc. -/
def linkSets (h : K₀ ≤ K) (h' : K ≤ L) (u : Place L) :
    Finset (Finset (Branch h)) :=
  Finset.univ.image fun σ => Finset.univ.filter (Linked h' u σ)

abbrev LinkSet (h : K₀ ≤ K) (h' : K ≤ L) (u : Place L) :=
  ↥(linkSets h h' u)

namespace LinkSet

def ofBranch (h' : K ≤ L) (u : Place L) (σ : Branch h) :
    LinkSet h h' u :=
  ⟨_, Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩⟩

lemma surjective : Function.Surjective (ofBranch (h := h) h' u) := by
  rintro ⟨s,hs⟩
  obtain ⟨σ,-,he⟩ := Finset.mem_image.mp hs
  exact ⟨σ, Subtype.ext he⟩

lemma mem_ofBranch_iff : τ ∈ (ofBranch h' u σ).val ↔ Linked h' u σ τ := by
  simp [ofBranch]

lemma ofBranch_eq_iff {s : LinkSet h h' u} :
    ofBranch h' u σ = s ↔ σ ∈ s.val := by
  constructor
  · rintro rfl
    exact mem_ofBranch_iff.mpr (Linked.refl ..)
  · intro he
    obtain ⟨τ,rfl⟩ := surjective s
    rw [mem_ofBranch_iff] at he
    ext φ
    rw [mem_ofBranch_iff, mem_ofBranch_iff]
    exact ⟨he.trans, he.symm.trans⟩

variable (s : LinkSet h h' u)

lemma nonempty : s.val.Nonempty := by
  obtain ⟨σ,he⟩ := surjective s
  exact ⟨_, ofBranch_eq_iff.mp he⟩

lemma linked_of_mem (hs : σ ∈ s.val) (ht : τ ∈ s.val) :
    Linked h' u σ τ := by
  rwa [← mem_ofBranch_iff, ofBranch_eq_iff.mpr hs]

lemma mem_of_linked (hs : σ ∈ s.val) (he : Linked h' u σ τ) :
    τ ∈ s.val := by
  rwa [← ofBranch_eq_iff.mpr hs, mem_ofBranch_iff]

lemma card_le (hsm : OrbitSmall h h' u) : s.val.card ≤ 2 := by
  obtain ⟨σ,rfl⟩ := surjective s
  simpa only [ofBranch, Nat.card_eq_fintype_card, Fintype.card_subtype] using hsm σ

lemma sum (h' : K ≤ L) (u : Place L) {M : Type*} [AddCommMonoid M]
    (f : Branch h → M) :
    ∑ s : LinkSet h h' u, ∑ σ ∈ s.val, f σ = ∑ σ, f σ := by
  simpa [ofBranch_eq_iff] using Finset.sum_fiberwise Finset.univ (ofBranch h' u) f

end LinkSet

def resource (K : Level) {L : Level} (u : Place L) : ℝ :=
  match u with
  | .finite v => logDiff K v.p
  | .infinite _ => 1

lemma resource_nonneg (K : Level) (u : Place L) : 0 ≤ resource K u := by
  cases u
  · exact logDiff_nonneg ..
  · exact zero_le_one

lemma resource_finite (K : Level) (u : FPlace L) :
    resource K (.finite u) = logDiff K u.p := rfl

lemma resource_infinite (K : Level) (u : IPlace L) :
    resource K (.infinite u) = 1 := rfl

lemma resource_pin (K : Level) (u : Pins L p) :
    resource K u.val = logDiff K p := by
  rw [← u.finite_mk,resource_finite,u.finite_p]

lemma resource_unram (h : K.Unram p) (u : Pins L p) :
    resource K u.val = 0 := by rw [resource_pin, logDiff_unram h]

lemma resource_below (K₀ : Level) (h' : K ≤ L) (u : Place L) :
    resource K₀ (Level.below h' u) = resource K₀ u := by
  cases u with
  | finite v =>
    exact resource_pin K₀ ((Fiber.mkFinite v rfl).down h')
  | infinite v => rfl

lemma resource_finite_support (K L : Level) :
    (Function.support (resource K (L := L))).Finite := by
  apply (((logDiff_finite K).biUnion fun p _ =>
    Set.finite_range (Subtype.val (p := _) : Pins L p → Place L)).union
    (Set.finite_range Place.infinite)).subset
  intro u hu
  cases u with
  | finite v =>
    exact .inl (Set.mem_iUnion₂.mpr ⟨v.p,hu,Fiber.mkFinite v rfl,rfl⟩)
  | infinite v => exact .inr ⟨_,rfl⟩

/-- Places with positive resource. -/
def posts (K L : Level) : Finset (Place L) :=
  (resource_finite_support K L).toFinset

lemma mem_posts : u ∈ posts K L ↔ 0 < resource K u := by
  simp [posts, (resource_nonneg K u).lt_iff_ne, eq_comm]

/-- Indexing links: a horizontal place with positive resource, and an orbit there. -/
abbrev Link (h : K₀ ≤ K) (h' : K ≤ L) :=
  Σ u : posts K L, LinkSet h h' u.val

namespace Link

variable (l : Link h h')

abbrev place : Place L := l.1.val

abbrev cell : Finset (Branch h) := l.2.val

lemma pos : 0 < resource K l.place := mem_posts.mp l.1.property

lemma nonempty : l.cell.Nonempty := l.2.nonempty

lemma linked (hs : σ ∈ l.cell) (ht : τ ∈ l.cell) : Linked h' l.place σ τ :=
  l.2.linked_of_mem hs ht

lemma mem (hs : σ ∈ l.cell) (he : Linked h' l.place σ τ) : τ ∈ l.cell :=
  l.2.mem_of_linked hs he

lemma cell_card_le (hsm : OrbitSmall h h' l.place) : l.cell.card ≤ 2 :=
  l.2.card_le hsm

lemma eq (m : Link h h') (hp : l.place = m.place)
    (hs : σ ∈ l.cell) (ht : σ ∈ m.cell) : l = m := by
  rcases l with ⟨i,x⟩
  rcases m with ⟨j,y⟩
  obtain rfl : i = j := Subtype.ext hp
  obtain rfl : x = y := (LinkSet.ofBranch_eq_iff.mpr hs).symm.trans
    (LinkSet.ofBranch_eq_iff.mpr ht)
  rfl

lemma sum (h' : K ≤ L) {M : Type*} [AddCommMonoid M] (f : Place L → Branch h → M) :
    ∑ l : Link h h', ∑ σ ∈ l.cell, f l.place σ =
      ∑ u ∈ posts K L, ∑ σ, f u σ := by
  rw [Fintype.sum_sigma, ← Finset.sum_attach (posts K L)]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact LinkSet.sum h' u.val (f u.val)

end Link
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
