module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AlgebraicCharts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.TangentChart

/-!
# Etale coordinates

A coordinate system on an affine chart is a tuple of functions whose differentials
identify tangent coordinates. We test at all ring points.
The differentials of any chart function admit expansions with coefficients valid
uniformly at all points. Also coordinates are available on a subscheme cut out by
some of the coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology

namespace BSD.Common.Sch

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : Sch R}
variable {u : X ⟶ Y} {f : R →+* S} {g : R →+* T}

section
variable (u : X ⟶ Y) [Mono u.scheme.left]

lemma NatHom.tangent_injective_of_mono (x : X.pt f) : Function.Injective (u.tangent x) :=
  fun _ _ e => Split.ext (u.app_injective_of_mono _ (congrArg Split.val e))

lemma NatHom.mem_range_tangent_of_mono (x : X.pt f) (v : Y.Tangent (u.app _ x)) :
    v ∈ Set.range (u.tangent x) ↔ v.val ∈ Set.range (u.app _) := by
  constructor
  · rintro ⟨w, rfl⟩; exact ⟨w.val, rfl⟩
  · rintro ⟨z, hz⟩
    refine ⟨⟨z, u.app_injective_of_mono _ ?_⟩, Split.ext hz⟩
    rw [u.naturality, hz, v.reduce]

end

namespace AffChart

variable {c : X.AffChart} {d : Y.AffChart} {x : X.pt f} {ι ι' : Type}

lemma MapsTo.dcoord (h : c.MapsTo u d) (hx : c.contains x) (a : d.S)
    (v : X.Tangent x) :
    d.dcoord (h.contains hx) a (u.tangent x v) = c.dcoord hx (h.map a) v :=
  h.dsplit_splitTo rfl hx _ _ _

lemma dcoord_bc (a : R →+* S) (b : S →+* T) {x : (X.bc a).pt b}
    (hx : (c.bc a).contains x) (s : c.S) (v : (X.bc a).Tangent x) :
    (c.bc a).dcoord hx (c.bcMap a s) v =
      c.dcoord ((c.bc_contains a x).mp hx) s v :=
  congrArg TrivSqZeroExt.snd (c.bc_coord a s v.val)

lemma CutEquations.tangent_range [Mono u.scheme.left] {z : ι → d.S}
    (k : d.CutEquations u z) (hy : d.contains (u.app _ x)) (v : Y.Tangent (u.app _ x)) :
    v ∈ Set.range (u.tangent x) ↔ ∀ j, d.dcoord hy (z j) v = 0 := by
  rw [u.mem_range_tangent_of_mono, k.contains_range (d.contains_split hy v)]
  refine forall_congr' fun j => ⟨fun h => congrArg TrivSqZeroExt.snd h, fun h => ?_⟩
  exact TrivSqZeroExt.ext ((d.fst_coord hy _ _).trans
    ((k.contains_range hy).mp (Set.mem_range_self x) j)) h

/-- Tangent coordinate criterion; in particular true with étale coordinates. -/
def IsCoord (c : X.AffChart) (z : ι → c.S) : Prop :=
  ∀ ⦃A⦄ [CommRing A] {f : R →+* A} {x : X.pt f} (hx : c.contains x),
    Function.Bijective (c.dcoords (M := A) hx z)

lemma isCoord_of_etale {z : ι → c.S} (het : Etale (c.toAffine z).scheme.left) :
    c.IsCoord z :=
  fun {_} _ {_ _} hx => c.bijective_dcoords hx _ het

namespace IsCoord

lemma bc {z : ι → c.S} (hz : c.IsCoord z) (a : R →+* S) :
    (c.bc a).IsCoord (c.bcMap a ∘ z) := by
  intro T _ b x hx
  have h := hz ((c.bc_contains a x).mp hx)
  convert! h using 1
  exact funext fun v => funext fun j => dcoord_bc a b hx (z j) v

lemma pull [Etale u.scheme.left] {z : ι → d.S}
    (hz : d.IsCoord z) (h : c.MapsTo u d) : c.IsCoord (h.map ∘ z) := by
  intro A _ f x hx
  have e : ⇑(c.dcoords (M := A) hx (h.map ∘ z)) =
      d.dcoords (M := A) (h.contains hx) z ∘ u.tangent x :=
    funext fun v => funext fun j => (h.dcoord hx (z j) v).symm
  rw [e]
  exact (hz _).comp (u.bijective_tangent x)

lemma shrink {z : ι → c.S} (hz : c.IsCoord z) {b : X.AffChart} (h : b ≤ c) :
    b.IsCoord (res h ∘ z) := by
  have : Etale (𝟙 X : X ⟶ X).scheme.left := by rw [scheme_id]; infer_instance
  intro A _ f x hx
  exact hz.pull (show b.MapsTo (𝟙 X) c from h) hx

lemma reindex {z : ι → c.S} (hz : c.IsCoord z) (e : ι' ≃ ι) :
    c.IsCoord (z ∘ e) :=
  fun {_} _ {_ _} hx => (Equiv.arrowCongr e.symm (Equiv.refl _)).bijective.comp (hz hx)

variable {z : ι → c.S} (hz : c.IsCoord z)

def equiv (hz : c.IsCoord z) (hx : c.contains x) : X.Tangent x ≃ₗ[S] (ι → S) :=
  .ofBijective _ (hz hx)

lemma equiv_apply (hx : c.contains x) (v : X.Tangent x) (i : ι) :
    hz.equiv hx v i = c.dcoord hx (z i) v := rfl

open scoped Classical in
def vector (hx : c.contains x) (i : ι) : X.Tangent x :=
  (hz.equiv hx).symm (Pi.single i 1)

open scoped Classical in
lemma equiv_vector (hx : c.contains x) (i : ι) :
    hz.equiv hx (hz.vector hx i) = Pi.single i 1 :=
  (hz.equiv hx).apply_symm_apply _

lemma vector_map (hx : c.contains x) {y : X.pt g} (hy : c.contains y)
    (φ : S →+* T) (h : φ.comp f = g) (he : X.map φ h x = y) (i : ι) :
    X.tangentMap φ h he (hz.vector hx i) = hz.vector hy i := by
  classical
  apply (hz.equiv hy).injective
  rw [equiv_vector]
  funext j
  rw [equiv_apply, dcoord_map _ hx, ← hz.equiv_apply, equiv_vector]
  simp [Pi.single_apply]

lemma vector_sum [Fintype ι] (hx : c.contains x) (v : X.Tangent x) :
    ∑ i, c.dcoord hx (z i) v • hz.vector hx i = v := by
  classical
  apply (hz.equiv hx).injective
  ext j
  simp [equiv_vector, Finset.sum_apply, Pi.single_apply, ← hz.equiv_apply]

/-- Partial derivative at the chart ring. -/
def diff (s : c.S) (i : ι) : c.S :=
  c.dcoord c.contains_pt s (hz.vector c.contains_pt i)

lemma dcoord_vector (hx : c.contains x) (s : c.S) (i : ι) :
    c.dcoord hx s (hz.vector hx i) = c.lift hx (hz.diff s i) := by
  rw [← hz.vector_map c.contains_pt hx _ _ (c.map_lift hx)]
  exact c.dcoord_map c.contains_pt hx _ _ _ _ _

lemma dcoord_expansion [Fintype ι] (hx : c.contains x) (s : c.S)
    (v : X.Tangent x) :
    c.dcoord hx s v = ∑ i, c.dcoord hx (z i) v * c.coord (hz.diff s i) x := by
  conv => lhs; rw [← hz.vector_sum hx v]
  simp only [map_sum, map_smul, dcoord_vector, smul_eq_mul, c.coord_of_contains hx]

end IsCoord

section Cut
variable [Mono u.scheme.left] {z : ι → d.S} {j : ι' → ι}
  (hz : d.IsCoord z) (h : c.MapsTo u d) (k : d.CutEquations u (z ∘ j))

include k hz h

/-- Delete a set of coordinate functions used as equations;
the rest restrict (via any compatible chart) to coordinates. -/
lemma IsCoord.cut :
    c.IsCoord (fun i : ↥(Set.range j)ᶜ => h.map (z i)) := by
  classical
  intro A _ f x hx
  have hy := h.contains hx
  let T := u.tangent x
  let e := hz.equiv hy
  let Z := (Set.range j)ᶜ
  let P := c.dcoords (M := A) hx (fun i : Z => h.map (z i))
  have ee (v : X.Tangent x) (i : Z) : e (T v) i = P v i := h.dcoord hx _ _
  have hr (w) : w ∈ Set.range T ↔ ∀ i, e w (j i) = 0 := k.tangent_range hy w
  constructor
  · intro v w hv
    apply u.tangent_injective_of_mono
    apply e.injective
    funext i
    by_cases hi : i ∈ Z
    · change e (T v) (⟨i, hi⟩ : Z) = e (T w) (⟨i, hi⟩ : Z)
      rw [ee, ee]
      exact congrFun hv _
    · obtain ⟨i, rfl⟩ : i ∈ Set.range j := not_not.mp hi
      exact ((hr _).mp (Set.mem_range_self v) i).trans
        ((hr _).mp (Set.mem_range_self w) i).symm
  · intro t
    obtain ⟨w, hw⟩ := e.surjective fun i => if hi : i ∈ Z then t ⟨i, hi⟩ else 0
    obtain ⟨v, rfl⟩ := (hr w).mpr fun i => by
      rw [hw]; beta_reduce; rw [_root_.dite_eq_right (show j i ∉ Z from fun hn => hn (Set.mem_range_self i))]
    exact ⟨v, funext fun i => (ee v i).symm.trans (by rw [hw]; beta_reduce; rw [_root_.dite_eq_left i.prop])⟩

end Cut

end AffChart

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
