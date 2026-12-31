module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrdersCurve

/-!
# Uniqueness of pullback via the markings

For functoriality on divisors: the target summand of each marker is determined
by its *legs*, and then the pull on that summand is determined on nonnegative
profiles by injectivity of the pattern ideals.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Permission.Marker

variable {Z : Type} [TopologicalSpace Z] {P : Permission Z}

def legs : P.Marker → Set (Fin P.n)
  | unary i => {i}
  | graph a => {a.i, a.j}

lemma legs_injective : Function.Injective (legs (P := P)) := by
  have ne (a : PairIdx P.n) (i : Fin P.n) : ({a.i, a.j} : Set _) ≠ {i} := by
    intro he
    have hi : a.i ∈ ({i} : Set _) := he ▸ Set.mem_insert ..
    have hj : a.j ∈ ({i} : Set _) := he ▸ Set.mem_insert_of_mem _ rfl
    simp only [Set.mem_singleton_iff] at hi hj
    exact a.ne (hi.trans hj.symm)
  rintro (i | a) (j | b) he
  · simpa [legs] using he
  · exact (ne _ _ he.symm).elim
  · exact (ne _ _ he).elim
  · simp only [legs] at he
    have hi : a.i ∈ ({b.i, b.j} : Set _) := he ▸ Set.mem_insert ..
    have hj : a.j ∈ ({b.i, b.j} : Set _) := he ▸ Set.mem_insert_of_mem _ rfl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    have ha := a.lt
    have hb := b.lt
    exact congrArg _ (PairIdx.ext (by omega) (by omega))

end OAI.NumberTheory.Langlands.HeckeLFunctions.Permission.Marker

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open HeckeLFunctions Permission Sites Context

variable {k : Type} [CommRing k]

namespace Marks

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {D E E' : Display k} (M : Marks X D) (N : Marks Y E) {U : Set X} {V : Set Y}

/-- Transport on nonnegative profiles with fixed designated support. -/
structure Transforms (f : DisplayMap E D) (φ : CcOn U →ₗ[ℝ] CcOn V) : Prop where
  mono : Monotone φ
  bulge (s) : ∃ t, ∀ p, 0 ≤ p → ccSupportOn p ≤ s → ccSupportOn (φ p) ≤ t ∧
    (M.ord (.bulge s.val p.val)).restrict f = N.ord (.bulge t.val (φ p).val)

lemma transforms_id :
    M.Transforms M (DisplayMap.id _) (LinearMap.id (M := CcOn U)) :=
  ⟨fun _ _ => id, fun s => ⟨s, fun _ _ hp => ⟨hp, rfl⟩⟩⟩

variable {M N} {f : DisplayMap E D} {φ φ' : CcOn U →ₗ[ℝ] CcOn V}

lemma Transforms.nonneg (h : M.Transforms N f φ) {p} (hp : 0 ≤ p) : 0 ≤ φ p :=
  (map_zero φ).symm.trans_le (h.mono hp)

lemma Transforms.comp {L : Marks Z E'} {W : Set Z} {g : DisplayMap E' E}
    {ψ : CcOn V →ₗ[ℝ] CcOn W} (h : M.Transforms N f φ) (h' : N.Transforms L g ψ) :
    M.Transforms L (g.comp f) (ψ.comp φ) where

  mono := h'.mono.comp h.mono
  bulge s := by
    obtain ⟨t, ht⟩ := h.bulge s
    obtain ⟨u, hu⟩ := h'.bulge t
    refine ⟨u, fun p hp hs => ?_⟩
    obtain ⟨hs', he⟩ := ht p hp hs
    obtain ⟨hs'', he'⟩ := hu _ (h.nonneg hp) hs'
    rw [← he] at he'
    exact ⟨hs'', he'⟩

lemma Transforms.unique (h : M.Transforms N f φ) (h' : M.Transforms N f φ')
    (hN : Function.Injective N.ord) : φ = φ' := by
  have he (p : CcOn U) (hp : 0 ≤ p) : φ p = φ' p := by
    obtain ⟨t, ht⟩ := h.bulge (ccSupportOn p)
    obtain ⟨u, hu⟩ := h'.bulge (ccSupportOn p)
    have hh := hN ((ht _ hp le_rfl).2.symm.trans (hu _ hp le_rfl).2)
    ext x
    have hp₁ : 0 ≤ (φ p).val := h.nonneg hp
    have hp₂ : 0 ≤ (φ' p).val := h'.nonneg hp
    rw [← Pattern.bulge_of_nonneg t.val hp₁, hh, Pattern.bulge_of_nonneg _ hp₂]
  refine LinearMap.ext fun p => ?_
  rw [← posPart_sub_negPart p, map_sub, map_sub, he _ (posPart_nonneg p),
    he _ (negPart_nonneg p)]

end Marks

namespace Sites.Frame

variable {Z Y : Type} [TopologicalSpace Z] [TopologicalSpace Y] [Group Z]
variable (F : Frame k Z) (sep : Bool)
variable (M : Marks Y (F.stage sep (free Z 1))) (N : Marks Z (F.stage sep (free Z 2)))
variable {P Q R : Permission Z}

omit [TopologicalSpace Z] in
lemma restrict_sub_comp {a b c} (I : (F.stage sep c).Eqn) (f : a ⟶ b) (g : b ⟶ c) :
    (I.restrict (F.sub sep g)).restrict (F.sub sep f) =
      I.restrict (F.sub sep (f ≫ g)) := by
  rw [sub_comp]
  rfl

omit [TopologicalSpace Z] in
lemma restrict_sub_injective {a b} (f : a ⟶ b) (g : b ⟶ a) (h : g ≫ f = 𝟙 b) :
    Function.Injective (fun I => Display.Eqn.restrict I (F.sub sep f)) := by
  intro I J he
  have := congrArg (fun K => Display.Eqn.restrict K (F.sub sep g)) he
  simp only [restrict_sub_comp, h, sub_id] at this
  exact this

lemma powerMarking_injective (hM : Function.Injective M.ord) (hN : Function.Injective N.ord)
    (i : P.Marker) :
    Function.Injective (F.powerMarking sep M N P i).ord := by
  cases i with
  | unary i =>
    refine (F.restrict_sub_injective sep (coord _ i).toOne
      (toFree fun _ => coord _ 0) ?_).comp hM
    refine Context.hom_ext (fun j => ?_)
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp

  | graph a =>
    refine (F.restrict_sub_injective sep (Context.pair (coord _ a.i) (coord _ a.j))
      (toFree fun i => coord _ (if i = a.i then 0 else 1)) ?_).comp hN
    refine Context.hom_ext (fun j => ?_)
    change Fin 2 at j
    fin_cases j <;> simp [a.ne.symm]

def CarriesOne (f : P ⟶ Q) (i : Q.Marker)
    (L : i.Part Y →ₗ[ℝ] P.Dvs Y) : Prop :=
  ∃ (j : P.Marker) (φ : i.Part Y →ₗ[ℝ] j.Part Y),
    (fun a => (f.sub.label a).leg) '' i.legs = j.legs ∧
    (F.powerMarking sep M N Q i).Transforms (F.powerMarking sep M N P j)
      (F.sub sep f.sub) φ ∧
    ∀ p, L p = j.incl Y (φ p)

def Carries (f : P ⟶ Q) (H : Q.Dvs Y →ₗ[ℝ] P.Dvs Y) : Prop :=
  ∀ i, F.CarriesOne sep M N f i (H.comp (i.incl Y))

lemma carries_id (P : Permission Z) : F.Carries sep M N (𝟙 P) LinearMap.id := by
  intro i
  refine ⟨i, LinearMap.id, Set.image_id _, ?_, fun _ => rfl⟩
  rw [id_sub, sub_id]
  exact Marks.transforms_id _

namespace Carries

variable {F sep M N} {f : P ⟶ Q} {H H' : Q.Dvs Y →ₗ[ℝ] P.Dvs Y}

lemma comp {g : Q ⟶ R} {K : R.Dvs Y →ₗ[ℝ] Q.Dvs Y}
    (h : F.Carries sep M N f H) (h' : F.Carries sep M N g K) :
    F.Carries sep M N (f ≫ g) (H.comp K) := by
  intro i
  obtain ⟨j, φ, hj, hφ, he⟩ := h' i
  obtain ⟨l, ψ, hl, hψ, he'⟩ := h j
  refine ⟨l, ψ.comp φ, ?_, ?_, ?_⟩
  · rw [← hl, ← hj, Set.image_image]
    rfl
  · rw [comp_sub, sub_comp]
    exact hφ.comp hψ
  · intro p
    simp only [LinearMap.comp_apply] at he he' ⊢
    rw [he, he']

lemma mono (h : F.Carries sep M N f H) : Monotone H := by
  intro p q hp
  rw [← Marker.sum_incl_proj p, ← Marker.sum_incl_proj q, map_sum, map_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  obtain ⟨j, φ, -, hφ, he⟩ := h i
  simp only [LinearMap.comp_apply] at he
  rw [he, he]
  exact j.incl_mono Y (hφ.mono (i.proj_mono Y hp))

lemma unique (h : F.Carries sep M N f H) (h' : F.Carries sep M N f H')
    (hM : Function.Injective M.ord) (hN : Function.Injective N.ord) : H = H' := by
  refine LinearMap.ext fun p => ?_
  rw [← Marker.sum_incl_proj p, map_sum, map_sum]

  refine Finset.sum_congr rfl (fun i _ => ?_)
  obtain ⟨j, φ, hj, hφ, he⟩ := h i
  obtain ⟨l, ψ, hl, hψ, he'⟩ := h' i
  obtain rfl : j = l := Marker.legs_injective (hj.symm.trans hl)
  simp only [LinearMap.comp_apply] at he he'
  rw [he, he', hφ.unique hψ (F.powerMarking_injective sep M N hM hN j)]

end Carries

lemma exists_carries {f : P ⟶ Q}
    (r : (i : Q.Marker) → (i.Part Y →ₗ[ℝ] P.Dvs Y) → Prop)
    (h : ∀ i, ∃ L, F.CarriesOne sep M N f i L ∧ r i L) :
    ∃ H, F.Carries sep M N f H ∧ ∀ i, r i (H.comp (i.incl Y)) := by
  choose L hL hr using h
  let H := ∑ i : Q.Marker, (L i).comp (i.proj Y)
  have he (i : Q.Marker) : H.comp (i.incl Y) = L i := by
    refine LinearMap.ext fun p => ?_
    simp only [H, LinearMap.comp_apply, LinearMap.sum_apply]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), Marker.proj_incl]
    intro j _ hne
    rw [Marker.proj_incl_of_ne hne, map_zero]
  exact ⟨H, fun i => he i ▸ hL i, fun i => he i ▸ hr i⟩

end Sites.Frame

end OAI.NumberTheory.Langlands.FundamentalCurve
