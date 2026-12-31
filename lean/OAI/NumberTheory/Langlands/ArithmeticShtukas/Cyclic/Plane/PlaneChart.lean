module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Plane
public import OAI.NumberTheory.Langlands.GrassChart

/-!
# Grassmannian charts of coordinate planes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Plane

open _root_.CategoryTheory AG Space Grass

variable {n r : ℕ} {k : Type} [CommRing k]
    {A B : CommAlgCat.{0} k}
    {R S : Type} [CommRing R] [CommRing S]

abbrev Pivot (n r : ℕ) := Fin r ↪ Fin n
abbrev Coords (e : Pivot n r) := Chart.indices e

abbrev Grassmann (k : Type) [CommRing k] (n r : ℕ) := Chart.G (pt k) (Fin n) r

def ofGrass : Grassmann k n r A ≃ Plane n r A where
  toFun x := equivQP (Finsupp.linearEquivFunOnFinite A A (Fin n)) x.pt
  invFun x := ⟨⟨⟩, (equivQP (Finsupp.linearEquivFunOnFinite A A (Fin n))).symm x⟩
  left_inv x :=
    congrArg (fun P : QuotientPoint A (Fin n →₀ A) r =>
      (⟨x.base,P⟩ : Grassmann k n r A))
      ((equivQP (Finsupp.linearEquivFunOnFinite A A (Fin n))).symm_apply_apply x.pt)
  right_inv _ := (equivQP (Finsupp.linearEquivFunOnFinite A A (Fin n))).apply_symm_apply _

lemma ofGrass_map (f : A ⟶ B) (x : Grassmann k n r A) :
    ofGrass ((Grassmann k n r).map f x) = base f.hom.toRingHom (ofGrass x) :=
  equivQP_commute (Finsupp.linearEquivFunOnFinite A A (Fin n))
    (Finsupp.linearEquivFunOnFinite B B (Fin n))
    isBC_finsuppOver (isBC n f.hom.toRingHom) (fun _ => rfl) x.pt

variable (e : Pivot n r)

def chart (x : Coords e → R) : Plane n r R :=
  (ofGrass (A := .of ℤ R)) ((Chart.map (pt ℤ) e).app (⟨⟩,x))

private def columns (x : Coords e → A) (j : Fin n) : Fin r →₀ A :=
  (Chart.col (pt k) e j).eval (⟨⟩,x)

private lemma columns_eq (x : Coords e → A) :
    columns (A := A) e x = columns (A := .of ℤ A) e x := by
  funext j
  unfold columns Chart.col
  split <;> rfl

private lemma kernel_eq (x : Coords e → A) :
    ((Chart.map (pt k) e).app (⟨⟩,x) : Grassmann k n r A).pt.kernel =
      LinearMap.ker (Finsupp.basisSingleOne.constr A (columns (A := A) e x)) := rfl

lemma ofGrass_chart (x : Coords e → A) :
    ofGrass (A := A) ((Chart.map (pt k) e).app (⟨⟩,x)) = chart e x := by
  let B := CommAlgCat.of ℤ A
  let q : Grassmann k n r A := (Chart.map (pt k) e).app (⟨⟩,x)
  let q' : Grassmann ℤ n r B := (Chart.map (pt ℤ) e).app (⟨⟩,x)
  have h : (q.pt : QuotientPoint A (Fin n →₀ A) r) = q'.pt :=
    QuotientPoint.ext <| (kernel_eq e x).trans <|
      (congrArg (fun c : Fin n → Fin r →₀ A =>
        LinearMap.ker (Finsupp.basisSingleOne.constr A c))
          (columns_eq e x)).trans (kernel_eq (A := B) e x).symm
  exact congrArg (equivQP (Finsupp.linearEquivFunOnFinite A A (Fin n))) h

lemma base_chart (f : R →+* S) (x : Coords e → R) :
    base f (chart e x) = chart e (fun i => f (x i)) := by
  let g : CommAlgCat.of ℤ R ⟶ CommAlgCat.of ℤ S := CommAlgCat.ofHom f.toIntAlgHom
  exact (ofGrass_map g ((Chart.map (pt ℤ) e).app (⟨⟩,x))).symm.trans
    (congrArg ofGrass ((Chart.map (pt ℤ) e).naturality g (⟨⟩,x)).symm)

lemma chart_injective : Function.Injective (chart (R := R) e) :=
  fun _ _ h => congrArg (fun z : Chart.affine (pt ℤ) e (.of ℤ R) => z.2)
    (Chart.inj (pt ℤ) e ((ofGrass (A := .of ℤ R)).injective h))

def chartOpen (e : Pivot n r) : Set (Grassmann k n r).Pt :=
  Set.range (ptMap (Chart.map (pt k) e))

lemma isOpen_chartOpen : IsOpen (chartOpen (k := k) e) :=
  (Grass.Chart.openImm _ e).isOpen

lemma mem_chart (x : Grassmann k n r A) :
    ofGrass x ∈ Set.range (chart e) ↔ ∀ q, point x q ∈ chartOpen e := by
  constructor
  · rintro ⟨c,h⟩ q
    have hx := (ofGrass (A := A)).injective ((ofGrass_chart (A := A) e c).trans h)
    subst x
    exact ⟨_, ptMap_point _ _ q⟩
  · intro h
    obtain ⟨z,rfl⟩ := (Grass.Chart.openImm _ e).exists_lift_point x h
    exact ⟨z.2, (ofGrass_chart e z.2).symm⟩

variable {K L : Type} [Field K] [Field L]

lemma chart_cover (x : Plane n r K) :
    ∃ e, x ∈ Set.range (chart e) := by
  obtain ⟨y,rfl⟩ := (ofGrass (A := .of ℤ K)).surjective x
  obtain ⟨e,he⟩ := Grass.Chart.cover _ (point y (default : PrimeSpectrum K))
  refine ⟨e,(mem_chart e y).mpr fun q => ?_⟩
  rw [show q = (default : PrimeSpectrum K) from @Subsingleton.elim (PrimeSpectrum K) _ _ _]
  exact he

private lemma mem_chart_of_base (f : K →+* L) (x : Plane n r K)
    (h : base f x ∈ Set.range (chart e)) : x ∈ Set.range (chart e) := by
  let g : CommAlgCat.of ℤ K ⟶ CommAlgCat.of ℤ L := CommAlgCat.ofHom f.toIntAlgHom
  obtain ⟨y,rfl⟩ := (ofGrass (A := .of ℤ K)).surjective x
  have hy : ofGrass ((Grassmann ℤ n r).map g y) ∈ Set.range (chart e) := by
    rw [ofGrass_map]; exact h
  have hz := (mem_chart _ _).mp hy (default : PrimeSpectrum L)
  rw [point_map] at hz
  refine (mem_chart e y).mpr fun q => ?_
  exact (congrArg (fun p : PrimeSpectrum K => point y p ∈ chartOpen e)
    (Subsingleton.elim _ q)).mp hz

lemma base_injective (f : K →+* L) : Function.Injective (base (n := n) (r := r) f) := by
  intro x y h
  obtain ⟨e,a,rfl⟩ := chart_cover x
  rw [base_chart] at h
  obtain ⟨b,rfl⟩ := mem_chart_of_base e f y ⟨_,h⟩
  rw [base_chart] at h
  exact congrArg _ (funext fun i => f.injective (congrFun (chart_injective e h) i))

lemma descends (f : K →+* L) (σ : L →+* L)
    (h : ∀ y, σ y = y → y ∈ Set.range f)
    {x : Plane n r L} (hx : base σ x = x) : x ∈ Set.range (base f) := by
  obtain ⟨e,a,rfl⟩ := chart_cover x
  rw [base_chart] at hx
  choose b hb using fun i => h _ (congrFun (chart_injective e hx) i)
  exact ⟨chart e b,(base_chart ..).trans (congrArg _ (funext hb))⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Plane
