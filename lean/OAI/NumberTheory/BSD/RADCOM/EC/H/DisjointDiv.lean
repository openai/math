module

public import OAI.NumberTheory.BSD.RADCOM.EC.H.Boundary
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Bpf

/-! Disjoint unions in `DivisorFamily`. -/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG.Space

open CategoryTheory

variable {A : Type} [CommRing A] {X : Space A} {ι : Type} {Y : ι → Space A}

/-- A divisor family universally, i.e. after any base change. -/
def UniversalDiv (s : X.Fn) (u : ∀ i, Y i ⟶ X) : Prop :=
  ∀ {R} [CommRing R] (φ : A →+* R),
    DivisorFamily (X.extend φ s) (fun i => (u i).base φ)

namespace DivisorFamily

variable [Fintype ι] {s : ι → X.Fn} {u : ∀ i, Y i ⟶ X}
variable (hp : Pairwise (fun i j => Bpf (s i) (s j)))

private lemma eval_mul_erase [DecidableEq ι] (s : ι → X.Fn)
    {R} (x : X R) (i : ι) :
    (∏ j, s j) x = s i x * (∏ j ∈ Finset.univ.erase i, s j x) :=
  (map_prod (Fn.eval x) _ _).trans
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

include hp

omit [Fintype ι] in
private lemma unit_others {R} (x : X R) {i j : ι} (h : ¬ IsUnit (s i x))
    (hne : j ≠ i) : IsUnit (s j x) :=
  (hp hne x).resolve_right h

omit hp in
private lemma unit_all {R} (x : X R) (h : ∀ i, IsUnit (s i x)) : IsUnit ((∏ i, s i) x) := by
  change IsUnit (Fn.eval x (∏ i, s i))
  rw [map_prod]
  exact Finset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one (fun i _ => h i)

private lemma unit_erase [DecidableEq ι] {R} (x : X R) {i} (h : ¬ IsUnit (s i x)) :
    IsUnit (∏ j ∈ Finset.univ.erase i, s j x) :=
  Finset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one
    (fun _ hj => unit_others hp x h (Finset.mem_erase.mp hj).1)

lemma prod_zero_iff {R} (x : X R) :
    (∏ i, s i) x = 0 ↔ ∃ i, s i x = 0 := by
  classical
  constructor
  · intro e
    by_cases h : ∀ i, IsUnit (s i x)
    · exact ((unit_all x h).ne_zero e).elim
    push Not at h
    obtain ⟨i,hi⟩ := h
    rw [eval_mul_erase s x i, (unit_erase hp x hi).mul_left_eq_zero] at e
    exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    rw [eval_mul_erase s x i, e, zero_mul]

variable {L : ι → Line X}

lemma cartier_prod (hm : ∀ i, s i ∈ (L i).sects) (hc : ∀ i, X.Cartier (s i)) :
    X.Cartier (∏ i, s i) := by
  classical
  intro R x
  by_cases h : ∀ i, IsUnit (s i x)
  · exact ⟨R,x,.id _ _,⟨fun _ => id⟩, mapOne_id x, (unit_all x h).isRegular⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨S,y,f,hf,rfl,hy⟩ := hc i x
  have hi' : ¬ IsUnit (s i y) :=
    fun e => hi ((((L i).basic_D (hm i)).mapOne_iff f y).mpr e)
  refine ⟨S,y,f,hf,rfl,?_⟩
  rw [eval_mul_erase s y i]
  exact hy.mul (unit_erase hp y hi').isRegular

lemma prod (hm : ∀ i, s i ∈ (L i).sects) (h : ∀ i, Divisor (s i) (u i)) :
    DivisorFamily (∏ i, s i) u where
  finite := inferInstance
  cartier := cartier_prod hp hm (fun i => (h i).cartier)
  image x := (prod_zero_iff hp x).trans (exists_congr fun i => (h i).image x)
  injective R := by
    rintro ⟨i,y⟩ ⟨j,z⟩ e
    dsimp only at e
    rcases eq_or_ne i j with rfl | hn
    · rw [(h i).injective R e]
    rcases hp hn (u i y) with k | k
    · exact (k.ne_zero (((h i).image _).mpr ⟨_,rfl⟩)).elim
    · exact (k.ne_zero (((h j).image _).mpr ⟨_,e.symm⟩)).elim

lemma universal_prod (hm : ∀ i, s i ∈ (L i).sects)
    (h : ∀ {R} [CommRing R] (φ : A →+* R) i, Divisor (X.extend φ (s i)) ((u i).base φ)) :
    UniversalDiv (∏ i, s i) u := by
  intro R _ φ
  rw [map_prod]
  exact prod (fun _ _ e => (hp e).extend φ) (fun i => Line.extend_mem _ φ (hm i)) (h φ)

end DivisorFamily
end OAI.NumberTheory.BSD.RADCOM.AG.Space
