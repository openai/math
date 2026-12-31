module

public import OAI.NumberTheory.Langlands.AG.Higher.Shapes
public import OAI.NumberTheory.Langlands.AG.Higher.Hat

/-! # Splash lemma: moving in affine space relative to all faces -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher
open _root_.CategoryTheory Space

open _root_.Topology TopologicalSpace Filter
open scoped RatTopology
open simplex

variable {k : Type} [Field k] {n : ℕ} {ι : Type} {X Y E : Space k}

abbrev post (X : Space k) {Y Z : Space k} (g : Y ⟶ Z) :
    X ×ₛ Y ⟶ X ×ₛ Z := prod.map (𝟙 _) g

lemma thin_union {ι : Type*} [Finite ι] [BM (Space k)] [PlotAPI k] [Good X]
    {s : ι → Set X.BasePts} {d} (h : ∀ i, Thin (s i) d) :
    Thin (⋃ i, s i) d := by
  classical
  suffices ∀ t : Finset ι, Thin (⋃ i ∈ t, s i) d by
    let fi := Fintype.ofFinite ι; simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (h _).union ih

set_option backward.isDefEq.respectTransparency.types false in
/-- Add a splash of affine space on the simplex interior. -/
def spurt (g : Sig (plane k ι) n) :
    plane k ι ×ₛ simplex k n ⟶ plane k ι where
  app x i := g.app x.2 i + (∏ j, x.2.val j) * x.1 i
  naturality a x := by
    ext; simp [Hom.naturality]

def heart (k : Type) [Field k] (n : ℕ) : Set (simplex k n).BasePts :=
  {x | ∀ j, x.val j ≠ 0}

/-- A family fixing a rim and wiggling the interior. -/
structure Splash (f : Fin (n+1) → Sig E n) (ι : Type) where
  functor : plane k ι ×ₛ simplex k (n+1) ⟶ E
  edge (j : Fin (n+1)) :
    post _ (facet j) ≫ functor = prod.snd ≫ f j
  free (x) (hx : x ∈ heart k (n+1)) :
    Function.Injective (fun a => functor.app (a,x))

variable {f : Fin (n+1) → Sig E n}

lemma Rim.splash (h : Rim f) (e : E ≅ plane k ι) : Nonempty (Splash f ι) := by
  obtain ⟨g,hg⟩ := (h.map e.hom).extend_plane
  refine ⟨spurt g ≫ e.inv, fun j => ?_, fun x hx => ?_⟩
  · rw [← Category.assoc]
    have : post _ (facet j) ≫ spurt g = prod.snd ≫ facet j ≫ g := by
      apply Space.hom_ext
      rintro A ⟨a,x⟩
      ext i
      change _ + (∏ l, ((facet j).app x).val l) * _ = _
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (zero_facet j x),zero_mul, add_zero]
      rfl
    rw [this,hg]; simp
  · intro a b hab
    have q := (move e.symm).injective hab
    ext i
    have c : ∏ j, x.val j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => hx _
    exact mul_left_cancel₀ c (add_left_cancel (congrFun q i))

namespace Splash

variable (σ : Splash f ι)

def fill (a : (plane k ι).BasePts) : Sig E (n+1) :=
  prod.lift (baseConst _ a) (𝟙 _) ≫ σ.functor

lemma fill_edge (a : (plane k ι).BasePts) (j) : facet j ≫ σ.fill a = f j := by
  have := congrArg (prod.lift (baseConst _ a) (𝟙 _) ≫ ·) (σ.edge j)
  exact this

lemma fill_app (a : (plane k ι).BasePts) (x : (simplex k (n+1)).BasePts) :
    (σ.fill a).app x = σ.functor.app (a,x) := by simp [fill]

end Splash

variable [BM (Space k)] [PlotAPI k] [ChowModelAPI k] [Shapes k]

lemma c_heart : IsConstructible (heart k (n+1)) := by
  have : heart k (n+1) =
      (⋃ j, Set.range ((facet j).app : (simplex k n).BasePts → _))ᶜ := by
    ext x; simp only [Set.mem_compl_iff,Set.mem_iUnion, not_exists]
    constructor
    · rintro h j ⟨y,rfl⟩; exact h j (zero_facet j y)
    · intro h j e; exact h j (relift_facet j e)
  rw [this]; exact (.compl (.iUnion (fun j => c_range (facet j))))

variable [Good X] [Good E] [Finite ι]

theorem Splash.interior (σ : Splash f ι) {s : Set (X ×ₛ E).BasePts}
    (c : IsConstructible s) {d : ℤ} (h : Thin s (d+Nat.card ι)) :
    ∀ᶠ a in wide Set.univ,
      Thin ((post X (σ.fill a)).app ⁻¹' s ∩ prod.snd.app ⁻¹' heart k (n+1)) (d+n) := by
  let b : plane k ι ×ₛ (X ×ₛ simplex k (n+1)) ⟶ (X ×ₛ E) ×ₛ simplex k (n+1) :=
    prod.lift (prod.lift (prod.snd ≫ prod.fst)
      (prod.lift prod.fst (prod.snd ≫ prod.snd) ≫ σ.functor)) (prod.snd ≫ prod.snd)
  let t := cross s (heart k (n+1))
  let u := b.app ⁻¹' t
  have cu := c_pre b (c_cross c c_heart)
  have hu : Thin u (d+n+Nat.card ι) := by
    have e : Set.InjOn b.app u := by
      rintro ⟨a,x,z⟩ ha ⟨a',x',z'⟩ - he
      obtain rfl : z = z' := congrArg Prod.snd he
      obtain rfl : x = x' := congrArg (fun y => y.1.1) he
      obtain rfl : a = a' := σ.free z ha.2 (congrArg (fun y => y.1.2) he)
      rfl
    rw [Thin, ← wt_inj b cu e, add_right_comm]
    exact (h.cross (simplex_body k n).eq.le).sub
      (by rintro _ ⟨x,hx,rfl⟩; exact ⟨hx.1,trivial⟩)
  refine (wide_fiber prod.fst cu hu (plane_body k ι).eq.ge).mono fun a ha => ?_
  rw [Thin, wt_part cu] at ha
  refine Thin.sub ha ?_
  rintro ⟨x,z⟩ ⟨g,hz⟩
  change (x,(σ.fill a).app z) ∈ s at g
  rw [σ.fill_app] at g
  exact ⟨g,hz⟩

/-- Generic movement from compatible faces: expected dimension.

The boundary hypothesis deliberately lax (allow *same* bound d+n not d+n-1),
to allow a strict upper bound variant when boundary wasn't strict. -/
theorem Splash.moves (σ : Splash f ι) {s : Set (X ×ₛ E).BasePts}
    (c : IsConstructible s) {d : ℤ} (h : Thin s (d+Nat.card ι))
    (hb : ∀ j, Thin ((post X (f j)).app ⁻¹' s) (d+n)) :
    ∀ᶠ a in wide Set.univ, Thin ((post X (σ.fill a)).app ⁻¹' s) (d+n) := by
  refine (σ.interior c h).mono fun a ha => ?_
  apply (ha.union (thin_union (fun j => (hb j).image (post X (facet j))))).sub
  rintro ⟨x,z⟩ hx
  by_cases e : ∀ j, z.val j ≠ 0
  · exact .inl ⟨hx,e⟩
  push Not at e
  obtain ⟨j,q⟩ := e
  obtain ⟨y,rfl⟩ := relift_facet _ q
  right
  refine Set.mem_iUnion.mpr ⟨j,(x,y), ?_,rfl⟩
  rw [← σ.fill_edge a]
  exact hx
