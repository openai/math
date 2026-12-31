module

public import OAI.NumberTheory.Langlands.AG.Grass.Kernel

/-!
# A bundle sliced into lines
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory

variable {k : Type} [CommRing k] {X Y : Space k}
  {A B : CommAlgCat.{0} k} {M : QC X} {ι : Type} [Fintype ι] {r : ℕ}

/-- A decomposition of a bundle into lines. -/
structure Slices (M : QC X) (ι : Type) where
  line : ι → QC X
  rank : ∀ i, (line i).HasRank 1
  proj : ∀ i, M ⟶ line i
  bijective {A : CommAlgCat.{0} k} (x : X A) : Function.Bijective (fun v i => (proj i).app x v)

abbrev Pieces (ι : Type) (r : ℕ) := {I : Finset ι // I.card = r}

private lemma family {R : Type} [CommRing R] (L : ι → Type)
    [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]
    (h : ∀ i, HasRank R (L i) 1) : HasRank R (∀ i, L i) (Fintype.card ι) := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      subst n
      simpa using (HasRank.pi R ι).equiv (LinearEquiv.ofSubsingleton _ (∀ i, L i))
    | inr hi =>
      obtain ⟨i⟩ := hi
      have hn' : n = 1 + Fintype.card {j // j ≠ i} := by
        rw [← hn]
        have : Nonempty ι := ⟨i⟩
        have := Fintype.card_pos (α := ι)
        simp
        omega
      have lt : Fintype.card {j // j ≠ i} < n := by omega
      rw [hn']
      refine (h i).of_exact (ih _ lt _ (fun j => h j.1) rfl) (i := LinearMap.single R L i)
        (q := LinearMap.pi (fun j => LinearMap.proj j.1)) ?_ ?_ ?_
      · intro v
        constructor
        · intro e
          refine ⟨v i, funext fun j => ?_⟩
          by_cases u : j = i
          · subst j; simp
          · exact (Pi.single_eq_of_ne u _).trans (congrFun e ⟨j,u⟩).symm
        · rintro ⟨w,rfl⟩
          exact funext fun j => Pi.single_eq_of_ne j.2 _
      · exact fun a b e => by simpa using congrFun e i
      · exact fun f => ⟨fun j => if u : j ≠ i then f ⟨j,u⟩ else 0,
          funext fun j => dite_eq_left j.2⟩

/-- Quotient points in a fiber of fixed rank form an antichain. -/
lemma grass_eq {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]
    {x y : QuotientPoint R N r} (h : x.kernel ≤ y.kernel) : x = y := by
  have inj := x.hasRank.injective_of_surjective y.hasRank (Submodule.factor_surjective h)
  refine QuotientPoint.ext (h.antisymm fun v hv => ?_)
  rw [← x.kernel.ker_mkQ, LinearMap.mem_ker]
  apply inj
  rw [map_zero]
  change y.kernel.mkQ v = 0
  rwa [← LinearMap.mem_ker, Submodule.ker_mkQ]

namespace Slices

variable (s : Slices M ι)

include s in
lemma hasRank : M.HasRank (Fintype.card ι) :=
  fun _ x => (family _ (fun i => s.rank i x)).equiv
    (LinearEquiv.ofBijective (LinearMap.pi (fun i => (s.proj i).appL x)) (s.bijective x)).symm

def pull (f : Y ⟶ X) : Slices ((QC.pull f).obj M) ι where
  line i := (QC.pull f).obj (s.line i)
  rank i := (s.rank i).pull f
  proj i := (QC.pull f).map (s.proj i)
  bijective _ := s.bijective _

def subset (I : Finset ι) (x : X A) : M.obj x →ₗ[A] (∀ i : I, (s.line i).obj x) :=
  LinearMap.pi (fun i => (s.proj i).appL x)

omit [Fintype ι]
lemma subset_surj (I : Finset ι) (x : X A) : Function.Surjective (s.subset I x) := by
  classical
  intro f
  obtain ⟨v,h⟩ := (s.bijective x).2 (fun i => if t : i ∈ I then f ⟨i,t⟩ else 0)
  exact ⟨v,funext fun i => (congrFun h i).trans (dite_eq_left i.2)⟩

def pt (I : Pieces ι r) (x : X A) : QuotientPoint A (M.obj x) r where
  kernel := LinearMap.ker (s.subset I.1 x)
  hasRank := by
    have h := family _ (fun i : I.1 => s.rank i x)
    rw [Fintype.card_coe, I.2] at h
    exact h.equiv ((s.subset I.1 x).quotKerEquivOfSurjective (s.subset_surj I.1 x)).symm

lemma mem_pt (I : Pieces ι r) (x : X A) (v) :
    v ∈ (s.pt I x).kernel ↔ ∀ i ∈ I.1, (s.proj i).app x v = 0 := by
  change s.subset I.1 x v = 0 ↔ _
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h => funext fun i => h _ i.2⟩

/-- A split section of a Grassmannian. -/
def grass (I : Pieces ι r) : X ⟶ Grass M r where
  app x := ⟨x,s.pt I x⟩
  naturality φ x := by
    symm
    refine Grass.map_eq_iff.mpr ⟨rfl,grass_eq (spanMap_le.mpr ?_)⟩
    intro v h
    exact (s.mem_pt ..).mpr (fun i hi => by simp [(s.mem_pt ..).mp h i hi])

lemma grass_π (I : Pieces ι r) : s.grass I ≫ Grass.π M r = 𝟙 _ := rfl

variable (I : Pieces ι r)

/-- Slices of the quotient on a split section. -/
def out : Slices ((QC.pull (s.grass I)).obj (Grass.Q M r)) I.1 where
  line i := s.line i
  rank i := s.rank i
  proj i := QC.Hom.mk' (fun x => (s.pt I x).kernel.liftQ ((s.proj i).appL x)
      (fun _ h => (s.mem_pt ..).mp h i i.2)) (by
    intro A B x y φ h u
    obtain ⟨v,rfl⟩ := (s.pt I x).kernel.mkQ_surjective u
    exact (s.proj i).naturality φ h v)
  bijective x := by
    let e := (s.subset I.1 x).quotKerEquivOfSurjective (s.subset_surj I.1 x)
    refine (show (fun u i => _) = (⇑e) from ?_) ▸ ?_
    · funext u i
      obtain ⟨v,rfl⟩ := (s.pt I x).kernel.mkQ_surjective u
      rfl
    · exact e.bijective

lemma out_proj (i : I.1) (x : X A) (v : M.obj x) :
    ((s.out I).proj i).app x ((s.pt I x).kernel.mkQ v) = (s.proj i).app x v := rfl

/-- Slices of the kernel on a split section. -/
def rest : Slices ((QC.pull (s.grass I)).obj (Grass.K M r)) {i // i ∉ I.1} where
  line i := s.line i
  rank i := s.rank i
  proj i := (QC.pull (s.grass I)).map (Grass.ι M r) ≫ s.proj i
  bijective x := by
    classical
    constructor
    · intro a b h
      refine Subtype.ext ((s.bijective x).1 (funext fun i => ?_))
      by_cases t : i ∈ I.1
      · exact ((s.mem_pt ..).mp a.2 i t).trans ((s.mem_pt ..).mp b.2 i t).symm
      · exact congrFun h ⟨i,t⟩
    · intro f
      obtain ⟨v,h⟩ := (s.bijective x).2 (fun i => if t : i ∉ I.1 then f ⟨i,t⟩ else 0)
      exact ⟨⟨v,(s.mem_pt ..).mpr (fun i t => (congrFun h i).trans (dite_eq_right (not_not_intro t)))⟩,
        funext fun i => (congrFun h i).trans (dite_eq_left i.2)⟩

lemma rest_proj (i : {i // i ∉ I.1}) (x : X A) (v) :
    ((s.rest I).proj i).app x v = (s.proj i).app x v.1 := rfl

end Slices

end OAI.NumberTheory.Langlands.AG
