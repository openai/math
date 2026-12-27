module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft.Drops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.JetPack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft

open _root_.CategoryTheory CategoryTheory Log

variable {C : Context} {I J : Type} {b : Budget I} {s t : I → Set ℝ}
local notation "L" => C.R.W.plotAQ
local notation "M" => C.R.paletteAQ.live


variable {U : Nat.Primes → Type}
  [∀ p, AddCommGroup (U p)] [∀ p : Nat.Primes, Module ℚ_[p] (U p)]
variable {d : Nat.Primes → Log.Shape} (e : ∀ p, Module.Basis (d p) ℚ_[p] (U p))
variable {X Y Z : I → Raw C.R.W.AQ}

structure Pitch (C : Context) (U : Nat.Primes → Type)
    [∀ p, AddCommGroup (U p)] [∀ p : Nat.Primes, Module ℚ_[p] (U p)]
    (s : I → Set ℝ) (X Y : I → Raw C.R.W.AQ) where
  cols i (p : Nat.Primes) :
    Columns ℚ_[p] (U p) ((X i).toFinite p) ((Y i).toFinite p)
  over i p : (cols i p).Over (Plus C p (s i))


abbrev Wire (C : Context) := (Raw.unit C.R.A).rational

namespace Pitch

section

variable (A : Pitch C U s X Y)

abbrev high : Profile C d s where
  slot i := (Y i).shape × (X i).shape
  vec i a p k := ((A.cols i p).col (e p k)).matrix a.1 a.2
  over i _ p _ := (A.over i p).col _ _ _

abbrev low : Profile C d s where
  slot i := (X i).shape × (Y i).shape
  vec i a p k := ((A.cols i p).row ((e p).coord k)).matrix a.1 a.2
  over i _ p _ := (A.over i p).row _ _ _

end

def socket (A : Pitch C U s (fun _ => Wire C) Y)
    (β : b.Fits fun i => (Y i).shape) : Socket C d b s where
  row := A.low e
  col := A.high e
  size i := (Y i).shape
  fits := β
  entry _ j := ((), j)
  entry' _ j := (j, ())
  ortho i p k l := by
    change (((A.cols i p).col (e p l) ≫ (A.cols i p).row ((e p).coord k)).matrix _ _) = _
    rw [Columns.col_row]
    by_cases h : k = l
    · subst l; simp; exact map_one _
    · simp [h]


lemma mat_sum {R a : Type*} [Ring R] [Fintype a] {X Y : Raw R} (f : a → (X ⟶ Y)) :
    (∑ i, f i).matrix = ∑ i, (f i).matrix :=
  map_sum (AddMonoidHom.mk' Proj.Hom.matrix Proj.Hom.matrix_add) f _

variable (A : Pitch C U s X Y) (B : Pitch C U t X Z)

def Reads (i) (f : Y i ⟶ Z i) : Prop :=
  ∀ p u, (A.cols i p).col u ≫ f.toFinite p = (B.cols i p).col u

lemma cancel (i) (f : Y i ⟶ Z i) (g : Z i ⟶ Y i)
    (a : A.Reads B i f) (c : B.Reads A i g) : f ≫ g = 𝟙 _ := by
  apply arrow_ext (C := C) default
  let F := Raw.baseChange (C.R.af default)
  change F.map _ = F.map _
  rw [F.map_comp,F.map_id]
  apply (A.cols i default).col_ext
  intro u
  rw [Category.comp_id, ← Category.assoc]
  change (_ ≫ f.toFinite _) ≫ _ = _
  rw [a]
  exact c _ _

def Match (b : Budget I) (A : Pitch C U s X Y) (B : Pitch C U t X Z) : Prop :=
  ∃ f : ∀ i, Y i ≅ Z i,
    Sight C b (fun i => s i ∪ t i) (fun i => (f i).hom) ∧
    Sight C b (fun i => s i ∪ t i) (fun i => (f i).inv) ∧
    ∀ i, A.Reads B i (f i).hom


private lemma arrow (α : b.Fits fun i => (X i).shape) (β : b.Fits fun i => (Y i).shape)
    (γ : b.Fits fun i => (Z i).shape) (h : Laced b (B.high e) (A.low e)) :
    ∃ f, Sight C b (fun i => t i ∪ s i) f ∧ ∀ i, A.Reads B i (f i) := by
  let F i p := (A.cols i p).map (B.cols i p) LinearMap.id
  refine (drops_sight β γ F (s := fun i => t i ∪ s i) ?_).imp (fun f h =>
    ⟨h.1,fun i p v => by rw [h.2]; exact Columns.col_map ..⟩)
  intro J r z y
  let G (j) (x : (X (r j)).shape) (p) := ∑ k,
    (B.high e).vec (r j) (z j,x) p k * (A.low e).vec (r j) (x,y j) p k
  let r' (j : Σ j, (X (r j)).shape) := r j.1
  refine (Drops.sum (s := fun j => t (r j) ∪ s (r j)) (α.comp r) G
    (h r' (fun j => (z j.1,j.2)) (fun j => (j.2,y j.1)))).congr fun j p => ?_
  unfold G
  rw [Finset.sum_comm]
  symm
  rw [← Category.id_comp (F (r j) p), ← (A.cols (r j) p).total (e p),
    Preadditive.sum_comp, mat_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun _ _ => ?_
  unfold F
  rw [Category.assoc,Columns.col_map]
  rfl


lemma match_of_laced (α : b.Fits fun i => (X i).shape) (β : b.Fits fun i => (Y i).shape)
    (γ : b.Fits fun i => (Z i).shape) (h : Laced b (A.high e) (B.low e))
    (k : Laced b (B.high e) (A.low e)) : Match b A B := by
  obtain ⟨f,hf,rf⟩ := arrow e A B α β γ k
  obtain ⟨g,hg,rg⟩ := arrow e B A α γ β h
  have u : (fun i => s i ∪ t i) = (fun i => t i ∪ s i) :=
    funext fun _ => Set.union_comm ..
  rw [← u] at hf
  exact ⟨fun i => ⟨f i,g i,A.cancel B i _ _ (rf i) (rg i),B.cancel A i _ _ (rg i) (rf i)⟩,
    hf,hg,rf⟩

end Pitch

variable (V : Primary)

abbrev Ground (C : Context) {I : Type} (_ : I) := Wire C

abbrev loaded (P : I → Pool C) (i) := ((P i).N V).rational
abbrev cargo (P : I → Pool C) (i) := ((P i).D V).rational

abbrev N (P : I → Pool C) :
    Pitch C (fun p => Module.Dual ℚ_[p] (V.dR p)) (waters P) (Ground C) (loaded V P) where
  cols i := (P i).jetN V
  over i := (P i).jetN_over V

abbrev D (P : I → Pool C) :
    Pitch C (fun p => V.dR p) (waters P) (Ground C) (cargo V P) where
  cols i := (P i).jetD V
  over i := (P i).jetD_over V


abbrev Neg (s : I → Set ℝ) (X Y : I → Raw C.R.W.AQ) :=
  Pitch C (fun p => Module.Dual ℚ_[p] (V.dR p)) s X Y

theorem seen_N (P : I → Pool C) (l : b.Light) :
    Seen C b (waters P) (loaded V P) :=
  ((Pool.showsN C V).pull P (Pack.zero_le l) (fun _ => le_rfl)).map C.R.W.aAQHom
    (fun _ _ => C.R.aAQ_mem_aqSupport.mpr)

theorem seen_D (P : I → Pool C) (l : b.Light) :
    Seen C b (waters P) (cargo V P) :=
  ((Pool.showsD C V).pull P (Pack.zero_le l) (fun _ => le_rfl)).map C.R.W.aAQHom
    (fun _ _ => C.R.aAQ_mem_aqSupport.mpr)

abbrev Basis (d : Nat.Primes → Log.Shape) := ∀ p, Module.Basis (d p) ℚ_[p] (V.dR p)

variable {V} (e : Basis V d)

abbrev twin := fun p => (e p).dualBasis

/-- Negative-pitch coefficients can be paired with D,
recovering rational entries (both cap and cup). -/
def Towed (b : Budget I) (A : Neg V s X Y) : Prop :=
  ∀ (P : I → Pool C), (∀ i, Disjoint (s i) (P i).supp) →
    ∀ {d} (e : Basis V d),
      Laced b (A.low (twin e)) ((D V P).low e) ∧
      Laced b (A.high (twin e)) ((D V P).high e)


namespace Towed

variable {W : I → Raw C.R.W.AQ} {A : Neg V s X Y} {B : Neg V t W Z}
variable (hs : ∀ i, (s i).Countable) (ht : ∀ i, (t i).Countable) (l : b.Light)
include hs ht l

lemma cross (h : Towed b A) (k : Towed b B) (hd : ∀ i, Disjoint (s i) (t i)) :
    Laced b (A.high (twin e)) (B.low (twin e)) := by
  refine Laced.symm (Laced.snake ht hs ?_) (fun i => (hd i).symm)
  intro P a c
  exact ⟨(D V P).socket e (seen_D V P l).fits,
    (k P a e).1, Laced.symm (h P c e).2 c⟩

lemma bridge (h : Towed b A) (k : Towed b B) (ready : ∀ P : I → Pool C, Towed b (N V P)) :
    Laced b (A.high (twin e)) (B.low (twin e)) := by
  apply Laced.snake hs ht
  intro P a c
  have hp : ∀ i, (waters P i).Countable := fun i => (P i).countable_supp
  exact ⟨(N V P).socket (twin e) (seen_N V P l).fits,
    cross e hs hp l h (ready P) a, cross e hp ht l (ready P) k (fun i => (c i).symm)⟩

end Towed


abbrev dims (V : Primary) (p : Nat.Primes) :=
  Log.Shape.mk (Fin (Module.finrank ℚ_[p] (V.dR p)))

abbrev canon (V : Primary) : Basis V (dims V) :=
  fun p => Module.finBasis ℚ_[p] _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft
