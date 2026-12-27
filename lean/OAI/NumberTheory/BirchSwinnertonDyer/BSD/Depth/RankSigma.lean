module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
namespace BSD.Depth

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C] [RankCat C]
    {T : TameSys C} [T.Law] {r : Regime}


/-! ## Sum operations in arithmetic depth systems -/

section
variable {I N : Type} [Finite N] {J : N → Type} {u : I → ℝ} {l : I → Label}
    {X Y : I → DSeq C} {f : ∀ i, Mat (X i) (Y i)}

theorem finite_cover (P : ∀ {K : Type}, (K → I) → Prop)
    (pull : ∀ {K L : Type} {a : K → I}, P a → ∀ j : L → K, P (a ∘ j))
    (empty : ∀ {K : Type} [IsEmpty K] {a : K → I}, P a)
    (glue : ∀ {K : Type} {a : K → I} (p : K → Prop),
      P (a ∘ (Subtype.val : {k // p k} → _)) →
      P (a ∘ (Subtype.val : {k // ¬p k} → _)) → P a)
    (e : ∀ i, J i → I) (h : ∀ i, P (e i))
    (cover : ∀ k, ∃ i, k ∈ Set.range (e i)) : P id := by
  classical
  let := Fintype.ofFinite N
  suffices ∀ (s : Finset N) {K : Type} (a : K → I),
      (∀ k, ∃ i ∈ s, a k ∈ Set.range (e i)) → P a by
    apply this Finset.univ; simpa
  intro s
  induction s using Finset.induction with
  | empty =>
    intro K _ H
    have : IsEmpty K := ⟨fun k => by simpa using H k⟩
    exact empty
  | insert i s _ ih =>
    intro K a H
    let p := fun k => a k ∈ Set.range (e i)
    apply glue p
    · choose f hf using fun k : {k // p k} => show ∃ _, _ from k.property
      exact (show e i ∘ f = a ∘ Subtype.val from funext hf) ▸ pull (h i) f
    · apply ih
      intro k
      obtain ⟨j,hj,e⟩ := H k
      rcases Finset.mem_insert.mp hj with rfl|m
      · exact (k.property e).elim
      · exact ⟨_,m,e⟩

omit [RankCat C] in
theorem RTame.empty [IsEmpty I] : RTame T u X where
  format := ⟨0, fun p => isEmptyElim p.1⟩
  obj := by
    have : IsEmpty (Σ i, (X i).ι) := ⟨fun p => isEmptyElim p.1⟩
    exact .empty

omit [RankCat C] in
theorem RTame.cover (e : ∀ i, J i → I)
    (h : ∀ i, RTame T (fun k => u (e i k)) (fun k => X (e i k)))
    (cover : ∀ k, ∃ i, k ∈ Set.range (e i)) : RTame T u X :=
  finite_cover (fun a => RTame T (u ∘ a) (X ∘ a))
    (fun g => g.reindex) .empty (fun p g k => by apply RTame.glue p; exact g; exact k) e h cover

theorem RWt.empty [IsEmpty I] : RWt T r u l f :=
  (zero (T:=T) (X:=X) (Y:=Y) .empty .empty).congr (fun i => isEmptyElim i)

theorem RWt.cover (e : ∀ i, J i → I)
    (h : ∀ i, RWt T r (fun k => u (e i k)) (fun k => l (e i k)) (fun k => f (e i k)))
    (cover : ∀ k, ∃ i, k ∈ Set.range (e i)) : RWt T r u l f :=
  finite_cover (fun a => RWt T r (u ∘ a) (l ∘ a) (fun i => f (a i)))
    (fun g => g.reindex) .empty (fun p g k => by apply RWt.glue p; exact g; exact k) e h cover

omit [RankCat C] in
theorem RTame.finite [Finite I] (h : ∀ i, RSeq T (X i)) : RTame T u X :=
  cover (fun i (_ : Unit) => i) (fun i => (h i).const _) (fun _ => ⟨_,(),rfl⟩)

theorem RWt.finite [Finite I] (h : ∀ i, RBound T r (l i) (f i)) :
    RWt T r u l f :=
  cover (fun i (_ : Unit) => i) (fun i => (h i).const _) (fun _ => ⟨_,(),rfl⟩)

theorem IsRMap.finite [Finite I] (h : ∀ i, IsRMap T r (f i)) (u : I → ℝ) :
    ∃ l, RWt T r u (fun _ => l) f := by
  choose m g using h
  obtain ⟨l,b⟩ := (Set.finite_range m).bddAbove
  exact ⟨l,RWt.finite fun i => (g i).weaken fun _ => b ⟨i,rfl⟩⟩

theorem RWt.of_entries (hx : RTame T u X) (hy : RTame T u Y)
    {K : Type} (e : K → MEntry X Y)
    (cover : ∀ i y x, f i y x ≠ 0 → (⟨i,x,y⟩ : MEntry X Y) ∈ Set.range e)
    (h : T.GoodMap (fun k => (e k).rparam u r)
      (fun k => f (e k).i (e k).y (e k).x))
    (g : Charged (fun k => (e k).param u)
      (fun k => (l (e k).i).phi (e k).dx (e k).dy)
      (fun k => f (e k).i (e k).y (e k).x)) :
    RWt T r u l f := by
  let p (a : MEntry X Y) := f a.i a.y a.x = 0
  choose j hj using fun a : {a // ¬ p a} => cover _ _ _ a.property
  have ev : e ∘ j = Subtype.val := funext hj
  refine ⟨hx,hy,.glue p ?_ ?_,.glue p ?_ ?_⟩
  · exact TameSys.Law.zero.congr fun a => a.property.symm
  · rw [← ev]; exact h.reindex j
  · simp only [show ∀ a : {a // p a}, f a.val.i a.val.y a.val.x = 0 from fun a => a.property]
    exact .zero
  · rw [← ev]; exact g.reindex j

namespace RWt
variable {M : I → Type} [∀ i, Finite (M i)] {U V : ∀ i, M i → DSeq C}

theorem level (hx : RTame T u X) (hy : RTame T u Y)
    (h : ∀ i, (f i).LevelId) :
    RWt T r u (fun _ => Label.basic) f :=
  .of_partial_id hx hy fun i y x hn =>
    let e := (h i y x).resolve_left hn
    ⟨e.2,by simp [e.1]⟩

theorem desc (hc : Moderate u fun i => Nat.card (M i)) (hy : RTame T u Y)
    {f : ∀ i j, Mat (U i j) (Y i)}
    (h : RWt T r (fun p : Sigma M => u p.1) (fun p => l p.1) (fun p => f p.1 p.2)) :
    RWt T r u l (fun i => Mat.desc (f i)) :=
  let e : MEntry (fun i => .sigma (U i)) Y → MEntry
      (fun p : Sigma M => U p.1 p.2) (fun p => Y p.1) :=
    fun a => ⟨⟨a.i,a.x.1⟩,a.x.2,a.y⟩
  ⟨.sigma hc h.source,hy,h.entries.reindex e,h.charge.reindex e⟩

theorem lift (hc : Moderate u fun i => Nat.card (M i)) (hx : RTame T u X)
    {f : ∀ i j, Mat (X i) (U i j)}
    (h : RWt T r (fun p : Sigma M => u p.1) (fun p => l p.1) (fun p => f p.1 p.2)) :
    RWt T r u l (fun i => Mat.lift (f i)) :=
  let e : MEntry X (fun i => .sigma (U i)) → MEntry
      (fun p : Sigma M => X p.1) (fun p => U p.1 p.2) :=
    fun a => ⟨⟨a.i,a.y.1⟩,a.x,a.y.2⟩
  ⟨hx,.sigma hc h.target,h.entries.reindex e,h.charge.reindex e⟩

theorem blocks (hc : Moderate u fun i => Nat.card (M i))
    {f : ∀ i j, Mat (U i j) (V i j)}
    (h : RWt T r (fun p : Sigma M => u p.1) (fun p => l p.1) (fun p => f p.1 p.2)) :
    RWt T r u l (fun i => Mat.blocks (f i)) := by
  apply of_entries (.sigma hc h.source) (.sigma hc h.target)
    (fun e : MEntry (fun p : Sigma M => U p.1 p.2) (fun p => V p.1 p.2) =>
      ⟨e.i.1, ⟨e.i.2,e.x⟩, ⟨e.i.2,e.y⟩⟩)
  · rintro i ⟨a,y⟩ ⟨b,x⟩ he
    obtain rfl : a = b := by_contra fun ne => he (Mat.blocks_ne _ ne)
    exact ⟨⟨⟨i,a⟩,x,y⟩,rfl⟩
  · simp only [Mat.blocks_self]
    exact h.entries
  · simp only [Mat.blocks_self]
    exact h.charge

end RWt

theorem IsRMap.level {X Y : DSeq C} (hx : RSeq T X) (hy : RSeq T Y)
    {f : Mat X Y} (h : f.LevelId) :
    IsRMap T r f := ⟨_, .level hx hy fun _ => h⟩

theorem IsRMap.desc {X : N → DSeq C} {Y : DSeq C} (hy : RSeq T Y)
    {f : ∀ i, Mat (X i) Y} (h : ∀ i, IsRMap T r (f i)) :
    IsRMap T r (Mat.desc f) := by
  obtain ⟨l,g⟩ := finite h (fun _ => 0)
  exact ⟨l,RWt.desc (.const ..) hy (f:=fun _ => f) (g.reindex (fun p : Σ _ : Unit, N => p.2))⟩

theorem IsRMap.lift {X : DSeq C} {Y : N → DSeq C} (hx : RSeq T X)
    {f : ∀ i, Mat X (Y i)} (h : ∀ i, IsRMap T r (f i)) :
    IsRMap T r (Mat.lift f) := by
  obtain ⟨l,g⟩ := finite h (fun _ => 0)
  exact ⟨l,RWt.lift (.const ..) hx (f:=fun _ => f) (g.reindex (fun p : Σ _ : Unit, N => p.2))⟩

end

namespace RCat
open MatSystem

variable {I : Type} [Finite I] (X : I → RCat T r)
    {Y Z : I → RCat T r} {W V : RCat T r}

theorem hom_ext' {T : TameSys C} [T.Law] {r : Regime} {W V : RCat T r}
    {f g : W ⟶ V} (h : ∀ y x, f y x = g y x) : f = g :=
  hom_ext (Mat.ext h)

theorem ent_congr {T : TameSys C} [T.Law] {r : Regime} {W V : RCat T r}
    {f g : W ⟶ V} (e : f = g) (y x) : f y x = g y x := by rw [e]

abbrev sigma : RCat T r :=
  of (.sigma fun i => (X i).seq)
    (.sigma (.const ..) (.finite fun p => (X p.2).rseq))

def σι (i) : X i ⟶ sigma X :=
  ⟨_, IsRMap.level (X i).rseq (sigma X).rseq (Mat.levelId_inj (fun j => (X j).seq) i)⟩

def σπ (i) : sigma X ⟶ X i :=
  ⟨_, IsRMap.level (sigma X).rseq (X i).rseq (Mat.levelId_proj (fun j => (X j).seq) i)⟩

theorem σι_level (i) : (σι X i).mat.LevelId := Mat.levelId_inj (fun j => (X j).seq) i

theorem σπ_level (i) : (σπ X i).mat.LevelId := Mat.levelId_proj (fun j => (X j).seq) i

@[simp] theorem σι_mat (i) : (σι X i).mat = Mat.inj (fun j => (X j).seq) i := rfl

@[simp] theorem σπ_mat (i) : (σπ X i).mat = Mat.proj (fun j => (X j).seq) i := rfl

variable [T.RankComplete]

@[reassoc (attr := simp)] theorem σι_σπ (i) : σι X i ≫ σπ X i = 𝟙 _ :=
  hom_ext (Mat.inj_proj_self (fun j => (X j).seq) i)

@[reassoc (attr := simp)] theorem σι_σπ_ne {i j} (h : i ≠ j) : σι X i ≫ σπ X j = 0 :=
  hom_ext (Mat.inj_proj_ne (fun j => (X j).seq) h)

theorem sigma_total [Fintype I] : ∑ i, σπ X i ≫ σι X i = 𝟙 _ := by
  apply hom_ext; rw [mat_sum]
  exact Mat.proj_inj_sum _

instance : Limits.HasFiniteBiproducts (RCat T r) where
  out _ := ⟨fun X => Limits.hasBiproduct_of_total
    { pt := sigma X, π := σπ X, ι := σι X
      ι_π := by
        intro i j
        split
        · subst j; simp
        · exact σι_σπ_ne _ (by assumption) }
    (sigma_total X)⟩

@[simp] theorem σι_comp_apply (i) (f : sigma X ⟶ W) (y x) :
    (σι X i ≫ f) y x = f y ⟨i,x⟩ :=
  Mat.inj_comp_apply ..

@[simp] theorem comp_σπ_apply (f : W ⟶ sigma X) (i y x) :
    (f ≫ σπ X i) y x = f ⟨i,y⟩ x :=
  Mat.comp_proj_apply ..

variable {X}

theorem σι_ext {f g : sigma X ⟶ W} (h : ∀ i, σι X i ≫ f = σι X i ≫ g) : f = g :=
  hom_ext' fun y x => by simpa using ent_congr (h x.1) y x.2

theorem σπ_ext {f g : W ⟶ sigma X} (h : ∀ i, f ≫ σπ X i = g ≫ σπ X i) : f = g :=
  hom_ext' fun y x => by simpa using ent_congr (h y.1) y.2 x

def σdesc (f : ∀ i, X i ⟶ W) : sigma X ⟶ W :=
  ⟨_, IsRMap.desc W.rseq (fun i => (f i).rbound)⟩

def σlift (f : ∀ i, W ⟶ X i) : W ⟶ sigma X :=
  ⟨_, IsRMap.lift W.rseq (fun i => (f i).rbound)⟩

omit [T.RankComplete] in
@[simp] theorem σdesc_apply [T.RankComplete] (f : ∀ i, X i ⟶ W) (y x) :
    σdesc f y x = f x.1 y x.2 := rfl

omit [T.RankComplete] in
@[simp] theorem σlift_apply [T.RankComplete] (f : ∀ i, W ⟶ X i) (y x) :
    σlift f y x = f y.1 y.2 x := rfl

@[reassoc (attr := simp)] theorem σι_desc (f : ∀ i, X i ⟶ W) (i) :
    σι X i ≫ σdesc f = f i := hom_ext' (by simp)

@[reassoc (attr := simp)] theorem lift_σπ (f : ∀ i, W ⟶ X i) (i) :
    σlift f ≫ σπ X i = f i := hom_ext' (by simp)

theorem lift_desc [Fintype I] (f : ∀ i, W ⟶ X i) (g : ∀ i, X i ⟶ V) :
    σlift f ≫ σdesc g = ∑ i, f i ≫ g i := by
  rw [← Category.comp_id (σlift f), ← sigma_total, Preadditive.comp_sum, Preadditive.sum_comp]
  simp

def sigmaMap (f : ∀ i, X i ⟶ Y i) : sigma X ⟶ sigma Y :=
  σdesc (fun i => f i ≫ σι Y i)

theorem sigmaMap_mat (f : ∀ i, X i ⟶ Y i) :
    (sigmaMap f).mat = Mat.blocks (fun i => (f i).mat) := rfl

@[simp] theorem sigmaMap_self (f : ∀ i, X i ⟶ Y i) (i y x) :
    sigmaMap f ⟨i,y⟩ ⟨i,x⟩ = f i y x := by simp [sigmaMap_mat]

theorem sigmaMap_ne (f : ∀ i, X i ⟶ Y i) {y x} (h : y.1 ≠ x.1) :
    sigmaMap f y x = 0 := by rw [sigmaMap_mat, Mat.blocks_ne _ h]

@[reassoc (attr := simp)] theorem σι_map (f : ∀ i, X i ⟶ Y i) (i) :
    σι X i ≫ sigmaMap f = f i ≫ σι Y i := σι_desc _ i

@[reassoc (attr := simp)] theorem map_σπ (f : ∀ i, X i ⟶ Y i) (i) :
    sigmaMap f ≫ σπ Y i = σπ X i ≫ f i :=
  σι_ext fun j => by
    by_cases e : j = i
    · subst j; simp
    · simp [e]

@[simp] theorem sigmaMap_id : sigmaMap (fun i => 𝟙 (X i)) = 𝟙 _ :=
  σι_ext (by simp)

@[reassoc] theorem sigmaMap_comp (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) :
    sigmaMap f ≫ sigmaMap g = sigmaMap (fun i => f i ≫ g i) :=
  σι_ext (by simp)

@[simp] theorem sigmaMap_zero : sigmaMap (fun i => (0 : X i ⟶ Y i)) = 0 :=
  σι_ext (by simp)

theorem sigmaMap_add (f g : ∀ i, X i ⟶ Y i) :
    sigmaMap (fun i => f i + g i) = sigmaMap f + sigmaMap g :=
  σι_ext (by simp [Preadditive.add_comp, Preadditive.comp_add])

theorem sigmaMap_neg (f : ∀ i, X i ⟶ Y i) :
    sigmaMap (fun i => -f i) = -sigmaMap f :=
  σι_ext (by simp)

theorem sigmaMap_sub (f g : ∀ i, X i ⟶ Y i) :
    sigmaMap (fun i => f i - g i) = sigmaMap f - sigmaMap g := by
  simp only [sub_eq_add_neg, sigmaMap_add, sigmaMap_neg]

theorem sigmaMap_smul {R : Type*} [Semiring R] [Linear R C] [T.Scalars R]
    (f : ∀ i, X i ⟶ Y i) (a : R) :
    sigmaMap (fun i => a • f i) = a • sigmaMap f :=
  σι_ext (by simp)

/-- Binary sum for an arbitrary Bool-indexed pair. -/
abbrev binBool (X : Bool → RCat T r) : BinSum (X false) (X true) where
  pt := sigma X
  inl := σι X false
  inr := σι X true
  fst := σπ X false
  snd := σπ X true
  inl_fst := σι_σπ ..
  inr_snd := σι_σπ ..
  inl_snd := σι_σπ_ne _ (by decide)
  inr_fst := σι_σπ_ne _ (by decide)
  total := by rw [add_comm]; simpa using sigma_total X

/-- Input pair (uses Bool.rec on underlying DSeq, not RCat). -/
abbrev binPair (W V : RCat T r) (b : Bool) : RCat T r :=
  of (Bool.rec W.seq V.seq b) (Bool.rec W.rseq V.rseq b)

abbrev bin (W V : RCat T r) : BinSum W V :=
  binBool (binPair W V)

end RCat
end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
