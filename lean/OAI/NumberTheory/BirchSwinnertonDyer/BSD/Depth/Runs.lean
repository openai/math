module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cruise
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Concrete

/-!
# Running between log delays

A propagator family runs between delays `a` and `b` if it has
a propagation bound with labels there, with rate budget exponentially
bounded (see `Cruise`). No extra weight allowed. For PM, also want
time support between `a` and `b`.

The general predicate is `DRuns S u v a b F` on a family `F` of
matrices. Parameters `u` (ordinary cost) and `v` (geometric).
Use `Runs` in the static case. See the definition of [`Ticks`](Ticks.lean) for the PM case.

Each bound includes format and delay regularity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

universe w w'

/-- Tag coefficient estimates with the interval. Static case `R = Unit`;
PM case `R = ℝᵒᵈ × ℝ` (PM support on that interval as well). -/
class RunTag (R : Type) [AddCommMonoid R] [SemilatticeSup R] where
  amt : ℝ → ℝ → R
  zero : amt 0 0 = 0
  add (a b c d : ℝ) : amt (a+c) (b+d) = amt a b + amt c d
  mono {a b c d : ℝ} : c ≤ a → b ≤ d → amt a b ≤ amt c d

attribute [reducible] RunTag.amt

abbrev RunTag.trivial : RunTag Unit where
  amt _ _ := ()
  zero := rfl
  add _ _ _ _ := rfl
  mono _ _ := le_rfl

abbrev RunTag.interval : RunTag (ℝᵒᵈ × ℝ) where
  amt a b := (a,b)
  zero := rfl
  add _ _ _ _ := rfl
  mono ha hb := ⟨ha,hb⟩

attribute [instance] RunTag.trivial RunTag.interval

variable {C : Type*} [Category* C]
    {R : Type} [AddCommMonoid R] [SemilatticeSup R] [RunTag R]
    {I : Type w} {X Y Z : I → DSeq C}

/-- Propagation bound for a family of depth matrices with controlled
budget, and where relevant auxiliary labels synchronized to the
delay interval. -/
def DRuns (S : WSys C R) (u v a b : I → ℝ)
    (F : ∀ i, Mat (X i) (Y i)) : Prop :=
  ∃ l, Cruise v a b l ∧ DWt S u l (fun i => RunTag.amt (a i) (b i)) (fun _ => 0) F

open BSD.P3.Vol in
/-- Runs (static): propagation over delay interval, rate budget with
exponential growth in `v`, parameter `u`. -/
abbrev Runs [Preadditive C] [CostCat C] (u v a b : I → ℝ)
    (F : ∀ i, Mat (X i) (Y i)) : Prop :=
  DRuns (weightSys C) u v a b F

namespace DRuns

variable {S : WSys.{w} C R} {u v u' v' a b a' b' : I → ℝ}
    {F G : ∀ i, Mat (X i) (Y i)}

lemma congr (h : DRuns S u v a b F) (he : ∀ i, F i = G i) :
    DRuns S u v a b G := funext he ▸ h

lemma congr_delay (h : DRuns S u v a b F)
    (ha : ∀ i, a i = a' i) (hb : ∀ i, b i = b' i) :
    DRuns S u v a' b' F :=
  funext ha ▸ funext hb ▸ h

lemma source (h : DRuns S u v a b F) : Format u (fun i => (X i).toShape) := by
  obtain ⟨_,_,hf⟩ := h
  exact hf.source

lemma target (h : DRuns S u v a b F) : Format u (fun i => (Y i).toShape) := by
  obtain ⟨_,_,hf⟩ := h
  exact hf.target

lemma ab (h : DRuns S u v a b F) (i : I) : a i ≤ b i := by
  obtain ⟨_,hl,_⟩ := h
  exact hl.ab i

lemma poly_a (h : DRuns S u v a b F) : Poly u a := by
  obtain ⟨_,hl,hf⟩ := h
  exact hf.regular.a.congr hl.a

lemma poly_b (h : DRuns S u v a b F) : Poly u b := by
  obtain ⟨_,hl,hf⟩ := h
  exact hf.regular.b.congr hl.b

lemma rebase (h : DRuns S u v a b F)
    (T : WSys.{w'} C R) [S.Reindexes T] {J : Type w'} (e : J → I) :
    DRuns T (fun j => u (e j)) (fun j => v (e j))
      (fun j => a (e j)) (fun j => b (e j)) (fun j => F (e j)) := by
  obtain ⟨_,hl,hf⟩ := h
  exact ⟨_,hl.reindex e,hf.rebase T e⟩

variable [Preadditive C] [∀ A B : C, TopologicalSpace (A ⟶ B)] [S.Law]

lemma reindex (h : DRuns S u v a b F) {J : Type w} (e : J → I) :
    DRuns S (fun j => u (e j)) (fun j => v (e j))
      (fun j => a (e j)) (fun j => b (e j)) (fun j => F (e j)) :=
  letI := WSys.Reindexes.refl S
  h.rebase S e

lemma mono (h : DRuns S u v a b F) (hu : Poly u' u) (hv : Lin v' v) :
    DRuns S u' v' a b F := by
  obtain ⟨_,hl,hf⟩ := h
  exact ⟨_,hl.mono hv,hf.mono hu⟩

lemma widen (h : DRuns S u v a b F)
    (ha : Poly u a') (hb : Poly u b')
    (ha' : ∀ i, a' i ≤ a i) (hb' : ∀ i, b i ≤ b' i) :
    DRuns S u v a' b' F := by
  obtain ⟨_,hl,hf⟩ := h
  obtain ⟨_,hm,hr,he⟩ := hl.widen hf.regular ha hb ha' hb'
  exact ⟨_,hm,(hf.weaken hr he).relax fun i => RunTag.mono (ha' i) (hb' i)⟩

lemma envelope (h : DRuns S u v a b F) (hv : Poly u v) :
    ∃ c, 0 ≤ c ∧ DWt S u (Cruise.envelope v h.ab c)
      (fun i => RunTag.amt (a i) (b i)) (fun _ => 0) F := by
  have ha := h.poly_a
  have hb := h.poly_b
  obtain ⟨_,hl,hf⟩ := h
  obtain ⟨c,hc,hK⟩ := hl.le_envelope
  exact ⟨c,hc,hf.weaken (Cruise.envelope_regular ha hb hv hl.ab c) hK⟩

lemma glue (p : I → Prop)
    (hp : DRuns S (fun i : {i // p i} => u i) (fun i => v i)
      (fun i => a i) (fun i => b i) (fun i => F i))
    (hn : DRuns S (fun i : {i // ¬ p i} => u i) (fun i => v i)
      (fun i => a i) (fun i => b i) (fun i => F i)) :
    DRuns S u v a b F := by
  classical
  obtain ⟨l,ch,dh⟩ := hp
  obtain ⟨m,ck,dk⟩ := hn
  let k i := if h : p i then l ⟨i,h⟩ else m ⟨i,h⟩
  have pos : (fun i : {i // p i} => k i) = l :=
    funext fun i => _root_.dite_eq_left i.property
  have neg : (fun i : {i // ¬ p i} => k i) = m :=
    funext fun i => _root_.dite_eq_right i.property
  refine ⟨k,Cruise.glue p ?_ ?_,DWt.glue p ?_ ?_⟩
  · rwa [pos]
  · rwa [neg]
  · rwa [pos]
  · rwa [neg]

lemma zero (hX : Format u fun i => (X i).toShape) (hY : Format u fun i => (Y i).toShape)
    (ha : Poly u a) (hb : Poly u b) (hab : ∀ i, a i ≤ b i) :
    DRuns S u v a b (fun i => (0 : Mat (X i) (Y i))) := by
  obtain ⟨_,hl,hr⟩ := Cruise.exists_regular v ha hb hab
  exact ⟨_,hl,DWt.zero hX hY hr⟩

lemma zero_const (hX : Format u fun i => (X i).toShape) (hY : Format u fun i => (Y i).toShape)
    {c d : ℝ} (hab : c ≤ d) :
    DRuns S u v (fun _ => c) (fun _ => d) (fun i => (0 : Mat (X i) (Y i))) :=
  zero hX hY (.const ..) (.const ..) fun _ => hab

lemma empty [IsEmpty I] : DRuns S u v a b F := by
  exact (zero ⟨.id,isEmptyElim⟩ ⟨.id,isEmptyElim⟩
    ⟨.id,isEmptyElim⟩ ⟨.id,isEmptyElim⟩ isEmptyElim).congr isEmptyElim

lemma id (hX : Format u fun i => (X i).toShape) :
    DRuns S u v (fun _ => 0) (fun _ => 0) (fun i => Mat.id (X i)) := by
  refine ⟨_,Cruise.basic _,?_⟩
  simp only [RunTag.zero]
  exact DWt.id hX

lemma add (h : DRuns S u v a b F) (k : DRuns S u v a b G) :
    DRuns S u v a b (fun i => F i + G i) := by
  obtain ⟨_,hl,hf⟩ := h; obtain ⟨_,hm,hg⟩ := k
  refine ⟨_,hl.sup hm,?_⟩
  simpa only [sup_idem] using hf.add_sup hg

lemma neg (h : DRuns S u v a b F) : DRuns S u v a b (fun i => -F i) := by
  obtain ⟨_,hl,hf⟩ := h
  exact ⟨_,hl,hf.neg⟩

lemma sub (h : DRuns S u v a b F) (k : DRuns S u v a b G) :
    DRuns S u v a b (fun i => F i - G i) :=
  (h.add k.neg).congr fun _ => (sub_eq_add_neg ..).symm

lemma mask (h : DRuns S u v a b F)
    (he : ∀ i y x, G i y x = F i y x ∨ G i y x = 0) : DRuns S u v a b G := by
  obtain ⟨_,hl,hf⟩ := h
  exact ⟨_,hl,hf.mask he⟩

section

variable {𝕜 : Type*} [NormedField 𝕜] [Linear 𝕜 C] [WSys.LawLinear 𝕜 S]

lemma smul_moderate (h : DRuns S u v a b F) {r : I → 𝕜}
    (hr : Moderate u (fun i => ‖r i‖)) :
    DRuns S u v a b (fun i => r i • F i) := by
  obtain ⟨_,hl,hf⟩ := h
  exact ⟨_,hl,hf.smul_moderate hr⟩

lemma smul_const (h : DRuns S u v a b F) (r : 𝕜) :
    DRuns S u v a b (fun i => r • F i) :=
  h.smul_moderate (.const ..)

end

section

variable {J : I → Type} [∀ i, Fintype (J i)]
    {f : ∀ i, J i → Mat (X i) (Y i)}

lemma sum (hX : Format u fun i => (X i).toShape)
    (hY : Format u fun i => (Y i).toShape)
    (ha : Poly u a) (hb : Poly u b) (hab : ∀ i, a i ≤ b i)
    (hJ : Moderate u fun i => Nat.card (J i))
    (hf : DRuns S (fun p : Σ i, J i => u p.1) (fun p => v p.1)
      (fun p => a p.1) (fun p => b p.1) (fun p => f p.1 p.2)) :
    DRuns S u v a b (fun i => ∑ j, f i j) := by
  obtain ⟨_,hl,h⟩ := hf
  obtain ⟨_,hm,hr,he⟩ := hl.descend Sigma.fst h.regular ha hb hab
  exact ⟨_,hm,DWt.sum hX hY hr hJ (h.weaken (hr.reindex Sigma.fst) he)⟩

lemma sum_nonempty (hne : ∀ i, Nonempty (J i))
    (hJ : Moderate u fun i => Nat.card (J i))
    (hf : DRuns S (fun p : Σ i, J i => u p.1) (fun p => v p.1)
      (fun p => a p.1) (fun p => b p.1) (fun p => f p.1 p.2)) :
    DRuns S u v a b (fun i => ∑ j, f i j) := by
  have h := hf.reindex fun i => ⟨i,(hne i).some⟩
  exact sum h.source h.target h.poly_a h.poly_b h.ab hJ hf

end

lemma finset_sum (hX : Format u fun i => (X i).toShape)
    (hY : Format u fun i => (Y i).toShape)
    (ha : Poly u a) (hb : Poly u b) (hab : ∀ i, a i ≤ b i)
    {J : Type*} {f : ∀ i, J → Mat (X i) (Y i)}
    (s : Finset J) (hf : ∀ j ∈ s, DRuns S u v a b (fun i => f i j)) :
    DRuns S u v a b (fun i => ∑ j ∈ s, f i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero hX hY ha hb hab
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (by simp)).add (ih fun k hk => hf k (by simp [hk]))

variable [IsTopCat C] {H : ∀ i, Mat (Y i) (Z i)}

lemma comp (h : DRuns S u v a b F) (k : DRuns S u v a' b' H)
    (ha : ExpLin v fun i => Real.exp (-a i)) :
    DRuns S u v (fun i => a i + a' i) (fun i => b i + b' i) (fun i => (F i).comp (H i)) := by
  obtain ⟨_,hl,hf⟩ := h; obtain ⟨_,hm,hg⟩ := k
  refine ⟨_,hl.mul hm ha,?_⟩
  simpa only [RunTag.add, zero_add] using hf.comp hg

lemma post (h : DRuns S u v a b F)
    (k : DRuns S u v (fun _ => 0) (fun _ => 0) H)
    (ha : ExpLin v fun i => Real.exp (-a i)) :
    DRuns S u v a b (fun i => (F i).comp (H i)) :=
  (h.comp k ha).congr_delay (fun _ => add_zero _) (fun _ => add_zero _)

lemma pre (h : DRuns S u v (fun _ => 0) (fun _ => 0) F)
    (k : DRuns S u v a b H) :
    DRuns S u v a b (fun i => (F i).comp (H i)) :=
  (h.comp k (.const ..)).congr_delay (fun _ => zero_add _) (fun _ => zero_add _)

end DRuns

open BSD.P3.Vol

lemma DRuns.preindex [Preadditive C] [CostCat C]
    {u v a b : I → ℝ} {F : ∀ i, Mat (X i) (Y i)}
    (h : Runs u v a b F) {J : Type*} (e : J → I) :
    Runs (fun j => u (e j)) (fun j => v (e j))
      (fun j => a (e j)) (fun j => b (e j)) (fun j => F (e j)) :=
  h.rebase (weightSys C) e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth
