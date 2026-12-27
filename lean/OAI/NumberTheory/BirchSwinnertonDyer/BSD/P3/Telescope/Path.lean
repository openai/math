module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Hub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Measured
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.MeasuredExists
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.ReadThread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mix.Transfer


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Telescope

open SharedCat Stars

variable {C : Type*} [Category* C] [Preadditive C]
variable {ι G : Type} [Group G]
variable {P : Aster ι G → Prop} {bw : ι → ℝ} {ℓ c : ℝ}

variable (m : Meter C) [m.Lawful] (D : ℕ → ℝ)

/-- Joint column coloring via projections. -/
def swatch (tag : Prop) {W : ℕ → C} {I : ℕ → Type} {Y : ∀ j, I j → C}
    (π : ∀ j i, W j ⟶ Y j i) : Color flat W := fun Z =>
  { carrier := {f | m.Permit D Sigma.fst tag (S := Z)
      (fun t : Sigma I => f t.1 ≫ π t.1 t.2)}
    zero_mem' := Meter.Permit.zero.congr fun _ => (zero_comp ..).symm
    add_mem' := fun hf hg => (Meter.Permit.add hf hg).congr fun _ => (Preadditive.add_comp ..).symm
    neg_mem' := fun hf => (Meter.Permit.neg hf).congr fun _ => (Preadditive.neg_comp ..).symm }

lemma mem_swatch (tag : Prop) {W : ℕ → C} {I : ℕ → Type} {Y : ∀ j, I j → C}
    (π : ∀ j i, W j ⟶ Y j i) {Z} {f : flat Z ⟶ W} :
    f ∈ swatch m D tag π Z ↔
      m.Permit D Sigma.fst tag (S := Z) (fun t : Sigma I => f t.1 ≫ π t.1 t.2) :=
  Iff.rfl

variable {X : Subtype P ⥤ C} {t u : ℕ → Thread P}

def fabric (tag : Prop) (v : ∀ j, Reading X (t j)) :
    Color flat (fun j => (v j).obj) :=
  swatch m D tag fun j => (v j).π

namespace fabric

variable {m D} {tag : Prop} (v : ∀ j, Reading X (t j)) {Z : C}

lemma adjust (e : ∀ j, t j = u j) :
    fabric m D tag (fun j => (v j).adjust (e j)) = fabric m D tag v := by
  obtain rfl := funext e
  rfl

lemma pure (A : Subtype P) {len : ℕ → ℕ} (e : ∀ j, t j = Thread.const (len j) A)
    (f : ∀ j, Z ⟶ (v j).obj) :
    f ∈ fabric m D tag v Z ↔
      m.Permit D id tag (fun j => f j ≫ ((v j).pure (e j)).hom) := by
  erw [← adjust v e,fabric,mem_swatch]
  constructor
  · intro h
    exact (h.pull (fun j => ⟨j,0⟩)).congr fun j => by rw [Reading.pure_hom_π _ _ 0]
  · intro h
    exact (h.pull Sigma.fst).congr fun a => by rw [Reading.pure_hom_π _ _ a.2]

lemma enter (h : tag)
    (A : Subtype P) {len : ℕ → ℕ} (e : ∀ j, t j = Thread.const (len j) A)
    (g : Z ⟶ X.obj A) :
    (fun j => g ≫ ((v j).pure (e j)).inv) ∈ fabric m D tag v Z := by
  apply (pure v A e _).mpr
  simpa using (⟨.const _ _,fun hn => (hn h).elim⟩ :
    m.Permit D id tag (fun _ => g))

lemma shift (σ : ℕ → ℕ) (s : Near (D ∘ σ) D)
    (f : ∀ j, Z ⟶ (v j).obj) (h : f ∈ fabric m D tag v Z) :
    (fun j => f (σ j)) ∈ fabric m D tag (fun j => v (σ j)) Z := by
  erw [fabric,mem_swatch] at h ⊢
  exact .retime σ s (h.pull fun ji : Σ j, Fin ((t (σ j)).len+1) => ⟨σ ji.1,ji.2⟩)

end fabric

/-- Guided thread arrows preserve color. -/
def Guided (X : Subtype P ⥤ C) (c : ℝ) : Prop :=
  ∀ ⦃t u : ℕ → Thread P⦄ ⦃tag tag' : Prop⦄
    (v : ∀ j, Reading X (t j)) (w : ∀ j, Reading X (u j)) (e : t ≤ u),
    (tag → tag') → (∀ j, (t j).Measured c (D j)) → (∀ j, (u j).Measured c (D j)) →
    (∀ j, Thread.Guides (Real.exp (-D j)) (t j) (u j)) →
    Color.Good (fabric m D tag v) (fabric m D tag' w) (fun j => (v j).res (w j) (e j))

variable [LinearOrder ι]
section
variable [HasFiniteBiproducts C]

attribute [local instance] piBip

/-- Ordered-removal conclusion on every measured tape, contracting the row
up to one below the number of available source labels. -/
def Rows (X : Subtype P ⥤ C) (Q : Finset ι) (ℓ : ℝ) (bw : ι → ℝ) (c : ℝ) : Prop :=
  ∀ ⦃R : Subtype P⦄ ⦃J : Finset ι⦄ (r : ℕ → Tape R J),
    Q ⊆ J → (∀ j, (r j).Measured ℓ bw c (D j)) →
    ∀ (Y : ℕ → (Subsets J ⥤ C)) (w : ∀ j, ((r j).eval X).Legs (Y j)),
    (∀ j i, Rail.Core ((w j).app i)) →
    ∀ (y : Tint flat (bus Y)),
    (∀ i, y.app i = swatch m D (¬ i.val ⊆ Q) (fun j => ((w j).app i).π)) →
    ∀ n, n < (J.card : ℤ) → (cubeFr J).Contractible n y

namespace Solving

variable {m D} {A B : Sample P} {Q : Finset ι}

/-- A batch of joins. -/
structure Book (X : Subtype P ⥤ C) (A B : Sample P)
    (ℓ : ℝ) (bw : ι → ℝ) (c : ℝ) (D : ℕ → ℝ) where
  join : ℕ → Join A B
  view : ∀ j, (join j).View X
  measure j : (join j).Measured ℓ bw c (D j)

namespace Book

variable (a : Book X A B ℓ bw c D)

def diagram (j : ℕ) : Mix A.block B.block ⥤ C := (a.view j).diagram

def read (x j) := (a.view j).read x

variable (Q) (g : Guided m D X c)

def tint (g : Guided m D X c) : Tint flat (bus a.diagram) where
  app x := fabric m D (¬ x.src ⊆ Q) (a.read x)
  map {x y} f := g (a.read x) (a.read y) (fun j => (a.join j).mono f.le)
    (fun h k => h (f.le.1.trans k))
    (fun j => (a.measure j).art x)
    (fun j => (a.measure j).art y)
    (fun j => (a.measure j).guides f.le)

def hub (r : ℤ) : Hub ((A.cochain r).obj X) ((B.cochain r).obj X) where
  X j := (a.view j).cochain r
  src j := (a.view j).source r
  tgt j := (a.view j).target r
  pal := Batch.palette ((Mix.cell _ _).offset r) (a.tint Q g)

variable {Q} {k r : ℤ}

private lemma row (h : Rows m D X Q ℓ bw c) (sub : Q ⊆ A.block \ B.block)
    (size : k - r + 2 ≤ A.block.card)
    (i : FaceIx B.block) :
    (cubeFr (A.block \ i.val)).Contractible (k + 1 - r - i.val.card)
      ((a.tint Q g).pull (Mix.rowFunctor A.block i)) := by
  refine h (fun j => (a.join j).tape i) (sub.trans (Finset.sdiff_subset_sdiff le_rfl i.property.1))
    (fun j => (a.measure j).tape i)
    _ (fun j => (a.view j).legs i) (fun j => (a.view j).core i) _ (fun s => ?_) _ ?_
  · exact (fabric.adjust (a.read (Mix.row _ i s)) (fun j => (a.join j).art_row i s)).symm
  · have := Finset.le_card_sdiff i.val A.block
    omega

lemma solved (h : Rows m D X Q ℓ bw c) (sub : Q ⊆ A.block \ B.block)
    (size : k - r + 2 ≤ A.block.card) :
    (a.hub Q g r).Solved m D (r + Q.card + 1) k where
  source := by
    let p := (Mix.sourceMap A.block B.block).offset r
    let e (j : ℕ) : p.functor ⋙ a.diagram j ≅ A.stars ⋙ X := (a.view j).sourceIso
    refine Hub.source_move (a.hub Q g r)
      (Mix.peels_source_id r k (a.tint Q g) (a.row g h sub size))
      (Batch.accord ((Mix.cell _ _).offset r) a.diagram)
      (Batch.fix ((simplex _).offset r) e)
      (Batch.commute (W := a.diagram) p e)
      (Batch.strict ((Mix.cell _ _).offset r) (a.tint Q g))
      (Batch.start_fix (k := k) ((simplex _).offset r)
        (X := fun j => p.functor ⋙ a.diagram j) ((a.tint Q g).pull p.functor) e ?_)
    intro i hi Z f
    change r + Q.card + 1 ≤ i.val.card + r at hi
    have tag : ¬ i.val ⊆ Q := fun h => by
      have := Finset.card_le_card h
      omega
    exact fabric.enter (a.read (p i)) tag (A.stars.obj i) (fun j => (a.join j).art_source i) f
  target := by
    let p := (Mix.targetMap A.block B.block).offset r
    refine Batch.exit (k := k) (Y := B.stars ⋙ X) p (a.tint Q g) (fun j => (a.view j).targetIso.hom) ?_
    intro i Z f hf
    exact ((fabric.pure (tag := ¬ ∅ ⊆ Q) (a.read (p i))
      (B.stars.obj i) (fun j => (a.join j).art_target i) f).mp hf).sparse (by simp)

variable (b : Book X A B ℓ bw c D)
variable {σ : ℕ → ℕ}

/-- Comparison to the ordinary join at the two indices. -/
def slide
    (s : Near (D ∘ σ) D)
    (hm : ∀ j, (a.join (σ j)).Measured ℓ bw c (D j))
    (h : ∀ j, (a.join (σ j)).Direct (b.join j)) :
    (a.hub Q g r).Slide (b.hub Q g r) σ where
  g j := (a.view _).res r (b.view j) (h j).arrow
  src j := ((a.view _).res_source r (b.view j) (h j).arrow).trans
    (by erw [(Sample.tower r X).map_id, Category.comp_id]; rfl)
  tgt j := ((a.view _).res_target r (b.view j) (h j).arrow).trans
    (by erw [(Sample.tower r X).map_id, Category.comp_id]; rfl)
  carry := by
    intro Z i f hf x
    let p := (Mix.inclMap (J := A.block) (K := B.block) Finset.Subset.rfl Finset.Subset.rfl).offset r
    let map (j : ℕ) : p.functor ⋙ a.diagram (σ j) ⟶ b.diagram j :=
      (a.view _).compare (b.view j) (h j).arrow
    let tag := ¬ x.src ⊆ Q
    have mx : Color.Good (fabric m D tag (fun j => a.read (p x) (σ j))) ((b.tint Q g).app x)
        (fun j => (map j).app x) :=
      g _ (b.read x) (fun j => (h j).arrow.le x) id
        (fun j => (hm j).art (p x)) (fun j => (b.measure j).art x)
        (fun j => .of_direct (h j x))
    let mix := (Mix.cell A.block B.block).offset r
    let y := f ≫ Batch.π mix a.diagram i (p x)
    have hmx := mx (fabric.shift (a.read (p x)) σ s y (hf (p x)))
    convert! hmx using 1
    funext j
    change (f (σ j) ≫ (p.resWith (X := a.diagram (σ j)) (map j)).f i) ≫ mix.π _ _ x =
      (f (σ j) ≫ mix.π _ _ (p x)) ≫ (map j).app x
    erw [Category.assoc,p.resWith_π,Category.assoc]

    rfl

end Book
end Solving
end

attribute [local instance] HasFastSums.hasFiniteBiproducts Abelian.hasFiniteBiproducts
variable [FDel C] [HasFastSums C] [HasFastSplitting C]

/-- The remaining two hypotheses. -/
structure Route (X : Subtype P ⥤ C) (ℓ : ℝ) (bw : ι → ℝ) (p : ℕ) : Prop where
  guided {D : ℕ → ℝ} : (∀ j, 0 ≤ D j) → ∀ {c}, 0 ≤ c → Guided m D X c
  rows {D : ℕ → ℝ} : (∀ j, 0 ≤ D j) → ∀ {c}, 0 ≤ c → ∀ Q : Finset ι, Q.card = p → Rows m D X Q ℓ bw c

namespace Solving

variable {m} {b : Base ι G} {X : Subtype (b.Short ℓ) ⥤ C}

private lemma read (pos : 0 < ℓ) (h : Fast12 X ℓ bw)
    {A B : Sample (b.Short ℓ)} (a : Join A B) :
    Nonempty (a.View X) :=
  let hp := (Stage.short b pos).domain.habitat
  ⟨⟨fun _ => (Reading.exists_precise hp (h.fast13 hp).fastPlacid _).choose⟩⟩

private lemma run (pos : 0 < ℓ) (h : Fast12 X ℓ bw)
    {A B : Sample (b.Short ℓ)} {Q : Finset ι} {k r : ℤ}
    (ok : Route m X ℓ bw Q.card)
    (runs : JoinRun A B ℓ bw) (sub : Q ⊆ A.block \ B.block)
    (size : k - r + 2 ≤ A.block.card) :
    Nonempty (Curve m r (r + Q.card + 1) k (runs.comparison 0) X) := by
  let d (j : ℕ) := runs.d + runs.Δ * j
  have hΔ := runs.Δ_pos
  have hd j : 0 ≤ d j := add_nonneg runs.d_nonneg (by positivity)
  let L : Book X A B ℓ bw runs.c d :=
    ⟨_,fun _ => (read pos h _).some,runs.cmp⟩
  let R : Book X A B ℓ bw runs.c d :=
    ⟨_,fun _ => (read pos h _).some,runs.ord⟩
  have g := ok.guided hd runs.c_nonneg
  have rows := ok.rows hd runs.c_nonneg Q rfl
  have shift : Near (d ∘ Nat.succ) d := by
    use runs.Δ
    intro j
    simp [d,mul_add,abs_of_pos hΔ]
  obtain ⟨series,eq⟩ := Hub.series ⟨_,_,runs.d_nonneg,hΔ,rfl⟩
    (L.solved g rows sub size) (R.solved g rows sub size)
    (L.slide g R (Near.refl d) runs.cmp runs.left)
    (L.slide g R shift runs.succ runs.right)
  exact ⟨⟨series,L.view 0,eq⟩⟩

theorem trims (T : Summation m)
    (pos : 0 < ℓ) (hb : ∀ i ∈ b.axes, 0 < bw i)
    (h : Fast12 X ℓ bw) {p : ℕ} (ok : Route m X ℓ bw p)
    (J : Finset ι) (hj : (↑J : Set ι) ⊆ b.axes)
    (r k : ℤ) (hk : p + 1 < k - r) (size : k - r + 2 + p ≤ J.card) :
    Trims X bw J r (r + p + 1) k := by
  obtain ⟨Q,sub,rfl⟩ := Finset.exists_subset_card_eq (show p ≤ J.card by omega)
  obtain ⟨A,B,a,g,⟨runs⟩⟩ := exists_join_run b pos hb J (J \ Q) hj
    (fun _ hi => hj (Finset.sdiff_subset hi))
  have l : Q ⊆ J \ (J \ Q) :=
    fun _ h => Finset.mem_sdiff.mpr ⟨sub h,fun k => (Finset.mem_sdiff.mp k).2 h⟩
  have sa : k - r + 2 ≤ J.card := by omega
  have sb : k - r + 2 ≤ (J \ Q).card := by
    have := Finset.le_card_sdiff Q J; omega
  obtain ⟨v⟩ := run pos h ok runs l sa
  exact v.trims T pos (by omega) a g sa sb

end Solving
end BSD.P3.Telescope

end OAI.NumberTheory.BirchSwinnertonDyer
