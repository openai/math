module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.MPath.MPathCount
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DepthBasic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.Depth

universe w v u₀

namespace MPath

section
variable {C : Type u₀} {n : ℕ} {X : Fin (n+1) → DSeq C}
    {x : (X fstV).ι} {y : (X lastV).ι}

abbrev depth (p : MPath X x y) (k : Fin (n+1)) : ℝ := (X k).d (p k)

abbrev penalties (l : Fin n → Label) (p : MPath X x y) : ℝ :=
  ∑ k, (l k).phi (p.depth (src k)) (p.depth (tgt k))

def slackGrade (l : Fin n → Label) (m : Label) (p : MPath X x y) : ℕ :=
  ⌊(m.phi ((X fstV).d x) ((X lastV).d y) - p.penalties l) / 2⌋₊

lemma penalties_le {l : Fin n → Label} {m : Label}
    (h : Label.ChainBound l m) (p : MPath X x y) :
    p.penalties l ≤ m.phi ((X fstV).d x) ((X lastV).d y) := by
  simpa only [depth, p.first, p.last] using h.phi p.depth

lemma penalties_le_sub {l : Fin n → Label} {m : Label}
    (h : Label.ChainBound l m) (p : MPath X x y) :
    p.penalties l ≤ m.phi ((X fstV).d x) ((X lastV).d y) - 2 * p.slackGrade l m := by
  have := Nat.floor_le (div_nonneg (sub_nonneg.mpr (p.penalties_le h)) (by norm_num : (0:ℝ) ≤ 2))
  unfold slackGrade
  linarith

lemma single_bound (p : MPath X x y) (l : Fin n → Label) (m : Label) (k : Fin n) :
    -(l k).phi (p.depth (src k)) (p.depth (tgt k)) ≤
      2 * (p.slackGrade l m + (1:ℝ)) - m.phi ((X fstV).d x) ((X lastV).d y) := by
  have hs := Nat.lt_floor_add_one ((m.phi ((X fstV).d x) ((X lastV).d y) - p.penalties l) / 2)
  have ht : p.penalties l ≤ (l k).phi (p.depth (src k)) (p.depth (tgt k)) := by
    rw [← neg_le_neg_iff, penalties, ← Finset.sum_neg_distrib]
    exact Finset.single_le_sum
      (fun i _ => neg_nonneg.mpr (Label.phi_nonpos (l i) (p.depth (src i)) (p.depth (tgt i))))
      (Finset.mem_univ k)
  unfold slackGrade
  linarith

end

section

variable {C : Type u₀} {I : Type w} {u : I → ℝ} {n : I → ℕ}
    {X : ∀ i, Fin (n i+1) → DSeq C}
    {l : ∀ i, Fin (n i) → Label} {m : I → Label}
    {x : ∀ i, (X i fstV).ι} {y : ∀ i, (X i lastV).ι}
    (hn : Poly u (fun i => n i))
    (hl : Regular (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2))
    (hm : Regular u m)
    (hx : Moderate u (fun i => (X i fstV).d (x i)))
    (hy : Moderate u (fun i => (X i lastV).d (y i)))

abbrev slackParam (u : I → ℝ) (l : ∀ i, Fin (n i) → Label) (m : I → Label)
    (q : Σ i, MPath (X i) (x i) (y i)) : ℝ :=
  |u q.1| + ell (q.2.slackGrade (l q.1) (m q.1))

lemma slackPoly :
    Poly (slackParam u l m) (fun q : Σ i, MPath (X i) (x i) (y i) => u q.1) :=
  (Poly.refl _).of_le' fun _ => le_add_of_nonneg_right (ell_nonneg _)

include hn hl hm hx hy

/-- Excursion estimate (all visited depths). -/
lemma moderate_depth :
    Moderate (fun z : Σ q : Σ i, MPath (X i) (x i) (y i), Fin (n q.1+1) =>
      slackParam u l m z.1) (fun z => z.1.2.depth z.2) := by
  let J := Σ i, MPath (X i) (x i) (y i)
  have h0 : Poly (slackParam u l m) (fun q : J => u q.1) := slackPoly
  have h1 : Moderate (slackParam u l m)
      (fun q : J => q.2.slackGrade (l q.1) (m q.1)) :=
    (Poly.refl _).of_le' fun _ => by
      rw [abs_of_nonneg (ell_nonneg _)]
      exact le_add_of_nonneg_left (abs_nonneg _)
  refine Label.excursion ((hn.comp Sigma.fst).mono h0)
    (l := fun q => l q.1) ?_ ?_ ?_ ?_
    (fun q k => q.2.single_bound (l q.1) (m q.1) k)
  · exact (hl.reindex (fun z : Σ q : J, Fin (n q.1) => ⟨z.1.1,z.2⟩)).mono (h0.comp Sigma.fst)
  · simp only [depth, first]
    exact (hx.comp Sigma.fst).mono h0
  · simp only [depth, last]
    exact (hy.comp Sigma.fst).mono h0
  · exact ((Moderate.const _ 2).mul (h1.add (.const _ 1))).sub
      (((hm.phi hx hy).comp Sigma.fst).mono h0)

lemma moderate_radius :
    Moderate (slackParam u l m)
      (fun q : Σ i, MPath (X i) (x i) (y i) => q.2.radius) := by
  choose k hk using fun q : Σ i, MPath (X i) (x i) (y i) => q.2.exists_radius_eq
  refine (((moderate_depth hn hl hm hx hy).comp (fun q => ⟨q, k q⟩)).abs.congr fun q => ?_)
  rw [hk q, depth]
  simp

/-- Grading by half-slack. -/
def slackGrading
    (hX : Format (fun z : Σ i, Fin (n i+1) => u z.1)
      (fun z => (X z.1 z.2).toShape)) :
    Grading u (fun i => MPath (X i) (x i) (y i)) :=
  (grading hn hX x y).regrade (fun i => slackGrade (l i) (m i))
    (moderate_radius hn hl hm hx hy)

@[simp] lemma slackGrading_deg
    (hX : Format (fun z : Σ i, Fin (n i+1) => u z.1)
      (fun z => (X z.1 z.2).toShape)) :
    (slackGrading hn hl hm hx hy hX).deg =
      fun i => slackGrade (l i) (m i) := rfl

end

end MPath

section

variable {C : Type u₀} [Category.{v} C] {R : Type} {S : WSys.{w} C R}
    {I : Type w} {A B A' B' : I → C} {u r w} {f : ∀ i, A i ⟶ B i}

lemma WSys.Good.transport (h : S.Good u r w f)
    (ha : ∀ i, A i = A' i) (hb : ∀ i, B i = B' i) :
    S.Good u r w (fun i => cast (congrArg₂ Quiver.Hom (ha i) (hb i)) (f i)) := by
  obtain rfl := funext ha
  obtain rfl := funext hb
  exact h

end

namespace DWt

variable {C : Type u₀} {I : Type w} {u : I → ℝ} {n : I → ℕ}
    {X : ∀ i, Fin (n i+1) → DSeq C}
    {l : ∀ i, Fin (n i) → Label} {m : I → Label}
    {x : ∀ i, (X i fstV).ι} {y : ∀ i, (X i lastV).ι}
    [Category.{v} C] {R : Type} [AddCommMonoid R] [SemilatticeSup R]
    [Preadditive C] [∀ A B : C, TopologicalSpace (A ⟶ B)]
    {S : WSys.{w} C R} [S.Law]
    {F : ∀ i k, Mat (X i (src k)) (X i (tgt k))}
    {r : ∀ i, Fin (n i) → R} {w : ∀ i, Fin (n i) → ℝ}

/-- Path terms are good with twice-grade extra decay.
Combined with `MPath.slackGrading` this permits summing paths, even
tails with a weight bonus. -/
lemma path_grade
    (hn : Poly u (fun i => n i))
    (h : DWt S (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2)
      (fun p => r p.1 p.2) (fun p => w p.1 p.2) (fun p => F p.1 p.2))
    (hm : Regular u m)
    (hb : ∀ i, Label.ChainBound (l i) (m i))
    (hx : Moderate u (fun i => (X i fstV).d (x i)))
    (hy : Moderate u (fun i => (X i lastV).d (y i))) :
    S.Good (MPath.slackParam u l m)
      (fun q : Σ i, MPath (X i) (x i) (y i) => ∑ k, r q.1 k)
      (fun q => (∑ k, w q.1 k) +
        (m q.1).phi ((X q.1 fstV).d (x q.1)) ((X q.1 lastV).d (y q.1)) -
        2 * q.2.slackGrade (l q.1) (m q.1))
      (fun q => Mat.pathTerm (F q.1) q.2) := by
  let J := Σ i, MPath (X i) (x i) (y i)
  let a : ∀ q : J, Fin (n q.1) → ℝ := fun q k =>
    w q.1 k + (l q.1 k).phi (q.2.depth (src k)) (q.2.depth (tgt k))
  have h0 : Poly (MPath.slackParam u l m) (fun q : J => u q.1) := MPath.slackPoly
  have h1 := MPath.moderate_depth hn h.regular hm hx hy
  refine WSys.Good.of_le (w := fun q => ∑ k, a q k) ?_ ?_
  · unfold Mat.pathTerm
    refine WSys.Good.transport ?_
      (fun q => congrArg _ q.2.first) (fun q => congrArg _ q.2.last)
    refine WSys.Law.chain
      (X := fun q : J => fun i => (X q.1 i).obj (q.2 i)) ((hn.comp Sigma.fst).mono h0) ?_
    refine (h.entries.reindex (fun z : Σ q : J, Fin (n q.1) =>
      ⟨⟨z.1.1,z.2⟩, z.1.2 (src z.2), z.1.2 (tgt z.2)⟩)).mono ?_
    exact ((h0.abs.comp Sigma.fst).add
      ((h1.comp (fun z : Σ q : J, Fin (n q.1) => ⟨z.1,src z.2⟩)).ell)).add
      ((h1.comp (fun z : Σ q : J, Fin (n q.1) => ⟨z.1,tgt z.2⟩)).ell)
  · intro q
    simp only [a, Finset.sum_add_distrib]
    rw [add_sub_assoc]
    gcongr
    exact q.2.penalties_le_sub (hb _)

end DWt

end BSD.Depth

/-! ## Finite gluing of propagation estimates -/

namespace BSD.Depth
open CategoryTheory BSD.Bound

universe w v u₀

namespace DWt

variable {C : Type u₀} [Category.{v} C] {R : Type} [AddCommMonoid R] [SemilatticeSup R]
    [Preadditive C] [∀ A B : C, TopologicalSpace (A ⟶ B)]
    {S : WSys.{w} C R} [S.Law]

section
variable {I : Type w} {X Y : I → DSeq C}
    {u : I → ℝ} {l : I → Label} {r : I → R} {w : I → ℝ} {F : ∀ i, Mat (X i) (Y i)}

/-- Descend/reindex along an inclusion of ranges. -/
lemma descend {J K : Type w} {f : J → I} (g : K → I)
    (h : DWt S (fun j => u (f j)) (fun j => l (f j)) (fun j => r (f j))
      (fun j => w (f j)) (fun j => F (f j)))
    (hfg : ∀ k, ∃ j, f j = g k) :
    DWt S (fun k => u (g k)) (fun k => l (g k)) (fun k => r (g k))
      (fun k => w (g k)) (fun k => F (g k)) := by
  choose j hj using hfg
  rw [← funext hj]
  exact h.reindex j

lemma of_surjective {J : Type w} {f : J → I} (hf : Function.Surjective f)
    (h : DWt S (fun j => u (f j)) (fun j => l (f j)) (fun j => r (f j))
      (fun j => w (f j)) (fun j => F (f j))) :
    DWt S u l r w F :=
  descend (F := F) (fun i => i) h hf

lemma of_isEmpty [IsEmpty I] : DWt S u l r w F := by
  have hp (z : I → ℝ) : Poly u z := (Poly.const u 0).congr fun i => isEmptyElim i
  have hf (Z : I → Shape) : Format u Z :=
    (Moderate.const (fun p : I × ℕ => |u p.1| + ell p.2) 0).congr fun p => isEmptyElim p.1
  have : F = fun _ => 0 := funext fun i => isEmptyElim i
  rw [this]
  exact zero (hf _) (hf _) ⟨hp _,hp _,hp _⟩

/-- Combining finitely many estimates covering a family. -/
lemma of_cover {J : Type*} [Finite J] {K : J → Type w}
    (f : ∀ j, K j → I) (hf : ∀ i, ∃ j k, f j k = i)
    (h : ∀ j, DWt S (fun k => u (f j k)) (fun k => l (f j k))
      (fun k => r (f j k)) (fun k => w (f j k)) (fun k => F (f j k))) :
    DWt S u l r w F := by
  classical
  let := Fintype.ofFinite J
  suffices hh : ∀ s : Finset J, ∀ (T : Type _) (g : T → I),
      (∀ t, ∃ j ∈ s, ∃ k, f j k = g t) →
      DWt S (fun t => u (g t)) (fun t => l (g t))
        (fun t => r (g t)) (fun t => w (g t)) (fun t => F (g t)) from
    hh Finset.univ I (fun i => i) (fun i => by simpa using hf i)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro T g hg
    have : IsEmpty T := ⟨fun t => by simpa using hg t⟩
    exact of_isEmpty
  | @insert j s _ ih =>
    intro T g hg
    apply glue (fun t => ∃ k, f j k = g t)
    · exact descend (F := F) (f := f j)
        (fun t : {t // ∃ k, f j k = g t} => g t.val) (h j) (fun t => t.property)
    · refine ih _ (fun t : {t // ¬ ∃ k, f j k = g t} => g t.val) ?_
      intro t
      obtain ⟨j',hj,hj'⟩ := hg t.val
      rcases Finset.mem_insert.mp hj with rfl|hs
      · exact (t.property hj').elim
      · exact ⟨j',hs,hj'⟩

lemma of_finite [Finite I] (h : ∀ i, DBound S (l i) (r i) (F i)) :
    DWt S u l r w F := by
  apply of_cover (fun i (_ : PUnit) => i) (fun i => ⟨i,⟨⟩,rfl⟩)
  intro i
  exact ((h i).const (fun _ => u i)).of_le_add (.const _ (-w i)) (by simp)

end

lemma of_slices {I : Type w} {J : Type} [Finite J]
    {X Y : (Σ _ : I, J) → DSeq C}
    {u : (Σ _ : I, J) → ℝ} {l : (Σ _ : I, J) → Label}
    {r : (Σ _ : I, J) → R} {w : (Σ _ : I, J) → ℝ}
    {F : ∀ i, Mat (X i) (Y i)}
    (h : ∀ j, DWt S (fun i => u ⟨i,j⟩) (fun i => l ⟨i,j⟩)
      (fun i => r ⟨i,j⟩) (fun i => w ⟨i,j⟩) (fun i => F ⟨i,j⟩)) :
    DWt S u l r w F :=
  of_cover (fun j i => ⟨i,j⟩) (fun _ => ⟨_,_,rfl⟩) h

end DWt

end BSD.Depth

/-!
## Uniform estimates

Uniform path-expansion and product estimates.
-/

open CategoryTheory BSD.Bound

namespace BSD.Depth

universe w v u₀

lemma Format.vertices {I : Type*} {n : I → ℕ} {u : I → ℝ}
    {X : ∀ i, Fin (n i+1) → Shape}
    (h₀ : Format u (fun i => X i fstV))
    (h : Format (fun p : Σ i, Fin (n i) => u p.1) (fun p => X p.1 (tgt p.2))) :
    Format (fun p : Σ i, Fin (n i+1) => u p.1) (fun p => X p.1 p.2) := by
  apply format_cases_of (fun p => p.2 = fstV)
  · have he : ∀ p : {p : Σ i, Fin (n i+1) // p.2 = fstV},
        X p.val.1 p.val.2 = X p.val.1 fstV :=
      fun p => congrArg _ p.property
    rw [funext he]
    exact h₀.comp _
  · have hv : ∀ i (v : Fin (n i+1)), v ≠ fstV → ∃ k, v = tgt k := by
      intro i v
      cases v using casesV
      · simp
      · exact fun _ => ⟨_,rfl⟩
    choose k he using (fun p : {p : Σ i, Fin (n i+1) // ¬ p.2 = fstV} =>
      hv p.val.1 p.val.2 p.property)
    rw [funext (fun p => congrArg _ (he p))]
    exact h.comp (fun p => ⟨_,k p⟩)

namespace DWt

variable {C : Type u₀} {I : Type w} {u : I → ℝ} {n : I → ℕ}
    {X : ∀ i, Fin (n i+1) → DSeq C}
    {l : ∀ i, Fin (n i) → Label} {m : I → Label}
    [Category.{v} C] {R : Type} [AddCommMonoid R] [SemilatticeSup R]
    [Preadditive C] [∀ A B : C, TopologicalSpace (A ⟶ B)]
    {S : WSys.{w} C R} [S.Law]
    {F : ∀ i k, Mat (X i (src k)) (X i (tgt k))}
    {r : ∀ i, Fin (n i) → R} {w : ∀ i, Fin (n i) → ℝ}

omit [AddCommMonoid R] [SemilatticeSup R] [Preadditive C]
  [∀ A B : C, TopologicalSpace (A ⟶ B)] [S.Law] in
lemma vertices
    (hX : Format u (fun i => (X i fstV).toShape))
    (h : DWt S (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2)
      (fun p => r p.1 p.2) (fun p => w p.1 p.2) (fun p => F p.1 p.2)) :
    Format (fun p : Σ i, Fin (n i+1) => u p.1)
      (fun p => (X p.1 p.2).toShape) :=
  Format.vertices (X := fun i j => (X i j).toShape) hX h.target

/-- Sum any subset of paths; fixed endpoint families. -/
lemma subpath_series
    {x : ∀ i, (X i fstV).ι} {y : ∀ i, (X i lastV).ι}
    (hn : Poly u (fun i => n i))
    (hX : Format u (fun i => (X i fstV).toShape))
    (h : DWt S (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2)
      (fun p => r p.1 p.2) (fun p => w p.1 p.2) (fun p => F p.1 p.2))
    (hm : Regular u m)
    (hb : ∀ i, Label.ChainBound (l i) (m i))
    (hx : Moderate u (fun i => (X i fstV).d (x i)))
    (hy : Moderate u (fun i => (X i lastV).d (y i)))
    (s : ∀ i, Set (MPath (X i) (x i) (y i))) :
    (∀ i, Summable (fun p : s i => Mat.pathTerm (F i) p.val)) ∧
      S.Good u (fun i => ∑ k, r i k)
        (fun i => (∑ k, w i k) +
          (m i).phi ((X i fstV).d (x i)) ((X i lastV).d (y i)))
        (fun i => ∑' p : s i, Mat.pathTerm (F i) p.val) := by
  let g := (MPath.slackGrading hn h.regular hm hx hy
    (vertices (X := X) hX h)).subtype (fun i p => p ∈ s i)
  refine WSys.Law.series g.deg g.finite g.moderate ?_
  refine ((path_grade (X := X) hn h hm hb hx hy).reindex
    (fun q : Σ i, s i => ⟨q.1,q.2.val⟩)).of_le ?_
  intro q
  refine sub_le_sub_left ?_ _
  change (g.deg q.1 q.2 : ℝ) ≤ 2 * g.deg q.1 q.2
  linarith [show (0 : ℝ) ≤ g.deg q.1 q.2 by positivity]

lemma subpaths_bound
    (hn : Poly u (fun i => n i))
    (hX : Format u (fun i => (X i fstV).toShape))
    (h : DWt S (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2)
      (fun p => r p.1 p.2) (fun p => w p.1 p.2) (fun p => F p.1 p.2))
    (hm : Regular u m)
    (hb : ∀ i, Label.ChainBound (l i) (m i))
    (s : ∀ i y x, Set (MPath (X i) x y)) :
    DWt S u m (fun i => ∑ k, r i k) (fun i => ∑ k, w i k)
      (fun i => Mat.of fun y x => ∑' p : s i y x, Mat.pathTerm (F i) p.val) := by
  refine ⟨hX,(vertices (X := X) hX h).comp (fun i => ⟨i,lastV⟩),hm,?_⟩
  let J := MEntry (fun i => X i fstV) (fun i => X i lastV)
  have hu : Poly (Entry.param u) (fun e : J => u e.i) := Entry.poly u
  exact (subpath_series (X := fun e : J => X e.i) (l := fun e => l e.i)
    (r := fun e => r e.i) (w := fun e => w e.i) (F := fun e => F e.i)
    ((hn.comp Entry.i).mono hu)
    ((hX.comp Entry.i).mono hu)
    ((h.reindex (fun p : Σ e : J, Fin (n e.i) => ⟨p.1.i,p.2⟩)).mono (hu.comp Sigma.fst))
    ((hm.reindex Entry.i).mono hu) (fun e => hb e.i)
    (x := Entry.x) (y := Entry.y) (Entry.moderate_x u) (Entry.moderate_y u)
    (fun e => s e.i e.y e.x)).2

lemma subpaths
    (hn : Poly u (fun i => n i))
    (hX : Format u (fun i => (X i fstV).toShape))
    (h : DWt S (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2)
      (fun p => r p.1 p.2) (fun p => w p.1 p.2) (fun p => F p.1 p.2))
    (s : ∀ i y x, Set (MPath (X i) x y)) :
    DWt S u (fun i => Label.chain (l i))
      (fun i => ∑ k, r i k) (fun i => ∑ k, w i k)
      (fun i => Mat.of fun y x => ∑' p : s i y x, Mat.pathTerm (F i) p.val) :=
  subpaths_bound (X := X) hn hX h (Regular.chain hn h.regular)
    (fun _ => Label.chainBound_chain _) s

end DWt

section

variable {C : Type u₀} [Category.{v} C] {R : Type} [AddCommMonoid R] [SemilatticeSup R]
    [Preadditive C] [∀ A B : C, TopologicalSpace (A ⟶ B)]
    {S : WSys.{w} C R} [S.Law]
    {n : ℕ} {X : Fin (n+1) → DSeq C}
    {F : ∀ k : Fin n, Mat (X (src k)) (X (tgt k))}

lemma IsPropagator.summable_subpaths
    (h : ∀ k, IsPropagator S (F k))
    (y x) (s : Set (MPath X x y)) :
    Summable (fun p : s => Mat.pathTerm F p.val) := by
  choose l r h using h
  exact (DWt.subpath_series (X := fun _ : PUnit => X) (S := S)
    (F := fun _ => F) (l := fun _ => l) (r := fun _ => r)
    (w := fun _ _ => 0) (u := fun _ => 0) (x := fun _ => x) (y := fun _ => y)
    (.const ..) (.const ..) (DWt.of_finite (fun p => h p.2))
    (.const ..) (fun _ => Label.chainBound_chain _)
    (.const ..) (.const ..) (fun _ => s)).1 ⟨⟩

lemma IsPropagator.summablePath
    (h : ∀ k, IsPropagator S (F k)) : Mat.SummablePath F := by
  intro y x
  exact (Equiv.Set.univ _).summable_iff.mp (summable_subpaths h y x Set.univ)

/-- Identification of recursive composition with the full path expansion. -/
lemma IsPropagator.pathsOK [IsTopCat C]
    (h : ∀ k, IsPropagator S (F k)) : Mat.PathsOK F := by
  induction n with
  | zero => exact Mat.PathsOK.nil F
  | succ n ih =>
    exact Mat.PathsOK.cons (summablePath h) (ih (fun k => h (tgt k)))

end

namespace DWt

section

variable {C : Type u₀} {I : Type w} {u : I → ℝ} {n : I → ℕ}
    {X : ∀ i, Fin (n i+1) → DSeq C}
    {l : ∀ i, Fin (n i) → Label} {m : I → Label}
    [Category.{v} C] {R : Type} [AddCommMonoid R] [SemilatticeSup R]
    [Preadditive C] [∀ A B : C, TopologicalSpace (A ⟶ B)]
    {S : WSys.{w} C R} [S.Law]
    {F : ∀ i k, Mat (X i (src k)) (X i (tgt k))}
    {r : ∀ i, Fin (n i) → R} {w : ∀ i, Fin (n i) → ℝ}
    [IsTopCat C]

lemma pathsOK
    (h : DWt S (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2)
      (fun p => r p.1 p.2) (fun p => w p.1 p.2) (fun p => F p.1 p.2)) (i : I) :
    Mat.PathsOK (F i) :=
  IsPropagator.pathsOK (fun k => (h.toBound ⟨i,k⟩).isPropagator)

/-- Chain estimate with any admissible chain bound. -/
lemma chain_bound
    (hn : Poly u (fun i => n i))
    (hX : Format u (fun i => (X i fstV).toShape))
    (h : DWt S (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2)
      (fun p => r p.1 p.2) (fun p => w p.1 p.2) (fun p => F p.1 p.2))
    (hm : Regular u m)
    (hb : ∀ i, Label.ChainBound (l i) (m i)) :
    DWt S u m (fun i => ∑ k, r i k) (fun i => ∑ k, w i k)
      (fun i => Mat.chain (F i)) := by
  refine (subpaths_bound (X := X) hn hX h hm hb (fun _ _ _ => Set.univ)).congr ?_
  intro i
  ext y x
  exact ((Equiv.Set.univ _).hasSum_iff.mpr (pathsOK (X := X) h i y x)).tsum_eq

lemma chain
    (hn : Poly u (fun i => n i))
    (hX : Format u (fun i => (X i fstV).toShape))
    (h : DWt S (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2)
      (fun p => r p.1 p.2) (fun p => w p.1 p.2) (fun p => F p.1 p.2)) :
    DWt S u (fun i => Label.chain (l i))
      (fun i => ∑ k, r i k) (fun i => ∑ k, w i k)
      (fun i => Mat.chain (F i)) :=
  chain_bound (X := X) hn hX h (Regular.chain hn h.regular)
    (fun _ => Label.chainBound_chain _)

end

section

variable {C : Type u₀} [Category.{v} C] {R : Type} [AddCommMonoid R] [SemilatticeSup R]
    [Preadditive C] [∀ A B : C, TopologicalSpace (A ⟶ B)] [IsTopCat C]
    {S : WSys.{w} C R} [S.Law]
    {I : Type w} {X : I → DSeq C} {n : I → ℕ}
    {u : I → ℝ} {l m : I → Label} {r : I → R} {w : I → ℝ}
    {F : ∀ i, Mat (X i) (X i)}

lemma repeat_bound (h : DWt S u l r w F)
    (hn : Poly u (fun i => n i))
    (hm : Regular u m)
    (hb : ∀ i, Label.ChainBound (fun _ : Fin (n i) => l i) (m i)) :
    DWt S u m (fun i => n i • r i) (fun i => n i * w i)
      (fun i => Mat.chain (X := fun _ => X i) (fun _ : Fin (n i) => F i)) := by
  simpa using chain_bound (X := fun i _ => X i) (l := fun i _ => l i)
    (r := fun i _ => r i) (w := fun i _ => w i) (F := fun i _ => F i)
    hn h.source (h.reindex Sigma.fst) hm hb

lemma «repeat» (h : DWt S u l r w F)
    (hn : Poly u (fun i => n i)) :
    DWt S u (fun i => Label.chain (fun _ : Fin (n i) => l i))
      (fun i => n i • r i) (fun i => n i * w i)
      (fun i => Mat.chain (X := fun _ => X i) (fun _ : Fin (n i) => F i)) :=
  h.repeat_bound hn (Regular.chain hn (h.regular.reindex Sigma.fst))
    (fun _ => Label.chainBound_chain _)

lemma repeat_basic (h : DWt S u (fun _ => .basic) r w F)
    (hn : Poly u (fun i => n i)) :
    DWt S u (fun _ => .basic)
      (fun i => n i • r i) (fun i => n i * w i)
      (fun i => Mat.chain (X := fun _ => X i) (fun _ : Fin (n i) => F i)) := by
  apply h.repeat_bound hn (.const ..)
  intro i
  constructor <;> simp

end

end DWt

end BSD.Depth

/-! ## Applying the chain estimate: two edges -/

open CategoryTheory BSD.Bound

namespace BSD.Depth.Two

universe w v u₀

abbrev edges {α : Sort*} (a b : α) : Fin 2 → α :=
  consV a (fun _ => b)

abbrev verts {α : Sort*} (a b c : α) : Fin 3 → α :=
  consV a (edges b c)

lemma sum_edges {α : Type*} [AddCommMonoid α] (a b : α) : ∑ k, edges a b k = a + b :=
  Fin.sum_univ_two _

lemma chainBound (l m : Label) : Label.ChainBound (edges l m) (l * m) := by
  constructor
  · rw [Fin.sum_univ_two]; exact le_rfl
  · rw [Fin.sum_univ_two]; exact le_rfl
  · intro k
    rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
    · rw [show Finset.univ.filter (fun j : Fin 2 => j < 0) = ∅ by decide,
        Finset.sum_empty, neg_zero, Real.exp_zero, one_mul]
      exact le_max_left _ _
    · rw [show Finset.univ.filter (fun j : Fin 2 => j < 1) = {0} by decide,
        Finset.sum_singleton]
      exact le_max_right _ _

variable {C : Type u₀} [Category.{v} C]

abbrev arrows {X Y Z : DSeq C} (f : Mat X Y) (g : Mat Y Z) :
    ∀ k, Mat (verts X Y Z (src k)) (verts X Y Z (tgt k)) :=
  consV f (consV g (fun k => Fin.elim0 k))

variable {R : Type} [AddCommMonoid R] [SemilatticeSup R]
    [Preadditive C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    {S : WSys.{w} C R} [S.Law]
    {I : Type w} {X Y Z : I → DSeq C}
    {F : ∀ i, Mat (X i) (Y i)} {G : ∀ i, Mat (Y i) (Z i)}
    {u l m r r' w w'}

lemma join (h : DWt S u l r w F) (k : DWt S u m r' w' G) :
    DWt S (fun p : Σ _ : I, Fin 2 => u p.1)
      (fun p => edges (l p.1) (m p.1) p.2)
      (fun p => edges (r p.1) (r' p.1) p.2)
      (fun p => edges (w p.1) (w' p.1) p.2)
      (fun p => arrows (F p.1) (G p.1) p.2) := by
  apply DWt.of_slices
  intro j
  rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
  · exact h
  · exact k

end BSD.Depth.Two

end OAI.NumberTheory.BirchSwinnertonDyer
