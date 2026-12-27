module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Augment
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Twists
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SliceExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.BundleSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.SpanSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Decomp


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

variable {ι : Type*} [LinearOrder ι]
variable {K L : Finset ι} {i j : ι}

namespace Row

/-- Predecessor row (cube incidence with minus sign
from the permanent last vertex). -/
def cell (K : Finset ι) : Cell (Subsets K) where
  deg := (cubeFr K).deg
  inc s t := -(cubeFr K).inc s t
  le h := (cubeFr K).le (neg_ne_zero.mp h)
  step h := (cubeFr K).step (neg_ne_zero.mp h)
  finite _ := Set.toFinite _
  sq s t := by simpa only [neg_mul_neg] using (cubeFr K).sq s t

lemma deg (s : Subsets K) : (cell K).deg s = s.val.card := rfl

lemma inc (s t : Subsets K) : (cell K).inc s t = -Cube.inc s.val t.val := rfl

def bot (K : Finset ι) : Subsets K := ⟨∅, Finset.empty_subset _⟩

lemma deg_bot : (cell K).deg (bot K) = 0 := rfl

lemma eq_bot {s : Subsets K} (h : (cell K).deg s = 0) : s = bot K := by
  simp [deg] at h; exact Subtype.ext h

omit [LinearOrder ι] in
lemma emptySubsingleton : Subsingleton (Subsets (∅ : Finset ι)) :=
  ⟨fun s t => Subtype.ext (by
    have hs := s.property; have ht := t.property; simp at hs ht; rw [hs,ht])⟩

/-- Slice the row along one edge. Same as CubeFr.Slice.direction
with sign flipped on the top. -/
def slice (h : CubeFr.Slice K L i) : (cell K).Direction (cell L) where
  e := h.equiv
  sign p := if p.fst then -Cube.signUnit i p.snd.val else 1
  deg := h.direction.deg
  inc := by
    rintro ⟨_|_,x⟩ ⟨_|_,y⟩
    · simp [inc]
    · simp [Cell.prod_inc, inc, Cube.inc_up (h.absent x) (h.absent y),
        Subtype.val_inj]
      split <;> simp [*]
    · simp [Cell.prod_inc, inc, Cube.inc_down (h.absent y)]
    · simpa [inc] using Cube.inc_insert_insert (h.absent x) (h.absent y)

end Row

/-- Embed a subfan. -/
def subfanEmb (u : L ⊆ K) : Cell.Embedding (fan L) (fan K) where
  e :=
    { toFun := subfan u
      inj' := fun _ _ h => Subtype.ext (congrArg (fun z : Faces K => z.val) h)
      map_rel_iff' := Iff.rfl }
  deg _ := rfl
  inc _ _ := rfl

lemma subfanEmb_range (u : L ⊆ K) (s : Faces K) :
    s ∈ Set.range (subfanEmb u) ↔ s.val ⊆ L := by
  constructor
  · rintro ⟨t, rfl⟩; exact t.property.1
  · exact fun h => ⟨⟨s.val, h, s.property.2⟩, rfl⟩

namespace Snoc

variable (w : Snoc L K j)

include w

lemma absent (s : Subsets L) : j ∉ s.val := fun h => w.not_mem (s.property h)

def add (s : Subsets L) : Faces K :=
  ⟨insert j s.val, Finset.insert_subset w.mem (s.property.trans w.sub),
    Finset.insert_nonempty ..⟩

lemma apex (s : Subsets L) : apex (w.add s) = j :=
  le_antisymm (w.le (apex_in _)) (le_apex (Finset.mem_insert_self ..))

lemma fringe (s : Subsets L) : fringe (w.add s) = s.val := by
  rw [Snake.fringe, apex]
  exact Finset.erase_insert (w.absent s)

lemma add_le {s t : Subsets L} : w.add s ≤ w.add t ↔ s ≤ t := by
  refine ⟨fun h => ?_, Finset.insert_subset_insert j⟩
  change s.val ⊆ t.val
  rw [← w.fringe s, ← w.fringe t, Snake.fringe, Snake.fringe, apex, apex]
  exact Finset.erase_subset_erase _ h

lemma sign (s : Subsets L) : Cube.sign j s.val = 1 := by
  have h : (s.val.filter (j < ·)) = ∅ :=
    Finset.filter_false_of_mem (fun _ hi => not_lt_of_ge (w.lt (s.property hi)).le)
  simp [Cube.sign, h]

/-- Row on the last vertex. -/
def row : Cell.Embedding (Row.cell L) (fan K) where
  e := OrderEmbedding.ofMapLEIff w.add fun _ _ => w.add_le
  deg s := by
    rw [Row.deg, ← fringe_card]
    exact congrArg (fun u => (u.card : ℤ)) (w.fringe s).symm
  inc s t := by
    have := Cube.inc_insert_insert (w.absent s) (w.absent t)
    rw [w.sign, w.sign, mul_one, one_mul] at this
    exact this

lemma range_low (s : Faces K) :
    s ∈ Set.range (subfanEmb w.sub) ↔ j ∉ s.val := by
  rw [subfanEmb_range]
  refine ⟨fun h hj => w.not_mem (h hj), fun h _ hx => ?_⟩
  rcases w.cases (s.property.1 hx) with hv|rfl
  · exact hv
  · exact (h hx).elim

lemma range_high (s : Faces K) :
    s ∈ Set.range w.row ↔ j ∈ s.val := by
  constructor
  · rintro ⟨t, rfl⟩; exact Finset.mem_insert_self ..
  · intro h
    have g : s.val.erase j ⊆ L := by rw [← w.erase]; exact Finset.erase_subset_erase _ s.property.1
    exact ⟨⟨_, g⟩, Subtype.ext (Finset.insert_erase h)⟩

lemma splitRow : Cell.Decomp (subfanEmb w.sub) w.row where
  isCompl := by
    have hx : Set.range (subfanEmb w.sub) = (Set.range w.row)ᶜ := by
      ext; rw [w.range_low, Set.mem_compl_iff, w.range_high]
    rw [hx]; exact isCompl_compl.symm
  lower := (subfanEmb _).lower (fun _ _ h hx => (w.range_low _).mpr
    (fun hj => (w.range_low _).mp hx (h hj)))

end Snoc
end BSD.P4.Snake

namespace BSD.P4.Snake

variable {ι T C : Type*} [LinearOrder ι] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

variable {K L : Finset ι} {i j k : ι} {F G : List (Edge ι)}

variable {D : Type*} [Category* D] [Abelian D]

open _root_.HomologicalComplex HomologicalComplex

namespace Row

/-- A cube where adjoining i imposes the regular cut c i. -/
def Regular (R : Subsets K ⥤ T ⥤ C) (c : ι → Cut T) :=
  ∀ ⦃s t : Subsets K⦄ (h : s ≤ t) (i : ι), i ∉ s.val → insert i s.val = t.val →
    IsSES (inMul (R.obj s) (c i)) (R.map (homOfLE h))

variable {R : Subsets K ⥤ T ⥤ C} {c : ι → Cut T}
variable (M : (T ⥤ C) ⥤ CochainComplex D ℤ)

/-- A recovery of the all-cuts twist via row. -/
structure Recovery (R : Subsets K ⥤ T ⥤ C) (p : Cut T) where
  f : M.obj (tw (R.obj (bot K)) (-(p : T))) ⟶ (cell K).total (R ⋙ M)
  quasi : QuasiIso f
  π (n : ℤ) : f.f n ≫ (cell K).totalπ (R ⋙ M) n n (bot K) =
    (M.map (inMul (R.obj (bot K)) p)).f n
  zero (n q : ℤ) (s : Subsets K) (ne : n ≠ q) :
    f.f n ≫ (cell K).totalπ (R ⋙ M) n q s = 0

attribute [instance] Recovery.quasi
attribute [reassoc] Recovery.π Recovery.zero

omit [Abelian C] in
lemma empty (R : Subsets (∅ : Finset ι) ⥤ T ⥤ C) :
    Nonempty (Recovery M R 0) := by
  have := emptySubsingleton (ι := ι)
  let e := (cell ∅).unitIso (R ⋙ M) (bot ∅) deg_bot
  let g := M.map (inMul (R.obj (bot ∅)) 0)
  refine ⟨⟨g ≫ e.inv, inferInstance, fun n => ?_, fun n q s ne => ?_⟩⟩
  · erw [comp_f, Category.assoc, ← Cell.unitIso_hom_f _ _ _ deg_bot,
      ← comp_f, e.inv_hom_id, id_f, Category.comp_id]
  · obtain rfl : s = bot ∅ := Subsingleton.elim ..
    rw [Cell.totalπ_zero _ _ (by simpa only [deg_bot, sub_zero]), comp_zero]

section
variable (w : CubeFr.Slice K L i)

lemma Regular.bottom (h : Regular R c) : Regular ((slice w).lo R) c :=
  fun _ _ l => h (w.bottom.monotone l)

abbrev dip (w : CubeFr.Slice K L i) (p : Cut T) (R : Subsets K ⥤ T ⥤ C) :=
  (slice w).lo R ⋙ (twFunctor (-(p : T)) ⋙ M)

/-- Bottom multiplying by the slice cut. -/
def kernel (p : Cut T) (R : Subsets K ⥤ T ⥤ C) :
    dip M w p R ⟶ (slice w).lo (R ⋙ M) where
  app s := M.map (inMul (R.obj (w.bottom s)) p)
  naturality s t f := by
    dsimp only [dip, Cell.Direction.lo, Functor.comp_map]
    erw [← M.map_comp, ← M.map_comp]
    congr 1
    ext; exact ((R.map _).naturality _).symm

variable [PreservesFiniteLimits M] [PreservesFiniteColimits M]

lemma ses (h : Regular R c) :
    IsSES (kernel M w (c i) R) ((slice w).transition (R ⋙ M)) :=
  .of_app fun s => (h (w.le s) i (w.absent s) rfl).map M

omit [PreservesFiniteLimits M] [PreservesFiniteColimits M] in
private lemma qcomp {X Y Z : CochainComplex D ℤ} {f : X ⟶ Y} {g : Y ⟶ Z}
    (_ : QuasiIso f) (_ : QuasiIso g) : QuasiIso (f ≫ g) := quasiIso_comp _ _

lemma merge (h : Regular R c) (p : Cut T)
    (r : Recovery (twFunctor (-(c i : T)) ⋙ M) ((slice w).lo R) p) :
    Nonempty (Recovery M R (c i + p)) := by
  let left := M.map (inSplit (R.obj (bot K)) (c i) p).hom
  let right := (slice w).totalKernelIncl _ _ (ses M w h).zero
  have : QuasiIso right := (slice w).quasiIso_totalKernelIncl (ses M w h)
  refine ⟨⟨left ≫ r.f ≫ right,
    qcomp (f := left) inferInstance (qcomp r.quasi this), fun n => ?_, fun n q s ne => ?_⟩⟩
  all_goals erw [comp_f, comp_f, Category.assoc, Category.assoc]
  · erw [(slice w).totalKernelIncl_bottom _ _ (ses M w h).zero n n (bot L),
      one_smul, r.π_assoc, Functor.comp_map,
      ← comp_f, ← comp_f, ← M.map_comp, ← M.map_comp,
      inSplit_mul]
    rfl
  · obtain ⟨⟨_|_,t⟩,rfl⟩ := (slice w).e.surjective s
    · erw [(slice w).totalKernelIncl_bottom _ _ (ses M w h).zero n q t,
        one_smul, r.zero_assoc n q t ne, zero_comp, comp_zero]
    · erw [(slice w).totalKernelIncl_top _ _ (ses M w h).zero n q t, comp_zero, comp_zero]

end

/-- Integrated resolution along the predecessor star. -/
lemma recover [PreservesFiniteLimits M] [PreservesFiniteColimits M] (h : Regular R c) :
    Nonempty (Recovery M R (∑ i ∈ K, c i)) := by
  induction K using Snoc.induction generalizing M with
  | empty =>
    rw [Finset.sum_empty]
    exact empty M R
  | step L K i w ih =>
    let s : CubeFr.Slice K L i := ⟨w.not_mem, w.eq.symm⟩
    have := comp_preservesFiniteLimits (twFunctor (-(c i : T))) M
    have := comp_preservesFiniteColimits (twFunctor (-(c i : T))) M
    obtain ⟨r⟩ := ih (twFunctor (-(c i : T)) ⋙ M) (h.bottom s)
    have eq : ∑ i ∈ K, c i = c i + ∑ i ∈ L, c i := by
      rw [w.eq, Finset.sum_insert w.not_mem]
    rw [eq]
    exact merge M s h _ r

end Row
end BSD.P4.Snake

namespace BSD.P4.Snake

variable {ι T C : Type*} [LinearOrder ι] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T}

variable {K L : Finset ι} {i j k : ι} {F G : List (Edge ι)}

variable {D : Type*} [Category* D] [Abelian D]

open _root_.HomologicalComplex HomologicalComplex

namespace Impl

lemma iso_hop (X : PosSys S C K) (hi : i ∈ K) (hj : j ∈ K)
    (eq : i = j) (e : i < j → S.Covers F [(i,j)]) :
    IsIso (X.hop hi hj eq.le e) := by
  subst j; simp; infer_instance

lemma row_regular (X : PosSys S C K) (w : Snoc L K j) :
    Row.Regular (w.row.pull X.faces) (fun i => S.cut (i,j)) := by
  intro s t h i hi eq
  let u : Faces K := w.row s
  let v : Faces K := w.row t
  have le : u ≤ v := w.row.e.monotone h
  have eu : apex u = j := w.apex s
  have ev : apex v = j := w.apex t
  have fu : fringe u = s.val := w.fringe s
  have fv : fringe v = t.val := w.fringe t
  have forest : Forest ((i,j) :: rays u) := by
    refine forest_cons.mpr ⟨fun _ he => ?_, forest_rays _⟩
    rw [mem_rays, fu] at he
    exact fun (e : _ = i) => hi (e ▸ he.1)
  have iff (e : Edge ι) : e ∈ rays v ↔ e ∈ ((i,j) :: rays u) := by
    rcases e with ⟨x,y⟩
    simp [mem_rays, eu, ev, fu, fv, ← eq, or_and_right]
  have c := (X.v (apex_in u)).ses_one (G := rays v) forest
    (.subset fun e => (iff e).mpr) (.subset fun e => (iff e).mp)
  let g := X.hop (apex_in u) (apex_in v) (apex_mono le) (cover_ray (le (apex_mem u)))
  have : IsIso g := iso_hop X _ _ (eu.trans ev.symm) _
  change IsSES (inMul ((X.v (apex_in u)).slot (rays u)) (S.cut (i,j)))
    ((X.v (apex_in u)).res (X.guard.rays_mono le) ≫ g)
  exact c.of_iso (.refl _) (.refl _) (asIso g) (by simp) (by simp)

lemma leg_iso (X : PosSys S C K) (s : Faces K) (hs : (fan K).deg s = 0)
    (hi : i ∈ K) (eq : apex s = i) :
    ∃ e : (X.v hi).obj ≅ X.faces.obj s,
      X.strand s = (X.leg hi).hom ≫ e.hom := by
  subst i
  have : IsIso ((X.v hi).π (rays s)) := by
    rw [rays_empty s hs]
    exact inferInstanceAs (IsIso (𝟙 (X.v hi).obj))
  let e := asIso ((X.v hi).π (rays s))
  exact ⟨e, rfl⟩

variable (X : PosSys S C K) (M : (T ⥤ C) ⥤ CochainComplex D ℤ)
    [PreservesFiniteLimits M] [PreservesFiniteColimits M]
    (w : Snoc L K j)

lemma row_square :
    ∃ f : M.obj (tw (X.v w.mem).obj (-(S.div L j : T))) ⟶
        (Row.cell L).total (w.row.pull (X.faces ⋙ M)),
      QuasiIso f ∧
      M.map (X.step w).gr ≫ X.aug M =
        f ≫ w.row.totalIncl (X.faces ⋙ M) w.splitRow.upper := by
  have hd : (fan K).deg (w.row (Row.bot L)) = 0 := by rw [← w.row.deg, Row.deg_bot]
  obtain ⟨e, he⟩ := leg_iso X (w.row (Row.bot L)) hd w.mem (w.apex _)
  obtain ⟨r⟩ : Nonempty (Row.Recovery M (w.row.pull X.faces) (S.div L j)) := by
    rw [Scene.div_eq]; exact Row.recover M (row_regular X w)
  let d := twMap e.hom (-(S.div L j : T))
  refine ⟨M.map d ≫ r.f, ?_, ?_⟩
  · exact quasiIso_comp (M.map d) r.f (hφ' := r.quasi)
  ext n
  apply Cell.totalπ_ext
  intro q s hs
  erw [comp_f, comp_f, comp_f, Category.assoc, Category.assoc, Category.assoc]
  rcases w.splitRow.cover s with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · erw [w.row.totalIncl_totalπ_zero _ _ _ _ _ (w.splitRow.left t), comp_zero, comp_zero]
    rcases eq_or_ne n q with rfl|ne
    · erw [X.aug_π _ _ _ (show (fan K).deg (subfanEmb w.sub t) = 0 by omega),
        ← comp_f, ← M.map_comp, ← X.res_strand w.sub t,
        (X.step w).ses.zero_assoc, zero_comp, M.map_zero, zero_f]
    · erw [X.aug_π_zero _ _ _ _ ne, comp_zero]
  · erw [w.row.totalIncl_totalπ]
    rcases eq_or_ne n q with rfl|ne
    · obtain rfl : t = Row.bot L := Row.eq_bot (by rw [w.row.deg]; omega)
      erw [r.π, X.aug_π _ _ _ hd, he,
        ← comp_f, ← comp_f, ← M.map_comp, ← M.map_comp, (X.step w).comm_assoc,
        inMul_nat]
    · erw [r.zero _ _ _ ne, X.aug_π_zero _ _ _ _ ne, comp_zero, comp_zero]

public lemma quasiIso_aug : QuasiIso (X.aug M) := by
  induction K using Snoc.induction with
  | empty =>
    have hz : IsZero ((fan ∅).total (X.faces ⋙ M)) := by
      rw [IsZero.iff_id_eq_zero]; ext n; apply Cell.totalπ_ext
      intro _ s _
      have := apex_in s
      simp at this
    have := (M.map_isZero X.isZero).isIso hz (X.aug M)
    infer_instance
  | step L K j w ih =>
    obtain ⟨f, q, hf⟩ := row_square X M w
    have ladder := ((X.step w).ses.map M).ladder
      (w.splitRow.totalSES (X.faces ⋙ M)) f (X.aug M) ((X.sub w.sub).aug M)
      hf.symm (X.res_aug M w.sub).symm
    exact ladder.quasiIso₂ q (ih (X.sub w.sub))

end Impl
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
