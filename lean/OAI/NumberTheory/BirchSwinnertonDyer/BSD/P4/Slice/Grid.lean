module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CoverResolution.CoverResolution
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.WindowOps
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Int.Interval

/-!
# Exactness for formal faces: the box cover

Work at fixed root, cover the spoke-times vector space by boxes of
bounded overlap. The Čech terms are spaces of sections over
tests **supported** in the corresponding intersections (in each spoke).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice

open _root_.CategoryTheory CategoryTheory Limits P3.Stars SharedCat CoverResolution

variable {ι : Type} {p : Aster ι Unit → Prop} {a : Test p}

/-- Fixed face and root, with shrink arrows only. -/
public structure Fixed (a : Test p) where
  test : Test p
  face : test.face = a.face
  center : test.center = a.center

public instance : Preorder (Fixed a) where
  le b c := b.test.Shrink c.test
  le_refl _ := .refl _
  le_trans _ _ _ := Test.Shrink.trans

namespace Fixed

public lemma shrink {b c : Fixed a} (h : b ≤ c) : b.test.Shrink c.test := h

public abbrev incl (a : Test p) : Fixed a ⥤ Test p where
  obj b := b.test
  map f := homOfLE (shrink f.le).le

abbrev Spoke (a : Test p) := {i // a.Leaf i}

instance : Fintype (Spoke a) := by
  classical
  exact (a.face.finite_toSet.subset (fun _ h => h.1)).fintype

abbrev Boxes (a : Test p) := Spoke a → ℤ

lemma leaf (b : Fixed a) (i : Spoke a) : b.test.Leaf i.val := by
  change i.val ∈ b.test.face ∧ i.val ≠ b.test.center
  rw [b.face,b.center]
  exact i.property

lemma le {b c : Fixed a}
    (h : ∀ i : Spoke a, c.test.wind i.val ≤ b.test.wind i.val) : b ≤ c where
  face := b.face.trans c.face.symm
  sub := (b.face.trans c.face.symm).le
  center := b.center.trans c.center.symm
  wind i hi := h ⟨i, by
    change i ∈ a.face ∧ i ≠ a.center
    rwa [← b.face,← b.center]⟩

lemma times (b : Fixed a) {t} (ht : t ∈ b.test.times) (i : Spoke a) :
    0 < b.test.wind i.val (t i.val - t a.center) := by
  rw [← b.center]
  exact ht i.val (b.leaf i)

def select (h : ℝ) (t : ι → ℝ) : Boxes a :=
  fun i => ⌊(t i.val - t a.center) / h⌋

def piece (h : ℝ) (n : Boxes a) : Set (ι → ℝ) :=
  {t | select h t = n}

def band (h : ℝ) (n : ℤ) : Set ℝ :=
  Set.Ioo (n*h - h/4) ((n+1)*h + h/4)

variable {h : ℝ} (pos : 0 < h)

lemma floor_eq (pos : 0 < h) (u : ℝ) (n : ℤ) :
    ⌊u/h⌋ = n ↔ u ∈ Set.Ico (n*h) ((n+1)*h) := by
  rw [Int.floor_eq_iff,le_div_iff₀ pos,div_lt_iff₀ pos]; rfl

include pos in
lemma sector (n : Boxes a) : IsSector a.face (piece h n) := by
  have eq : piece h n = ⋂ i : Spoke a, {t : ι → ℝ |
      t i.val - t a.center ∈ Set.Ico (n i*h) ((n i+1)*h)} := by
    ext t
    simp [piece,select,funext_iff,floor_eq pos]
  rw [eq]
  exact IsSector.iInter fun i => .Ico i.property.1 a.mem _ _

include pos in
lemma cover (b : Fixed a) :
    ∃ s : Finset (Boxes a), b.test.times ⊆ ⋃ n ∈ s, piece h n := by
  classical
  choose u hu using fun i : Spoke a => (b.test.wind i.val).support_bound
  have f := Set.finite_Icc (fun i => ⌊-u i / h⌋) (fun i => ⌊u i / h⌋)
  refine ⟨f.toFinset, fun t ht => Set.mem_iUnion₂.mpr ⟨select h t, f.mem_toFinset.mpr ?_, rfl⟩⟩
  have bd i := abs_le.mp (hu i _ (b.times ht i))
  exact ⟨fun i => Int.floor_mono (div_le_div_of_nonneg_right (bd i).1 pos.le),
    fun i => Int.floor_mono (div_le_div_of_nonneg_right (bd i).2 pos.le)⟩

lemma uniq (pos : 0 < h) {x : ℝ} {m n : ℤ}
    (hm : x ∈ band h m) (hn : x ∈ band h n) (e : m % 2 = n % 2) : m = n := by
  obtain ⟨hm,hm'⟩ := hm; obtain ⟨hn,hn'⟩ := hn
  have u : (m : ℝ) < n+2 := (mul_lt_mul_iff_left₀ pos).mp (by linarith)
  have v : (n : ℝ) < m+2 := (mul_lt_mul_iff_left₀ pos).mp (by linarith)
  norm_cast at u v
  omega

def inside (h : ℝ) (n : Boxes a) (w : ι → Window) : Prop :=
  ∀ i, tsupport (w i.val) ⊆ band h (n i)

def U (h : ℝ) (n : Boxes a) : Set (Fixed a) :=
  {b | inside h n b.test.wind}

include pos in
lemma overlap (s : Finset (Boxes a)) (b : Region (U h) s) (t) (ht : t ∈ b.val.test.times) :
    s.card ≤ 2 ^ Fintype.card (Spoke a) := by
  classical
  have inBand (n : Boxes a) (hn : n ∈ s) (i : Spoke a) :
      t i.val - t a.center ∈ band h (n i) :=
    b.property _ hn i (subset_tsupport _ (b.val.times ht i).ne')
  let color (n : Boxes a) (i) := decide (n i % 2 = 0)
  have hj : Set.InjOn color ↑s := by
    intro m hm n hn e
    funext i
    apply uniq pos (inBand m hm i) (inBand n hn i)
    have := congrFun e i
    simp [color] at this
    omega
  simpa using Finset.card_le_card_of_injOn color (fun _ _ => Finset.mem_univ _) hj

variable {B : Base ι Unit} (stage : Stage B (3*h) p)

include pos stage

lemma make (n : Boxes a) (w : ι → Window) (hw : inside h n w) :
    ∃ b : Fixed a, b.test.wind = w := by
  let A : Aster ι Unit := { a.val with wind := fun i _ => w i }
  refine ⟨⟨⟨A, stage.short_le _ ⟨⟨(stage.valid _ a.property).1, fun _ => B.palette.const _⟩,
    fun i hi => ?_⟩⟩, rfl, rfl⟩, rfl⟩
  let k := n ⟨i,hi⟩
  exact ⟨k*h - h/4, (k+1)*h + h/4, by linarith, fun _ t ht =>
    Set.Ioo_subset_Icc_self (hw ⟨i,hi⟩ (subset_tsupport _ ht.ne'))⟩

lemma cofiltered (s : Finset (Boxes a)) (hs : s.Nonempty) :
    IsCofiltered (Region (U h) s) := by
  obtain ⟨n,hn⟩ := hs
  have build w (hw : ∀ k ∈ s, inside h k w) :
      ∃ b : Region (U h) s, b.val.test.wind = w := by
    obtain ⟨b,rfl⟩ := make pos stage n w (hw n hn)
    exact ⟨⟨b,hw⟩, rfl⟩
  have : Nonempty (Region (U h) s) := by
    obtain ⟨b,-⟩ := build (fun _ => 0) (fun _ _ _ => by
      change tsupport (0 : ℝ → ℝ) ⊆ _
      rw [tsupport_zero]
      exact Set.empty_subset _)
    exact ⟨b⟩
  have : IsCodirectedOrder (Region (U h) s) := by
    constructor
    intro b c
    obtain ⟨d,hd⟩ := build (fun i => b.val.test.wind i + c.val.test.wind i)
      (fun k hk i => (tsupport_add _ _).trans
        (Set.union_subset (b.property k hk i) (c.property k hk i)))
    refine ⟨d, le (fun i => ?_), le (fun i => ?_)⟩ <;> rw [hd]
    · exact le_add_of_nonneg_right (Window.zero_le _)
    · exact le_add_of_nonneg_left (Window.zero_le _)
  infer_instance

omit stage in
lemma fringe (n : ℤ) :
    ∃ w : Window, (∀ u, w u ≤ 1) ∧ tsupport w ⊆ band h n ∧
      ∀ u, ⌊u/h⌋ = n → w u = 1 := by
  have hp : 0 < h/10 := by positivity
  let l := n*h - h/10
  let r := (n+1)*h + h/10
  let w := Window.plateau l r (h/10)
  refine ⟨w,fun _ => Window.plateau_le_one ..,?_,?_⟩
  · have : tsupport w ⊆ Set.Icc (l-h/10) (r+h/10) :=
      closure_minimal (fun u hu =>
        Set.Ioo_subset_Icc_self ((Window.plateau_pos hp).mp
          (lt_of_le_of_ne (w.nonneg _) (Ne.symm hu)))) isClosed_Icc
    intro u hu
    obtain ⟨h1,h2⟩ := this hu
    unfold l at h1; unfold r at h2
    constructor <;> linarith
  · intro u hu
    obtain ⟨h1,h2⟩ := (floor_eq pos _ _).mp hu
    exact Window.plateau_one hp ⟨by unfold l; linarith, by unfold r; linarith⟩

lemma push (n : Boxes a) :
    ∃ e : Fixed a → Fixed a, Monotone e ∧ (∀ b, e b ∈ U h n) ∧
      (∀ k b, b ∈ U h k → e b ∈ U h k) ∧
      ∀ b : Fixed a, b.test.Clip (e b).test (piece h n) := by
  classical
  let k (i : ι) : ℤ := if hi : a.Leaf i then n ⟨i,hi⟩ else 0
  have val (i : Spoke a) : k i.val = n i := _root_.dite_eq_left i.property
  choose w sm sup one using fun i => fringe pos (k i)
  have hw (b : Fixed a) : inside h n (fun i => b.test.wind i * w i) := by
    intro i
    rw [← val]
    exact tsupport_mul_subset_right.trans (sup i.val)
  choose e he using fun b => make pos stage n _ (hw b)
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · intro b c h
    refine le (fun i => ?_)
    rw [he,he]
    exact fun t => mul_le_mul_of_nonneg_right ((shrink h).wind (b.leaf i) t) ((w _).nonneg t)
  · intro b
    change inside _ _ (e b).test.wind
    rw [he]; exact hw b
  · intro m b hb i
    rw [he]
    exact tsupport_mul_subset_left.trans (hb i)
  · intro b
    have sh : b ≤ e b := by
      refine le (fun i => ?_)
      rw [he]
      exact fun t => mul_le_of_le_one_right (Window.nonneg ..) (sm _ t)
    refine ⟨sh,(sector pos n).mono b.face.ge, fun t ht i hi => ?_⟩
    rw [he, b.center, Window.mul_apply, one, mul_one]
    let j : Spoke a := ⟨i, by
      change i ∈ a.face ∧ i ≠ a.center
      rwa [← b.face, ← b.center]⟩
    exact (congrFun (show select h t = n from ht) j).trans (val j).symm

variable {C : Type*} [Category* C] [Abelian C]

lemma product (a : Test p) {X : Slice p C} (l : X.Laws) :
    LocalProduct (U h) (incl a ⋙ l.system) := by
  have good (n : Boxes a) (b : Fixed a) := (sector pos n).mono b.face.ge
  have dj (m n : Boxes a) (hne : m ≠ n) : Disjoint (piece h m) (piece h n) :=
    Set.disjoint_left.mpr fun t (hm : select h t = m) hn => hne (hm.symm.trans hn)
  let cut (n : Boxes a) : incl a ⋙ l.system ⟶ incl a ⋙ l.system :=
    { app := fun b => X.cut b.test (piece h n)
      naturality := fun b _ f => l.arr_cut (shrink f.le).le (good n b) }
  apply localProduct_of_idempotents _ _ cut
  · intro n; ext b; exact l.cut_idem (good n b)
  · intro m n ne; ext b
    exact (l.proj _).comp_of_disjoint (good m b) (good n b) (dj m n ne)
  · intro b
    obtain ⟨s,hs⟩ := cover pos b
    refine ⟨s, ((l.proj _).biUnion (fun n (_ : n ∈ s) => good n b)
      (fun _ _ _ _ e => dj _ _ e)).symm.trans ?_⟩
    exact l.cut_eq_id (.biUnion (fun n _ => good n b)) hs
  · intro n
    obtain ⟨e,m,u,v,c⟩ := push pos stage n
    exact ⟨e, fun b => (c b).toShrink, m,u,v,
      fun b => ⟨_,l.arr_inv (c b),l.inv_arr (c b)⟩⟩

omit pos stage

variable {A : Type*} [Category* A] [HasZeroMorphisms A]
  [HasLimitsOfSize.{0,0} C] [AB5StarOfSize.{0,0} C]
  {K L : CochainComplex A ℤ} {f : K ⟶ L}

public lemma testQi (dp : Domain B p) (X : A ⥤ Fixed a ⥤ C)
    [X.PreservesZeroMorphisms]
    (terms : ∀ t, ∃ (Y : Slice p C) (l : Y.Laws), X.obj t = incl a ⋙ l.system)
    (q : ∀ b, TestQi f (X ⋙ (evaluation _ _).obj b)) :
    TestQi f (X ⋙ lim) := by
  obtain ⟨ℓ,d⟩ := dp
  have ph : 0 < ℓ/3 := by linarith [d.pos]
  have s : Stage B (3*(ℓ/3)) p := by rwa [show 3*(ℓ/3) = ℓ by ring]
  refine testQi_lim _ (cofiltered ph s) X ?_ (2 ^ Fintype.card (Spoke a)) ?_ q
  · intro t
    obtain ⟨_,l,eq⟩ := terms t
    rw [eq]
    exact product ph s _ l
  · intro t u hu b
    obtain ⟨_,l,eq⟩ := terms t
    rw [eq]
    exact l.isZero (a := b.val.test) (Set.eq_empty_of_forall_notMem (
      fun x hx => hu.not_ge (overlap ph u b x hx)))

end Fixed

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice
