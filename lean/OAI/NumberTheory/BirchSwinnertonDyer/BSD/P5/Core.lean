module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.Plateau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PondCore


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5

open P3.Stars P4 P4.Slice CategoryTheory

structure Rack where
  axes : Set ℝ
  span : ℝ
  center : ℝ

namespace Rack

def base (r : Rack) : Base ℝ Unit := ⟨r.axes, .mono _⟩

def domain (r : Rack) (a : Aster ℝ Unit) : Prop :=
  r.base.Short r.span a ∧ a.root = r.center

abbrev Test (r : Rack) := Slice.Test r.domain

variable {r : Rack}

namespace Test

lemma root (a : Test r) : a.center = r.center := a.2.2
lemma root_mem (a : Test r) : r.center ∈ a.face := a.root ▸ a.mem

lemma axes (a : Test r) : ↑a.face ⊆ r.axes := a.2.1.1.1
lemma leaf_iff {a : Test r} {i} : a.Leaf i ↔ i ∈ a.face ∧ i ≠ r.center := by
  rw [← a.root]; rfl

lemma short {a : Test r} {i} (hi : a.Leaf i) :
    ShortWind r.span (fun _ : Unit => a.wind i) :=
  a.2.1.2 _ hi


def mk (r : Rack) (face : Finset ℝ) (mem : r.center ∈ face)
    (axes : ↑face ⊆ r.axes)
    (w : ℝ → Window)
    (short : ∀ i ∈ face, i ≠ r.center → ShortWind r.span (fun _ : Unit => w i)) :
    Test r :=
  ⟨⟨face, r.center, mem, fun i _ => w i⟩,
    ⟨⟨axes, fun _ => ⟨_, rfl⟩⟩, fun i hi => short i hi.1 hi.2⟩, rfl⟩

variable {a b : Test r} {i j : ℝ}

/-- Add several leaves. -/
structure Sprout (a b : Test r) : Prop where
  sub : a.face ⊆ b.face
  wind ⦃i : ℝ⦄ : a.Leaf i → b.wind i = a.wind i

lemma Sprout.restrict (h : a.Sprout b) : a.Restrict b :=
  ⟨h.sub, a.root.trans b.root.symm, fun _ hi => (h.wind hi).le⟩

lemma Sprout.leaf (h : a.Sprout b) (hi : a.Leaf i) : b.Leaf i :=
  h.restrict.leaf hi

lemma Sprout.le (h : a.Sprout b) : a ≤ b :=
  h.restrict.le

lemma sprout_of_graft (h : a.Graft b j) : a.Sprout b :=
  ⟨h.restrict.sub, h.wind⟩

lemma Sprout.trans {c} (h : a.Sprout b) (k : b.Sprout c) : a.Sprout c :=
  ⟨h.sub.trans k.sub, fun _ hi => (k.wind (h.leaf hi)).trans (h.wind hi)⟩

lemma Sprout.refl (a : Test r) : a.Sprout a := ⟨le_rfl, fun _ _ => rfl⟩

/-- Subtest on a smaller face. -/
def on (a : Test r) (s : Finset ℝ) (mem : r.center ∈ s) (h : s ⊆ a.face) :
    Test r :=
  .mk r s mem (fun _ hi => a.axes (h hi)) a.wind
    (fun _ hi ne => short (leaf_iff.mpr ⟨h hi,ne⟩))

lemma on_sprout (a : Test r) (s mem h) : (a.on s mem h).Sprout a :=
  ⟨h, fun _ _ => rfl⟩

def erase (a : Test r) (hi : a.Leaf i) : Test r :=
  a.on (a.face.erase i)
    (Finset.mem_erase.mpr ⟨(leaf_iff.mp hi).2.symm,a.root_mem⟩)
    (Finset.erase_subset _ _)

lemma graft_erase (a : Test r) (hi : a.Leaf i) : (a.erase hi).Graft a i :=
  ⟨Finset.notMem_erase _ _, (Finset.insert_erase hi.1).symm, a.root, fun _ _ => rfl⟩

lemma graft_leaf (h : a.Graft b i) : b.Leaf i :=
  leaf_iff.mpr ⟨by rw [h.face]; exact Finset.mem_insert_self ..,
    fun eq => h.fresh (eq.symm ▸ a.root_mem)⟩

lemma graft_leaf_iff (h : a.Graft b i) : b.Leaf j ↔ j = i ∨ a.Leaf j := by
  by_cases e : j = i
  · simp [e,graft_leaf h]
  · simp [leaf_iff,h.face,e]


lemma restrict_base {a' b' : Test r}
    (h : a.Graft b i) (h' : a'.Graft b' i) (g : b.Restrict b') :
    a.Restrict a' where
  sub _ hj :=
    ((show _ ∈ insert i a'.face from h'.face ▸ g.sub (h.restrict.sub hj))
      |> Finset.mem_insert.mp).resolve_left (ne_of_mem_of_not_mem hj h.fresh)
  center := a.root.trans a'.root.symm
  wind j hj := by
    have hj' : a'.Leaf j :=
      ((graft_leaf_iff h').mp (g.leaf (h.restrict.leaf hj))).resolve_left
        (ne_of_mem_of_not_mem hj.1 h.fresh)
    rw [← h'.wind hj', ← h.wind hj]
    exact g.wind (h.restrict.leaf hj)

lemma restrict_lift {a' b' : Test r}
    (h : a.Graft b i) (h' : a'.Graft b' i)
    (g : a.Restrict a') (le : b'.wind i ≤ b.wind i) :
    b.Restrict b' where
  sub := by rw [h.face,h'.face]; exact Finset.insert_subset_insert _ g.sub
  center := b.root.trans b'.root.symm
  wind j hj := by
    rcases (graft_leaf_iff h).mp hj with rfl|hj
    · exact le
    · rw [h.wind hj, h'.wind (g.leaf hj)]
      exact g.wind hj

/-- Update one window. -/
def edit (a : Test r) (i : ℝ) (w : Window)
    (h : a.Leaf i → ShortWind r.span (fun _ : Unit => w)) : Test r :=
  .mk r a.face a.root_mem a.axes (Function.update a.wind i w)
    (fun j hj ne => by
      have q := leaf_iff.mpr ⟨hj,ne⟩
      by_cases e : j = i
      · subst j; simpa using h q
      · simpa [e] using short q)


def add (a : Test r) (i : ℝ) (w : Window)
    (axis : i ∈ r.axes) (sw : ShortWind r.span (fun _ : Unit => w)) : Test r :=
  .mk r (insert i a.face) (Finset.mem_insert_of_mem a.root_mem)
    (by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact axis
      · exact a.axes hj)
    (Function.update a.wind i w)
    (by
      intro j hj ne
      by_cases e : j = i
      · subst j; simpa using sw
      · simpa [e] using short (leaf_iff.mpr ⟨(Finset.mem_insert.mp hj).resolve_left e,ne⟩))

lemma wind_add (a : Test r) (i w hi sw) :
    (a.add i w hi sw).wind i = w := Function.update_self ..

lemma graft_add (a : Test r) (notMem : i ∉ a.face) (w hi sw) :
    a.Graft (a.add i w hi sw) i :=
  ⟨notMem, rfl, a.root.symm,
    fun _ hj => Function.update_of_ne (ne_of_mem_of_not_mem hj.1 notMem) ..⟩

lemma exists_add (a : Test r) (notMem : i ∉ a.face) (hi : i ∈ r.axes)
    (w : Window) (sw : ShortWind r.span (fun _ : Unit => w)) :
    ∃ b : Test r, a.Graft b i ∧ b.wind i = w :=
  ⟨_, graft_add a notMem _ hi sw, wind_add ..⟩

def small (a : Test r) (i : ℝ) (w : Window) (le : w ≤ a.wind i) : Test r :=
  a.edit i w (fun hi => (short hi).of_le (fun _ => le))

lemma small_wind (a : Test r) (i w le) :
    (a.small i w le).wind i = w := Function.update_self ..


lemma small_ne (a : Test r) (ne : j ≠ i) (w le) :
    (a.small i w le).wind j = a.wind j := Function.update_of_ne ne ..

lemma small_shrink (a : Test r) (i w le) :
    a.Shrink (a.small i w le) :=
  ⟨⟨le_refl _, a.root, fun j _ => by
      by_cases e : j = i
      · subst j; rw [small_wind]; exact le
      · exact (small_ne _ e ..).le⟩, rfl⟩

end Test

/-- Times relative to center. -/
def time (r : Rack) (j : ℝ) (t : ℝ → ℝ) := t j - t r.center

open scoped ContDiff

/-- Optional clipping gate. -/
structure Gate where
  interval : Set ℝ
  basic : interval = Set.univ ∨ ∃ a b, interval = Set.Icc a b
  /-- Clip multiplier. -/
  factor : ℝ → ℝ
  nonneg : ∀ t, 0 ≤ factor t
  le : ∀ t, factor t ≤ 1
  one : ∀ t ∈ interval, factor t = 1
  smooth : ContDiff ℝ ∞ factor

namespace Gate

def all : Gate where
  interval := Set.univ
  basic := .inl rfl
  factor := fun _ => 1
  nonneg _ := by norm_num
  le _ := le_rfl
  one _ _ := rfl
  smooth := contDiff_const

def intervalCut (lo hi margin : ℝ) (h : 0 < margin) : Gate where
  interval := Set.Icc lo hi
  basic := .inr ⟨_,_,rfl⟩
  factor := Window.plateau lo hi margin
  nonneg := Window.nonneg _
  le _ := Window.plateau_le_one ..
  one _ ht := Window.plateau_one h ht
  smooth := Window.smooth _


def wind (g : Gate) (w : Window) : Window where
  toFun t := w t * g.factor t
  nonneg' _ := mul_nonneg (w.nonneg _) (g.nonneg _)
  smooth' := w.smooth.mul g.smooth
  compact' := w.compact.mul_right

lemma wind_le (g : Gate) (w) : g.wind w ≤ w :=
  fun _ => mul_le_of_le_one_right (w.nonneg _) (g.le _)

lemma wind_mono (g : Gate) : Monotone g.wind :=
  fun _ _ e _ => mul_le_mul_of_nonneg_right (e _) (g.nonneg _)

@[simp] lemma wind_all (w : Window) : all.wind w = w := by
  ext t; exact mul_one _

def region (g : Gate) (r : Rack) (i : ℝ) : Set (ℝ → ℝ) :=
  time r i ⁻¹' g.interval

lemma sector (g : Gate) (a : Test r) {i} (hi : i ∈ a.face) :
    IsSector a.face (g.region r i) := by
  unfold region
  rcases g.basic with eq|⟨lo,hi',eq⟩
  · rw [eq]; exact .univ
  · rw [eq]; exact .Icc hi a.root_mem ..

def test (g : Gate) (a : Test r) (i : ℝ) : Test r :=
  a.small i _ (g.wind_le _)

lemma test_shrink (g : Gate) (a : Test r) (i) : a.Shrink (g.test a i) :=
  Test.small_shrink ..

lemma test_wind (g : Gate) (a : Test r) (i) : (g.test a i).wind i = g.wind (a.wind i) :=
  Test.small_wind ..


lemma test_ne (g : Gate) (a : Test r) {i j} (ne : j ≠ i) :
    (g.test a i).wind j = a.wind j := a.small_ne ne ..

lemma test_clip (g : Gate) (a : Test r) {i} (hi : i ∈ a.face) :
    a.Clip (g.test a i) (g.region r i) :=
  ⟨g.test_shrink a i, g.sector a hi, fun t ht j _ => by
    by_cases e : j = i
    · subst j
      rw [test_wind,a.root]
      exact (show ∀ x y : ℝ, y=1 → x*y=x by simp_all) _ _ (g.one _ ht)
    · rw [test_ne _ _ e]⟩

lemma test_restrict (g : Gate) {a b : Test r} (f : a.Restrict b) (i) :
    (g.test a i).Restrict (g.test b i) where
  sub := f.sub
  center := rfl
  wind j hj := by
    have q : a.Leaf j := ((g.test_shrink a i).leaf_iff _).mpr hj
    by_cases e : j = i
    · subst j; rw [test_wind,test_wind]; exact g.wind_mono (f.wind q)
    · rw [test_ne _ _ e,test_ne _ _ e]; exact f.wind q

lemma test_graft (g : Gate) {a b : Test r} {j} (h : a.Graft b j) (i) :
    (g.test a i).Graft (g.test b i) j where
  fresh := h.fresh
  face := h.face
  center := rfl
  wind k hk := by
    have q : a.Leaf k := ((g.test_shrink a i).leaf_iff _).mpr hk
    by_cases e : k = i
    · subst k; rw [test_wind,test_wind,h.wind q]
    · rw [test_ne _ _ e,test_ne _ _ e,h.wind q]

end Gate


/-- One removal job. -/
structure Ticket (M : Type) where
  j : ℝ
  m : M
  i : ℝ
  gate : Gate

namespace Ticket

variable {M : Type} {W : M → Window} {a b c : Test r}

abbrev region (t : Ticket M) (r : Rack) := t.gate.region r t.i
abbrev clipped (t : Ticket M) (a : Test r) := t.gate.test a t.i

/-- Applicability on input test `b`. -/
structure Ok (t : Ticket M) (W : M → Window) (b : Test r) : Prop where
  leaf : b.Leaf t.j
  attach : t.i ∈ b.face
  ne : t.i ≠ t.j
  center : t.i = r.center → W t.m ≤ b.wind t.j
  cover : t.i ≠ r.center → ∀ x y,
    0 < t.gate.wind (b.wind t.i) x → 0 < W t.m y →
    Real.exp (-y) * t.gate.wind (b.wind t.i) x + W t.m y ≤ b.wind t.j (x+y)

variable {t : Ticket M}

lemma Ok.mem (h : t.Ok W b) (g : a.Graft b t.j) : t.i ∈ a.face :=
  (Finset.mem_insert.mp (g.face ▸ h.attach)).resolve_left h.ne

lemma Ok.sector (h : t.Ok W b) : IsSector b.face (t.region r) :=
  t.gate.sector b h.attach

lemma Ok.clip (h : t.Ok W b) (g : a.Graft b t.j) :
    a.Clip (t.clipped a) (t.region r) := t.gate.test_clip a (h.mem g)

lemma Ok.covered (h : t.Ok W b) (g : a.Graft b t.j) :
    (t.clipped a).Cover (t.clipped b) t.j t.i (W t.m) where
  toGraft := t.gate.test_graft g _
  attach := (h.mem g : t.i ∈ a.face)
  atCenter e := by rw [clipped,Gate.test_ne _ _ h.ne.symm]; exact h.center e
  atLeaf e := by
    have l : a.Leaf t.i := Test.leaf_iff.mpr ⟨h.mem g,e⟩
    rw [clipped,clipped,Gate.test_wind,Gate.test_ne _ _ h.ne.symm,← g.wind l]
    exact h.cover e

variable {C : Type*} [Category* C]

/-- Use gate inverse with explicit sector projection. -/
def run (X : Pond r.domain W C) (h : t.Ok W b) (g : a.Graft b t.j) :
    X.obj b ⟶ X.obj a :=
  X.arr (t.gate.test_shrink b t.i).le ≫
    X.remove t.m (h.covered g) ≫ X.inv (h.clip g) ≫ X.cut a (t.region r)

/-- Reset endomorphism (removal and reinsertion). -/
def reset (X : Pond r.domain W C) (h : t.Ok W b) :
    X.obj b ⟶ X.obj b :=
  run X h (b.graft_erase h.leaf) ≫ X.arr (b.graft_erase h.leaf).le

/-- Distinct removed leaves and retained attachments. -/
structure Apart (t s : Ticket M) : Prop where
  ne : t.j ≠ s.j
  left : t.i ≠ s.j
  right : s.i ≠ t.j

lemma Apart.symm {s} (h : t.Apart s) : s.Apart t :=
  ⟨h.ne.symm,h.right,h.left⟩

end Ticket
end Rack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
