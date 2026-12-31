module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Sleeve
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Sewing sleeves into finite arrays

To track whole joint solution cuts we also need the combined piece as its
own sleeve (and compatibility independent of biproduct choices).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BiproData

open scoped Ac

variable {C : Ac} {J K : Type*} [Finite J] [Finite K] {X : J → C} {Y : K → C}
variable (p : BiproData X) (q : BiproData Y)

/-- A matrix by its cells. -/
def blockMap (f : ∀ k j, Mor (X j) (Y k)) : Mor p.obj q.obj :=
  p.iso.hom ≫ₐ bipro.matrix f ≫ₐ q.iso.inv

theorem blockMap_cell (f : ∀ k j, Mor (X j) (Y k)) (j k) :
    p.incl j ≫ₐ p.blockMap q f ≫ₐ q.proj k = f k j := by
  rw [blockMap, Mor.seq_assoc, Mor.seq_assoc, iso_inv_proj,
    ← Mor.seq_assoc, incl_iso_hom]
  exact bipro.entry_matrix ..

theorem blockMap_eq (h : Mor p.obj q.obj) (f : ∀ k j, Mor (X j) (Y k))
    (w : ∀ j k, p.incl j ≫ₐ h ≫ₐ q.proj k = f k j) :
    p.blockMap q f = h :=
  q.ext_in fun _ => p.ext_out fun _ => by rw [blockMap_cell, w]

theorem blockMap_standard (f : ∀ k j, Mor (X j) (Y k)) :
    (biproData X).blockMap (biproData Y) f = bipro.matrix f :=
  blockMap_eq _ _ _ _ fun _ _ => bipro.entry_matrix ..

end OAI.NumberTheory.Langlands.BiproData

namespace OAI.NumberTheory.Langlands.BiproData

open scoped Ac

variable {C : Ac} {J K : Type*} [Fintype J] [Fintype K] {X : J → C} {Y : K → C}
variable (p : BiproData X) (q : BiproData Y)

theorem blockMap_proj (f : ∀ k j, Mor (X j) (Y k)) (k) :
    p.blockMap q f ≫ₐ q.proj k = ∑ j, p.proj j ≫ₐ f k j := by
  rw [← Mor.aid_seq (p.blockMap q f ≫ₐ _), ← p.total, Mor.sum_seq]
  simp only [Mor.seq_assoc, blockMap_cell]

theorem blockMap_sum (f : ∀ k j, Mor (X j) (Y k)) :
    p.blockMap q f = ∑ k, ∑ j, p.proj j ≫ₐ f k j ≫ₐ q.incl k := by
  rw [← Mor.seq_aid (p.blockMap q f), ← q.total, Mor.seq_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Mor.seq_assoc, blockMap_proj, Mor.sum_seq]
  simp

end OAI.NumberTheory.Langlands.BiproData

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat

open CategoryTheory.Langlands

open scoped Ac

variable {I : Type} {U : UFrame I}
variable {b : I → Bench} {H D : I → Heart}
variable {e : ∀ i, (b i).Eye (H i)}
variable {G : Type} [AddCommGroup G] {R : ∀ i, Graded (b i).N G}
variable {m : Air U H} {n : Air U D} {p : Paper R}

section

variable [Serre.Available.{0}]
variable (m)

theorem array_sum (X Y : m.plan.cat) {J : Type*} (s : Finset J)
    (f : J → ∀ i, Mor (X.rep i) (Y.rep i)) :
    m.plan.map X Y (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, m.plan.map X Y (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact m.plan.map_zero ..
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj, ULPlan.map_add, ih]

@[instance_reducible]
def arrayData {J : Type*} [Fintype J] (X : J → m.plan.cat)
    (w : ∀ i, BiproData (fun j => (X j).rep i)) : BiproData X where
  obj := m.obj fun i => (w i).obj
  incl j := m.plan.map _ _ fun i => (w i).incl j
  proj j := m.plan.map _ _ fun i => (w i).proj j
  diag j := by
    rw [← m.plan.map_seq]
    simp_rw [BiproData.diag]
    rfl
  off h := by
    rw [← m.plan.map_seq]
    simp_rw [fun i => (w i).off h]
    exact m.plan.map_zero ..

  ext_out {Y f g} h := by
    rw [← Mor.aid_seq f, ← Mor.aid_seq g]
    let Z := m.obj fun i => (w i).obj
    have : aid Z = m.plan.map Z Z (fun i => ∑ j, (w i).proj j ≫ₐ (w i).incl j) :=
      congrArg (m.plan.map Z Z) (funext fun i => (w i).total.symm)
    rw [this, array_sum, Mor.sum_seq, Mor.sum_seq]
    apply Finset.sum_congr rfl
    intro j _
    rw [m.plan.map_seq Z (X j), Mor.seq_assoc, Mor.seq_assoc, h]

end

structure Hem (e : ∀ i, (b i).Eye (H i)) (m : Air U H) where
  idx : Fidx
  term : idx → Sleeve e m

namespace Hem

variable (s : p.Storage) (x y : Hem e m)

@[instance_reducible]
def hull (i) :=
  biproData (fun j => ((x.term j).base i).obj)

@[instance_reducible]
def edge (i) :=
  biproData (fun j => (x.term j).tip i)

@[instance_reducible]
def total : Sleeve e m where
  base i := (s i).gather x.idx (fun j => (x.term j).base i) (x.hull i)
  tip i := (x.edge i).obj
  clip i := bundle (x.hull i) (x.edge i) (fun j => (x.term j).clip i)

abbrev Cells := ∀ k j, (x.term j).Cells (y.term k)

def block (f : x.Cells y) : (x.total s).Cells (y.total s) :=
  fun i => (x.hull i).blockMap (y.hull i) fun k j => f k j i

variable [Serre.Available.{0}]

@[instance_reducible]
def sum : BiproData (fun j => (x.term j).obj) :=
  { arrayData m (fun j => (x.term j).obj) x.edge with obj := (x.total s).obj }

abbrev Arrow := ∀ k j, Mor (x.term j).obj (y.term k).obj

def Reads (p : Paper R) (f : x.Cells y) (g : x.Arrow y) :=
  ∀ k j, (x.term j).Reads (y.term k) p (f k j) (g k j)


theorem reads_proj (j) :
    (x.total s).Reads (x.term j) p (fun i => (x.hull i).proj j) ((x.sum s).proj j) :=
  Sleeve.reads (x := x.total s) (y := x.term j) (g := fun i => (x.edge i).proj j)
    (.of_forall fun i => (s i).visible_proj ..)
    (.of_forall fun i =>
      bundle_proj (x.hull i) (x.edge i) (fun j => (x.term j).clip i) j)

theorem reads_incl (j) :
    (x.term j).Reads (x.total s) p (fun i => (x.hull i).incl j) ((x.sum s).incl j) :=
  Sleeve.reads (x := x.term j) (y := x.total s) (g := fun i => (x.edge i).incl j)
    (.of_forall fun i => (s i).visible_incl x.idx (fun j => (x.term j).base i) _ j)
    (.of_forall fun i =>
      bundle_incl (x.hull i) (x.edge i) (fun j => (x.term j).clip i) j)

variable {x y} {f : x.Cells y} {g : x.Arrow y}

theorem Reads.total (h : x.Reads y p f g) :
    (x.total s).Reads (y.total s) p (x.block s y f) ((x.sum s).blockMap (y.sum s) g) := by
  unfold block
  simp only [ BiproData.blockMap_sum]
  refine Sleeve.reads_sum (x := x.total s) (y := y.total s) _
     (fun k i => ∑ j, (x.hull i).proj j ≫ₐ f k j i ≫ₐ
    (y.hull i).incl k) _ fun k => ?_
  refine Sleeve.reads_sum (x := x.total s) (y := y.total s) _
     (fun j i => (x.hull i).proj j ≫ₐ f k j i ≫ₐ
    (y.hull i).incl k) _ fun j => ?_
  exact (x.reads_proj s j).seq ((h k j).seq (y.reads_incl s k))


variable (x y)

@[instance_reducible]
def stitch :
    @BiproData (Veil e m s) _ (fun j => (x.term j).strip) where
  obj := (x.total s).strip
  incl j := ⟨_, (x.reads_incl s j).result⟩
  proj j := ⟨_, (x.reads_proj s j).result⟩
  diag j := Subtype.ext ((x.sum s).diag j)
  off h := Subtype.ext ((x.sum s).off h)
  ext_out {Y f g} h := by
    refine Subtype.ext ((x.sum s).ext_out (Y := Strip.obj Y) fun j => ?_)
    exact Subtype.mk.inj (h j)

variable (v : Reel e m p n)

@[instance_reducible]
def turn : BiproData (fun j => v.read (x.term j).strip) :=
  { (v.af s).mapBipro (x.stitch s) with
    obj := v.read (x.total s).strip
    incl j := v.map (x.term j).strip (x.total s).strip ((x.sum s).incl j)
    proj j := v.map (x.total s).strip (x.term j).strip ((x.sum s).proj j) }

def turnArrow (g : x.Arrow y) :=
  fun k j => v.map (x.term j).strip (y.term k).strip (g k j)

variable {x y}


theorem Reads.map_total (h : x.Reads y p f g) :
    v.map (x.total s).strip (y.total s).strip ((x.sum s).blockMap (y.sum s) g) =
      (x.turn s v).blockMap (y.turn s v) (x.turnArrow y v g) := by
  symm
  apply BiproData.blockMap_eq
  intro j k
  change v.map (x.term j).strip (x.total s).strip ((x.sum s).incl j) ≫ₐ
    v.map (x.total s).strip (y.total s).strip ((x.sum s).blockMap (y.sum s) g) ≫ₐ
    v.map (y.total s).strip (y.term k).strip ((y.sum s).proj k) = _
  have l := (h.total s).result
  have r := (y.reads_proj s k).result
  rw [← v.map_seq l r, ← v.map_seq (x.reads_incl s j).result (l.seq r),
    BiproData.blockMap_cell]
  rfl

end Hem
end OAI.NumberTheory.Langlands.LatticeModifications.Coat

end
end

/-!
# Projections of joint solution sets

Consider an exact matrix system of sleeves. Exactness is a condition
on values in the assemblage; solutions themselves may be computed
as a joint cut at raw level and supplied (invoiced) as the image of
an ambient arrow. We want to know that the *projection* of the
ambient arrow to one particular sleeve continues to generate the
full high cut under all the specializations of interest. We do **not**
require the projection itself to be paid (which can be difficult in
practice). Instead we use

* paid property on the joint solution cut,
* projection-solvability for the matrix system over values, and
* exactness of the system (also under the specialization), which
  forces rank preservation by the semicontinuity inequality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace BiproData

variable {C : Ac} [Abel C] {J K L : Type*} [Finite J] [Finite K] [Finite L]
variable {X : J → C} {Y : K → C} {Z : L → C}
variable (p : BiproData X) (q : BiproData Y) (r : BiproData Z)

theorem blockMap_ker (f : ∀ k j, Mor (X j) (Y k)) :
    (p.blockMap q f).ker = p.iso.inv.push (bipro.matrix f).ker := by
  rw [blockMap, Mor.ker_seq, q.iso.inv_monic.ker_seq]
  generalize (bipro.matrix f).ker = S
  calc
    _ = p.iso.inv.push (p.iso.hom.push (p.iso.hom.pull S)) := by
      rw [← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]
    _ = _ := by rw [p.iso.hom_epic.push_pull]

theorem blockMap_select (f : ∀ k j, Mor (X j) (Y k)) (j) :
    (p.proj j).push (p.blockMap q f).ker =
      (bipro.proj X j).push (bipro.matrix f).ker := by
  rw [blockMap_ker, ← Mor.seq_push, iso_inv_proj]

theorem blockMap_exact {f : ∀ k j, Mor (X j) (Y k)} {g : ∀ l k, Mor (Y k) (Z l)}
    (h : ExactA (bipro.matrix f) (bipro.matrix g)) :
    ExactA (p.blockMap q f) (q.blockMap r g) := by
  rw [ExactA.iff_range, blockMap_ker, blockMap, p.iso.hom_epic.range_seq, Mor.range_seq,
    ExactA.iff_range.mp h]

end BiproData

namespace Sq

variable {C : Ac} [Abel C] {A A' B B' : C}

/-- Pulling on a split pair. -/
theorem push_pull_split {q : Sq A A'} {r : Sq B B'}
    {p p' i i'} (hp : q.Square r p p') (hi : r.Square q i i')
    (h : i ≫ₐ p = aid _) (S) :
    p.push (q.pull S) = r.pull (p'.push S) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨u,hu,c⟩ := (mem_pull _).mp hx
    exact (mem_pull _).mpr ⟨_, ⟨u,hu,rfl⟩, hp c⟩
  · intro b hb
    obtain ⟨_, ⟨u,hu,rfl⟩, c⟩ := (mem_pull _).mp hb
    obtain ⟨a,w⟩ := q.exists_has u
    let d := b - p a

    have hd : r.has d 0 := by simpa using r.has_sub c (hp w)
    refine ⟨i d + a, (mem_pull _).mpr ⟨u,hu,?_⟩, ?_⟩
    · simpa using q.has_add (hi hd) w
    · simp [← Mor.seq_apply, h, d]

end Sq

namespace LatticeModifications.Coat

open Filter

variable {I : Type} {U : UFrame I}
variable {b : I → Bench} {H D : I → Heart}
variable {e : ∀ i, (b i).Eye (H i)}
variable {G : Type} [AddCommGroup G] {R : ∀ i, Graded (b i).N G}
variable {m : Air U H} {n : Air U D} {p : Paper R}

namespace Hem

variable (s : p.Storage) (x : Hem e m)

/-- Raw ambient biproduct. -/
@[instance_reducible]
def wires (i) :=
  (s i).sum x.idx (fun j => ((x.term j).base i).wire)

def proj (j : x.idx) : (x.total s).strip.Arr (x.term j).strip :=
  fun i => (b i).F.map ((x.wires s i).proj j)

def incl (j : x.idx) : (x.term j).strip.Arr (x.total s).strip :=
  fun i => (b i).F.map ((x.wires s i).incl j)

variable (j : x.idx)

theorem proj_good :
    (x.total s).strip.Good p (x.term j).strip (x.proj s j) :=
  fun i => (s i).proj x.idx (fun _ => _) j

theorem incl_good :
    (x.term j).strip.Good p (x.total s).strip (x.incl s j) :=
  fun i => (s i).incl x.idx (fun _ => _) j

theorem diag (i) : x.incl s j i ≫ₐ x.proj s j i = aid _ := by
  rw [incl, proj, ← AF.map_seq, BiproData.diag]
  exact AF.map_aid ..


theorem proj_base (i) :
    ((x.total s).base i).Fits ((x.term j).base i) (x.proj s j i) ((x.hull i).proj j) :=
  bundle_proj ((e i).eval.mapBipro (x.wires s i)) (x.hull i)
    (fun j => ((x.term j).base i).q) j

theorem incl_base (i) :
    ((x.term j).base i).Fits ((x.total s).base i) (x.incl s j i) ((x.hull i).incl j) :=
  bundle_incl ((e i).eval.mapBipro (x.wires s i)) (x.hull i)
    (fun j => ((x.term j).base i).q) j

variable [Serre.Available.{0}]

theorem proj_fits :
    (x.total s).strip.Fits (x.term j).strip (x.proj s j) ((x.sum s).proj j) :=
  Strip.fits (x.total s).strip (x.term j).strip (x.proj s j)
    (fun i => (x.edge i).proj j) (.of_forall fun i =>
    Sq.Square.horiz (x.proj_base s j i)
      (bundle_proj (x.hull i) (x.edge i) (fun j => (x.term j).clip i) j))

theorem incl_fits :
    (x.term j).strip.Fits (x.total s).strip (x.incl s j) ((x.sum s).incl j) :=
  Strip.fits (x.term j).strip (x.total s).strip (x.incl s j)
    (fun i => (x.edge i).incl j) (.of_forall fun i =>
    Sq.Square.horiz (x.incl_base s j i)
      (bundle_incl (x.hull i) (x.edge i) (fun j => (x.term j).clip i) j))


end Hem

variable [Serre.Available.{0}]

namespace Strip

theorem edge_seq (w x y : Strip e m) (a : w.Arr x) (b : x.Arr y) :
    w.edge y (fun i => a i ≫ₐ b i) = w.edge x a ≫ₐ x.edge y b := by
  simp only [edge, Bench.Eye.map_seq]
  rw [← m.plan.map_seq]

theorem edge_id (x : Strip e m) :
    x.edge x (fun _ => aid _) = aid _ := by
  simp only [edge, Bench.Eye.map_aid]
  rfl

end Strip

namespace Reel

variable (v : Reel e m p n)

theorem edge_seq {w x y : Strip e m} {a : w.Arr x} {b : x.Arr y}
    (ha : w.Good p x a) (hb : x.Good p y b) :
    v.edge w y (fun i => a i ≫ₐ b i) = v.edge w x a ≫ₐ v.edge x y b := by
  simp only [edge, fun i => (v.film i).seq (ha i) (hb i)]
  rw [← n.plan.map_seq]

theorem edge_id (x : Strip e m) :
    v.edge x x (fun _ => aid _) = aid _ := by
  simp only [edge, Film.id]
  rfl

end Reel

namespace Hem

variable (s : p.Storage) (x : Hem e m)
variable (j : x.idx)

theorem project {w : Strip e m} {a : w.Arr (x.total s).strip}
    {S} (ha : w.Supplies (x.total s).strip a S) :
    w.Supplies (x.term j).strip (fun i => a i ≫ₐ x.proj s j i) (((x.sum s).proj j).push S) := by
  rw [Strip.Supplies, w.edge_seq (x.total s).strip, Mor.range_seq, ha]
  refine Sq.push_pull_split (x.proj_fits s j) (x.incl_fits s j) ?_ _
  rw [← Strip.edge_seq]
  simp only [diag, Strip.edge_id]

variable (v : Reel e m p n)

theorem turn_project {w : Strip e m} {a : w.Arr (x.total s).strip}
    (ha : w.Good p (x.total s).strip a)
    {S} (h : (v.edge w (x.total s).strip a).range = (v.q (x.total s).strip).pull S) :
    (v.edge w (x.term j).strip (fun i => a i ≫ₐ x.proj s j i)).range =
      (v.q (x.term j).strip).pull (((x.turn s v).proj j).push S) := by
  have po := x.proj_good s j
  have ii := x.incl_good s j
  rw [v.edge_seq ha po, Mor.range_seq, h]
  refine Sq.push_pull_split (v.map_square po (x.proj_fits s j)) (v.map_square ii (x.incl_fits s j)) ?_ _
  rw [← v.edge_seq ii po]
  simp only [diag, Reel.edge_id]


def Small :=
  ∀ j, elen m.plan.cat (x.term j).obj ≠ ⊤

variable {x} {y z : Hem e m}

theorem Small.total (h : x.Small) :
    elen m.plan.cat (x.total s).obj ≠ ⊤ := by
  change elen m.plan.cat (x.sum s).obj ≠ ⊤
  rw [Length.iso _ (x.sum s).iso, Length.apply_bipro, ENNReal.sum_ne_top]
  exact fun i _ => h i

variable {f : x.Cells y} {g : x.Arrow y}
variable {f' : y.Cells z} {g' : y.Arrow z}

theorem Reads.tight (h : x.Reads y p f g) (h' : y.Reads z p f' g')
    (hy : y.Small) (ex : ExactA (bipro.matrix g) (bipro.matrix g'))
    (ex' : ExactA (bipro.matrix (x.turnArrow y v g)) (bipro.matrix (y.turnArrow z v g'))) :
    v.Tight (x.total s).strip (y.total s).strip
      ((x.sum s).blockMap (y.sum s) g) := by
  apply v.tight_of_exact (h.total s).result (h'.total s).result
  · exact BiproData.blockMap_exact _ _ _ ex
  · rw [h.map_total, h'.map_total]
    exact BiproData.blockMap_exact _ _ _ ex'
  · exact hy.total s

variable (x y) (t : p.Stock e)

def Generated (f : x.Cells y) (w : Strip e m) (a : w.Arr (x.total s).strip) :=
  w.Good p _ a ∧ (∀ i, (t i).paid (a i)) ∧
    ∀ᶠ i in U.f, ((e i).map (a i)).range =
      (x.total s).kernel (y.total s) (x.block s y f) i

variable {s x y t} {w : Strip e m} {a : w.Arr (x.total s).strip}

theorem Reads.invoice (h : x.Reads y p f g) (ha : x.Generated s y t f w a) :
    w.Invoice t (x.total s).strip a ((x.sum s).blockMap (y.sum s) g).ker :=
  (h.total s).sends.invoice t ha.2.1 ha.2.2

theorem Reads.full (h : x.Reads y p f g)
    (ok : (bipro.proj _ j).push (bipro.matrix g).ker = ⊤)
    (ha : x.Generated s y t f w a) :
    (w.edge (x.term j).strip (fun i => a i ≫ₐ x.proj s j i)).range =
      (x.term j).strip.q.hi := by
  rw [x.project s j (h.invoice ha).1, BiproData.blockMap_select, ok, Sq.pull_top]

theorem Reads.turn_full (h : x.Reads y p f g) (h' : y.Reads z p f' g')
    (hx : x.Small) (hy : y.Small)
    (ex : ExactA (bipro.matrix g) (bipro.matrix g'))
    (ex' : ExactA (bipro.matrix (x.turnArrow y v g)) (bipro.matrix (y.turnArrow z v g')))
    (ok : (bipro.proj _ j).push (bipro.matrix (x.turnArrow y v g)).ker = ⊤)
    (ha : x.Generated s y t f w a)
    (hv : ∀ i, (v.film i).Redeems (t i)) :
    (v.edge w (x.term j).strip (fun i => a i ≫ₐ x.proj s j i)).range =
      (v.q (x.term j).strip).hi := by
  have w := (h.tight s v h' hy ex ex').covers (hx.total s) hv (h.invoice ha)
  rw [x.turn_project s j v ha.1 w, h.map_total, BiproData.blockMap_select, ok, Sq.pull_top]


end Hem
end LatticeModifications.Coat
end OAI.NumberTheory.Langlands
