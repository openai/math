module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Peg
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RouteOps
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Basic

/-!
# The star-slot bounds API

`arcs`: cut set. `pricks`: twist payment. A `Bunch` represents one
joint-kernel slot of an insertion or shrinking cube; `StarPower`
gathers cohomology bounds.

For compact comparison, following Synthetic II.
-/

@[expose] public section

noncomputable section
open scoped Classical ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

def arcs (i : ℕ) (L : Finset ℕ) (c : ℕ → Seam K) : Set (Paint K) :=
  (fun j => seam j i (c j)) '' L

def pricks (i : ℕ) (L : Finset ℕ) (p : ℕ → Seam K) : Paint K :=
  ∑ j ∈ L, seam j i (p j)

/-- Nonnegativity and compact support. -/
def Bud (c : Seam K) := 0 ≤ c ∧ HasCompactSupport c

variable (K) in
structure Bunch where
  i : ℕ
  leaves : Finset ℕ
  paid : Finset ℕ
  c : ℕ → Seam K
  p : ℕ → Seam K

namespace Bunch

variable (B : Bunch K) (b : ℕ → ℝ)

def out := B.leaves \ B.paid

def axes := insert B.i B.leaves

abbrev cut := arcs B.i B.paid B.c

abbrev twist (d : Holes) := -drip K B.i d - pricks B.i B.leaves B.p


structure Closed : Prop where
  root : B.i ∉ B.leaves
  sub : B.paid ⊆ B.leaves
  c : ∀ j ∈ B.paid, Bud (B.c j)
  p : ∀ j ∈ B.leaves, Bud (B.p j)
  walls : ∀ j ∈ B.out, b j ≤ (B.p j).mass

def Small (C : Set (Seam K)) (m : ℝ) : Prop :=
  B.leaves.card ≤ m ∧ (∀ j ∈ B.axes, b j ≤ m) ∧
  (∀ j ∈ B.paid, B.c j ∈ C) ∧ ∀ j ∈ B.leaves, B.p j ∈ C

def weight : ℝ :=
  ((∏ j ∈ B.paid, (B.c j).mass) *
    ∏ j ∈ B.out, ((B.p j).mass - b j)) /
  ∏ j ∈ B.axes, b j

variable {R : Type} [Ring R]

abbrev sx (F : Fabric R (Paint K)) (d) := F.slot B.cut (B.twist d)

abbrev tag (F : Fabric R (Paint K)) (d) (x) :=
  F.slot (insert (tack K B.i x) B.cut) (B.twist d)

end Bunch

variable {E : Point} (F : Fabric E.R (Paint K)) (b : ℕ → ℝ)

/-- Uniform depth threshold on a given family.
Positive `d` is depth (negative is pole). -/
structure Room (C : Set (Seam K)) (m T : ℝ) : Prop where
  hot (B : Bunch K) : B.Closed b → B.Small b C m →
    ∀ d, charge d ≤ -T → (B.sx F d).Pure B.out.card
  cold (B : Bunch K) : B.Closed b → B.Small b C m → B.out = ∅ →
    ∀ d, T ≤ charge d → (B.sx F d).Pure 1


structure StarPower (ν : ℝ) : Prop where
  pos (i) : 0 < b i
  tagged (B : Bunch K) : B.Closed b →
    ∀ d x, 0 ≤ x → (B.tag F d x).Pure B.out.card ∧
      E.length ((B.tag F d x).H B.out.card) =
        ENNReal.ofReal (ν * B.weight b * Pin.width x)
  frozen (B : Bunch K) : B.Closed b → (∀ j ∈ B.out, b j < (B.p j).mass) →
    ∃ T, ∀ d, T ≤ charge d → (B.sx F d).Pure (1 + B.out.card)
  fin (C : Set (Seam K)) (m : ℝ) : C.Finite → ∃ T, Room F b C m T
  twins (B : Bunch K) : B.Closed b → 2 ≤ B.out.card →
    (∀ j ∈ B.out, b j = (B.p j).mass) → ∀ d n, (B.sx F d).Van n

variable {i : ℕ} {L : Finset ℕ} {c : ℕ → Seam K}

@[simp] lemma arcs_empty : arcs i ∅ c = ∅ := by simp [arcs]

lemma arcs_insert (j) : arcs i (insert j L) c = insert (seam j i (c j)) (arcs i L c) := by
  simp [arcs,Set.image_insert_eq]

lemma arcs_congr {c' : ℕ → Seam K} (h : ∀ j ∈ L, c j = c' j) :
    arcs i L c = arcs i L c' :=
  Set.EqOn.image_eq (fun j hj => by rw [h j hj])

@[simp] lemma pricks_empty : pricks i ∅ c = 0 := by simp [pricks]

lemma pricks_congr {c' : ℕ → Seam K} (h : ∀ j ∈ L, c j = c' j) :
    pricks i L c = pricks i L c' := Finset.sum_congr rfl (by intro j jL; rw [h j jL])


lemma pricks_insert {j} (jL : j ∉ L) :
    pricks i (insert j L) c = seam j i (c j) + pricks i L c := by simp [pricks,jL]

def Arbor (k : Set (Paint K)) (p u : Finset ℕ) :=
  ∃ l : Route (Pole K) (Seam K),
    l.Legal (shortRoad K) ∧ l.cuts = k ∧ l.pay = p ∧ l.used ⊆ u

namespace Arbor

variable {k : Set (Paint K)} {p u : Finset ℕ}

lemma forest (h : Arbor k p u) : Forest (shortRoad K) k := by
  obtain ⟨_,g,rfl,_⟩ := h
  exact g.forest

lemma nil : Arbor (∅ : Set (Paint K)) ∅ u :=
  ⟨.nil,trivial,rfl,rfl,by simp⟩

lemma add (h : Arbor k p u) {i j : ℕ} (hu : i ∈ u) (hn : j ∉ u)
    {c : Seam K} (hc : Bud c) :
    Arbor (insert (seam j i c) k) (insert j p) (insert j u) := by
  obtain ⟨l,g,rfl,rfl,b⟩ := h
  refine ⟨.cons (.edge j i c) l,⟨⟨by grind, hc⟩, fun m => hn (b m),g⟩,rfl,rfl,?_⟩
  rw [Route.used, Job.used_edge, Finset.union_subset_iff]
  exact ⟨by simp [hu], b.trans (Finset.subset_insert ..)⟩

lemma mark (h : Arbor k p u) (hu : i ∈ u) (hn : i ∉ p) {x} (hx : 0 ≤ x) :
    Arbor (insert (tack K i x) k) (insert i p) u := by
  obtain ⟨l,g,rfl,rfl,b⟩ := h

  let a : Route (Pole K) (Seam K) := .cons (.tag i (Pole.pin K x)) .nil
  refine ⟨l.append a,g.append (by simp [a,hx]) (by simp [a,hn]),?_,?_,?_⟩
  · simp [a,tack_eq]
  · simp [a]
  · simp [a,Finset.insert_subset_iff,hu,b]

lemma mono (h : Arbor k p u) {v} (uv : u ⊆ v) : Arbor k p v := by
  obtain ⟨_,g,rfl,rfl,b⟩ := h
  exact ⟨_,g,rfl,rfl,b.trans uv⟩

lemma dot (h : Arbor k p u) (hn : i ∉ p) {x} (hx : 0 ≤ x) :
    Arbor (insert (tack K i x) k) (insert i p) (insert i u) :=
  (h.mono (Finset.subset_insert ..)).mark (Finset.mem_insert_self ..) hn hx

lemma arbor_arcs (ni : i ∉ L) (hc : ∀ j ∈ L, Bud (c j)) :
    Arbor (arcs i L c) L (insert i L) := by
  induction L using Finset.induction_on with
  | empty => rw [arcs_empty]; exact nil
  | @insert j L jL ih =>
    rw [arcs_insert, Finset.insert_comm i]
    apply add (ih (by grind) (fun k kL => hc k (by simp [kL]))) (by simp) (by grind)
    exact hc _ (by simp)


variable {R : Type} [Ring R] {G : Fabric R (Paint K)}
  (reg : ∀ {k}, Forest (shortRoad K) k → G.Reg k)

private lemma zeroMonic : G.Monic k 0 := by
  refine ⟨le_rfl, fun d => ?_⟩
  have : ∀ x, x = d → ∀ h : x ≤ d, Function.Injective (G.up k h).f := by
    rintro x rfl h a b e; simpa only [Fabric.up_self] using e
  exact this _ (by simp) _

include reg

lemma mono_arc (h : Arbor k p u) {j} (hu : i ∈ u) (hn : j ∉ u)
    {c : Seam K} (hc : Bud c) : G.Monic k (seam j i c) := by
  by_cases e : seam j i c = (0 : Paint K)
  · rw [e]; exact zeroMonic
  apply (reg (h.add hu hn hc).forest).monic
  obtain ⟨l,_,rfl,rfl,b⟩ := h
  exact Job.notMem_cuts (c := .edge j i c) e (fun m => hn (b m))

lemma mono_dot (h : Arbor k p u) (hn : i ∉ p) {x} (hx : 0 ≤ x) :
    G.Monic k (tack K i x) := by
  by_cases e : tack K i x = 0
  · rw [e]; exact zeroMonic
  apply (reg (h.dot hn hx).forest).monic
  obtain ⟨l,_,rfl,rfl,_⟩ := h
  exact Route.notMem_mark hn e

end Arbor

lemma Bunch.Closed.arbor {B : Bunch K} {b} (g : B.Closed b) :
    Arbor B.cut B.paid (insert B.i B.paid) :=
  Arbor.arbor_arcs (fun m => g.root (g.sub m)) g.c

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
