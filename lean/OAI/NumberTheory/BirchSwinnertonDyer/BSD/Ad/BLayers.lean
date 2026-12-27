module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Slots


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open H.Row Mat

structure Layers where
  Layer : Slot → Type 1
  links {A B : Slot} (L : Layer A) (M : Layer B) : AddSubgroup (Op A B)
  root (A) : Layer A
  sum {A B} (L : Layer A) (M : Layer B) : Layer (A + B)
  prod {A B} (L : Layer A) (M : Layer B) : Layer (A * B)

namespace Layers

variable (c : Layers)

def Link {A B} (L : c.Layer A) (M : c.Layer B) (f : Op A B) :=
  f ∈ c.links L M

/-- Free both ways via relabeling. `via` points forward (physical direction). -/
def Tie {A B} (L : c.Layer A) (M : c.Layer B) (via : Reindex A B) :=
  c.Link L M (via.symm.mat ℂ) ∧ c.Link M L (via.mat ℂ)

structure Lawful : Prop where
  one {A} (L : c.Layer A) : c.Link L L 1
  mm {A B C} {L : c.Layer A} {M : c.Layer B} {N : c.Layer C} {f g} :
    c.Link L M f → c.Link M N g → c.Link L N (f ◆ g)
  inl {A B} (L : c.Layer A) (M : c.Layer B) :
    c.Link (c.sum L M) L (Mat.inl A B ℂ)
  inr {A B} (L : c.Layer A) (M : c.Layer B) :
    c.Link (c.sum L M) M (Mat.inr A B ℂ)
  fst {A B} (L : c.Layer A) (M : c.Layer B) :
    c.Link L (c.sum L M) (Mat.fst A B ℂ)
  snd {A B} (L : c.Layer A) (M : c.Layer B) :
    c.Link M (c.sum L M) (Mat.snd A B ℂ)
  kron {A B C D} {L : c.Layer A} {M : c.Layer B} {N : c.Layer C} {P : c.Layer D} {f g} :
    c.Link L M f → c.Link N P g → c.Link (c.prod L N) (c.prod M P) (f ⍟ g)
  swap {A B} (L : c.Layer A) (M : c.Layer B) :
    c.Tie (c.prod L M) (c.prod M L) (.swap A B)
  assoc {A B C} (L : c.Layer A) (M : c.Layer B) (N : c.Layer C) :
    c.Tie (c.prod (c.prod L M) N) (c.prod L (c.prod M N)) (.assoc A B C)
  unitL {A} (L : c.Layer A) :
    c.Tie (c.prod (c.root 1) L) L (.unitL A)
  root_prod (A B) :
    c.Tie (c.prod (c.root A) (c.root B)) (c.root (A * B)) (.refl _)

variable {c} {A B C : Slot} {L : c.Layer A} {M : c.Layer B}

theorem Link.zero : c.Link L M 0 := (c.links L M).zero_mem

theorem Link.add {f g} (hf : c.Link L M f) (hg : c.Link L M g) : c.Link L M (f + g) :=
  (c.links L M).add_mem hf hg

theorem Link.neg {f} (hf : c.Link L M f) : c.Link L M (-f) :=
  (c.links L M).neg_mem hf

variable {N : c.Layer C}

theorem Lawful.cols (h : c.Lawful)
    {f g} (hf : c.Link L M f) (hg : c.Link L N g) : c.Link L (c.sum M N) (f.cols g) := by
  rw [cols_eq]
  exact (h.mm hf (h.fst ..)).add (h.mm hg (h.snd ..))

theorem Lawful.rows (h : c.Lawful)
    {f g} (hf : c.Link L N f) (hg : c.Link M N g) : c.Link (c.sum L M) N (f.rows g) := by
  rw [rows_eq]
  exact (h.mm (h.inl ..) hf).add (h.mm (h.inr ..) hg)

/-- Full-rank row array at a column layer. -/
structure Gen (c : Layers) (A : Slot) where
  col : Slot
  lay : c.Layer col
  row : Op A col
  full : row.Surj

/-- Root generator, single wire at zero temperature. -/
def base (c : Layers) (A) : c.Gen A := ⟨A, c.root A, 1, .one⟩

namespace Gen

variable (G : c.Gen A) (H : c.Gen B)

/-- Wire output rows, surjectively. -/
def push {f : Op B A} (hf : f.Surj) : c.Gen B :=
  ⟨G.col, G.lay, f ◆ G.row, hf.mm G.full⟩

def plus : c.Gen (A + B) :=
  ⟨_, c.sum G.lay H.lay, G.row.bidi H.row, G.full.bidi H.full⟩

def ten : c.Gen (A * B) :=
  ⟨_, c.prod G.lay H.lay, G.row ⍟ H.row, G.full.kron H.full⟩

/-- There is a free column map realizing the row map. -/
def Sends (f : Op B A) : Prop :=
  ∃ l, c.Link H.lay G.lay l ∧ f ◆ G.row = H.row ◆ l

def Below (H : c.Gen A) := G.Sends H 1

theorem below_iff (H : c.Gen A) :
    G.Below H ↔ ∃ l, c.Link H.lay G.lay l ∧ G.row = H.row ◆ l := by
  simp [Below, Sends]

theorem push_push {f : Op B A} {g : Op C B} (hf : f.Surj) (hg : g.Surj) :
    (G.push hf).push hg = G.push (hg.mm hf) := by simp [push]

@[simp] theorem push_one : G.push .one = G := by simp [push]

variable {D : Slot}

theorem ten_push {f : Op C A} {g : Op D B} (hf : f.Surj) (hg : g.Surj) :
    (G.push hf).ten (H.push hg) = (G.ten H).push (hf.kron hg) := by
  simp [push, ten, kron_mm]

theorem plus_push {f : Op C A} {g : Op D B} (hf : f.Surj) (hg : g.Surj) :
    (G.push hf).plus (H.push hg) = (G.plus H).push (hf.bidi hg) := by
  simp [push, plus, bidi_mm]

end Gen
end Layers
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
