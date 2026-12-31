module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.EtchMat
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Frame

/-! # Uniform grid expressions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Etch
open LatticeModifications PIT Supply Probe
open scoped Ac

structure Board (n : ℕ) where
  k : ℕ
  word : Keys (n+1) k → Tokens
  anchor : Tokens
  a : Asset
  b : Asset

namespace Board

variable {n : ℕ} (d : Board n)

abbrev keys := Keys (n+1) d.k

abbrev val (v : Finset d.keys) := deg (v.biUnion d.word)

abbrev diag (t : ℚ) : Diagram where
  idx := Grid.Box.idx n d.k t
  g u := deg d.anchor + d.val (Grid.Box.keys n _ t u)
  a _ := d.b.mul d.a

structure SetUp where
  ped : Obj
  grab (v : Finset d.keys) : CarFam (d.val v) ped ped
  fits : Fits d.a ped

namespace SetUp

variable {d : Board n}

abbrev rack (s : d.SetUp) (w : World) : Rack.Frame w.R d.keys :=
  ⟨s.ped w, d.word, fun v => s.grab v w⟩

abbrev grid (s : d.SetUp) (w : World) : Grid.Frame w.R n :=
  ⟨d.k, s.rack w, d.anchor, obj d.b w⟩

def Paid (s : d.SetUp) (P : Set Tokens) :=
  ∀ v, Built P d.a d.a (s.grab v)

lemma pkt (s : d.SetUp) (t) :
    Wrap (d.diag t) (fun w => (s.grid w).pkt t) := by
  rcases s with ⟨ped, grab, fits⟩
  subst ped; rfl

variable {s : d.SetUp} {P : Set Tokens}

lemma Paid.take (h : s.Paid P) (v g) :
    Built P d.a d.a (fun w => (s.rack w).take v g) := by
  unfold Rack.Frame.take
  dsimp only [rack]
  by_cases e : deg (v.biUnion d.word) = g
  · simp only [dite_eq_left e]
    exact (h v).regrade e
  · simp only [dite_eq_right e]
    exact .zero s.fits s.fits

lemma Paid.path (h : s.Paid P) (t r v) :
    Made P (d.diag t) (d.diag r) (fun w => (s.grid w).path t r v) := by
  rcases s with ⟨ped, grab, fits⟩
  subst ped
  constructor
  intro i j
  dsimp only [Mat.at, Grid.Frame.path, grid]
  by_cases e : Grid.Box.Shifts n d.k (t := t) (s := r) v i j
  · simp only [ite_eq_left e]
    let x := Grid.Box.keys n d.k t i
    let y := Grid.Box.keys n d.k r j
    have eq : d.val y - d.val x =
        deg d.anchor + d.val y - (deg d.anchor + d.val x) := by abel
    exact ((h.take (y \ x) (d.val y - d.val x)).wl (c := d.b) rfl).regrade eq
  · simp only [ite_eq_right e]
    exact .zero rfl rfl

end SetUp
end Board

variable {σ : Type}

structure Album (d : σ → ℕ) where
  board (a) : Board (d a)
  run (a) : (board a).SetUp

namespace Album

variable {d : σ → ℕ} (s : Album d)

abbrev atlas (w : World) : Atlas.Frame w.R d :=
  ⟨.unit _ _, fun a => (s.run a).grid w⟩

abbrev diagList (l : List σ) (x : σ → ℚ) : Diagram :=
  l.foldr (fun a r => r.mul ((s.board a).diag (x a))) .unit

lemma pktList (l x) :
    Wrap (s.diagList l x) (fun w => (s.atlas w).pktList l x) := by
  induction l with
  | nil => rfl
  | cons a _ ih => exact ih.mul ((s.run a).pkt (x a))

def Paid (P : Set Tokens) := ∀ a, (s.run a).Paid P

variable {P : Set Tokens} {x y : σ → ℚ}

lemma Paid.crossList {s} (h : Paid s P) (m : Monom d x y) (l : List σ) :
    Made P (s.diagList l x) (s.diagList l y) (fun w => (s.atlas w).crossList m l) := by
  induction l with
  | nil => simp only [Atlas.Frame.crossList]; exact .id rfl
  | cons a l ih =>
    simp only [Atlas.Frame.crossList]
    exact (ih.wr ((s.run a).pkt (x a))).seq
      (((h a).path _ _ (m.pow a)).wl (s.pktList l y))

open _root_.CategoryTheory
variable [Finite σ]

abbrev diag := s.diagList (Atlas.order σ)

lemma pkt (x) : Wrap (s.diag x) (fun w => (s.atlas w).pkt x) :=
  s.pktList _ _

variable {s}

lemma Paid.arrow (h : s.Paid P) (f : bundle d x ⟶ bundle d y) :
    Made P (s.diag x) (s.diag y) (fun w => (s.atlas w).arrow f) := by
  induction f using Line.induction with
  | zero => simp only [map_zero]; exact .zero (s.pkt _) (s.pkt _)
  | add _ _ h₁ h₂ => simp only [map_add]; exact h₁.add h₂
  | smul c _ h₁ => simp only [map_smul]; exact h₁.smul c
  | edge m => simp only [Atlas.Frame.arrow_edge]; exact h.crossList m _

end Album

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Etch
