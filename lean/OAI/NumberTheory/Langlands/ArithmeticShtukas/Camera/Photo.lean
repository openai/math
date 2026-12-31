module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Shutter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Screen
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.JoinKer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Pose

/-!
# Photo studio, economics of offers

The inputs for paid invoices. No renewal data is needed to compile a shutter,
only the economics on pose-indexed readings in each wire separately,
and a comparison between the product readings and the mask cash.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open _root_.Filter LatticeModifications Replay Anchor UV Origin
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
    {o : Origin l a} {Ω : Plaque S}
    {K : Ac.{0}} [Tensor K] {Store' : Store} {W : Stock K Store'} {x y : K}
    {A : Type} {G : Sweep.Grid}

structure Foil (o : Origin l a) (W : Stock K Store') (x : K) where
  cut : Pose l → Sb (W.F x)
  price : Pose l → ℝ
  free {f} : o.Valid f → W.ctrl.Supports ⊥ (cut f)
  glue {f} : o.Valid f → ∀ π : Finpartition f.u,
    π.parts.inf (fun v => cut (f.shrink v)) = cut f
  account {f} : o.Valid f → ∀ π : Finpartition f.u,
    (∑ v ∈ π.parts, price (f.shrink v)) ≤ price f

structure Bill (P : Page W x (Plaque S)) (Ω : Plaque S) : Prop where
  generates (u : Sb (W.F P.z)) : (∀ m, (P.cash m).range ≤ u) → u = ⊤
  bot : P.cash ⊥ = 0
  res : ∀ w, ∃ t, ∀ m, P.cash m ≫ₐ t = P.cash (m ⊓ w)
  budget (δ : ℝ) : 0 < δ → ∃ π : Finpartition Ω,
    W.rank P.z ≤ (∑ m ∈ π.parts, len _ (P.cash m).ker.quot) + δ
  tiny (c : ℕ → Plaque S) (h : ∀ n, c n ≤ Ω) :
    Tendsto (fun n => area (c n)) atTop (𝓝 0) →
      Tendsto (fun n => len _ (P.cash (c n)).ker.quot) atTop (𝓝 0)

structure Ticket (o : Origin l a) (Ω : Plaque S) where
  f : Pose l
  g : Pose l
  ok : o.Offer Ω f g

def Backed (P : Page W x (Plaque S)) (X : Foil o W x) (Y : Foil o W P.y)
    (Ω : Plaque S) : Prop :=
  ∀ m ≤ Ω, IsGLB (Set.range fun t : Ticket o m => W.rect (X.cut t.f) (Y.cut t.g)) (P.cash m).ker

structure Photo (o : Origin l a) (Ω : Plaque S)
    (iv : Invoice G W x (Plaque S) A) where
  X : Foil o W x
  Y (u : Pixel G) : Foil o W (iv.page u).y
  bill (u) : Bill (iv.page u) Ω
  backed (u) : Backed (iv.page u) X (Y u) Ω
  left {f} : o.Valid f → len _ (X.cut f).quot ≤ X.price f
  right {g} : o.Valid g → ∃ c, ∀ u,
    ∃ z, ∃ h : W.arr (iv.page u).y z, h.ker = (Y u).cut g ∧
      W.rank z ≤ (Y u).price g ∧ iv.tag u c h

/-- One ticket used at a specified submask. -/
structure Slide (o : Origin l a) (Ω : Plaque S) where
  m : Plaque S
  le : m ≤ Ω
  t : Ticket o m

/-- A subwindow that will decide the basis. -/
def Cuts (w : Plaque S) (b : Set (Plaque S)) : Prop :=
  ∀ m ∈ b, w ≤ m ∨ Disjoint w m

structure Burst (s : Slide o Ω) (b : Set (Plaque S)) (c : Plaque S) where
  rows : Finpartition s.t.f.u
  cols : Finpartition s.t.g.u
  pair : ∀ v ∈ rows.parts, ∀ h ∈ cols.parts,
    o.Offer c (s.t.f.shrink v) (s.t.g.shrink h) ∨
      ∃ w ≤ s.m, Cuts w b ∧ o.Offer w (s.t.f.shrink v) (s.t.g.shrink h)

structure Strip (D : Finset (Slide o Ω)) (b : Set (Plaque S)) (c : Plaque S) where
  shrink : c ≤ Ω
  atSlide (s : D) : Burst (s : Slide o Ω) b c

variable {D : Finset (Slide o Ω)} {b : Set (Plaque S)} {c : Plaque S}
    (B : Strip D b c)

namespace Strip

abbrev L := Σ s, ↥(B.atSlide s).rows.parts
abbrev R := Σ s, ↥(B.atSlide s).cols.parts

def f (i : B.L) := i.1.val.t.f.shrink i.2.val
def g (j : B.R) := j.1.val.t.g.shrink j.2.val

lemma vf (i : B.L) : o.Valid (B.f i) :=
  i.1.val.t.ok.left.shrink ((B.atSlide i.1).rows.le i.2.property)
lemma vg (j : B.R) : o.Valid (B.g j) :=
  j.1.val.t.ok.right.shrink ((B.atSlide j.1).cols.le j.2.property)

lemma cost_f (X : Foil o W x) :
    (∑ i, X.price (B.f i)) ≤ ∑ s : D, X.price s.val.t.f := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum fun s _ => ?_
  refine le_trans (le_of_eq ?_) (X.account s.val.t.ok.left (B.atSlide s).rows)
  exact Finset.sum_attach _ (fun v => X.price (s.val.t.f.shrink v))

lemma cost_g (Y : Foil o W y) :
    (∑ j, Y.price (B.g j)) ≤ ∑ s : D, Y.price s.val.t.g := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum fun s _ => ?_
  refine le_trans (le_of_eq ?_) (Y.account s.val.t.ok.right (B.atSlide s).cols)
  exact Finset.sum_attach _ (fun v => Y.price (s.val.t.g.shrink v))

def Definite (k : B.L × B.R) (w : Plaque S) : Prop :=
  w ≤ k.1.1.val.m ∧ Cuts w b ∧ o.Offer w (B.f k.1) (B.g k.2)

open Classical in
def win (k : B.L × B.R) : Option (Plaque S) :=
  if h : ∃ w, B.Definite k w then some h.choose else none

lemma win_yes {k w} (h : B.win k = some w) : B.Definite k w := by
  unfold win at h
  split at h
  · rename_i a
    cases h
    exact a.choose_spec
  · cases h

open Classical in
def sel (i : B.L) (j : B.R) (m : Plaque S) : Bool :=
  match B.win (i,j) with
  | none => false
  | some w => decide (w ≤ m)

lemma decided (i : B.L) (j : B.R) {m} (hm : m ∈ b) :
    Decided (B.win (i, j)) m (B.sel i j m) := by
  unfold sel
  cases e : B.win (i,j) with
  | none => exact rfl
  | some w =>
    have or := (B.win_yes e).2.1 m hm
    by_cases h : w ≤ m
    · simp [h, Decided]
    · simp [h, Decided, or.resolve_left h]

end Strip
