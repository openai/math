module

public import OAI.NumberTheory.BSD.C04.Dummy
public import OAI.NumberTheory.BSD.C04.Herm.PadI
public import OAI.NumberTheory.BSD.Cat.Mat.Reindex
public import OAI.NumberTheory.BSD.Cat.Ultra.Limit

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.C06.Symm

variable {n : ℕ} {ι κ ν : Type}

/-- Enumerated placement of ι variables among n (including order of unused axes). -/
abbrev Placement (n : ℕ) (ι : Type) : Type :=
  (ι ⊕ Fin (n - Nat.card ι)) ≃ Fin n

def emb (i : Placement n ι) : ι ↪ Fin n :=
  Embedding.inl.trans i.toEmbedding

section Moves

theorem bound (i : Placement n ι) : Nat.card ι ≤ n := by
  simpa using Nat.card_le_card_of_injective _ (emb i).injective

theorem placement_card [Finite ι] (h : Nat.card ι ≤ n) :
    Nat.card (Placement n ι) = Nat.card (Equiv.Perm (Fin n)) := by
  obtain ⟨i⟩ : Nonempty (Placement n ι) :=
    Finite.card_eq.mp (by simp [Nat.card_sum]; omega)
  exact Nat.card_congr (i.equivCongr (.refl _))

/-- Inclusion together with coherent alignment of ambient axes. -/
@[ext] structure Move (ι κ : Type) where
  e : ι ↪ κ
  align {n : ℕ} (h : Nat.card κ ≤ n) :
    (ι ⊕ Fin (n - Nat.card ι)) ≃ (κ ⊕ Fin (n - Nat.card κ))
  align_inl {n : ℕ} (h : Nat.card κ ≤ n) (a) : align h (.inl a) = .inl (e a)

namespace Move

variable (f : Move ι κ) (g : Move κ ν)

/-- Match placements compositionally. A placement of the target axes implies the
needed size bound. -/
def pull (j : Placement n κ) : Placement n ι :=
  (f.align (bound j)).trans j

theorem emb_pull (j : Placement n κ) :
    emb (f.pull j) = f.e.trans (emb j) := by
  ext a
  simp [emb, pull, f.align_inl]

theorem pull_bijective (h : Nat.card κ ≤ n) :
    Bijective (f.pull (n := n)) :=
  ((f.align h).symm.equivCongr (.refl _)).bijective

def refl (ι : Type) : Move ι ι where
  e := .refl _
  align _ := .refl _
  align_inl _ _ := rfl

def trans [Finite ν] : Move ι ν where
  e := f.e.trans g.e
  align h :=
    (f.align ((Nat.card_le_card_of_injective _ g.e.injective).trans h)).trans (g.align h)
  align_inl _ _ := by rw [Equiv.trans_apply, align_inl, align_inl]; rfl

theorem pull_refl (i : Placement n ι) : (refl ι).pull i = i := rfl

theorem pull_trans [Finite ν] (i : Placement n ν) :
    (f.trans g).pull i = f.pull (g.pull i) := rfl

/-- Permute variables, align unused variables in order. -/
def perm (p : ι ≃ κ) : Move ι κ where
  e := p.toEmbedding
  align _ := p.sumCongr (finCongr (by rw [Nat.card_congr p]))
  align_inl _ _ := rfl

theorem perm_refl : perm (.refl ι) = refl ι := by
  apply Move.ext
  · rfl
  · funext n h
    apply Equiv.ext
    rintro (_|_) <;> rfl

theorem perm_trans [Finite ν] (p : ι ≃ κ) (q : κ ≃ ν) :
    perm (p.trans q) = (perm p).trans (perm q) := by
  apply Move.ext
  · rfl
  · funext n h
    apply Equiv.ext
    rintro (_|_) <;> rfl

/-- Pack unused axes equivariantly. -/
def pack (ν : Type) [Finite ν] {a b : ℕ} (h : a = Nat.card ν + b) :
    Fin a ≃ (ν ⊕ Fin b) :=
  (Finite.card_eq.mp (by simpa [Nat.card_sum] using h)).some

theorem pack_nat [Finite ν] {a a' b b' : ℕ}
    (ha : a = a') (hb : b = b') (h : a = Nat.card ν + b) (h' : a' = Nat.card ν + b')
    (x : Fin a) :
    pack ν h' ((finCongr ha) x) =
      ((Equiv.refl ν).sumCongr (finCongr hb)) (pack ν h x) := by
  subst a' b'
  change pack ν h x = _
  cases pack ν h x <;> rfl

variable [Finite ι] [Finite κ] [Finite ν]

theorem pack_bound (h : Nat.card (ι ⊕ ν) ≤ n) :
    n - Nat.card ι = Nat.card ν + (n - Nat.card (ι ⊕ ν)) := by
  rw [Nat.card_sum] at *
  omega

/-- Append ν (align new variables with unused variables). -/
def dummy (ι ν : Type) [Finite ι] [Finite ν] : Move ι (ι ⊕ ν) where
  e := .inl
  align h :=
    ((Equiv.refl ι).sumCongr (pack ν (pack_bound h))).trans (Equiv.sumAssoc ..).symm
  align_inl _ _ := rfl

theorem dummy_nat (p : ι ≃ κ) :
    (perm p).trans (dummy κ ν) =
      (dummy ι ν).trans (perm (p.sumCongr (.refl ν))) := by
  apply Move.ext
  · rfl
  · funext n h
    apply Equiv.ext
    rintro (x | x)
    · rfl
    let e := p.sumCongr (.refl ν)
    have hi : Nat.card (ι ⊕ ν) ≤ n := (Nat.card_congr e).le.trans h
    have ha : n - Nat.card ι = n - Nat.card κ := by rw [Nat.card_congr p]
    have hb : n - Nat.card (ι ⊕ ν) = n - Nat.card (κ ⊕ ν) :=
      congrArg (n - ·) (Nat.card_congr e)
    change (Equiv.sumAssoc ..).symm (.inr (pack ν (pack_bound h) ((finCongr ha) x))) =
      (e.sumCongr (finCongr hb)) ((Equiv.sumAssoc ..).symm (.inr (pack ν (pack_bound hi) x)))
    rw [pack_nat ha hb (pack_bound hi)]
    cases pack ν (pack_bound hi) x <;> rfl

end Move
end Moves

variable {C : Stage}

theorem perm_pad {e : ι ≃ κ} {A : Herm ι ℚ} {B} (h : A.reindex e = B) :
    A.padI (Move.perm e).e = B := (Herm.padI_equiv _ e).trans h

theorem dummy_pad [Finite ι] [Finite κ] {A : Herm ι ℚ} {B : Herm (ι ⊕ κ) ℚ}
    (h : A.block 1 = B) : A.padI (Move.dummy ι κ).e = B := (Herm.padI_inl _).trans h

abbrev Objects (C : Stage) := ∀ (ι : Type) [Finite ι], Herm ι ℚ → C.Obj

theorem Move.trans_pad [Finite ν] (f : Move ι κ) (g : Move κ ν)
    {A : Herm ι ℚ} {B : Herm κ ℚ} {D : Herm ν ℚ}
    (hf : A.padI f.e = B) (hg : B.padI g.e = D) :
    A.padI (f.trans g).e = D := by
  rwa [show (f.trans g).e = f.e.trans g.e from rfl, ← Herm.padI_padI, hf]

/-- Covariant operation compatible with coherent appends and permutations. -/
structure Action (X : Objects C) where
  map {ι κ : Type} [Finite ι] [Finite κ] (f : Move ι κ) {A : Herm ι ℚ} {B : Herm κ ℚ}
      (hf : A.padI f.e = B) : X ι A ⟶ₒ X κ B
  map_refl {ι : Type} [Finite ι] (A : Herm ι ℚ) :
    map (.refl ι) (A.padI_refl) = (X ι A).id
  map_trans {ι κ ν : Type} [Finite ι] [Finite κ] [Finite ν] (f : Move ι κ) (g : Move κ ν)
      {A : Herm ι ℚ} {B : Herm κ ℚ} {D : Herm ν ℚ}
      (hf : A.padI f.e = B) (hg : B.padI g.e = D) :
    map (f.trans g) (f.trans_pad g hf hg) = map g hg ∘ₒ map f hf

abbrev Walls (X : Objects C) := ∀ (ι : Type) [Finite ι], WallAct WallPos.weight (X ι)

namespace Action
variable {X : Objects C}

def Commutes (s : Action X) (w : Walls X) : Prop :=
  ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Move ι κ)
    {A A' : Herm ι ℚ} {B B' : Herm κ ℚ} (p : WallPos ι ℚ)
    (hf : A.padI f.e = B) (hf' : A'.padI f.e = B'),
    s.map f hf' ∘ₒ (w ι p).run A A' =
      (w κ (p.pad f.e)).run B B' ∘ₒ s.map f hf

def BijAt (s : Action X) (κ : Type) [Finite κ] : Prop :=
  ∀ {ι : Type} [Finite ι] (f : Move ι κ) {A : Herm ι ℚ} {B : Herm κ ℚ}
    (hf : A.padI f.e = B), Bijective (s.map f hf)

theorem congr (s : Action X) [Finite ι] [Finite κ] {f f' : Move ι κ}
    (h : f = f') {A : Herm ι ℚ} {B : Herm κ ℚ}
    {hf : A.padI f.e = B} {hf' : A.padI f'.e = B} :
    s.map f hf = s.map f' hf' := by subst f'; rfl

section Export

variable {c : ℝ} (V : ∀ (ι : Type) [Finite ι], WallSys ι ℚ C c)
variable (s : Action (fun i _ => (V i).obj))
variable (hc : s.Commutes fun i _ => (V i).D) (hb : ∀ (κ : Type) [Finite κ], s.BijAt κ)

include hc hb

def sym : SymWall ℚ C c where
  sys := V
  reindex e _ _ h := ⟨s.map (.perm e) (perm_pad h), hb _ _ _⟩
  reindex_id A _ := (s.congr Move.perm_refl).trans (s.map_refl A)
  reindex_trans e f _ _ _ he hf _ :=
    (s.congr (Move.perm_trans e f)).trans
      (s.map_trans _ _ (perm_pad he) (perm_pad hf))
  reindex_nat e p _ _ _ _ h h' _ :=
    hc (.perm e) p (perm_pad h) (perm_pad h')

def dummy : (sym V s hc hb).Dummy where
  app h := ⟨s.map (.dummy _ _) (dummy_pad h), hb _ _ _⟩
  wall p h h' := hc (.dummy _ _) p (dummy_pad h) (dummy_pad h')
  perm e h h' ha hh :=
    ((s.map_trans (.perm e) (.dummy _ _)
      (perm_pad ha) (dummy_pad h')).symm.trans
      (s.congr (Move.dummy_nat e))).trans
      (s.map_trans (.dummy _ _) (.perm _)
        (dummy_pad h) (perm_pad hh))

end Export

section Transport

open Filter

variable {I : Type*} {C' : I → Stage} {P : Transport C' C}
  {Y : ∀ i, Objects (C' i)}
  (l : ∀ (ι : Type) [Finite ι] (A : Herm ι ℚ), P.Link (fun i => Y i ι A) (X ι A))
  (s : ∀ i, Action (Y i))

def transport : Action X where
  map f A B hf := (l _ A).map (l _ B) fun i => (s i).map f hf
  map_refl A :=
    ((l _ A).rel_map _ _).congr_eq (l _ A).rel_id (fun i => (s i).map_refl A)
  map_trans f g A B _ hf hg :=
    ((l _ A).rel_map _ _).congr_eq
      (((l _ B).rel_map _ _).comp ((l _ A).rel_map _ _)) (fun i => (s i).map_trans f g hf hg)

theorem rel_map [Finite ι] [Finite κ] (f : Move ι κ) {A : Herm ι ℚ} {B}
    (hf : A.padI f.e = B) :
    (l ι A).relHom (l κ B) (fun i => (s i).map f hf) ((transport l s).map f hf) :=
  (l ι A).rel_map _ _

theorem transport_bij [P.Exact] [C.Strict] [Finite κ] {u : Ultrafilter I}
    (h : P.Limit u) (hb : ∀ᶠ i in (u : Filter I), (s i).BijAt κ) :
    (transport l s).BijAt κ :=
  fun f _ _ hf => h.bijective (rel_map l s f hf) (hb.mono fun _ hb' => hb' f hf)

theorem transport_commutes (d : ∀ i, Walls (Y i)) {w : Walls X}
    (h : ∀ (ι : Type) [Finite ι] (p : WallPos ι ℚ) (A B : Herm ι ℚ),
      (l ι A).relHom (l ι B) (fun i => (d i ι p).run A B) ((w ι p).run A B))
    (hs : ∀ i, (s i).Commutes (d i)) :
    (transport l s).Commutes w :=
  fun f _ _ _ _ p hf hf' =>
    ((rel_map l s f hf').comp (h _ p _ _)).congr_eq
      ((h _ (p.pad f.e) _ _).comp (rel_map l s f hf)) fun i => hs i f p hf hf'

end Transport
end Action

theorem Move.match_width (f : Move ι κ) {A : Herm ι ℚ} {B}
    (hf : A.padI f.e = B) (j : Placement n κ) :
    A.padI (emb (f.pull j)) = B.padI (emb j) := by
  rw [emb_pull, ← Herm.padI_padI, hf]

theorem Move.match_wall (f : Move ι κ) (p : WallPos ι ℚ) (j : Placement n κ) :
    p.pad (emb (f.pull j)) = WallPos.pad (emb j) (p.pad f.e) := by
  rw [WallPos.pad_pad, emb_pull]

theorem Move.match_col (f : Move ι κ) (v : Col ι) (j : Placement n κ) :
    v.pad (emb (f.pull j)) = (v.pad f.e).pad (emb j) := by
  rw [Col.pad_pad, emb_pull]

namespace Sum

variable (W : Herm (Fin n) ℚ → C.Obj)

def castIso {A B} (e : A = B) : W A ≅ₒ W B :=
  e ▸ Iso.refl _

theorem castIso_trans {A B D} (e : A = B) (e' : B = D) (x : W A) :
    castIso W (e.trans e') x = castIso W e' (castIso W e x) := by
  subst B D
  rfl

theorem cast_wall (w : WallAct WallPos.weight W)
    {A A' B B'} {p p' : WallPos (Fin n) ℚ} (hp : p = p') (e : A = B)
    (e' : A' = B') (x : W A) :
    castIso W e' ((w p).run A A' x) = (w p').run B B' (castIso W e x) := by
  subst B B' p'
  rfl

/-- Summands indexed by placements. Use identity padding. -/
abbrev term (A : Herm ι ℚ) (i : Placement n ι) : C.Obj :=
  W (A.padI (emb i))

abbrev objects : Objects C :=
  fun _ _ A => C.pi (term W A)

/-- The operation is pullback on summand indices. -/
def action : Action (objects W) where
  map f A _ hf :=
    (Iso.pi (fun j => castIso W (f.match_width hf j))).hom ∘ₒ piPull f.pull (term W A)
  map_refl _ := rfl
  map_trans f g _ _ _ hf hg := by
    apply Hom.ext
    intro x
    funext i
    exact castIso_trans W (f.match_width hf _) (g.match_width hg i) _

variable [Finite ι] [Finite κ]

theorem map_eval (f : Move ι κ) {A : Herm ι ℚ} {B} (hf : A.padI f.e = B)
    (j : Placement n κ) :
    eval (term W B) j ∘ₒ (action W).map f hf =
      (castIso W (f.match_width hf j)).hom ∘ₒ eval (term W A) (f.pull j) := rfl

theorem bijAt (h : Nat.card κ ≤ n) : (action W).BijAt κ := by
  intro ι _ f A B hf
  exact (Iso.pi (fun j => castIso W (f.match_width hf j))).bijective.comp
    (show Bijective (piPull f.pull (term W A)) from
      ⟨piPull_injective (f.pull_bijective h).2, piPull_surjective (f.pull_bijective h).1⟩)

theorem commutes (w : WallAct WallPos.weight W) {d : Walls (objects W)}
    (h : ∀ (ι : Type) [Finite ι] (p : WallPos ι ℚ) (A B : Herm ι ℚ),
      (d ι p).run A B = Hom.piMap fun i =>
        (w (p.pad (emb i))).run (A.padI (emb i)) (B.padI (emb i))) :
    (action W).Commutes d := by
  intro ι κ _ _ f A A' B B' p hf hf'
  rw [h, h]
  apply Hom.ext
  intro x
  funext j
  exact cast_wall W w (f.match_wall p j) (f.match_width hf j) (f.match_width hf' j) _

end Sum

end OAI.NumberTheory.BSD.C06.Symm
