module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.TheoryExtension

/-!
# Syntax and semantics of transferred formulas

The constructors build a many-sorted interpretation, a one-sorted formula,
the required label lookups and a proof relating the two interpretations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow

open HerbrandSearch

universe u
variable {C : Type u}

variable {Γ : List (Fam C)} {A B : Fam C} {k : Label C → Label C} {M : ManySortedModel C} {w : World}

/-- Matching environments. Variables of a given sort are obtained
by applying that sort's normalizer to raw variables. -/
def Match (r : Worldward k M w) : {Γ : List (Fam C)} → env M Γ → List w.D → Prop
  | [], _, _ => True
  | _ :: _, _, [] => False
  | A :: _, u, y :: v => r.enc A u.1 = w.un A.key y ∧ Match r u.2 v

theorem Match.cons {r : Worldward k M w} {u : env M Γ} {v : List w.D}
    (h : Match r u v) {x : M.ty A} {y : w.D} (hxy : r.enc A x = w.un A.key y) :
    Match r (Γ := A :: Γ) (x, u) (y :: v) := by
  exact ⟨hxy, h⟩

theorem Match.nil (r : Worldward k M w) {v : List w.D} :
    Match r (Γ := []) () v := True.intro

/-- Shallow variable. -/
structure V (Γ : List (Fam C)) (A : Fam C) where
  denote (M : ManySortedModel C) : env M Γ → M.ty A
  index : ℕ
  correct : ∀ {k M w} (r : Worldward k M w) {u : env M Γ} {v}, Match r u v →
    r.enc A (denote M u) = w.un A.key ((Tm.var index).eval w v)

/-- Shallow term, generating a raw term correctly representing its
value *after* applying the sort's normalizer. -/
structure T (Γ : List (Fam C)) (A : Fam C) where
  denote (M : ManySortedModel C) : env M Γ → M.ty A
  raw : Tm
  trail : (Label C → Label C) → Trace C
  correct : ∀ {k M w} (r : Worldward k M w), trail k = trail id →
    ∀ {u : env M Γ} {v}, Match r u v →
    r.enc A (denote M u) = w.un A.key (raw.eval w v)

/-- Shallow formula. -/
structure F (Γ : List (Fam C)) where
  denote (M : ManySortedModel C) : env M Γ → Prop
  raw : Fm
  trail : (Label C → Label C) → Trace C
  correct : ∀ {k M w} (r : Worldward k M w), trail k = trail id →
    ∀ {u : env M Γ} {v}, Match r u v → (denote M u ↔ raw.eval w v)

def V.zero : V (A :: Γ) A where
  denote _ u := u.1
  index := 0
  correct := by
    intro k M w r u v h
    cases v with
    | nil => rw [Match] at h; contradiction
    | cons => rw [Match] at h; simpa [Tm.eval] using h.1

def V.succ (i : V Γ A) : V (B :: Γ) A where
  denote M u := i.denote M u.2
  index := i.index.succ
  correct := by
    intro k M w r u v h
    cases v with
    | nil => rw [Match] at h; contradiction
    | cons => rw [Match] at h; simpa [Tm.eval] using i.correct r h.2

def T.var (i : V Γ A) : T Γ A where
  denote := i.denote
  raw := .var i.index
  trail _ := .empty
  correct r _ _ _ := i.correct r

def T.norm (x : T Γ A) : Tm := .un A.key x.raw

theorem T.correct_norm (x : T Γ A) (r : Worldward k M w) (hr : x.trail k = x.trail id)
    {u : env M Γ} {v} (h : Match r u v) :
    r.enc A (x.denote M u) = x.norm.eval w v := by
  rw [T.norm, Tm.eval]
  exact x.correct r hr h

def T.fn (A : Fam C) (t : Tag) (f : ∀ c, A c) : T Γ A where
  denote M _ := M.fn A t f
  raw := .con (Nat.pair A.key t.key)
  trail k := .pair (.leaf (k (.sort A))) (.leaf (k (.sym A t f)))
  correct := by
    intro k M w r hr u v _
    simp only [Trace.pair.injEq, Trace.leaf.injEq, id_eq] at hr
    rw [Tm.eval]
    exact r.fn A t f hr.1 hr.2

def T.app (f : T Γ (A ⟶ₛ B)) (x : T Γ A) : T Γ B where
  denote M u := M.app (f.denote M u) (x.denote M u)
  raw := .bin (Nat.pair A.key B.key) f.norm x.norm
  trail k := .pair (.pair (f.trail k) (x.trail k))
    (.pair (.pair (.leaf (k (.sort A))) (.leaf (k (.sort B)))) (.leaf (k (.sort (A ⟶ₛ B)))))
  correct := by
    intro k M w r hr u v h
    simp only [Trace.pair.injEq, Trace.leaf.injEq, id_eq] at hr
    obtain ⟨⟨hf, hx⟩, ⟨hA, hB⟩, hAB⟩ := hr
    rw [Tm.eval, ← x.correct_norm r hx h, ← f.correct_norm r hf h]
    exact r.app A B hA hB hAB _ _

def F.eq (x y : T Γ A) : F Γ where
  denote M u := x.denote M u = y.denote M u
  raw := .eq x.norm y.norm
  trail k := .pair (.leaf (k (.sort A))) (.pair (x.trail k) (y.trail k))
  correct := by
    intro k M w r hr u v h
    simp only [Trace.pair.injEq, Trace.leaf.injEq, id_eq] at hr
    obtain ⟨hA, hx, hy⟩ := hr
    rw [Fm.eval, ← x.correct_norm r hx h, ← y.correct_norm r hy h]
    exact (r.inj A hA).eq_iff.symm

def F.truth (x : T Γ Fam.prop) : F Γ where
  denote M u := M.truth (x.denote M u)
  raw := .truth x.norm
  trail k := .pair (.leaf (k (.sort .prop))) (x.trail k)
  correct := by
    intro k M w r hr u v h
    simp only [Trace.pair.injEq, Trace.leaf.injEq, id_eq] at hr
    rw [Fm.eval, ← x.correct_norm r hr.2 h]
    exact r.truth hr.1 _

def F.and (p q : F Γ) : F Γ where
  denote M u := p.denote M u ∧ q.denote M u
  raw := .conj p.raw q.raw
  trail k := .pair (p.trail k) (q.trail k)
  correct := by
    intro k M w r hr u v h
    simp only [Trace.pair.injEq] at hr
    rw [Fm.eval]
    exact and_congr (p.correct r hr.1 h) (q.correct r hr.2 h)

def F.neg (p : F Γ) : F Γ where
  denote M u := ¬ p.denote M u
  raw := .neg p.raw
  trail := p.trail
  correct := by
    intro k M w r hr u v h
    rw [Fm.eval]
    exact not_congr (p.correct r hr h)

def F.all (p : F (A :: Γ)) : F Γ where
  denote M u := ∀ x : M.ty A, p.denote M (x, u)
  raw := .all p.raw
  trail k := .pair (.leaf (k (.sort A))) (p.trail k)
  correct := by
    intro k M w r hr u v h
    simp only [Trace.pair.injEq, Trace.leaf.injEq, id_eq] at hr
    have ran := r.onto A hr.1
    rw [Fm.eval]
    constructor
    · intro hh y
      have hy : w.un A.key y ∈ Set.range (r.enc A) := by rw [ran]; exact ⟨y, rfl⟩
      obtain ⟨x, hxy⟩ := hy
      exact (p.correct r hr.2 (h.cons hxy)).mp (hh x)
    · intro hh x
      have hx : r.enc A x ∈ Set.range (w.un A.key) := by rw [← ran]; exact ⟨x, rfl⟩
      obtain ⟨y, hyx⟩ := hx
      exact (p.correct r hr.2 (h.cons hyx.symm)).mpr (hh y)

def F.true : F Γ where
  denote _ _ := True
  raw := .eq (.con 0) (.con 0)
  trail _ := .empty
  correct := by intro k M w r hr u v h; simp [Fm.eval]

/-- Derived connective. -/
def F.like (p : F Γ) (d : (M : ManySortedModel C) → env M Γ → Prop)
    (hd : ∀ M e, p.denote M e ↔ d M e) : F Γ where
  denote := d
  raw := p.raw
  trail := p.trail
  correct := by
    intro k M w r hr u v h
    exact (hd M u).symm.trans (p.correct r hr h)

def F.false : F Γ :=
  F.like (.neg .true) (fun _ _ => False) fun _ _ =>
    show (¬ True) ↔ _ from by simp

def F.imp (p q : F Γ) : F Γ :=
  F.like (.neg (.and p (.neg q))) (fun M u => p.denote M u → q.denote M u) fun M u =>
    show ¬(p.denote M u ∧ ¬ q.denote M u) ↔ _ from by simp

def F.or (p q : F Γ) : F Γ :=
  F.like (.imp (.neg p) q) (fun M u => p.denote M u ∨ q.denote M u) fun M u =>
    show (¬ p.denote M u → q.denote M u) ↔ _ from or_iff_not_imp_left.symm

def F.iff (p q : F Γ) : F Γ :=
  F.like (.and (.imp p q) (.imp q p)) (fun M u => p.denote M u ↔ q.denote M u) fun M u =>
    show ((p.denote M u → q.denote M u) ∧ (q.denote M u → p.denote M u)) ↔ _ from
      ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

def F.ex (p : F (A :: Γ)) : F Γ :=
  F.like (.neg (.all (.neg p))) (fun M u => ∃ x, p.denote M (x, u)) fun M u =>
    show ¬(∀ x : M.ty A, ¬p.denote M (x, u)) ↔ _ from not_forall_not

def pred (p : F (C := C) []) (M : ManySortedModel C) : Prop := p.denote M ()

/-- The finite transfer principle. -/
def transfer (p : F (C := C) []) (h : ∀ c, pred p (std c)) : Event (pred p) where
  fm := p.raw
  trail := p.trail
  valid _ hk c _ r := (p.correct r hk (.nil _)).mp (h c)
  good w _ hw := (p.correct (worldwardRefl C w) rfl (.nil _)).mpr hw

end OAI.NumberTheory.EffectiveVojta.ManySortedModel.Shallow
