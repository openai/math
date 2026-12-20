module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Shift

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Sheet.Arr Sheet.Ob
namespace WallRep
variable {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom} {ℓ : C.LocLen}
  {A : HMat ℕ} {p q : Wall J} {v : QRow ℕ} {a c t : ℝ}

/-- A specific clipped affine length profile with span `a` and slope `c`.
Under locality the slope is automatically nonnegative. -/
def Profile (W : WallRep C J) (D : WallDom) (ℓ : C.LocLen)
    (A : HMat ℕ) (v : QRow ℕ) (a c : ℝ) : Prop :=
  ∀ t, D.Scalar t → ℓ.obj (W.X (A + t • v.sq)) = c * max (a + t) 0

theorem Profile.len (h : W.Profile D ℓ A v a c) (dc : D.Closed) :
    ℓ.obj (W.X A) = c * max a 0 := by
  simpa using h _ dc.zero

theorem Profile.nonneg (h : W.Profile D ℓ A v a c)
    (dc : D.Closed) (loc : W.IsLocal D ℓ) (hA : D.Valid A) (hv : D.Ray v) :
    0 ≤ c := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-a)
  have s := dc.rat (.natCast n)
  have pos : 0 < max (a+n) 0 := lt_max_of_lt_left (by linarith)
  refine nonneg_of_mul_nonneg_left ?_ pos
  rw [← h _ s]
  exact ℓ.nonneg (loc (dc.step' hA hv s))

theorem Profile.growsAt (h : W.Profile D ℓ A v a c)
    (dc : D.Closed) (loc : W.IsLocal D ℓ) (hA : D.Valid A) (hv : D.Ray v) :
    W.GrowsAt D ℓ A v :=
  ⟨_, _, h.nonneg dc loc hA hv, h⟩

theorem Profile.add (h : W.Profile D ℓ A v a c) (dc : D.Closed) (ht : D.Scalar t) :
    W.Profile D ℓ (A + t • v.sq) v (a + t) c := by
  intro x hx
  rw [add_assoc, ← add_smul, h _ (dc.add ht hx), add_assoc]

theorem Profile.sub (h : W.Profile D ℓ A v a c) (dc : D.Closed) (ht : D.Scalar t) :
    W.Profile D ℓ (A - t • v.sq) v (a - t) c := by
  simpa [sub_eq_add_neg] using h.add dc (dc.neg ht)

theorem GrowsAt.profile (h : W.GrowsAt D ℓ A v) :
    ∃ a c, 0 ≤ c ∧ W.Profile D ℓ A v a c := h

theorem GrowsAt.add (h : W.GrowsAt D ℓ A v) (dc : D.Closed) (ht : D.Scalar t) :
    W.GrowsAt D ℓ (A + t • v.sq) v :=
  let ⟨_, _, hc, g⟩ := h.profile; ⟨_, _, hc, g.add dc ht⟩

theorem GrowsAt.sub (h : W.GrowsAt D ℓ A v) (dc : D.Closed) (ht : D.Scalar t) :
    W.GrowsAt D ℓ (A - t • v.sq) v :=
  let ⟨_, _, hc, g⟩ := h.profile; ⟨_, _, hc, g.sub dc ht⟩

theorem ConstantAt.add (h : W.ConstantAt D ℓ A v) (dc : D.Closed) (ht : D.Scalar t) :
    W.ConstantAt D ℓ (A + t • v.sq) v := by
  intro x hx
  rw [add_assoc, ← add_smul, h _ (dc.add ht hx), h _ ht]

theorem ConstantAt.sub (h : W.ConstantAt D ℓ A v) (dc : D.Closed) (ht : D.Scalar t) :
    W.ConstantAt D ℓ (A - t • v.sq) v := by
  simpa [sub_eq_add_neg] using h.add dc (dc.neg ht)

/-- Locality for rank. -/
theorem isLocal (W : WallRep C J) (D : WallDom) [C.Length] :
    W.IsLocal D (Length.loc C) := fun _ _ => trivial

end WallRep

class WallRayTheory : Prop where
  /-- On a growing line, each step action is monic. -/
  mono {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom} {ℓ : C.LocLen} [ℓ.Strict]
      [Nontrivial J] {A : HMat ℕ} {p : Wall J}
      (g : W.GrowsAt D ℓ A p.v)
      (dc : D.Closed) (loc : W.IsLocal D ℓ) (l : W.Laws D) (cv : W.Cover D)
      (hA : D.Valid A) (hp : D.Step p) :
      (W.d p A).Mono
  /-- On a regular line, left exactness. -/
  pullback {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom} {ℓ : C.LocLen} [ℓ.Strict]
      [Nontrivial J] {A : HMat ℕ} {p q : Wall J}
      (cv : W.Cover D)
      (dc : D.Closed) (loc : W.IsLocal D ℓ) (l : W.Laws D)
      (shape : W.GrowsAt D ℓ A p.v ∨ W.ConstantAt D ℓ A p.v)
      (hA : D.Valid A) (hp : D.Step p) (hq : D.Step q) (ha : p.Alt q) :
      IsPullback (W.d p A) (W.d q A) (W.d q (A + p.wt)) (W.d p (A + q.wt))
  /-- Critical splitting. -/
  split {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom} {ℓ : C.LocLen} [ℓ.Strict]
      [Nontrivial J] {A : HMat ℕ} {p q : Wall J} {c : ℝ}
      (prof : W.Profile D ℓ A p.v (p.t + q.t) c)
      (dc : D.Closed) (loc : W.IsLocal D ℓ) (l : W.Laws D) (cv : W.Cover D)
      (hA : D.Valid A) (hp : D.Step p) (hq : D.Step q) (ha : p.Alt q) :
      ((W.into p A).copair (W.into q A)).Iso
  cover {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom} {ℓ : C.LocLen} [ℓ.Strict]
      (r : W.Regular D ℓ) (dc : D.Closed) (l : W.Laws D) (lx : W.Lex D) :
      W.Cover D
  mark_mono {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom} {ℓ : C.LocLen} [ℓ.Strict]
      {T : Tower} {P : HMat ℕ → Prop} {m : MarkMap T C} [Nontrivial J] [T.BasicLaws]
      {A H : HMat ℕ} {v : QRow ℕ} {t : ℝ} {x y : T.A}
      (g : W.GrowsAt D ℓ A v)
      (dc : D.Closed) (loc : W.IsLocal D ℓ) (l : W.Laws D) (cv : W.Cover D)
      (pc : D.MarkClosed P) (ml : W.MarkLaws D P m) (mc : W.MarkCover D P m)
      (hv : D.Ray v) (ht : D.Scalar t) (pos : 0 < t) (he : H = t • v.sq)
      (hA : D.Valid A) (hH : P H) (hS : H.Step) (hp : T.Pencil H x y) :
      (m H A x).Mono
  markLex {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom} {ℓ : C.LocLen} [ℓ.Strict]
      {T : Tower} {P : HMat ℕ → Prop} {m : MarkMap T C} [Nontrivial J] [T.BasicLaws]
      (r : W.Regular D ℓ) (dc : D.Closed) (l : W.Laws D) (cv : W.Cover D)
      (pc : D.MarkClosed P) (ps : D.MarkSteps P)
      (ml : W.MarkLaws D P m) (mc : W.MarkCover D P m) :
      m.Lex D P
  markCover {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom} {ℓ : C.LocLen} [ℓ.Strict]
      {T : Tower} {P : HMat ℕ → Prop} {m : MarkMap T C}
      (r : W.Regular D ℓ) (dc : D.Closed)
      (pc : D.MarkClosed P) (ps : D.MarkSteps P)
      (ml : W.MarkLaws D P m) (lx : m.Lex D P) :
      W.MarkCover D P m

namespace WallRep

alias GrowsAt.mono := WallRayTheory.mono
alias Cover.pullback := WallRayTheory.pullback
alias Profile.split := WallRayTheory.split
alias Regular.cover := WallRayTheory.cover
alias GrowsAt.mark_mono := WallRayTheory.mark_mono
alias Regular.markLex := WallRayTheory.markLex
alias Regular.markCover := WallRayTheory.markCover

variable {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom} {ℓ : C.LocLen}
  {A : HMat ℕ} {p q : Wall J} {v : QRow ℕ} {a c t : ℝ}
variable [ℓ.Strict] [Nontrivial J] [WallRayTheory]

theorem Grows.mono (g : W.Grows D ℓ p.v)
    (dc : D.Closed) (loc : W.IsLocal D ℓ) (l : W.Laws D) (cv : W.Cover D)
    (hA : D.Valid A) (hp : D.Step p) : (W.d p A).Mono :=
  (g hA).mono dc loc l cv hA hp

theorem Regular.lex (r : W.Regular D ℓ)
    (dc : D.Closed) (l : W.Laws D) (cv : W.Cover D) : W.Lex D :=
  fun _ _ _ hA hp => cv.pullback dc r.isLocal l (r.shape hA hp.ray) hA hp

theorem Regular.lex_iff_cover (r : W.Regular D ℓ)
    (dc : D.Closed) (l : W.Laws D) : W.Lex D ↔ W.Cover D :=
  ⟨r.cover dc l, r.lex dc l⟩

theorem Regular.markLex_iff_cover (r : W.Regular D ℓ)
    (dc : D.Closed) (l : W.Laws D) (cv : W.Cover D)
    {T : Tower} {P : HMat ℕ → Prop} {m : MarkMap T C} [T.BasicLaws]
    (pc : D.MarkClosed P) (ps : D.MarkSteps P) (ml : W.MarkLaws D P m) :
    m.Lex D P ↔ W.MarkCover D P m :=
  ⟨r.markCover dc pc ps ml, r.markLex dc l cv pc ps ml⟩

end WallRep
end OAI.NumberTheory.BSD.RADCOM
