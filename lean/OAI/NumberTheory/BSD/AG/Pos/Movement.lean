module
public import OAI.NumberTheory.BSD.AG.Pos.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
import OAI.NumberTheory.BSD.AG.Pos.Koszul
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.Line.Setup

open Filter

variable {X : Space} {P I : Type} {S : Setup X P}
variable {D D' : Line X} {L : I → Line X}

/-- A sum of basic pencil degrees. -/
inductive Forward (S : Setup X P) : Line X → Prop
  | zero : S.Forward 0
  | succ (p : P) {D : Line X} (h : S.Forward D) : S.Forward (S.d p + D)

namespace Forward

theorem single (p : P) : S.Forward (S.d p) := by simpa using succ (S := S) p zero

theorem add (h : S.Forward D) (h' : S.Forward D') : S.Forward (D+D') := by
  induction h with
  | zero => simpa
  | succ p _ ih =>
    rw [add_assoc]
    exact succ p ih

theorem nsmul (h : S.Forward D) (n : ℕ) : S.Forward (n • D) := by
  induction n with
  | zero => rw [zero_smul]; exact zero
  | succ n ih => rw [succ_nsmul]; exact ih.add h

theorem sum (s : Finset P) : S.Forward (∑ p ∈ s, S.d p) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun _ _ => single _)

theorem total [Fintype P] : S.Forward (∑ p, S.d p) :=
  sum Finset.univ

theorem total_sub [Fintype P] (p : P) : S.Forward ((∑ p, S.d p) - S.d p) := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p), add_sub_cancel_right]
  exact sum _

end Forward

namespace Stable

/-- If a predicate propagates backwards along basic pencil moves, it suffices
to prove the predicate after any number of moves. -/
theorem propagate_line (h : S.Stable L)
    (Q : I → Prop)
    (step : ∀ i p j, Iso (L i + S.d p) (L j) → Q j → Q i)
    (d : S.Forward D) (i : I) :
    ∃ j, Nonempty (Iso (L i + D) (L j)) ∧ (Q j → Q i) := by
  induction d generalizing i with
  | zero =>
    rw [add_zero]
    exact ⟨i,⟨.refl _⟩,id⟩
  | succ p _ ih =>
    obtain ⟨j,⟨e⟩⟩ := h.add i p
    obtain ⟨k,⟨e'⟩,hq⟩ := ih j
    rw [← add_assoc]
    exact ⟨k,⟨(e.add (.refl _)).trans e'⟩,(step i p j e).comp hq⟩

theorem add_forward (h : S.Stable L) (d : S.Forward D) (i : I) :
    ∃ j, Nonempty (Iso (L i + D) (L j)) :=
  let ⟨j,e,_⟩ := h.propagate_line (fun _ => True) (by simp) d i
  ⟨j,e⟩

theorem sub_forward
    (back : ∀ i p, ∃ j, Nonempty (Iso (L i - S.d p) (L j)))
    (d : S.Forward D) (i : I) :
    ∃ j, Nonempty (Iso (L i - D) (L j)) := by
  induction d generalizing i with
  | zero =>
    rw [sub_zero]
    exact ⟨i,⟨.refl _⟩⟩
  | succ p _ ih =>
    obtain ⟨j,⟨e⟩⟩ := back i p
    obtain ⟨k,⟨e'⟩⟩ := ih j
    rw [← sub_sub]
    exact ⟨k,⟨(e.sub (.refl _)).trans e'⟩⟩

variable {V : VB X}

theorem positive_twist_forward (h : S.Stable L)
    (d : S.Forward D) (v : V.Positive L) : (V.twist D).Positive L :=
  v.twist _ fun i => .of_exists_line_iso (h.add_forward d i)

/-- For a predicate propagating backwards through short exact sequences
with positive terms, to establish it on a positive bundle V, it suffices
to establish another predicate R on V+D. Here R must be preserved
by doubling a bundle.

Think of R as an Ext vanishing condition. -/
theorem propagate (h : S.Stable L)
    (Q R : VB X → Prop)
    (step : ∀ {A B C : VB X} {i : A ⟶ᵥ B} {p : B ⟶ᵥ C},
      VB.SES i p → A.Positive L → C.Positive L → Q B → Q A)
    (prod : ∀ B, R B → R (B.prod B))
    (terminal : ∀ B, B.Positive L → R B → Q B)
    (d : S.Forward D) (v : V.Positive L) (r : R (V.twist D)) : Q V := by
  induction d generalizing V with
  | zero =>
    exact terminal V v (by simpa only [VB.twist_zero] using r)
  | succ p _ ih =>
    have vp := h.positive_twist v p
    refine step ((S.pen p).ses V) v (h.positive_twist vp p) (ih (vp.prod vp) ?_)
    rw [VB.prod_twist, VB.twist_twist]
    exact prod _ r

end Stable

variable [Fintype P]

/-- Enlarge the domain by allowing negative twists. If stable for
forward moves, this enlargement will be stable for moves of both signs. -/
def enlarge (S : Setup X P) (L : I → Line X) : I × ℕ → Line X :=
  fun (i,n) => L i - n • ∑ p, S.d p

theorem Stable.enlarge (h : S.Stable L) : S.Stable (S.enlarge L) where
  nonempty := h.nonempty.map (fun i => (i,0))
  add := by
    rintro ⟨i,n⟩ p
    obtain ⟨j,⟨e⟩⟩ := h.add i p
    refine ⟨(j,n),?_⟩
    simp only [Setup.enlarge]
    rw [sub_add_eq_add_sub]
    exact ⟨e.sub (.refl _)⟩

theorem Stable.enlarge_back (h : S.Stable L) (i : I × ℕ) (p : P) :
    ∃ j, Nonempty (Iso (S.enlarge L i - S.d p) (S.enlarge L j)) := by
  obtain ⟨i,n⟩ := i
  obtain ⟨j,⟨e⟩⟩ := h.add_forward (.total_sub p) i
  let H := ∑ p, S.d p
  refine ⟨(j,n+1),?_⟩
  simp only [Setup.enlarge]
  rw [show L i - n • H - S.d p = L i + (H - S.d p) - (n+1) • H by
    rw [succ_nsmul]; abel]
  exact ⟨e.sub (.refl _)⟩

theorem Good.positive_enlarge (g : S.Good) (h : S.Stable L) (V : VB X) :
    V.Positive (S.enlarge L) :=
  (g _ h.enlarge).all h.enlarge_back V

theorem Stable.eventually_positive_of_enlarge (h : S.Stable L) {V : VB X}
    (v : V.Positive (S.enlarge L)) :
    ∀ᶠ n : ℕ in atTop, (V.twist (n • ∑ p, S.d p)).Positive L := by
  let H := ∑ p, S.d p
  induction v with
  | line i =>
    obtain ⟨i,n⟩ := i
    filter_upwards [eventually_ge_atTop n] with m hm
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    simp only [VB.line_twist, Setup.enlarge, add_smul]
    rw [← add_assoc, sub_add_cancel]
    exact .of_exists_line_iso (h.add_forward (.nsmul .total k) i)
  | extension ses _ _ ih₁ ih₂ =>
    exact (ih₁.and ih₂).mono fun _ hh => .extension (ses.twist _) hh.1 hh.2
  | retract i r eq _ ih =>
    exact ih.mono fun n => .retract (i.twist _) (r.twist _)
      (congrArg (fun f => VB.Hom.twist f (n • H)) eq)

/-- In any stable domain, every bundle becomes positive after enough twists. -/
theorem Good.eventually_positive (g : S.Good) (h : S.Stable L) (V : VB X) :
    ∀ᶠ n : ℕ in atTop, (V.twist (n • ∑ p, S.d p)).Positive L :=
  h.eventually_positive_of_enlarge (g.positive_enlarge h V)

theorem Good.eventually_positive_add (g : S.Good) (h : S.Stable L) (M : Line X) :
    ∀ᶠ n : ℕ in atTop, (M + n • ∑ p, S.d p).vb.Positive L := by
  simpa only [VB.line_twist] using g.eventually_positive h M.vb

end OAI.NumberTheory.BSD.AG.Line.Setup
