module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Rack.RackLaws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Legal

/-!
# Transport of surrounding gates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {L L' : Type}

variable {M M' : Osc p L}

namespace Panel
variable {G : Panel s p L}

lemma Legal.pull (h : G.Legal M) (f : L' → L) : (G.pull f).Legal (M.pull f) where
  src := h.src
  dst := h.dst
  grade := h.grade
  here _ _ _ _ := by rw [Osc.pull_here]; exact h.here _ _ _ _
  tame := h.tame.subset (by
    rintro i _ ⟨l, y, x, rfl⟩
    exact ⟨f l, y, x, rfl⟩)

lemma Legal.extend (h : G.Legal M) (hs : M.Sub M') (hm : M.Valid) (hm' : M'.Valid) :
    G.Legal M' :=
  ⟨h.src, h.dst, h.grade, fun _ _ _ _ => (h.here _ _ _ _).extend hs hm hm', h.tame⟩

lemma Legal.rename (h : G.Legal M) (hm : M.Valid) (e : Equiv.Perm Var) :
    (G.rename e).Legal (M.rename e) where
  src := h.src
  dst := h.dst
  grade := h.grade
  here _ _ _ _ := (h.here _ _ _ _).rename _ hm
  tame := (h.tame.rename e).subset (by
    rintro i _ ⟨l, y, x, rfl⟩
    exact ⟨_, ⟨l, y, x, rfl⟩, rfl⟩)

lemma Legal.rename_congr (h : G.Legal M) (hm : M.Valid)
    {e e' : Equiv.Perm Var} (he : Set.EqOn e e' M.dom) :
    G.rename e = G.rename e' := by
  apply congrArg (Panel.mk G.time G.src G.dst)
  funext l i y x
  exact ((h.here l i y x).dom hm).rename_congr he

variable (G)

lemma rename_refl : G.rename (.refl _) = G := by simp [rename]

lemma rename_trans (e e' : Equiv.Perm Var) :
    G.rename (e.trans e') = (G.rename e).rename e' := by
  simp [rename]

end Panel

namespace Rack
variable {R : Rack s p L}

lemma Legal.pull (h : R.Legal M) (f : L' → L) : (R.pull f).Legal (M.pull f) :=
  fun j => (h j).pull f

lemma Legal.extend (h : R.Legal M) (hs : M.Sub M') (hm : M.Valid) (hm' : M'.Valid) :
    R.Legal M' :=
  fun j => (h j).extend hs hm hm'

lemma Legal.rename (h : R.Legal M) (hm : M.Valid) (e : Equiv.Perm Var) :
    (R.rename e).Legal (M.rename e) :=
  fun j => (h j).rename hm e

lemma Legal.rename_congr (h : R.Legal M) (hm : M.Valid)
    {e e' : Equiv.Perm Var} (he : Set.EqOn e e' M.dom) :
    R.rename e = R.rename e' :=
  congrArg (Rack.mk _) (funext fun j => (h j).rename_congr hm he)

lemma Legal.dom (h : R.Legal M) (hm : M.Valid) (l i y x) :
    Uses (R.val l i y x) M.dom := by
  let := Fintype.ofFinite R.I
  rw [val, finprod_eq_prod_of_fintype]
  exact uses_prod fun j _ => ((h j).here _ _ _ _).dom hm

variable (R)

lemma rename_refl : R.rename (.refl _) = R :=
  congrArg (Rack.mk _) (funext fun j => (R.cell j).rename_refl)

lemma rename_trans (e e' : Equiv.Perm Var) :
    R.rename (e.trans e') = (R.rename e).rename e' :=
  congrArg (Rack.mk _) (funext fun j => (R.cell j).rename_trans e e')

lemma val_pull (f : L' → L) (l i y x) :
    (R.pull f).val l i y x = R.val (f l) i y x := rfl

lemma val_rename (e : Equiv.Perm Var) (l i y x) :
    (R.rename e).val l i y x = MvPolynomial.rename e (R.val l i y x) := by
  let := Fintype.ofFinite R.I
  change (∏ᶠ j : R.I, _) = MvPolynomial.rename e (∏ᶠ j : R.I, _)
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, map_prod]

end Rack

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator
