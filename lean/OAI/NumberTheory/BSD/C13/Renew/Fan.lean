module

public import OAI.NumberTheory.BSD.C12.Gram.Spec
public import OAI.NumberTheory.BSD.C13.Renew.Energy
public import OAI.NumberTheory.BSD.C13.Renew.Rays
public import OAI.NumberTheory.BSD.C12.Align
public import OAI.NumberTheory.BSD.C08.Ext.Extend
public import OAI.NumberTheory.BSD.C08.Induce.API

/-!
# Align to horizontal bank and vertical extensions

Obtain vertical extension per direction simultaneously with the horizontal
families, preserving precisely the oriented and mixed pair formulas
needed by `Rays` and `Supports.moment`. Turn this into a common bank once
we're in the arithmetic system with suitable probes.
-/

public section

open scoped Quaternion RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C13
open Mixed

variable {A A' : AC} [A.Tensor] [A'.Tensor] {G : PhaseGroup} {X : Case}
variable {pr : Set Nat.Primes} {V : PlaceEnv A pr} {V' : PlaceEnv A' pr}

/-- Chosen horizontal atoms together with vertical extensions, one available
per direction with all the mixed laws needed on that direction. The arithmetic
data are not needed to state this (or to obtain it from a Screen). -/
structure Fan (k : A'.KLin Kalg) (P : Probes X.E A'.N)
    (R : Rot V G) (R' : Rot V' G) (M : V.Map V') where
  atom (i : Axis) : BLex (widthChart X.E {i}) A'
  line (i : Axis) (ci : i.color = .E) (di : i.div = true) : (atom i).IsLine k
  norm (i : Axis) (ci : i.color = .E) (di : i.div = true) : (atom i).pair i.row i.row = 1
  pair (i j : Axis) (ci : i.color = .E) (di : i.div = true)
      (cj : j.color = .E) (dj : j.div = true) (ne : i ≠ j) :
    P.pair (atom i) (atom j) = if (label X i).1 = (label X j).1
      then qb (label X i).2 * star (qb (label X j).2)
      else 0
  mixed (dir : Fin X.a) :
    ∃ v : VerticalExt X.E (lam X) R R' M k,
      ∀ i : Axis, i.color = .E → i.div = true → lam X ≠ i → (label X i).1 = dir →
        v.Mixed (atom i) (fun z => ⟪z.mark, qb (tag X i)⟫)

variable {S T : ArithSys} {P : Probes X.E T.A.N} {e : S.Ext T}
    {R : Rot (S.goodEnv X.E) G} {R' : Rot (T.goodEnv X.E) G}
    [BLex.ScoreAPI] [RaysAPI] [InduceAPI] [R.Rich]

/-- Promote to a bank with oriented readings, upgrading the mixed laws to
full energy without changing any of the ambient data. -/
theorem Fan.energy (h : Fan T.k P R R' (e.plus.map X.E)) (hp : P.Good T.k.N) :
    ∃ F : Bank X T, Supports P F.toSeed ∧
      ∀ dir : Fin X.a, ∃ v : VerticalExt X.E (lam X) R R' (e.plus.map X.E) T.k,
        v.Energy F dir := by
  let f : Seed X T := {
    atom := h.atom
    atom_linear hi := (h.line _ (hi.1 (by simp)) (hi.2 (by simp))).linear
    atom_exact hi := (h.line _ (hi.1 (by simp)) (hi.2 (by simp))).exact }
  have hf := RaysAPI.supports (F := f) hp ⟨h.line, h.norm, h.pair⟩
  obtain ⟨F, hF⟩ := hf.bank
  refine ⟨F, hF.symm ▸ hf, fun dir => ?_⟩
  obtain ⟨v, hv⟩ := h.mixed dir
  refine ⟨v, ?_⟩
  intro d L hl x B K hg w hr W hw
  rw [hF]
  refine hf.moment L _ (v.linear x B K w hg) (v.exact x B K w hg) ?_ ?_
    (v.pair_self x B K w hg hr) ?_ hw.2
  · rwa [← (v.exact x B K w hg).rank_eval 0, v.rank_eval_zero x B K w hg]
  · exact ((x.good.induce x.full).bag hg).bag_rank w
  · intro i hi
    have ne : lam X ≠ i :=
      Finset.disjoint_iff_ne.mp L.parts_free.disj _ (Finset.mem_singleton_self _) i hi
    exact hv i (L.refs_uniform.1 hi) (L.refs_uniform.2 hi) ne
      (by rw [L.label_ref hi, hl]) x B K w hg hr

end OAI.NumberTheory.BSD.C13

namespace OAI.NumberTheory.BSD.Deck.Screen.Align
open C13 Mixed

variable {X : Case} {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I}
    {P : Probes X.E s.B.N}

variable [VerticalExtAPI]

/-- Choose horizontal atoms and obtain the requisite extensions in the *same*
screen, using the label condition to supply the mixed laws. -/
theorem fan (a : s.Align X.a P)
    {pr : Set Nat.Primes} {V : PlaceEnv D.A pr} {V' : PlaceEnv s.B pr}
    {R : Rot V G} {R' : Rot V' G} [R.Rich] [R'.Rich]
    {S : AC.Strong D.A s.B}
    (split : D.Split R) (setting : ReSetting R R' S s.tr) :
    Nonempty (Fan s.k P R R' setting.env) := by
  let f (i : Axis) : BLex (widthChart X.E {i}) s.B :=
    if h : i.color = .E ∧ i.div = true then
      (a.H i h.1 h.2 (label X i).1 (label X i).2).eval 1
    else 0
  have hf (i) (ci : i.color = .E) (di : i.div = true) :
      f i = (a.H i ci di (label X i).1 (label X i).2).eval 1 :=
    dite_eq_left ⟨ci, di⟩
  refine ⟨⟨f, ?_, ?_, ?_, ?_⟩⟩
  · intro i ci di
    rw [hf i ci di]
    exact a.h_line ..
  · intro i ci di
    rw [hf i ci di]
    exact a.h_score ..
  · intro i j ci di cj dj ne
    rw [hf i ci di, hf j cj dj]
    exact a.hh_pair _ _ _ _ _ _ _ _ _ _ ne
  · intro dir
    have c := lam_color X
    have d := lam_div X
    obtain ⟨v, hv⟩ := VerticalExtAPI.extend split setting (a.V _ c d dir)
      ⟨d, c, a.v_line _ c d dir, a.v_score _ c d dir, a.v_semi _ c d dir 1⟩
    refine ⟨v, ?_⟩
    intro i ci di ne hi
    rw [hf i ci di]
    apply hv i ne di ci _ (a.h_line ..)
    · exact Z.continuous_mark.inner continuous_const
    · intro z
      rw [a.vh_pair _ _ _ _ _ _ _ _ _ _ ne, ite_eq_left hi.symm]
      rfl

end OAI.NumberTheory.BSD.Deck.Screen.Align
