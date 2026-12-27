module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hill.Hill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Transit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Braced
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Admit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.NoEscape

/-!
# Using the slope estimate on the local and folded models
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum.Call.Load

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Probe SharedCat Local Landing Basin Strict Reflex
open Tilt Parity Log P3.Raw Rec P3.Vol P3.Paired Nest
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

variable {p : Nat.Primes}

local notation "◯" => (some p.val)
local notation:max "♭₀" => Frac.functor ◯
local notation:max "♭" => CategoryTheory.Functor.map ♭₀
local notation:max "𝒬" => Frac.obj ◯
local notation:max "η" => Frac.ι ◯

section Fold

variable {P : Probe.{0}} [P.Saturated] (V : CochainComplex P.RAb ℤ)

local notation:max "cz" => tot.map (V.iCycles ·)
local notation:max "cq" => tot.map (V.homologyπ ·)

private lemma cycle (i) :
    ExactPair (cz i) (dt V i (i+1) rfl) := by
  have := (cb_ses (V := V) (i+1)).mono
  rw [← cb_eq, exactPair_comp_mono_iff]
  exact (cb_ses i).toExactPair

private def rolled : CochainComplex P.RAb (ZMod 2) :=
  CochainComplex.of (tot V.X) (fun i => dt V i _ rfl) (fun i => by
    rw [← cb_eq i, assoc, assoc, (cycle V (i+1)).zero, comp_zero, comp_zero])

private lemma rolled_d (i) :
    (rolled V).d i (i+1) = dt V i (i+1) rfl :=
  CochainComplex.of_d (tot V.X) (fun i => dt V i _ rfl) i

private lemma zig {C : Type*} [Category* C] [Abelian C] (S : ShortComplex C)
    {Z H : C} {i : Z ⟶ S.X₂} {b : S.X₁ ⟶ Z} {q : Z ⟶ H}
    (mono : Mono i) (epi : Epi q)
    (r : ExactPair i S.g) (l : ExactPair b q) (w : b ≫ i = S.f) :
    Nonempty (S.homology ≅ H) := by
  let b' : S.X₁ ⟶ Z := r.isKernel.lift (KernelFork.ofι _ S.zero)
  have k : ExactPair b' q := by
    convert l using 1
    rw [← cancel_mono i, w]
    exact Fork.IsLimit.lift_ι ..
  let d : S.LeftHomologyData := ⟨_, _, i, q, r.zero, r.isKernel, k.zero, k.isCokernel⟩
  exact ⟨d.homologyIso⟩

private lemma rolled_h (j) :
    Nonempty ((rolled V).homology j ≅ tot (V.homology ·) j) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by simp⟩
  let S := (rolled V).sc' i (i+1) (i+1+1)
  have z : ExactPair (cz (i+1)) S.g := by
    change ExactPair _ ((rolled V).d _ _)
    rw [rolled_d]
    exact cycle V _
  have c := cq_ses (V := V) (i+1)
  have := (cb_ses (V := V) i).epi
  have l := (exactPair_epi_comp_iff (cb V i)).mpr c.toExactPair
  have w : _ := zig S (cb_ses _).mono c.epi z l (by
    erw [assoc, cb_eq, ← rolled_d]
    rfl)
  exact w.map ((rolled V).homologyIsoSc' i (i+1) (i+1+1) (by simp) (by simp) ≪≫ ·)

open Adic

private lemma rolled_pc (pc : ∀ j, PCompact p (V.X j)) (s : Parity.Sums p (V.X ·)) (i) :
    PCompact p ((rolled V).X i) :=
  (s i).toTiny.pc (Separated.of_isLimit
    (limit.isLimit (Discrete.functor (fun n : Idx i => V.X n)))
    (fun j => (pc j.as).separated))

private lemma rolled_tf (tf : ∀ j, TF p (V.X j)) (i) :
    TF p ((rolled V).X i) := by
  change Mono (p.val • 𝟙 (tot V.X i))
  refine ⟨fun f g e => tot.ext fun n hn => ?_⟩
  have := (tf n).mono
  rw [← cancel_mono (p.val • 𝟙 _)]
  simpa using e =≫ tot.π V.X n hn

private lemma folded_bound (i)
    (h : Hill.Peak p (rolled V) i) :
    Hill.tors p (tot (V.homology ·) i) ≠ ⊤ := by
  obtain ⟨e⟩ := rolled_h V i
  exact (elen_iso (kernel.mapIso _ _ e ((♭₀).mapIso e)
    (Frac.ι_map ..))).symm.trans_ne h.sharp.tors

end Fold

open Adic

section

variable {P : Probe.{0}} [P.Saturated]
variable {J U : Lat P} (v : Verse J U)
    (f : (Lat.adicFunctor P p).obj U ≅ (Lat.adicFunctor P p).obj J)
variable {W : P.RAb} {V : CochainComplex P.RAb ℤ}
  {b : Frac.obj (some p.val) W ⟶ Frac.obj (some p.val) (V.homology 1)}
  (m : Peg V b (v.send (Lat.adicFunctor P p) f).reply)

local notation:max "G" => Lat.adicFunctor P p
local notation:max "door" => Aligned.door v f

private lemma folded (pc : ∀ j, PCompact p (V.X j)) (tf : ∀ j, TF p (V.X j))
    (φ : 𝒬 W ⟶ 𝒬 ((G).obj J)) [Mono φ]
    (tip : m.tip ≫ φ = (door 0).hom ≫ (G).map v.rest ≫ η _)
    (i) :
    Hill.tors p (tot (V.homology ·) i) ≠ ⊤ := by
  have both : ∀ i : ZMod 2, i=0 ∨ i=1 := by decide
  let s (j : ZMod 2) := m.tooth j ≫ (door j).hom
  have even : ExactPair (s 0) ((G).map v.rest) := by
    exact Aligned.pullTip v f m φ tip
  have odd : IsIso (s 1) := by
    have := m.odd.isIso
    unfold s
    infer_instance
  have jac : Mono ((G).map v.jac) := mono_of_mono_fac (show _ ≫ (G).map v.rest = 𝟙 _ by
    rw [← Functor.map_comp, v.jac_rest, (G).map_id])
  apply folded_bound
  refine Hill.peak (L := fun _ => v.B)
    (rolled_pc V pc m.terms) (rolled_tf V tf) v.δ
    (fun j => if j = 0 then 𝟙 _ - v.rest ≫ v.jac else 𝟙 _) ?_ s ?_ ?_ ?_ i
  · intro j
    split
    · rw [comp_sub, comp_id, sub_comp, id_comp, assoc, ← assoc v.jac, v.jac_rest,
        id_comp, sub_self, sub_zero]
    · rw [comp_id]
  · have mono (j) : Mono (s j) := by
      rcases both j with rfl|rfl
      · have := m.even.mono
        unfold s
        infer_instance
      · infer_instance
    exact mono
  · intro j
    rcases both j with rfl|rfl
    · erw [ite_eq_left rfl, Functor.map_sub, (G).map_id, sub_sub_cancel, Functor.map_comp]
      exact (exactPair_comp_mono_iff _).mpr even
    · erw [ite_eq_right (by decide), (G).map_id, sub_self]
      exact ⟨comp_zero, (ShortComplex.exact_iff_epi _ rfl).mpr
        (inferInstanceAs (Epi (s 1)))⟩
  · intro j
    rw [rolled_d]
    have d :
        (v.send G f).reply.complex.d j (j+1) ≫ (door (j+1)).hom = (door j).hom ≫ v.echoBack G f j := by
      exact Aligned.door_d v f j
    have l :
        ♭ (dt V j (j+1) rfl) ≫ s (j+1) = s j ≫ v.echoBack G f j := by
      unfold s
      rw [← assoc, m.comm, assoc, assoc, d]
    suffices s j ≫ (G).map (v.δ j) = s j ≫ v.echoBack G f j from this.trans l.symm
    rcases both j with rfl|rfl
    · erw [v.echo_even, comp_add, ← assoc _ ((G).map v.rest), even.zero, zero_comp, add_zero]
    · rw [v.echo_odd]

end

variable {B : Basin} {Y : Primary} {ι : Type} [Fintype ι] {Q : Quorum B Y ι}
variable {s : Soundings} {S : Finset Nat.Primes} {h : Q.Call s S} {k : h.Load}
variable {E : CochainComplex B.R.sat.RAb ℤ}
variable {α : Marking Y →
      (Frac.obj (some p.val) (Torch B.toContext p) ⟶ Frac.obj (some p.val) (E.homology 1))}
  {c : ℝ}
  (a : k.Junction α c)

local notation:max "G" => Lat.adicFunctor B.R.sat p

private lemma pos_peak (i : ℤ) : Hill.Peak p a.V i := by
  have t (j) := (k.localScore p j).isIso_ι
  let s (j) := ♭ (a.v.f j) ≫ inv (η ((k.score p).X j))
  have eq (j) : s j ≫ η _ = ♭ (a.v.f j) := by
    rw [← cancel_mono (inv (η ((k.score p).X j))), assoc, IsIso.hom_inv_id, comp_id]
  have high (j) (hj : 0 < j) : IsIso (s j) := by
    have := a.span j hj
    unfold s
    infer_instance
  have low (j) (hj : j ≤ 0) := (♭₀).map_isZero (a.positive j hj)
  have mono (j) : Mono (s j) := by
    rcases lt_or_ge 0 j with hj|hj
    · have := high j hj
      infer_instance
    · exact ⟨fun _ _ _ => (low j hj).eq_of_tgt ..⟩
  have exact_low (j) (hj : j ≤ 0) : ExactPair (s j) (𝟙 _) := by
    rw [(low j hj).eq_of_src (s j) 0]
    exact ⟨zero_comp, (ShortComplex.exact_iff_mono _ rfl).mpr
      (inferInstanceAs (Mono (𝟙 _)))⟩
  refine Hill.peak (L := fun j => (k.verse.s j).pt) a.pc a.tf
    (k.verse.x.blocks.d k.verse.s) (fun j => if 0 < j then 𝟙 _ else 0)
    (by intro j; split <;> simp) s mono ?_ ?_ i
  · intro j
    split
    · rename_i hj
      erw [(G).map_id, sub_self]
      have := high j hj
      exact ⟨comp_zero, (ShortComplex.exact_iff_epi _ rfl).mpr
        (inferInstanceAs (Epi (s j)))⟩
    · rename_i hj
      erw [(G).map_zero, sub_zero]
      exact exact_low j (not_lt.mp hj)
  · intro j
    suffices s j ≫ (k.score p).d j (j+1) = ♭ (a.V.d j _) ≫ s (j+1) by
      rw [score_d] at this
      exact this
    rw [← cancel_mono (η _), assoc, assoc _ (s (j+1)), eq, ← Frac.ι_map, ← assoc, eq,
      ← Functor.map_comp, ← Functor.map_comp, a.v.comm]

/-- Cohomology rank on the positive-degree global complex.
(The ambient `k.K` includes also a muted degree zero, retained in
the graph setup.) -/
def globalRate (k : h.Load) (i : ℤ) : ℝ :=
  if 0 < i then QForm.rank (k.K.homology i) else 0

/-- Slope before any fullness or rational cohomology hypothesis,
on a positive lattice computing the exit complex. -/
lemma Junction.slope (i : ℤ) : Hill.Sharp p a.V i (k.globalRate i) := by
  have h := pos_peak a i
  suffices pdim p (𝒬 (a.V.homology i)) = k.globalRate i by rw [← this]; exact h.sharp
  by_cases pos : 0 < i
  · rw [globalRate, ite_eq_left pos, ← QForm.pdim_adic p]
    have := a.quasi
    let e := ((♭₀).mapIso (asIso (homologyMap a.u i))).symm ≪≫
      (a.t.spans i pos).iso ≪≫ k.K.mapHomologyIso (QForm.realizeFunctor _ (.finite p)) i
    exact h.ban.pdim_iso e
  · rw [globalRate, ite_eq_right pos]
    exact h.ban.pdim_eq_zero.mpr ((♭₀).map_isZero
      ((a.V.exactAt_iff_isZero_homology _).mp (.of_isZero (a.positive i (not_lt.mp pos)))))

private lemma finite_series {P : Probe.{0}} [P.Saturated] {A : ℤ → P.RAb}
    (fin : ∀ i, Hill.tors p (tot A i) ≠ ⊤) :
    (∑' n, Hill.tors p (A n)) ≠ ⊤ := by
  rw [← ENNReal.tsum_fiberwise _ (fun n : ℤ ↦ (n : ZMod 2)), tsum_fintype]
  exact ENNReal.sum_ne_top.mpr (fun i _ => ne_top_of_le_ne_top (fin i) price_lower)

lemma Junction.fold_budget : (∑' n, Hill.tors p (a.V.homology n)) ≠ ⊤ := by
  have : IsIso (♭ (comb Q p)) := by
    exact comb_span Q p
  have : IsIso (♭ (comb Q p ≫ (Q.pitch p).hom)) := by
    rw [Functor.map_comp]; infer_instance
  exact finite_series (folded k.verse (Q.pitch p) a.peg a.pc a.tf _ a.tip)

include a in
/-- With stabilization and rational bounds, promote to the full grade.
Thus one has in particular admissibility on parity totals, as used
in orientation. -/
lemma Junction.promote
    (moor : ∀ i, Moored p (E.homology i))
    (tail : ∀ᶠ i in Filter.cofinite, IsZero (𝒬 (E.homology i))) :
    Grade p (E.homology ·) := by
  have := a.quasi
  let e (i) := asIso (homologyMap a.u i)
  refine ⟨(fun i => Braced.iso ?_ (e i).symm), tail, ?_⟩
  · exact Admit.braced a.tf (fun j => (a.pc j).complete)
      (fun j n => (a.slope j).finite n) (fun j => (moor j).iso (e j)) i
  · exact (tsum_congr (fun i => elen_iso (kernel.mapIso _ _ (e i) ((♭₀).mapIso (e i))
      (Frac.ι_map ..)))).trans_ne a.fold_budget

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum.Call.Load
