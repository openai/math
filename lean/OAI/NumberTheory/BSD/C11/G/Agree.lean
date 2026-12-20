module
public import OAI.NumberTheory.BSD.C11.G.Accord
public import OAI.NumberTheory.BSD.C11.F.Resolve.Defs
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Ultra
public import OAI.NumberTheory.BSD.C05.Energy.Rebase.Defs
import OAI.NumberTheory.BSD.Prob.Crop.Subquot

/-! # Comparing the full and the rebased limit degree

Rebasing here means restricting probes, possibly very singular.
Taking limit after rebasing may introduce new regular cuts. However
it doesn't change the degrees or interval calls on the old regular cuts.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.G
open HeckeWeil.AR Paints

section
variable {M : Type*} [RankLat M]

/-- E agrees with D on all the regular cuts of D, even for calls. -/
structure Agrees (D E : Degree M) : Prop where
  reg {x} : D.reg x → E.reg x
  d {x} : D.reg x → E.d x = D.d x
  calls {x y} : D.reg x → D.reg y → x ≤ y → ∀ s, E.callBetween x y s = D.callBetween x y s

variable {D E : Degree M} (h : Agrees D E)
include h

lemma Agrees.resolved {α : Type*} [MeasurableSpace α] {x : Label M α} {g : α → ℝ}
    (r : D.Resolved x g) : E.Resolved x g where
  integrable := r.integrable
  reg s := h.reg (r.reg s)
  d hs := (h.d (r.reg _)).trans (r.d hs)
  call t := (h.calls D.reg_bot D.reg_top bot_le t).trans (r.call t)

private lemma Agrees.crop {N : Type*} [RankLat N] {f : N → M} {b}
    {d e : Degree N} (hd : D.Crops f d b) (he : E.Crops f e b) : Agrees d e := by
  have reg {x} (hx : d.reg x) := he.reg_iff.mp (h.reg (hd.reg hx))
  refine ⟨reg, ?_, ?_⟩
  · intro x hx
    rw [he.d_eq (reg hx), h.d (hd.reg hx), h.d hd.reg_bot, hd.d_eq hx]
  · intro x y hx hy hxy t
    rw [he.callBetween (reg hx), h.calls (hd.reg hx) (hd.reg hy) (hd.mono hxy), hd.callBetween hx]

end

section
open ShaFiniteness Stage Obj Plane
variable {C : Stage} [C.Full] {W Y : C.Obj}

private lemma Level.crops {D : Degree W.Cut} {E : Degree Y.Cut}
    {F : Degree (W ×ₒ Y).Cut} {p : W.Subquot Y}
    (h : Level D E F p) :
    D.Crops p.pull E 0 where
  toFolio := p.pull_folio
  reg_iff := h.reg_pull _
  d_eq hx := by rw [h.d_pull hx, zero_mul, add_zero, add_sub_cancel_left]

lemma Accord.agrees {β : Set.Ioc (0 : ℝ) 1} {flip : Bool}
    {P : Present W Y} {D : PlaneDegree β W.Cut}
    (h : Accord flip P D) {S} (hS : 0 ≤ S)
    {old : Degree W.Cut} {y : Degree Y.Cut} {f : Degree (W ×ₒ Y).Cut}
    (a : Agrees old (D.pp S)) (l : Level old y f P.base) :
    Agrees y (h.target.pp S) := by
  rw [h.pp_target hS]
  exact a.crop l.crops (.restrict P.base.pull_folio h.bot h.top)

end

section
open Filter Topology MatrixDegree
open scoped Matrix

variable {β : Set.Ioc (0 : ℝ) 1}
variable {ι κ : Type} [Fintype ι] [Fintype κ] {A : Matrix ι κ ℝ}
variable {I : Type*} {u : Ultrafilter I}
variable {L : I → Type*} [∀ i, RankLat (L i)] {M : Type*} [RankLat M]
variable {R : RLim u 1 L M} {d : ∀ i, MatrixDegree (Paint.mono ι β) (L i)}
variable {D : MatrixDegree (Paint.mono ι β) M} {E : MatrixDegree (Paint.mono κ β) M}

private lemma upper
    (old : RankLimit R d D)
    (new : RankLimit R (fun i => (d i).rebase A) E)
    {x} (hx : D.reg x) (ex : E.reg x) :
    E.d x ≤ (D.rebase A).d x := by
  obtain ⟨a,ha⟩ := new.recover ex
  refine (Paint.mono κ β).le_iff_probe.mpr ?_
  intro i v
  have hp := (Paint.mono κ β).probe_nonneg i v
  rw [← E.d_view hp, ← (D.rebase A).d_view hp, view_rebase D A hp]
  by_contra! bad
  obtain ⟨r,hr,hr'⟩ := exists_between bad
  rw [← ha.lim] at hx hr
  have reg := ha.eventually_reg
  simp only [reg_rebase] at reg
  have lo := old.view_lt reg hx tendsto_const_nhds
    (.of_forall fun _ => monoPush_nonneg β A hp) hr
  have hi := ha.d_view tendsto_const_nhds (.of_forall fun _ => hp)
  simp only [view_rebase _ A hp] at hi
  exact hr'.not_ge (le_of_tendsto hi (lo.mono fun _ => le_of_lt))

private lemma rec_rebase
    (old : RankLimit R d D)
    (new : RankLimit R (fun i => (d i).rebase A) E)
    {a x} (ha : Rec R d D a x) :
    Rec R (fun i => (d i).rebase A) E a x ∧ E.d x = (D.rebase A).d x := by
  have reg : ∀ᶠ i in (u : Filter I), ((d i).rebase A).reg (a i) := by
    simp only [reg_rebase]
    exact ha.eventually_reg
  have lc : Continuous (monoPush β Aᵀ) := LinearMap.continuous_of_finiteDimensional _
  have lim : Tendsto (fun i => ((d i).rebase A).d (a i)) u (𝓝 ((D.rebase A).d x)) := by
    simp only [d_rebase]
    exact (lc.tendsto _).comp ha.d
  obtain ⟨ex,le⟩ := new.limit reg lim
  rw [ha.lim] at ex le
  have eq := (upper old new ha.reg ex).antisymm le
  exact ⟨⟨ha.lim, ex, reg, eq.symm ▸ lim⟩,eq⟩

/-- Rebase after limit vs. limit after rebase. -/
lemma agrees_rebase
    (old : IsLimit R d D)
    (new : IsLimit R (fun i => (d i).rebase A) E)
    {X} (hx : 0 ≤ X) :
    Agrees ((D.rebase A).view X) (E.view X) := by
  have rec' {a x} (ha : Rec R d D a x) := rec_rebase old.toRankLimit new.toRankLimit ha
  constructor
  · rw [reg_view, reg_rebase, reg_view]
    intro x h
    exact (rec' (old.recover h).choose_spec).1.reg
  · rw [reg_view, reg_rebase]
    intro x h
    rw [E.d_view hx, (D.rebase A).d_view hx, (rec' (old.recover h).choose_spec).2]
  · rw [reg_view, reg_rebase, (D.view_rebase A hx)]
    intro x y hr hs hxy t
    obtain ⟨a,ha⟩ := old.recover hr
    obtain ⟨b,hb,s⟩ := old.recover_between ha old.rec_top (.of_forall fun _ => le_top) hs hxy le_top
    have ab := s.mono fun _ => And.left
    have n := new.tendsto_callBetween (rec' ha).1 (rec' hb).1 ab
      tendsto_const_nhds (.of_forall fun _ => hx) (tendsto_const_nhds (x := t))
    simp only [view_rebase _ _ hx] at n
    exact tendsto_nhds_unique n (old.tendsto_callBetween ha hb ab tendsto_const_nhds
      (.of_forall fun _ => monoPush_nonneg β A hx) tendsto_const_nhds)

end
end OAI.NumberTheory.BSD.C11.G
