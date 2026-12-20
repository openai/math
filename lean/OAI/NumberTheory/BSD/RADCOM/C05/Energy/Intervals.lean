module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Boundary
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Subdegree
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Defs
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Clamp
import OAI.NumberTheory.BSD.RADCOM.Pressure.Objective
import OAI.NumberTheory.BSD.RADCOM.C09.Relax.Transform
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Perturb
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.RankConeAPI
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side

/-!
# Interval calls at matrix energy limits

At a moving PSD test, the matrix limit scalarized at the limit test
may have fewer regular cuts than the scalar relaxation. On the
matrix-regular cuts the two agree by dominance. They have the same
calls by boundary flow, even after charging by finite flags regular
for the smaller degree. By clamp penalties, this call equality then
holds restricted to any regular interval. This proves interval call
convergence: we know it for the scalar relaxation by scalar
relaxation theory.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

open Energy
variable {B : Blocks} {v : Dims B}
variable {ι : Type*} {l : Filter ι} {u : Ultrafilter ι}
variable {L : ι → Type*} [∀ i, RankLat (L i)] {M : Type*} [RankLat M]
variable {d : ∀ i, Deg (L i) (Form v)} {D : Deg M (Form v)}
variable {e : ι → Euler v} {E : Euler v}

section compare

namespace Subdegree
variable {s t : Deg M ℝ}

lemma weak (h : s.Subdegree t) (hs : s.Law) (ht : t.Weak) : s.Weak where
  toLaw := hs
  usc := by
    intro x hx c hc
    have hu := ht.usc.mono (show {x | s.Reg x} ⊆ _ from fun _ => h.reg)
    filter_upwards [self_mem_nhdsWithin, hu x hx c ((h.eq hx).symm.trans_lt hc)] with y hy hlt
    exact (h.eq hy).trans_lt hlt
  bdd := ht.bdd.imp fun _ hc _ hx => (h.eq hx).trans_le (hc (h.reg hx))
  host := ⟨⊤, fun _ _ => le_top⟩

/-- Equal clamp-penalty calls imply equal interval calls. -/
lemma H_restrict_eq (h : s.Subdegree t)
    (hs : s.EBase) (ht : t.Weak)
    (eq : ∀ x, s.FinReg x → ∀ b : ℝ, 0 ≤ b → (s.charge x b).H = (t.charge x b).H)
    {x y} (hx : s.Reg x) (hy : s.Reg y) (le : x ≤ y) :
    (s.restrict (· ∈ Icc x y)).H = (t.restrict (· ∈ Icc x y)).H := by
  funext r
  have hq := eq _ (hs.finReg_clampFlag hx hy)
  refine eq_of_forall_le_iff (fun b => ?_)
  rw [(h.weak hs.toLaw ht).le_restrict_iff hx hy le, ht.le_restrict_iff (h.reg hx) (h.reg hy) le]
  exact forall_congr' fun _ => forall_congr' fun hb => by rw [hq _ hb]

lemma recover {C : RankCone l L M} {p : ∀ i, Deg (L i) ℝ} {xs x}
    (h : s.Subdegree t) (hx : Recover l C.Rep p s xs x) :
    Recover l C.Rep p t xs x :=
  ⟨hx.rep,h.reg hx.reg,hx.ev,h.eq hx.reg ▸ hx.lim⟩

end Subdegree
end compare

variable {C : RankCone u L M}
variable {xs ys : ∀ i, L i} {x y : M} {rs : ι → ℝ} {r : ℝ}

lemma ELimit.tendsto_H_restrict {p : ∀ i, Deg (L i) ℝ} {T : Deg M ℝ}
    (ht : ELimit C p T)
    (hx : Recover u C.Rep p T xs x) (hy : Recover u C.Rep p T ys y)
    (le : ∀ᶠ i in u, xs i ≤ ys i) (hr : Tendsto rs u (𝓝 r)) :
    Tendsto (fun i => ((p i).restrict (· ∈ Icc (xs i) (ys i))).H (rs i)) u
      (𝓝 ((T.restrict (· ∈ Icc x y)).H r)) := by
  have hl : Relaxed u ⊤ ⊤ C.Rep p T :=
    ⟨ht.relax,C.valCone,Eventually.of_forall (fun _ _ _ => le_top),_,hx.reg⟩
  exact (hl.restrict_Icc (ht.net.base.mono fun _ hi => hi.toLaw) hx hy le).tendsto_H hr

private lemma interval_of_restrict {p : ∀ i, Deg (L i) ℝ} {T : Deg M ℝ}
    (ht : Flow u p T)
    (hx : Recover u C.Rep p T xs x) (hy : Recover u C.Rep p T ys y)
    (le : ∀ᶠ i in u, xs i ≤ ys i) (hr : Tendsto rs u (𝓝 r))
    (hl : Tendsto (fun i => ((p i).restrict (· ∈ Icc (xs i) (ys i))).H (rs i)) u
      (𝓝 ((T.restrict (· ∈ Icc x y)).H r))) :
    Tendsto (fun i => ((p i).interval (xs i) (ys i)).H (rs i)) u
      (𝓝 ((T.interval x y).H r)) := by
  have hxy : x ≤ y := by rw [← hx.rep, ← hy.rep]; exact C.mono le
  have hs := C.tendsto_len' xs
  rw [hx.rep] at hs
  rw [ht.fin.feasible.H_interval_score hx.reg hxy]
  refine (hl.sub (hx.lim.sub (hr.mul hs))).congr' ?_
  filter_upwards [ht.net.fin, hx.ev, le] with i hi hx hxy
  exact (hi.feasible.H_interval_score hx hxy _).symm

lemma ELimit.tendsto_H_interval {p : ∀ i, Deg (L i) ℝ} {T : Deg M ℝ}
    (ht : ELimit C p T)
    (hx : Recover u C.Rep p T xs x) (hy : Recover u C.Rep p T ys y)
    (le : ∀ᶠ i in u, xs i ≤ ys i) (hr : Tendsto rs u (𝓝 r)) :
    Tendsto (fun i => ((p i).interval (xs i) (ys i)).H (rs i)) u
      (𝓝 ((T.interval x y).H r)) :=
  interval_of_restrict ht.flow hx hy le hr (ht.tendsto_H_restrict hx hy le hr)

namespace EILimit
variable (h : EILimit C d D e E)
include h

lemma recover_between
    (hx : VRecover u C.Rep d D xs x) (hy : VRecover u C.Rep d D ys y)
    {z} (hz : D.Reg z) (lo : x ≤ z) (hi : z ≤ y) :
    ∃ zs, VRecover u C.Rep d D zs z ∧ ∀ i, xs i ≤ ys i → zs i ∈ Icc (xs i) (ys i) := by
  have ht := h.testPD tendsto_const_nhds Form.pd_one
  obtain ⟨zs,hr,le⟩ := ht.relax.recover_between C.valCone.repLat
    (ht.net.base.mono fun _ hi => hi.toLaw)
    (hx.test tendsto_const_nhds) (hy.test tendsto_const_nhds) hz lo hi
  exact ⟨_,(h.recover_iff tendsto_const_nhds Form.pd_one).mp hr,le⟩

variable {J : Type*} [Fintype J]
variable {a : ι → Form v} {A : Form v}

section extension

variable (ha : Tendsto a u (𝓝 A)) (hn : ∀ᶠ i in u, 0 ≤ a i)
variable {T : Deg M ℝ} (ht : ELimit C (fun i => (d i).test (a i)) T)
include ha hn ht

lemma test_subdegree [FreeUl u] : (D.test A).Subdegree T :=
  ⟨fun hx => (h.test_regular ha hn ht.relax hx).1,
    fun hx => (h.test_regular ha hn ht.relax hx).2.symm⟩

variable {g : J → F M} {b : J → ℝ}

theorem test_H_charges_eq (hg : ∀ j, D.FinReg (g j)) (hb : 0 ≤ b) :
    ((D.test A).charges g b).H = (T.charges g b).H := by
  choose ff hf using fun j => h.flagRec (hg j)
  let f i j := ff j i
  have hs := h.side_flow (f := f) hf (ha.prodMk_nhds tendsto_const_nhds)
    (hn.mono fun _ hi => ⟨hi,hb⟩)
  have hl := ht.charges (f := f) (fun j => (hf j).rep) tendsto_const_nhds
    (Eventually.of_forall fun _ => hb)
  funext r
  exact tendsto_nhds_unique (hs.tendsto_H (tendsto_const_nhds (x := r)))
    (hl.flow.tendsto_H tendsto_const_nhds)

theorem test_H_restrict_charges_eq [FreeUl u]
    (hg : ∀ j, D.FinReg (g j)) (hb : 0 ≤ b)
    (hx : D.Reg x) (hy : D.Reg y) (le : x ≤ y) :
    (((D.test A).charges g b).restrict (· ∈ Icc x y)).H =
      ((T.charges g b).restrict (· ∈ Icc x y)).H := by
  refine ((h.test_subdegree ha hn ht).charges g b).H_restrict_eq
    ((h.base.test (ge_of_tendsto ha hn)).charges g hb)
    (ht.good.charges g hb).full.toGood.weak ?_ hx hy le
  intro z hz c hc
  rw [charge_eq_charges, charge_eq_charges, ← charges_sumElim, ← charges_sumElim]
  exact h.test_H_charges_eq ha hn ht (fun | .inl j => hg j | .inr _ => hz)
    (fun | .inl j => hb j | .inr _ => hc)

end extension

variable [FreeUl u]

lemma side_weak {g : J → F M} {z : Side v J} (hz : 0 ≤ z) :
    (D.side g z).Weak := by
  have ht := (h.net.test tendsto_const_nhds (Eventually.of_forall fun _ => hz.1)).limit C
  have hs := h.test_subdegree tendsto_const_nhds (Eventually.of_forall fun _ => hz.1) ht
  exact (hs.charges g z.2).weak (h.base.side g hz).toLaw
    (ht.good.charges g hz.2).full.toGood.weak

lemma test_weak (hA : 0 ≤ A) : (D.test A).Weak := by
  simpa only [side_test] using h.side_weak (g := fun _ : Unit => 0) (z := (A,0)) ⟨hA,le_rfl⟩

section

variable {f : ∀ i, J → F (L i)} {g : J → F M}
  {z : ι → Side v J} {Z : Side v J}
  (hf : ∀ j, FlagRec C d D (fun i => f i j) (g j))
  (hz : Tendsto z u (𝓝 Z)) (hn : ∀ᶠ i in u, 0 ≤ z i)
  (hx : VRecover u C.Rep d D xs x) (hy : VRecover u C.Rep d D ys y)
  (le : ∀ᶠ i in u, xs i ≤ ys i) (hr : Tendsto rs u (𝓝 r))
include hf hz hn hx hy le hr

theorem tendsto_H_side_restrict :
    Tendsto (fun i =>
      (((d i).side (f i) (z i)).restrict (· ∈ Icc (xs i) (ys i))).H (rs i)) u
      (𝓝 (((D.side g Z).restrict (· ∈ Icc x y)).H r)) := by
  have h₁ := hn.mono fun _ hi => hi.1
  have h₂ := hn.mono fun _ hi => hi.2
  have hxy : x ≤ y := by rw [← hx.rep,← hy.rep]; exact C.mono le
  have ht := (h.net.test hz.fst_nhds h₁).limit C
  have hl := ht.charges (fun j => (hf j).rep) hz.snd_nhds h₂
  have hs := (h.test_subdegree hz.fst_nhds h₁ ht).charges g Z.2
  have he := h.test_H_restrict_charges_eq hz.fst_nhds h₁ ht
    (fun j => (hf j).reg) (ge_of_tendsto hz.snd_nhds h₂) hx.reg hy.reg hxy
  rw [side, he]
  exact hl.tendsto_H_restrict (hs.recover (hx.side (fun j => (hf j).rep) hz))
    (hs.recover (hy.side (fun j => (hf j).rep) hz)) le hr

theorem tendsto_H_side_interval :
    Tendsto (fun i =>
      (((d i).side (f i) (z i)).interval (xs i) (ys i)).H (rs i)) u
      (𝓝 (((D.side g Z).interval x y).H r)) :=
  interval_of_restrict (h.side_flow hf hz hn)
    (hx.side (fun j => (hf j).rep) hz) (hy.side (fun j => (hf j).rep) hz)
    le hr (h.tendsto_H_side_restrict hf hz hn hx hy le hr)

end

variable (ha : Tendsto a u (𝓝 A)) (hn : ∀ᶠ i in u, 0 ≤ a i)
  (hx : VRecover u C.Rep d D xs x) (hy : VRecover u C.Rep d D ys y)
  (le : ∀ᶠ i in u, xs i ≤ ys i) (hr : Tendsto rs u (𝓝 r))
include ha hn hx hy le hr

theorem tendsto_H_restrict :
    Tendsto (fun i =>
      (((d i).test (a i)).restrict (· ∈ Icc (xs i) (ys i))).H (rs i)) u
      (𝓝 (((D.test A).restrict (· ∈ Icc x y)).H r)) := by
  simpa only [side_empty] using h.tendsto_H_side_restrict
    (f := 0) (g := fun _ : Empty => 0) (fun j => nomatch j)
    (ha.prodMk_nhds (tendsto_const_nhds (x := 0))) (hn.mono fun _ hi => ⟨hi,le_rfl⟩) hx hy le hr

theorem tendsto_H_interval :
    Tendsto (fun i => (((d i).test (a i)).interval (xs i) (ys i)).H (rs i)) u
      (𝓝 (((D.test A).interval x y).H r)) :=
  interval_of_restrict (h.test_flow ha hn) (hx.test ha) (hy.test ha) le hr
    (h.tendsto_H_restrict ha hn hx hy le hr)

end EILimit

end OAI.NumberTheory.BSD.RADCOM.Deg
