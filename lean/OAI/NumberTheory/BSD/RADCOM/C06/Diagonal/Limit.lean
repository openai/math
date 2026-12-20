module
public import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Freeze
public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic

/-!
# The frozen limit at admissible arrays

After freezing, we can go to the limit whenever the **collapsed**
width converges. This applies in particular to narrow strips and
to their shifts by cheap-wall degrees.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C06.Diagonal

open Filter Topology Sheet WallDom
local notation "R" => WallDom.rat

variable {g : Chart} {p : Finset ℕ} {X Y : Widths} {A H : HMat ℕ}

def fixed (A : HMat ℕ) : Widths := fun _ => A

theorem fixed_add (A H) : fixed (A + H) = fixed A + fixed H := rfl

namespace Chart

/-- Convergence after collapsing along the diagonal. -/
def Goes (g : Chart) (X : Widths) (A : HMat ℕ) : Prop :=
  Tendsto (fun i => (X i).pull g.fold) atTop (𝓝 A)

theorem Goes.add (h : g.Goes X A) (h' : g.Goes Y H) : g.Goes (X + Y) (A + H) := by
  simpa only [Goes, Pi.add_apply, HMat.add_pull] using Tendsto.add h h'

theorem Goes.neg (h : g.Goes X A) : g.Goes (-X) (-A) := by
  simpa only [Goes, Pi.neg_apply, HMat.neg_pull] using Tendsto.neg h

/-- Admissible widths for the limit frozen system. -/
structure Good (g : Chart) (p : Finset ℕ) (X : Widths) : Prop where
  ok (i) : (g.dom p).Valid (X i)
  converges : ∃ A, g.Goes X A

theorem Good.mono {p'} (h : g.Good p X) (hp : p ⊆ p') : g.Good p' X :=
  ⟨fun i => (h.ok i).mono (Finset.union_subset_union_right hp), h.converges⟩

theorem Good.add (h : g.Good p X) (h' : g.Good p Y) : g.Good p (X + Y) :=
  let ⟨_,e⟩ := h.converges
  let ⟨_,e'⟩ := h'.converges
  ⟨fun i => (h.ok i).add (h'.ok i), _, e.add e'⟩

theorem Good.neg (h : g.Good p X) : g.Good p (-X) :=
  let ⟨_,e⟩ := h.converges
  ⟨fun i => (h.ok i).neg, _, e.neg⟩

theorem Good.fixed (h : (g.dom p).Valid A) : g.Good p (fixed A) :=
  ⟨fun _ => h, A.pull g.fold, tendsto_const_nhds⟩

theorem Good.zero : g.Good p 0 := .fixed (valid_zero _ _)

private theorem eps_lim : Tendsto eps atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem Scope.strip_goes (hp : g.Scope p) (ha : (R p).Valid A) : g.Goes (g.strip A) A := by
  have := (eps_lim.smul (tendsto_const_nhds (x := (HMat.diagId g.l).pull g.fold))).add
    (tendsto_const_nhds (x := A))
  simpa only [Goes, strip, thin, HMat.add_pull, HMat.smul_pull,
    g.pull_fold (ha.mono hp.upper).on, zero_smul, zero_add] using this

theorem Scope.strip (hp : g.Scope p) (ha : (R p).Valid A) : g.Good p (g.strip A) :=
  ⟨g.strip_valid ha, _, hp.strip_goes ha⟩

theorem strip_add (g : Chart) (A H) : g.strip (A + H) = g.strip A + fixed H :=
  funext fun _ => (add_assoc ..).symm

theorem strip_left (g : Chart) (A H) : g.strip (H + A) = fixed H + g.strip A :=
  funext fun _ => add_left_comm _ H A

end Chart

theorem Leg.goes (a : Leg g) (t : ℚ) : g.Goes (a.degree t) 0 := by
  simpa only [Chart.Goes, a.degree_fold, mul_zero, zero_smul] using
    (Chart.eps_lim.const_mul (t : ℝ)).smul
      (tendsto_const_nhds (x := (QMat.unitRow a.k).sq))

theorem Leg.good (a : Leg g) (hp : g.Scope p) (t : ℚ) : g.Good p (a.degree t) := by
  refine ⟨fun i => ?_, _, a.goes t⟩
  rw [a.degree_apply]
  exact ((a.ray i).sq.mono (Finset.union_subset_union_right hp.lower)).smul
    ((RatReal.cast t).mul (eps_rat i))

variable {C : Sheet} [C.Length] {W : ℕ → WallRep C ℤ}

abbrev Limit [UPTheory] (U : Ultrafilter ℕ) (C : Sheet) [C.Length] :=
  UP U (fun _ => C)

namespace Batch

variable (B : Batch g p W) (U : Ultrafilter ℕ)

include B in
theorem strip_const (ha : (R p).Valid A) :
    Tendsto (fun i => ((W i).X (g.strip A i)).rk) U
      (𝓝 (B.c * ((B.b + A).restr p).detP)) := by
  simp only [fun i => B.strip_rank i ha]
  exact tendsto_const_nhds

include B in
theorem strip_fit (ha : (R p).Valid A) :
    UP.Fits U (fun i => (W i).X (g.strip A i)) :=
  .of_tendsto (B.strip_const U ha)

theorem tendsto [FreeUl U] (hx : g.Good p X) (e : g.Goes X A) :
    Tendsto (fun i => ((B.D i).X (X i)).rk) U (𝓝 (B.c * ((B.b + A).restr p).detP)) := by
  have hc : Continuous (fun X => B.c * ((B.b + X).restr p).detP) := by fun_prop
  simp only [fun i => B.rank i (hx.ok i)]
  exact ((hc.tendsto A).comp e).mono_left (FreeUl.le_atTop U)

theorem fits [FreeUl U] (hx : g.Good p X) :
    UP.Fits U (fun i => (B.D i).X (X i)) :=
  let ⟨_,e⟩ := hx.converges
  .of_tendsto (B.tendsto U hx e)

variable [UPTheory]

/-- Limit object at an admissible width array. -/
def obj (X : Widths) : (Limit U C).Ob :=
  UP.ob U (fun i => (B.D i).X (X i))

theorem rank_obj [FreeUl U] (hx : g.Good p X) (e : g.Goes X A) :
    (B.obj U X).rk = B.c * ((B.b + A).restr p).detP :=
  tendsto_nhds_unique (UP.ob_rk (B.fits U hx)) (B.tendsto U hx e)

/-- Limit freezing map at narrow widths. -/
def proj (A : HMat ℕ) : (Limit U C).Arr :=
  UP.arr U (fun i => B.q i (g.strip A i))

theorem proj_on (ha : (R p).Valid A) :
    B.proj U A :ₒ (narrow U g.l W).X A ⟶ B.obj U (g.strip A) :=
  UP.arr_on (.of_forall fun i => (B.frozen i).hom.on (g.strip_valid ha i))

omit [C.Length] [UPTheory] in
private theorem d_on (t : ∀ i, (W i).Typed (g.dom p))
    {w : Wall ℤ} (ha : (R p).Valid A) (hw : (R p).Step w) (i) :
    (W i).d w (g.strip A i) :ₒ (W i).X (g.strip A i) ⟶ (W i).X (g.strip (A + w.wt) i) := by
  rw [g.strip_add]
  exact (t i).on (g.strip_valid ha i) (hw.mono Finset.subset_union_right)

private theorem narrow_typed (t : ∀ i, (W i).Typed (g.dom p)) :
    (narrow U g.l W).Typed (R p) :=
  ⟨fun ha hw => UP.arr_on (.of_forall (d_on t ha hw))⟩

include B in
theorem typed : (narrow U g.l W).Typed (R p) :=
  narrow_typed U fun i => (B.std i).laws.typed

theorem frozen_typed : (narrow U g.l B.D).Typed (R p) :=
  narrow_typed U fun i => (B.frozen i).laws.typed

variable [FreeUl U]

omit [UPTheory] in
theorem fits_q (ha : (R p).Valid A) :
    UP.FitsArr U (fun i => B.q i (g.strip A i)) :=
  .of_on (B.strip_fit U ha) (B.fits U (B.scope.strip ha))
    (.of_forall fun i => (B.frozen i).hom.on (g.strip_valid ha i))

theorem proj_iso (ha : (R p).Valid A) : (B.proj U A).Iso := by
  have mono : (B.proj U A).Mono :=
    UP.arr_mono (B.fits_q U ha) (.of_forall fun i => (B.frozen i).mono ha)
  apply mono.iso_of_le
  rw [(B.proj_on U ha).src, (B.proj_on U ha).tgt,
    B.rank_obj U (B.scope.strip ha) (B.scope.strip_goes ha)]
  exact le_of_eq (tendsto_nhds_unique (B.strip_const U ha) (UP.ob_rk (B.strip_fit U ha)))

theorem iso : (narrow U g.l W).Iso (R p) (narrow U g.l B.D) (B.proj U) where
  on := B.proj_on U
  iso := B.proj_iso U
  comm {A w} ha hw := by
    have hs := ha.step hw

    have fw : UP.FitsArr U (fun i => (W i).d w (g.strip A i)) :=
      .of_on (B.strip_fit U ha) (B.strip_fit U hs) (.of_forall
        (d_on (fun i => (B.std i).laws.typed) ha hw))
    have fd : UP.FitsArr U (fun i => (B.D i).d w (g.strip A i)) :=
      .of_on (B.fits U (B.scope.strip ha)) (B.fits U (B.scope.strip hs)) (.of_forall
        (d_on (fun i => (B.frozen i).laws.typed) ha hw))
    refine (UP.arr_comp (B.fits_q U hs) fw).symm.trans ((UP.arr_congr
      (.of_forall fun i => ?_)).trans (UP.arr_comp fd (B.fits_q U ha)))
    rw [g.strip_add]
    exact (B.frozen i).hom.comm (g.strip_valid ha i) (hw.mono Finset.subset_union_right)

end Batch
end OAI.NumberTheory.BSD.RADCOM.C06.Diagonal
