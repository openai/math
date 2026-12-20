module

public import OAI.NumberTheory.BSD.C06.Pair.SourceAPI
public import OAI.NumberTheory.BSD.C07.Rays.API
public import OAI.NumberTheory.BSD.C06.Ice.Pick
public import OAI.NumberTheory.BSD.C06.Pair.TrialLength
import OAI.NumberTheory.BSD.C06.Pair.Normalized
import OAI.NumberTheory.BSD.C07.Pair.Plus.Cap

/-!
The laws other than the ice inequality. Derive diagonal estimates, monotonicity
and real vanishing from diagonal evaluation, Euler theory and Rays.
-/

noncomputable section
open OAI.NumberTheory.RankCircuits.EC (Geo)
namespace OAI.NumberTheory.BSD.C06.Pair.Source
open ShaFiniteness HeckeWeil.AR C07 EP
open scoped HeckeWeil.AR.DualLen

variable [RFClosed] {S : ArithSys} {E : Geo} {c : Color} {ι : Type} [Fintype ι]
variable {δ s : ℚ}
variable (D : Source S E c ι) (A : Span c ι) (x : Single δ s)

public lemma cut_pair (f : Focus ι) :
    D.cut A x f.pair = (D.coupled A x).diags f.pick f.pick 0 (fun _ => x.l) (fun _ => x.e) := by
  rw [cut, Coupled.diags, Coupled.diags]
  exact f.iSup_pair fun i => (D.coupled A x).diag i i 0 x.l x.e

namespace Valid
variable {D} (hD : D.Valid) {a b : ι → ℚ} {M : Finset ι}
include hD

section
variable [CoupledCutsAPI]

public lemma display (r : Ready δ M a b) :
    (D.coupled A x).Display (s • a) ((x.r*s) • b)
      (D.cut A x M) (D.diags x a b M) := by
  have hf := D.fit_ready A x r
  refine (CoupledCutsAPI.cuts (hD.coupled A x) hf).diags
    (Subtype.val_injective (p := (· ∈ M))) Subtype.val_injective
    0 (l := fun _ => x.l) (e := fun _ => x.e)
    (fun _ => x.slope) (fun i => ?_)
  rw [← hf.crit]
  exact (D.e_lt_crit x r i.property).le

variable [EulerAPI]

private lemma diag_val (r : Ready δ M a b) :
    D.poly A x M (A.diag a b) = len (D.diags x a b M) / x.unit (Fintype.card ι) := by
  have hd := hD.display A x r
  rw [poly, normalize_eval, D.pulled A x,
    LexMod.Cut.dualEuler_eval hd.ambient.gen hd.good, hd.dlen, div_eq_inv_mul]
  rfl

public lemma diagLaw [BoardAPI] [DecidableEq ι] (M) : DiagLaw A δ M (D.poly A x M) where
  nonneg r := by
    apply normalize_nonneg
    rw [D.pulled A x]
    have hd := hD.display A x r
    exact LexMod.Cut.dualEuler_nonneg hd.ambient.gen hd.good
  low r := by rw [hD.diag_val A x r]; exact (hD.estimate_diags x r).1
  high r := by rw [hD.diag_val A x r]; exact (hD.estimate_diags x r).2

private lemma diff {N} (h : M ⊆ N) (r : Ready δ N a b) :
    (D.poly A x M - D.poly A x N).Nonneg (A.diag a b) := by
  rw [poly, poly, ← map_sub]
  apply normalize_nonneg
  rw [D.pulled A x]
  exact LexMod.Cut.dualEuler_anti
    (hD.display A x (r.mono h le_rfl le_rfl)).good
    (hD.display A x r).good (D.cut_mono A x h)

end

private lemma real [RaysAPI] (f : Focus ι) (z : ℤˣ) :
    (u (f.dir A.y (z : ℤ)) * u (f.dir A.z (z : ℤ))) • D.poly A x f.pair = 0 := by
  refine normalize_mixed_zero _ _ (f.dir_int_good A.y _).2 (f.dir_int_good A.z _).2 ?_
  rw [D.cut_pair]
  obtain ⟨K, hp⟩ := hD.packet
  have hv := RaysAPI.vanish (hD.coupled A x) hp hD.full
    (A.y.equiv ∘ f.pick) f.pick (A.y.equiv.injective.comp f.pick_injective)
    f.pick_injective 0 (fun _ => x.l) (fun _ => x.e) (fun _ => x.slope) z
  have e : (D.coupled A x).view.e ∘ (A.y.equiv ∘ f.pick) = f.pick := by
    funext b
    exact A.y.equiv.symm_apply_apply _
  rw [e] at hv
  exact hv

public lemma provesLaw [CoupledCutsAPI] [EulerAPI] [BoardAPI] [RaysAPI] : D.Law A x where
  display := hD.display A x
  diagLaw := hD.diagLaw A x
  diff h := hD.diff A x h
  real := hD.real A x

end Valid
end OAI.NumberTheory.BSD.C06.Pair.Source
