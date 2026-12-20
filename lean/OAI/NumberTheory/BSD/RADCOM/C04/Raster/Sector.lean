module
public import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Diagram
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Local
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Period
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.DeltaAPI

/-!
# Residual reduction averages

At every sector the readout shifts reduced intersection lengths
by just duration times length of the stem. Thus disjointness and
inclusion pass from component reductions.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

open Filter OAI.NumberTheory.HeckeWeil.AR Jet FA First
open OAI.NumberTheory.RankCircuits Topology

variable {F : NF} {p : Nat.Primes} {z : ℝ}

/-- Place at fixed prime. -/
abbrev PrimeEmb (K : NF) (p : Nat.Primes) := Emb K (some p)

abbrev atEmb {K : NF} (σ : PrimeEmb K p) : FinPlace K := ⟨p, σ⟩

/-- Sector condition. -/
abbrev Above {K : NF} (σ : PrimeEmb K p) (v : Sector F (some p)) :=
  (absOf (atEmb σ)).restr F = v


variable [AngleAPI.{1,0}]

private lemma delta_eq {K : NF} {ν : FinPlace K → ℝ} (A : Arith.{1} ν)
    (hK : F ≤ K) (v : Sector F (some p)) (u w : A.L) {d}
    (hh : ∀ σ : PrimeEmb K p, Above σ v →
      len (A.red (atEmb σ) z u ⊓ A.red (atEmb σ) z w) = d) :
    A.delta p F v z u w = d := by
  refine Eq.trans (Finset.expect_congr rfl ?_) (Finset.expect_const (v.fiber_nonempty hK) _)
  rintro ⟨p', σ⟩ hσ
  have e : p' = p := (Tape.mem_over K _).mp (v.fiber_subset K hσ)
  subst p'
  have he := (v.mem_fiber hK σ).mp hσ
  rw [AV.down_eq] at he
  exact hh σ he

namespace Hatch
variable {s : Study} {x : TI} (h : Hatch s x)

abbrev ar (i) := (h.page i).A (s.p.w x)

/-- Reduction in a residual component. -/
abbrev red {i : s.Ω} (σ : PrimeEmb (s.tape i).big p) :=
  (h.ar i).red (atEmb σ)

variable [GeometryAPI] [ProjectionAPI] (v : Sector F (some p))

private lemma read_delta (hz : 0 < z) (f g : h.Batch) {b : s.Ω → ℝ} {d : ℝ}
    (hb : Tendsto b s.U (𝓝 d))
    (he : ∀ᶠ i in s.U, ∀ σ, Above σ v → len (h.red σ z (f i) ⊓ h.red σ z (g i)) = b i) :
    (s.arena x).δ p F v z (h.take f) (h.take g) = z * len (s.stem x) + d := by
  change s.X.delta .. = _
  rw [take, take, h.delta_comap v hz.le, h.ker]
  refine congrArg (_ + ·) (tendsto_nhds_unique
    (h.Y.cone.tendsto_delta_arith' (A := h.ar) v (s.broad F) hz.le f g) (hb.congr' ?_))
  filter_upwards [s.broad F, he] with i hi hi'
  exact (delta_eq (h.ar i) hi v (f i) (g i) hi').symm

lemma incident (hz : 0 < z) (f g : h.Batch)
    (he : ∀ᶠ i in s.U, ∀ σ, Above σ v → h.red σ z (g i) ≤ h.red σ z (f i)) :
    (s.arena x).δ p F v z (h.take f) (h.take g) = z * len (h.take g) := by
  rw [h.len_take, mul_add]
  apply h.read_delta v hz f g ((h.Y.cone.tendsto_len' g).const_mul z)
  filter_upwards [he] with i hi
  intro σ hσ
  rw [inf_eq_right.mpr (hi σ hσ)]
  exact (h.ar i).len_red _ _ hz.le

lemma apart (f g : h.Batch)
    (he : ∀ z, 0 < z → ∀ᶠ i in s.U, ∀ σ : PrimeEmb _ p,
      Disjoint (h.red σ z (f i)) (h.red σ z (g i))) :
    (s.arena x).Apart v (h.take f) (h.take g) := by
  intro z hz
  refine (h.read_delta v hz f g tendsto_const_nhds ?_).trans (add_zero _)
  filter_upwards [he z hz] with i hi
  intro σ _
  rw [(hi σ).eq_bot, len_bot]

lemma free {ι : Type*} [Finite ι] (f : ι → h.Batch)
    (he : ∀ j z, 0 < z → ∀ᶠ i in s.U, ∀ σ : PrimeEmb _ p,
      Disjoint (h.red σ z (f j i)) (h.red σ z (⨆ l, ⨆ (_ : l ≠ j), f l i))) :
    (s.arena x).Free v (fun j => h.take (f j)) := by
  intro j
  rw [iSup_subtype', show (s.arena x).base = s.stem x from rfl, ← h.take_iSup]
  apply h.apart
  intro z hz
  filter_upwards [he j z hz] with i hi
  intro σ
  simpa only [iSup_subtype'] using hi σ

end Hatch

end OAI.NumberTheory.BSD.RADCOM.C04.Raster
