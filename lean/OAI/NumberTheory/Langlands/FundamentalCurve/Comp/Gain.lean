module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Stave
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Spark

/-! Earnings and vertical tape conclusion. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Toric
open scoped Ac

variable {B : Base} {L : ℝ} {G : Type} [Fintype G]
  [Nonempty G] [Excess B.R]

lemma Tuck.degree {S : SectorRay B G} [∀ i, (S.v i).canSpec.Good]
    {A T : B.R.Bundle} {f : Mor A.gen T.gen} {X : A.Cut} (u : Tuck S A T f)
    {k : ℝ} (g : S.Good) (hf : f.Monic) (hx : A.Rational X)
    (e : ∀ t, k < t → u.Earns X (-t)) :
    (A.d X).toReal + -k * rk X ≤ (T.d (f.push X)).toReal :=
  le_of_tendsto (Filter.Tendsto.add tendsto_const_nhds
      (Filter.Tendsto.mul_const _ (nhdsWithin_le_nhds (a := k) |> Filter.tendsto_id.mono_left).neg))
    (Filter.eventually_of_mem (self_mem_nhdsWithin (s := Set.Ioi k))
      (fun _ h => (e _ h).degree g hf hx))

variable [Full B.R] {Y : Yard B L} {s : Shirt Y G}

def Shirt.rate (s : Shirt Y G) (ℓ) := s.fare ℓ + 2 * logPrime s.ray.r

namespace Bobbin.Good
variable [ETape.DepthAPI]
  {ι : Type} [Fintype ι] {b : Bobbin s ι}
  (d : s.Valid) (h : b.Good)
include h d

omit [Nonempty G] [Excess B.R] in
lemma rise_iso (I w) : (h.rise I w).IsIso :=
  ⟨_,d.grow_erase _ _ _,d.erase_grow _ _ _⟩

variable [ETape.StructureAPI] [SectorTwist] [Grouping B.R]
  [∀ i, (s.ray.v i).canSpec.Good]

lemma price (I : Box L) {w} (n : 0 ≤ w) :
    -(b.fabric d I (b.base+w)).deg ≤ s.mass I * I.band.upper *
      (w + s.rate I.band.len * I.age) := by
  have i := h.rise_iso d I w
  have k := (h.ribbon d I w).degree d.ray i.monic (Bundle.rational_top _)
    (fun _ => (h.glow d w (Tax.tight I)).earns_top d.ray)
  rw [Mor.push_top,i.epic.range,Bundle.d_top,Bundle.d_top,EReal.toReal_coe,
    EReal.toReal_coe,Sb.rk_top] at k
  change _ + _ * rk (s.active I w) ≤ _ at k
  rw [d.rank I w] at k
  have p := d.price I n
  rw [(d.rational I w).d_eq,EReal.toReal_coe] at p
  change -(d.clean I w).deg ≤ _ at p
  unfold Shirt.loss at k
  unfold Shirt.rate
  linarith only [p,k]

lemma reed_laws {t} (spin : s.Spun b.core t) (pulse : Pulse s.split s.g) :
    (b.stave d t).Laws :=
  h.reed d spin pulse (fun ℓ => ⟨s.rate ℓ,fun I _ l n => l ▸ h.price d I n⟩)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Good
