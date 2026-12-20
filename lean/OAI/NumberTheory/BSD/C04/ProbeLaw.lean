module
public import OAI.NumberTheory.BSD.C04.ProbeCore
public import OAI.NumberTheory.BSD.C04.Canon.CA
public import OAI.NumberTheory.BSD.C04.AgeBound
public import OAI.NumberTheory.BSD.C04.B.Complete.Contact
public import OAI.NumberTheory.BSD.LogPrime
public import OAI.NumberTheory.ShaFiniteness.Green.World
public import OAI.NumberTheory.ShaFiniteness.Spec.Lifts

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter

namespace OAI.NumberTheory.BSD.C04

open C02

/-- Truncated simplex aperture, including infinite if the slope vanishes. -/
def apWidth (R s : ℝ) : ℝ := if s = 0 then R else min R s⁻¹

structure ProbeLaw (E : Geo) (C : ℝ) (b : GRW) {K : NF} (A : CA K) (z : Probes b A.L) :
    Prop where
  rank : total A.L = 1

  rep_len {B : Box} {c : Selector} {P : Fin b.g → Pt} (hm : B.m ≤ b.W) (hc : c.Ok K)
      (hP : ∀ i, P i ∈ Defined E K.field) :
      len ((z.rep B c P).cut ⊤) = B.m / (b.W * (c.deg : ℝ))

  rep_mono {B B' : Box} {c c' : Selector} {P : Fin b.g → Pt} (hB : B ≤ B') (hm : B'.m ≤ b.W)
      (hc : c.Ok K) (hc' : c'.Ok K) (hsub : c.colors hc ⊆ c'.colors hc')
      (hP : ∀ i, P i ∈ Defined E K.field) (s) :
      (z.rep B c P).cut s ≤ (z.rep B' c' P).cut s

  /-- Unused axes may change label. -/
  rep_congr {B : Box} {c : Selector} {P Q : Fin b.g → Pt} (hm : B.m ≤ b.W) (hc : c.Ok K)
      (hP : ∀ i, P i ∈ Defined E K.field) (hQ : ∀ i, Q i ∈ Defined E K.field)
      (s : LowerSet (Age (Fin b.g)))
      (hs : ∀ u (y y' : Fin b.g → ℝ), (∀ i, P i = Q i → y i = y' i) → (u, y) ∈ s → (u, y') ∈ s) :
      (z.rep B c P).cut s = (z.rep B c Q).cut s

  rep_indep {ι : Type} [Fintype ι] (B : ι → Box) (c : ι → Selector) (P : ι → Fin b.g → Pt)
      (hm : ∀ i, (B i).m ≤ b.W) (hc : ∀ i, (c i).Ok K)
      (hP : ∀ i j, P i j ∈ Defined E K.field)
      (hdis : Pairwise fun i j ↦ (B i).Apart (B j) ∨
        Disjoint ((c i).colors (hc i)) ((c j).colors (hc j)))
      (hsum : ∑ i, (B i).m / (b.W * ((c i).deg : ℝ)) ≤ 1) :
      iSupIndep (fun i ↦ (z.rep (B i) (c i) (P i)).cut ⊤)

  prefix_indep {B : Box} {c : Selector} (hm : B.m ≤ b.W) (hc : c.Ok K)
      {ι : Type} [Fintype ι] (P : ι → Fin b.g → Pt) (d : ι → ℝ) (j : Fin b.g)
      (hP : ∀ i j, P i j ∈ Defined E K.field)
      (hd : ∀ i, 0 ≤ d i) (hsum : ∑ i, d i ≤ b.R)
      (hinj : Function.Injective (fun i ↦ P i j)) :
      iSupIndep (fun i ↦ (z.rep B c (P i)).cut (Age.yPrefix j (d i)))

  shape_height {B : Box} {c : Selector} {P : Fin b.g → Pt} {s : Fin b.g → ℝ}
      (hm : B.m ≤ b.W) (hc : c.Ok K)
      (hP : ∀ i, P i ∈ Defined E K.field) (hs : ∀ i, 0 ≤ s i) :
      A.h (z.shape B c P s) ≤ ↑(len (z.shape B c P s) *
        ageBound E C b.W B.band B.h K.field (fun _ ↦ b.R) P (fun i ↦ apWidth b.R (s i)))

  cross {B : Box} {c : Selector} {P : Fin b.g → Pt} {s : Fin b.g → ℝ}
      (hm : B.m ≤ b.W) (hc : c.Ok K)
      (hP : ∀ i, P i ∈ Defined E K.field) (hs : ∀ i, 0 ≤ s i)
      {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ v : K.Pl in cofinite,
        let α := B.h * B.band.lower * logp v.1
        let g := (frobeniusAt v.2)⁻¹
        let Q := fun i ↦ E.auto (Spec.above g) (P i)
        dist (A.R v (dil α (z.shape B c P s)))
          (A.R v (dil α (z.shape (B.shift (logp v.1)) (c.act hc g) Q s))) ≤ α * ε

  change_pt {B : Box} {c : Selector} {P : Fin b.g → Pt} {s : Fin b.g → ℝ}
      (hm : B.m ≤ b.W) (hc : c.Ok K)
      (hP : ∀ i, P i ∈ Defined E K.field) (hs : ∀ i, 0 ≤ s i)
      (j : Fin b.g) (hsj : B.h ≤ (s j)⁻¹) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ v : K.Pl in cofinite, ∀ Q : Fin b.g → Pt, (∀ i, Q i ∈ Defined E K.field) →
        (∀ i, i ≠ j → P i = Q i) →
        0 < contact E (liftWorld (.fin v)) (Q j) (P j) →
        let α := (s j)⁻¹ * B.band.lower * contact E (liftWorld (.fin v)) (Q j) (P j)
        dist (A.R v (dil α (z.shape B c P s))) (A.R v (dil α (z.shape B c Q s))) ≤ α * ε

  digit_cap (p : Nat.Primes) : InCap 0 1 (z.digit p)
  digit_len (p : Nat.Primes) (s : ℝ) :
    len (cut (z.digit p) s) = min 1 (max 0 (1 - s))
  digit_compl (p : Nat.Primes) (s : ℝ) : ∃ U, IsCompl (cut (z.digit p) s) U
  digit_height (p : Nat.Primes) : A.h (z.digit p) = 0

  digit_compare (p : Nat.Primes) (hu : ∃ F : NF, F ≤ K ∧ Unram F.field p)
      (B : Box) (hB : B.h * logp p ≤ b.W) :
      ∃ f : ShaFiniteness.F A.L, InCap 0 1 f ∧ z.shape B .all 0 0 ≤ f ∧
        ∀ v : K.Pl, v.1 = p →
          A.R v (dil (b.W * B.band.lower) (z.digit p)) =
          A.R v (dil (b.W * B.band.lower) f)

end OAI.NumberTheory.BSD.C04
