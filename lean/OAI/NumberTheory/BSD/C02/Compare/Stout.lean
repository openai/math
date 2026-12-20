module

public import OAI.NumberTheory.BSD.C02.Compare.Kit
public import OAI.NumberTheory.BSD.C02.Compare.Bench
public import OAI.NumberTheory.BSD.C02.Fiscal.Cash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rehearsal

open NumberField Filter
open RankCircuits (Arch)
open scoped Topology

abbrev Block (B : Bench) (A : Row Time) :=
  (t : Time) → Comb (𝓞 B.F) (A t)

variable {B : Bench} {A : Row Time}

def tilted (g : Block B A) (t : Time) (u : ℝ)
    (l : (g t).col → ℝ) : ℝ :=
  (∑ i, Real.exp (u * (g t).score i) * l i) /
    (∑ i, Real.exp (u * (g t).score i))

structure Stout (g : Block B A) (fee : ℝ) where
  mag : ℝ
  tally : ℝ → ℝ
  ell (σ : Arch B.F) (t : Time) : (g t).col → ℝ
  mag_nonneg : 0 ≤ mag
  scores : ∃ a : ℝ, ∀ t i, |(g t).score i| ≤ a
  bound (σ : Arch B.F) :
    ∀ᶠ t in timeF, ∀ i, |ell σ t i| ≤ mag * B.rate t
  qr (σ : Arch B.F) :
    ∀ᶠ n in divF, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in divF,
      Mill.QR (Mill.emb σ (g ⟨n,t⟩)) (ell σ ⟨n,t⟩) (ε * t)
  tends : Tendsto tally (𝓝[>] 0) (𝓝 fee)
  tilt (σ : Arch B.F) (u : ℝ) (hu : 0 < u) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ t in timeF, tilted g t u (ell σ t) ≤ u * (tally u + ε) * B.rate t

class StoutAPI : Prop where
  free (B : Bench) {A : Row Time} {m : Reed A} (hm : m.Neat) :
    ∃ p : Stout (B := B) (fun t => ((m t).map (Int.castRingHom _)).dual) 0,
      p.mag = 0 ∧ p.tally = 0
  graph {B : Bench} {A D : Row Time} {b α : ℝ} (hA : Slim A) (hD : Slim D)
      (C : (t : Time) → Matrix (D t) (A t) (𝓞 B.F))
      (hb : 0 ≤ b) (ha : 0 ≤ α)
      (ratio : ∀ᶠ t in timeF,
        (Fintype.card (A t) : ℝ) / ((Fintype.card (A t) : ℝ) + Fintype.card (D t)) ≤ α)
      (bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in timeF, ∀ σ : B.F →+* ℂ, ∀ i j,
        ‖σ (C t i j)‖ ≤ Real.exp ((b + ε) * B.rate t)) :
    Nonempty (Stout (B := B) (A := A + D)
      (fun t => (Comb.graph _ _ (C t)).dual) (b * α))
  prod {B : Bench} {A D : Row Time} {g : Block B A} {h : Block B D} {c d}
      (p : Stout g c) (q : Stout h d) :
    Nonempty (Stout (B := B) (A := A * D) (fun t => (g t).prod (h t)) (c + d))
  dilate {B : Bench} {A : Row Time} {g : Block B A} {c r} (hr : 0 < r)
      (p : Stout g c) :
    Nonempty (Stout (B := B) (fun t => (g t).dilate r) (r * c))

end OAI.NumberTheory.BSD.C02.Rehearsal
