module
public import OAI.NumberTheory.BSD.RADCOM.C13.Coordinates
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.RF
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Test
public import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Defs
public import OAI.NumberTheory.BSD.RADCOM.Mix.Packet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

namespace Translation
open Mix Cones Filter Topology

structure Bank (W : Coh) (E : Curve) where
  R : W.C.RF
  σ : ℕ → W.RFPacket E

variable {W : Coh} {T : Tower} {E : Curve} {a d : ℕ}

structure Bank.Vertical [W.Zonal] (b : Bank W E) (Ps : GoodSet) (d : ℕ) (w : ℚ) : Prop where
  rf : b.R.IsRF Ps
  mult : b.R.ρ = (w : ℝ) ^ d
  packets : b.R.IsRFPacketFam Ps (Y d) (fun _ => w) b.σ
  reg {j : ℕ} : j ∈ Y d → b.R.RFPacketReg (b.σ j)
  cheap {j : ℕ} : j ∈ Y d → ∀ (B : Box) (g : E.dyadic) (u : ℝ),
    Tendsto (fun t =>
      let D := B.translate t
      W.qdeg (b.R.S D D.mass) (b.σ j D D.mass g u)) atBot (𝓝 0)

def shape (p : Fin d → Post a) (w A : ℚ) : Shape where
  Y := Y d
  Z := (frames p).mark
  a _ := w
  c _ := A

def Bank.loom (b : Bank W T.E) (M : Mix T W a)
    (p : Fin d → Post a) (t : Fin d → ℚ) (A : ℚ) : Loom W T.E.dyadic where
  R := b.R
  packY := b.σ
  Z := M.obj (frames p) (rays p t A)
  packZ := M.hpacket (frames p) (rays p t A)

/-- Upper bound per ambient rank. -/
structure CostLE (X : W.C.Ob) (U : W.G.Cut) (F : ℝ) : Prop where
  reg : W.Reg X U
  le : W.qdeg X U ≤ F * W.r X

/-- Hypothesis on literal horizontal tests. -/
def Budget (M : Mix T W a) (Z : Finset ℕ) (A : ℚ) (S : W.C.Ob)
    {ι : Type*} (s : Finset ι) (τ : ι → ℕ → T.E.dyadic) (K : ι → W.G.Cut)
    (r F : ℝ) : Prop :=
  ∀ A' ∈ Set.Icc A (2*A), ∀ e ∈ Set.Icc 0 r,
    let Q := A' • HMat.diagId Z
    let X := M.obj ⟨Z,∅⟩ Q
    CostLE (X * S)
      ((W.η.ob X).horizontalTest (M.hpacket ⟨Z,∅⟩ Q) Z (W.η.ob S) s τ K e) F

/-- Joint assertions at positive widths `w A`. -/
structure Joint [W.Zonal] (M : Mix T W a) (Ps : GoodSet) (C : ℝ)
    (l : Loom W T.E.dyadic) (p : Fin d → Post a) (w A : ℚ) : Prop where
  law (τ) : l.Law Ps (shape p w A) (.offset (Y d) (mate p) τ)
  unary : d = 1 → w = 1 → ∀ {B : Box}, 0 < B.h → B.h ≤ B.ell → B.nuLo = A →
    ∃ e ∈ Set.Ioo (0.001 * (A : ℝ)) (0.001000001 * (A : ℝ)),
      CostLE (l.obj B B.mass)
        ((l.net B B.mass).cone B (.same (Y d) (mate p)) (.const (Y d) e (2 * (A : ℝ))))
        (C * A)
  amplified {B : Box} {S : W.C.Ob} {ι : Type}
      {s : Finset ι} {τ : ι → ℕ → T.E.dyadic} {K : ι → W.G.Cut} {r F L : ℝ} {N : ℕ} :
    0 < B.h → B.nuHi ≤ L → W.Neutral S → 0 < W.r S → (∀ i ∈ s, W.Reg S (K i)) →
    0 < r → r ≤ (A : ℝ) / 100 → 0 ≤ F →
    Budget M (frames p).mark A S s τ K r F →
    10^10 * (d : ℝ)^3 * A ≤ 2^N * r →
    10^8 * (d : ℝ)^2 * A / B.nuLo ≤ w →
    ∃ e ∈ Set.Ioo (r/2) r,
      CostLE (l.obj B B.mass * S)
        (l.pairedTest B B.mass (Y d) (mate p) (W.η.ob S) s τ K e L)
        (C * (F + (B.nuLo * B.h / B.ell + r) * ((N : ℝ) + 1)^2))

theorem Joint.law_same [W.Zonal] {M : Mix T W a} {Ps : GoodSet} {C : ℝ}
    {l : Loom W T.E.dyadic} {p : Fin d → Post a} {w A : ℚ}
    (h : Joint M Ps C l p w A) :
    l.Law Ps (shape p w A) (.same (Y d) (mate p)) := by
  simpa only [Pairing.offset_zero] using h.law 0

/-- Specifications of a bank. -/
structure Bank.Output [W.Zonal] (b : Bank W T.E) (M : Mix T W a)
    (Ps : GoodSet) (C : ℝ) (i : Fin a) (w : ℚ) (t : Fin d → ℚ) : Prop
    extends b.Vertical Ps d w where
  joint {p : Fin d → Post a} : PostsOK p i → ∀ {A : ℚ}, 0 < A →
    Joint M Ps C (b.loom M p t A) p w A

/-- Existence at fixed big-O constant. -/
def At [W.Zonal] (M : Mix T W a) (Ps : GoodSet) (C : ℝ) : Prop :=
  ∀ (i : Fin a) {d : ℕ}, 0 < d → ∀ {w : ℚ}, 0 < w → ∀ (t : Fin d → ℚ),
    ∃ b : Bank W T.E, b.Output M Ps C i w t

end Translation

namespace Mix

variable {W : Coh} {T : Tower} {a : ℕ} [W.Zonal]

class Translates (M : Mix T W a) (Ps : GoodSet) : Prop where
  exists_at : ∃ C, 1 ≤ C ∧ Translation.At M Ps C

theorem translation (M : Mix T W a) (Ps : GoodSet) [M.Translates Ps] :
    ∃ C, 1 ≤ C ∧ Translation.At M Ps C := Translates.exists_at

end Mix

end OAI.NumberTheory.BSD.RADCOM
