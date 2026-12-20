module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.MiddleLaw
public import Mathlib.Analysis.Calculus.Deriv.Basic

public section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Sky
open Filter
open scoped Topology

variable {G : QGroup} {a : ℕ}

/-- Centered loss as probe width increases. -/
class LossLaw (S : Sky G a) : Prop extends MiddleLaw S where
  /-- Iterated centering. -/
  tendsto_center_add {ι α : Type} [Finite ι] (B : Edges ι Packet)
      {l : Filter α} {r A} {D : HMat ι} {f : α → HMat ι} {D'}
      (h : Centering a l r A 0 D) (hf : Tendsto f l (𝓝 D')) :
    Tendsto (fun n => S.center (B + A n) (f n)) l (𝓝 (S.center B (D' + D)))
  loss_nonneg {ι : Type} [Finite ι] (B : Edges ι Packet) (D) (x : QCol ι)
      {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ S.loss B D x t
  loss_mono_width {ι : Type} [Finite ι] (B : Edges ι Packet) (D) (x : QCol ι)
      {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    S.loss B D x s ≤ S.loss B D x t
  rate_nonneg {ι : Type} [Finite ι] (B : Edges ι Packet) (D) (x : QCol ι) :
    0 ≤ S.rate B D x
  loss_le_rate {ι : Type} [Finite ι] (B : Edges ι Packet) (D) (x : QCol ι)
      {t : ℝ} (ht : 0 ≤ t) :
    S.loss B D x t ≤ S.rate B D x
  tendsto_loss {ι : Type} [Finite ι] (B : Edges ι Packet) (D) (x : QCol ι) :
    Tendsto (S.loss B D x) atTop (𝓝 (S.rate B D x))
  rate_le_loss_add (b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ ∀ {ι : Type} [Fintype ι]
      (B : Edges ι Packet) (D) (x : QCol ι), (∑ i, ‖x i ()‖) ≤ b →
      S.rate B D x ≤
        S.loss B (D + η • HMat.diag (fun i => ‖x i ()‖)) x t +
        η * budget (widths a D)

export LossLaw (tendsto_center_add loss_nonneg loss_mono_width rate_nonneg
  loss_le_rate tendsto_loss rate_le_loss_add)

/-- First variation and its consequences. -/
class CenterLaw (S : Sky G a) : Prop extends LossLaw S where
  center_mono {ι : Type} [Finite ι] (B : Edges ι Packet)
      {D D' : HMat ι} (h : D ≤ D') :
    S.center B D ≤ S.center B D'
  loss_mono {ι : Type} [Finite ι] (B : Edges ι Packet)
      {D D' : HMat ι} (h : D ≤ D') (x : QCol ι) {t : ℝ} (ht : 0 ≤ t) :
    S.loss B D x t ≤ S.loss B D' x t
  rate_mono {ι : Type} [Finite ι] (B : Edges ι Packet)
      {D D' : HMat ι} (h : D ≤ D') (x : QCol ι) :
    S.rate B D x ≤ S.rate B D' x
  secant_cov {ι : Type} [Finite ι] (B : Edges ι Packet)
      (D : HMat ι) (x : QCol ι) {s : ℝ} (hs : 0 ≤ s) :
    S.center B (D + s • x.cov) - S.center B D ∈
      Set.Icc (s * S.rate B D x) (s * S.rate B (D + s • x.cov) x)
  deriv_center {ι : Type} [Finite ι] (B : Edges ι Packet)
      (D : HMat ι) (x : QCol ι) (t : ℝ) :
    HasDerivWithinAt (fun s => S.center B (D + s • x.cov))
      (S.rate B (D + t • x.cov) x) (Set.Iic t) t
  rate_le {ι : Type} [Finite ι] (B : Edges ι Packet) (D) (x : QCol ι) :
    S.rate B D x ≤ Real.exp 1 * a * ‖x‖ ^ 2 * budget (widths a D)
  center_sub_le {ι : Type} [Finite ι] (B : Edges ι Packet)
      {D D' : HMat ι} (h : D ≤ D') :
    S.center B D' - S.center B D ≤
      Real.exp 1 * a * (D'-D).tr * budget (widths a D')
  eventually_probeLoss_le {ι α : Type} [Finite ι] (B : Edges ι Packet)
      {l : Filter α} {r A k} {D : HMat ι} (x : QCol ι) {p : α → ι → Packet}
      (h : Centering a l r A k D)
      (hq : ∀ i, Tendsto (fun n => star (p n i).q) l (𝓝 (x i ())))
      (hδ : ∀ i, Tendsto (fun n => (p n i).δ) l (𝓝 0))
      {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ t, 0 ≤ t → S.probeLoss (B + A n) (k n) (p n) t ≤
      (S.center B (D + s • x.cov) - S.center B D) / s + ε

export CenterLaw (center_mono loss_mono rate_mono secant_cov deriv_center
  rate_le center_sub_le eventually_probeLoss_le)

/-- Centering and first variation from the raw volume laws. -/
class CenterService : Prop where
  proveCenter {G : QGroup} {a : ℕ} (S : Sky G a) [S.Laws] : S.CenterLaw

end OAI.NumberTheory.BSD.RADCOM.C09.Sky
