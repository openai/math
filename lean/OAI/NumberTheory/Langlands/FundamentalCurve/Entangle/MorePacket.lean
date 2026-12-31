module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.ChargeCost
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.ProbePad

/-! More operations on rectangle data. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal

section Scale

namespace Packet

variable {L α : Type*}

def scale (P : Packet L α) (s : ℝ) : Packet L α where
  m := s • P.m
  e := s^2 * P.e

lemma scale_a (P : Packet L α) (s) : (P.scale s).a = s • P.a := rfl
lemma scale_b (P : Packet L α) (s) : (P.scale s).b = s • P.b := rfl

variable [Fintype α] [Lattice L] [Ranked L]

lemma scale_one (P : Packet L α) (s : ℝ) (x) (p) :
    (P.one x p).scale s = (P.scale s).one x (s • p) := by
  apply Packet.ext
  · funext y
    simp [one,scale,smul_add,smul_comm s]
  · simp [one,scale,dot,Lor.Q_smul]; ring

lemma reach_scale {P : Packet L α} {s : ℝ} {A : L → Lor α → Prop}
    (hs : s ≠ 0) (hA : ∀ {x p}, A x p → A x (s⁻¹ • p))
    {R} (h : (P.scale s).Reach A R) :
    ∃ Q, P.Reach A Q ∧ Q.scale s = R := by
  induction h with
  | refl => exact ⟨P,.refl,rfl⟩
  | one _ hx ih =>
    obtain ⟨Q,hQ,rfl⟩ := ih
    exact ⟨_,hQ.one (hA hx), by rw [scale_one,smul_smul,mul_inv_cancel₀ hs,one_smul]⟩

end Packet

variable {ι I J : Type} [Fintype I] [Fintype J] {X : Probes ι I} {Y : Probes ι J}

lemma Probes.Allowed.smul {p} (h : X.Allowed Y p) {s : ℝ} (hs : 0 ≤ s) :
    X.Allowed Y (s • p) := by
  obtain ⟨hsupp,u,v,hu,hv,ha,hb,h⟩ := h
  refine ⟨?_, (s * u ·), (s * v ·),fun i => mul_nonneg hs (hu i),
    fun j => mul_nonneg hs (hv j),?_,?_,?_⟩
  · intro i j hij; simp [hsupp i j hij]
  · rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left ha hs
  · rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hb hs
  · intro i j
    simp only [Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
    linear_combination s^2 * (h i j)

lemma Chart.packet_scale {L : Type*} [CompleteLattice L] [Fintype ι]
    (c : Chart L ι) (κ e) (s : ℝ) :
    c.packet κ e (X.scale s) (Y.scale s) =
      (c.packet κ e X Y).scale (s^2) := by
  apply Packet.ext
  · funext x; exact X.scale_val Y s _ _
  · simp [packet,Packet.scale]
    ring

end Scale

namespace Packet

variable {L α : Type*} [CompleteLattice L] [Ranked L] [Fintype α]

/-- Energy inequality after additional charges on the first axis. -/
def Axial (P : Packet L α) (reg : L → Prop) : Prop :=
  ∀ {K : Type} [Fintype K] (u : K → L) (s : K → ℝ),
    (∀ i, reg (u i)) → (∀ i, 0 ≤ s i) → ∀ t : ℝ, 0 < t →
    (fuel reg (P.a + Chart.bill u s)).toReal + 2*t*(P.e + ∑ i, s i * P.b (u i)) ≤
      (fuel reg (P.a + Chart.bill u s + t • P.b)).toReal

lemma Reach.axial {P R : Packet L α} {reg : L → Prop}
    {A : L → Lor α → Prop} (h : P.Reach A R)
    (ha : ∀ x, reg x → ∀ s : ℝ, 0 ≤ s → A x (s,0,0))
    (hr : ∀ Q, P.Reach A Q → Q.Rect reg) :
    R.Axial reg := by
  intro K _ u s hu hs t ht
  let Q := R.charge u (fun i => (s i,0,0))
  have hQ : P.Reach A Q := h.charge fun i => ha _ (hu i) _ (hs i)
  have hQa : Q.a = R.a + Chart.bill u s := by
    funext x; simp [Q,Packet.charge,a,Prod.fst_sum,Chart.bill]
  have hQb : Q.b = R.b := by
    funext x; simp [Q,Packet.charge,b,Prod.snd_sum]
  have he : Q.e = R.e + ∑ i, s i * R.b (u i) := by
    simp [Q,Packet.charge,Lor.pair,b]
  simpa only [hQa,hQb,he] using hr Q hQ t ht

end Packet

lemma Chart.Rect.axial
    {L : Type*} [CompleteLattice L] [Ranked L]
    {ι I J : Type} [Fintype ι] [Fintype I] [Fintype J]
    {X : Probes ι I} {Y : Probes ι J} {c : Chart L ι} {κ e}
    (h : c.Rect κ e X Y) {R}
    (hr : (c.packet κ e X Y).Reach (fun x p => c.reg x ∧ X.Allowed Y p) R) :
    R.Axial c.reg :=
  hr.axial (fun _ hx _ hs => ⟨hx,X.allowed_axial Y hs le_rfl⟩)
    (fun _ => rect_iff_reach.mp h)
