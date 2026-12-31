module

public import OAI.NumberTheory.Langlands.FuelBand
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.AX
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic

/-! # The axial energy inequality -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

def CutTilt.receipt {L : Type*} (J : CutTilt L) (d : L → ℝ) : ℝ :=
  (J.map (fun a => (a.1:ℝ)*d a.2)).sum

namespace FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise

variable {L : Type*} [CompleteLattice L] [Ranked L]
variable {ι : Type} [Fintype ι]
variable {c : Chart L ι} {κ : Fin 2 → ℝ} {e : Form (Test ι)} {X Y : Test ι}

theorem AX.paid (h : AX c κ e) (hx : X ∈ tests ι) : Paid c.reg (c.d X) :=
  ⟨c.raw hx, h.finite _ hx⟩

private theorem reach (h : AX c κ e)
    {A B : Type} [Fintype A] [Fintype B] (x : Probes ι A) (y : Probes ι B)
    (hx : x.test = sym X) (hy : y.test = sym Y) (J : CutTilt L) (hj : J.Uses c.reg) :
    ∃ P, (c.packet κ e x y).Reach (fun a r => c.reg a ∧ x.Allowed y r) P ∧
      (∀ a, c.reg a → P.a a = c.d X a + J.bonus a) ∧
      (∀ a, c.reg a → P.b a = c.d Y a) ∧
      P.e = e X Y + J.receipt (c.d Y) := by
  induction J with
  | nil =>
    refine ⟨_, .refl, ?_, ?_, ?_⟩
    · intro a ha
      simp [Packet.a,Chart.packet,Probes.val,hx,c.deg_sym ha,Chart.d]
    · intro a ha
      simp [Packet.b,Chart.packet,Probes.val,hy,c.deg_sym ha,Chart.d]
    · simp only [Chart.packet,hx,hy,h.sym,CutTilt.receipt,List.map_nil,List.sum_nil,add_zero]
      rw [e.sym,h.sym,e.sym]
  | cons r J ih =>
    rw [CutTilt.uses_cons] at hj
    obtain ⟨P,hp,u,v,w⟩ := ih hj.2
    refine ⟨_, hp.one (x := r.2) ⟨hj.1,x.allowed_axial y r.1.coe_nonneg le_rfl⟩, ?_, ?_, ?_⟩
    · intro a ha
      specialize u a ha
      simp [Packet.a,Packet.one] at u ⊢
      rw [u]
      ring
    · intro a ha
      simpa [Packet.b,Packet.one] using v a ha
    · specialize v r.2 hj.1
      simp only [Packet.b] at v
      simp [Packet.one,w,Packet.dot,Lor.pair,Lor.Q_axial,v,CutTilt.receipt]
      ring

theorem AX.axial [CutOK L] (h : AX c κ e) (hx : X ∈ tests ι) (hy : Y ∈ tests ι)
    {J : CutTilt L} (hj : J.Uses c.reg) {t : ℝ} (ht : 0 < t) :
    billRaw c.reg (c.d X + J.bonus) + 2*t*(e X Y + J.receipt (c.d Y)) ≤
      billRaw c.reg (c.d (X + t • Y) + J.bonus) := by
  obtain ⟨x,ex⟩ := Probes.exists_eq hx
  obtain ⟨y,ey⟩ := Probes.exists_eq hy
  obtain ⟨P,hp,u,v,w⟩ := reach h x y ex ey J hj
  have r : P.Rect c.reg := by
    obtain ⟨_,_,a,g,p,rfl⟩ := hp.exists_charge
    exact h.rect x y a g (fun i => (p i).1) (fun i => (p i).2)
  have e1 : fuel c.reg P.a = fuel c.reg (c.d X + J.bonus) := fuel_congr c.reg_top u
  have e2 : fuel c.reg (P.a + t • P.b) = fuel c.reg (c.d (X + t • Y) + J.bonus) := by
    apply fuel_congr c.reg_top
    intro a ha
    simp [c.d_add,c.d_smul,u a ha,v a ha]
    ring
  rw [billRaw,billRaw, ← e1, ← e2, ← w]
  exact r t ht

end FundamentalCurve.Entangle
end OAI.NumberTheory.Langlands
