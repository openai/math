module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Sign
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Bench
public import OAI.NumberTheory.Langlands.Law.Join
public import OAI.NumberTheory.Langlands.Law.Calc
public import OAI.NumberTheory.Langlands.LawEnvelope
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.InkCompact
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Admits.AdmitsClub
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Reduction to ink movement and generic simulation

Three arenas for word coefficients:
* `B`, measured shape coefficients, with `A`-admissible action.
* `G`, for despecialization output (rational generic).
* `K`, for final realization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open CategoryTheory.Langlands

open scoped Ac
open Law

variable {N I L B A G K : Ac.{0}} [Tensor N] [Tensor I] [Tensor L]
    [Tensor A] [Abel A] [Measured A]
    [Tensor B] [Abel B] [Measured B]
    [Tensor G] [Abel G] [Measured G]
    [Tensor K] [Abel K] [Measured K]
    {i : TFun N I} {l : TFun N L}

/-- Movement of Ink solutions from an admissible bench to approximate
Ink solutions in `G`. -/
def Movement (j : TFun A B) (b : Arena i l B) (g : Arena i l G) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (c : κ → Sign i l ι)
    (P : Bench B), Admits j P → ∀ {X : P.H}, len _ X = 1 →
    ∀ x : ι → Mor X X, (∀ t, ((c t).ink b).Holds P.S.toBiAF x) →
    ∀ ε : ℝ, 0 < ε →
      ∃ (Y : G) (_ : len _ Y = 1) (y : ι → Mor Y Y),
        ∀ t, ((c t).ink g).Near (tensorBi G) y ε

/-- Probe responses in G are feasible in K. -/
def Simulation (g : Arena i l G) (k : Arena i l K) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (q : κ → Probe i l ι) (p : Fmt G ι),
    k.Feasible q (g.response q (tensorBi G) p)

/-- Probe responses in admissible benches are feasible in K. Here the
requests may restrict to square, unit mass, unlike `Simulation`. -/
def Solver (j : TFun A B) (b : Arena i l B) (k : Arena i l K) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (q : κ → Probe i l ι)
    (P : Bench B), Admits j P → ∀ {X : P.H}, len _ X = 1 →
    ∀ x : ι → Mor X X, k.Feasible q (b.response q P.S.toBiAF ⟨X,X,x⟩)

theorem Reply.Close.trans {κ : Type} {u v w : Reply κ} {ε δ : ℝ}
    (h : u.Close v ε) (k : v.Close w δ) : u.Close w (ε+δ) :=
  ⟨(abs_sub_le ..).trans_lt (add_lt_add h.1 k.1),
    (abs_sub_le ..).trans_lt (add_lt_add h.2.1 k.2.1),
    fun t => (abs_sub_le ..).trans_lt (add_lt_add (h.2.2 t) (k.2.2 t))⟩

theorem Simulation.feasible {g : Arena i l G} {k : Arena i l K} (h : Simulation g k)
    {ι κ : Type} [Fintype ι] [Fintype κ] {q : κ → Probe i l ι} {v : Reply κ}
    (hv : g.Feasible q v) : k.Feasible q v := by
  intro ε hε
  obtain ⟨p,hp⟩ := hv (ε/2) (half_pos hε)
  obtain ⟨p',hp'⟩ := h q p (ε/2) (half_pos hε)
  exact ⟨p',by simpa using hp'.trans hp⟩

variable [Abel N] [Measured N] [TensorMeasured N] [TensorMeasured A]
    [TensorMeasured B] [TensorMeasured G] [InkAPI] [Calc] [EnvelopeAPI]

theorem solver {j : TFun A B} {b : Arena i l B} {g : Arena i l G} {k : Arena i l K}
    (hj : j.ArrowCofinal) (join : JoinPrinciple A)
    (hb : b.wire.toAF.Scales 1) (hg : g.wire.toAF.Scales 1)
    (strong : Transverse.Strong (len N))
    (move : Movement j b g) (sim : Simulation g k) : Solver j b k := by
  intro ι κ _ _ q P hP X hx x
  let r := (b.response q P.S.toBiAF ⟨X,X,x⟩).rank
  have hu (t) : r t ≤ len N (q t).Y :=
    ((len _).rk_le_src _).trans (by
      change len _ (P.S X (b.wire (q t).Y)) ≤ _
      rw [P.meas.len_mul,hx,one_mul,hb.len_eq])
  obtain ⟨s,set,press⟩ := InkAPI.stamps strong _ r (fun _ => Length.rk_nonneg _ _) hu
  let c t := (q t).stamp (s t) t
  obtain ⟨Q,hQ,X',hx',x',holds⟩ := compact_ink hj (fun t => (c t).ink b) (by
    intro δ hδ
    obtain ⟨Q,hQ,u,z,-,hz⟩ := press b.wire hb (fun t => (q t).coeff b)
      (Admits.club hj join) hP x (fun _ => by rw [hx,one_mul,Probe.eval_coeff]; rfl) δ hδ
    exact ⟨Q,hQ,u X,(u.scales.len_eq X).trans hx,z,fun t => by
      unfold c; rw [Probe.ink_stamp]; exact hz t⟩)
  apply sim.feasible
  intro ε hε
  obtain ⟨Y,hy,y,near⟩ := move c Q hQ hx' x' holds (ε/2) (half_pos hε)
  have size : |len _ Y - len _ X| < ε := by simpa [hx,hy]
  refine ⟨⟨Y,Y,(fun a => y (.inl a))⟩,size,size,?_⟩
  intro t
  have hr := InkAPI.read (set t) hg (ActionA.regular_isMeasured G) ((q t).coeff g) t y
  specialize near t
  unfold c at near
  rw [Probe.ink_stamp] at near
  rw [hy,one_mul,Probe.eval_coeff] at hr
  have h := near.1.trans_lt (half_lt_self hε)
  erw [hr] at h
  exact h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
