module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock.Restore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock.Osc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CircleJet.SecondCircleEst

-- internal

/-!
# Packet compression to Hessian oscillations (Stock)

We record a single oscillation `Chirp` with generous powers.
So the metric Hessian is the base Hessian plus, up to o(1),

    n ⊗ n ⊗ (k ∂θ² V)

where n is the phase gradient. Also, ∂θ V is small and has
derivative n ⊗ (k ∂θ² V) up to an error o(1/(1+|n|)).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock

set_option autoImplicit false
noncomputable section

open Cyl ER Filter Topology
open scoped Accelerate

-- begin internal

section

private abbrev Pt := X 4 × ℝ

variable {K : Scale} {x : ℋ (X 4)} {x₀ : X 4}
variable {ψ : ℋ ScalF} {V : ℋ (Pt → Ten ℝ)}

open CircleJet

private def osc (k : ℝ) (p : ScalF) (A : Pt → Mat 4) : Osc where
  n x i := pd i p x
  D x := k • W k p A x
  B := CircleJet.B k p A
  δ := k⁻¹

/-! ## Oscillation estimates: active -/

private structure Quiet (o : ℋ Osc) (w : ℋ GField) (x : ℋ (X 4)) : Prop where
  reg : Ev (CAt 2 w x)
  val : Cv (w x) 0
  pd_cv (i : Fin 4) : Cv (pd i w x) 0
  hess (i j : Fin 4) :
    Cv (pds [i, j] w x - (o.n x i * o.n x j) • o.D x) 0

section
open scoped Dominance

variable {A : ℋ (Pt → Mat 4)} {d : ℋ ℝ}
local notation "k" => (K.val)
local notation "q" => (graph k ψ x)
local notation "tiny" => (k ^ (-0.02 : ℝ))
local notation "o" => (osc k ψ A)

private theorem active (hd : Ev (1 ≤ d))
    (hf : K.g.Drift 2 ψ x 1 d) (ha : K.g.Sym 2 A q 1 (tiny / d)) (hs : Ev (((o).D x).Symm)) :
    Quiet o (wave k ψ A) x ∧ Osc.Good o x := by
  have h := leading hd hf ha
  constructor
  · refine ⟨h.reg, ?_, fun i => ?_, fun i j => ?_⟩
    · rw [cv_zero_iff]; dominance only [h.val, hd]
    · rw [cv_zero_iff]; dominance only [h.first i]
    · simp only [pds_cons, pds_nil, osc, cv_zero_iff]
      dominance only [h.second i j]
  · have n : K.g.Sym 1 (o).n x 1 d := Gauge.Sym.pi (one_less 1 hf)
    refine ⟨Ev.all (inv_pos.mpr K.pos), hs, ?_, ?_, ?_, fun i => ?_⟩
    · simp only [osc]
      rw [cv_zero_iff]
      dominance only [h.kick, hd]
    · evt [n.uc 1 le_rfl, hf.uc 1 (by decide), ha.uc 2 le_rfl] with r f a
      exact .inl ⟨r.diff1, (B_reg f a).diff1⟩
    · have hj : K.g.Dom (jac (o).n x) d :=
        Gauge.Dom.pi fun i => Gauge.Dom.pi fun j => ((one_less 0 n.drift j).apply i).val
      rw [cv_zero_iff]
      have hb : K.g.Dom ((o).B x) (tiny / d) := h.amp
      dominance only [hj, n.val, hb]
    · rw [cv_zero_iff]
      have hslope : K.g.Dom (pd i (o).B x - (o).n x i • (o).D x) (tiny / d) := h.slope i
      dominance +defeq only [n.val, hslope]

end

/-! ## Absent amplitude -/

private theorem dark_zero {A : Pt → Mat 4} {p : ScalF} {t : X 4} {k : ℝ}
    (ha : ∀ᶠ y in 𝓝 t, ∀ θ, A (y, θ) = 0) :
    wave k p A =ᶠ[𝓝 t] 0 ∧
      (osc k p A).B =ᶠ[𝓝 t] 0 ∧ (osc k p A).D t = 0 := by
  constructor
  · filter_upwards [ha] with y hy
    simp [wave, graph, hy]
  refine ⟨ha.mono fun _ hy => (dark hy).1, ?_⟩
  simp [osc, (dark ha.self_of_nhds).2]

private theorem cvzero {E : Type} [Zero E] [TopologicalSpace E] {z : ℋ E}
    (hz : Ev (z = 0)) : Cv z 0 :=
  cv_const.congr_ev (hz.mono fun h => h.symm)

private theorem silent {o : ℋ Osc} {w : ℋ GField}
    (h : Ev (w =ᶠ[𝓝 x] 0 ∧ o.B =ᶠ[𝓝 x] 0 ∧ o.D x = 0))
    (hd : Ev (0 < o.δ)) :
    Quiet o w x ∧ Osc.Good o x := by
  constructor
  · exact {
      reg := h.mono fun h => contDiffAt_const.congr_of_eventuallyEq h.1
      val := cvzero (h.mono fun h => h.1.self_of_nhds)
      pd_cv := fun i => cvzero (h.mono fun h => (pds_congr [i] h.1).trans (pds_zero _))
      hess := fun i j => cvzero (h.mono fun h => by
        rw [h.2.2, smul_zero, sub_zero]
        exact (pds_congr [i, j] h.1).trans (pds_zero _)) }
  · exact {
      pos := hd
      symm := h.mono fun h => by rw [h.2.2]; exact fun _ _ => rfl
      small := cvzero (h.mono fun h => by rw [h.2.2, norm_zero, mul_zero])
      reg := h.mono fun h => .inr h.2
      amp := cvzero (h.mono fun h => by rw [h.2.1.self_of_nhds]; simp)
      slope := fun i => cvzero (h.mono fun h => by
        rw [h.2.2, smul_zero, sub_zero, pd_congr i h.2.1]
        simp [pd]) }

/-! ## Packet consequence -/

private def mat (v : Pt → Ten ℝ) : Pt → Mat 4 := fun z => unpack (v z)

private theorem symm_osc {v : Pt → Ten ℝ} {k : ℝ} {p : ScalF} {t : X 4} :
    ((osc k p (mat v)).D t).Symm := by
  have h (w : Pt → Ten ℝ) : pd (.inr ()) (mat w) = mat (pd (.inr ()) w) :=
    funext (pd_unpack _ _)
  simp only [osc, W, h]
  exact unpack_symm (k • pd (.inr ()) (pd (.inr ()) v) _)

private theorem Chirp.quiet (h : Chirp K ψ V x) :
    Quiet (osc K.val ψ (mat V)) (tensor (chirp K.val ψ V)) x ∧
      Osc.Good (osc K.val ψ (mat V)) x := by
  change Quiet _ (wave K.val ψ (mat V)) _ ∧ _
  rcases h with h | ⟨d, hd, hp, hv⟩
  · refine silent ?_ (Ev.all (inv_pos.mpr K.pos))
    evt [h]
    apply dark_zero
    filter_upwards [h] with z hz
    exact fun θ => by simp only [mat, hz]; rfl
  · exact active hd hp (hv.clm unpackCLM) (Ev.all symm_osc)

private theorem Quiet.cv {o : ℋ Osc} {w : ℋ GField} (h : Quiet o w x) :
    CvJet 1 w x 0 x₀ := by
  have reg : UCAt 1 w x := (UCAt.of_ev h.reg).lower (by decide)
  refine CvJet.of_pd (k := 0) reg contDiffAt_const h.val (fun i => ?_)
  rw [show pd i (0 : GField) = 0 from funext (fun _ => pd_const i _)]
  exact .of_zero (reg.pd i le_rfl) contDiffAt_const (h.pd_cv i)

private theorem Quiet.compare {o : ℋ Osc} {w s : ℋ GField} {s₀ : GField}
    (h : Quiet o w x) (hg : Osc.Good o x)
    (hc : CvJet 2 (s - w) x s₀ x₀) :
    CvJet 1 s x s₀ x₀ ∧ Osc.Models o s x s₀ x₀ := by
  constructor
  · simpa only [Pi.sub_apply, Pi.zero_apply, sub_add_cancel, add_zero] using!
      (hc.lower (l := 1) (by decide)).add h.cv
  refine ⟨hg, fun i j => ?_⟩
  refine Cv.congr_ev (by simpa only [add_zero] using! (hc.cv [i, j] (by simp)).add (h.hess i j)) ?_
  evt [hc.uc 2 le_rfl, h.reg] with rs rw'
  rw [← add_sub_assoc, ← pds_add [i, j] rs rw']
  simp only [Pi.sub_apply, sub_add_cancel]

end

-- end internal

variable {D : ℋ (Set (X 4))} {y : X 4} {g : ℋ TenF} {g₀ : TenF}

/-- Thus at Packet points we have C¹ convergence and the polarized-Hessian model. -/
public theorem Packet.compress (h : Packet g D g₀ y) :
    (∀ x : ℋ (X 4), Ev (x ∈ D) → Cv x y →
      CvJet 1 (tensor g) x (tensor g₀) y) ∧
    Packets (tensor g) D (tensor g₀) y := /-impl-/ by
  obtain ⟨K', w, v, h⟩ := h
  have t : ∀ᶠ z in 𝓝 y, ∀ x : ℋ (X 4), Ev (x ∈ D) → Cv x z →
      CvJet 1 (tensor g) x (tensor g₀) z ∧
        Osc.Models (osc K'.val w (mat v)) (tensor g) x (tensor g₀) z := by
    filter_upwards [h] with z hz x hx hc
    obtain ⟨ch, low⟩ := hz x hx hc
    obtain ⟨hq, hg⟩ := ch.quiet
    exact hq.compare hg (low.clm unpackCLM)
  exact ⟨fun x hx hc => (t.self_of_nhds x hx hc).1,
    _, t.mono fun _ hz x hc hx => (hz x hx hc).2⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock
