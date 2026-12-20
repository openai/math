module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.Results
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Principal
import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.Independent
import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.Two
import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.Last

/-!
# Exact vacuum recovery

Builds the last two recovery conditions of `Vacuum` using geometry of
the principal parts description and strong evaluation properties.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open _root_.AlgebraicGeometry Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d q n n' : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Board

variable {B : Board k d q} {A T : ℕ} {E : (B.D (q*A)).TB ι}

open Detection Function

variable {σ : Type} [DecidableEq σ] [Fintype σ]


variable [Panel.ExpansionLaw]

open Readers (finalGraph)

variable (s : B.Symbols A)

lemma stage_product (T w : ℕ) (t : Fin 3) :
    (∏ i, (s.stage T w).act i ((s.stage T w).mu t)) =
      Jet.paint w (((B.pMu A T t)^2)^q) := by
  simp only [← Warp.full_bandAct B.Q.pos (s.stage T w) rfl,
    s.stage_mu, Warp.bandAct_paint]
  rw [← Warp.paint_prod]
  · let : NeZero q := ⟨B.Q.pos.ne'⟩
    rw [Fin.prod_univ_succ]
    simp [Warp.act, B.Q.inflate_mu _ _ B.Q_over, pMu, sq, mul_pow]
  · intro i
    simpa using (Warp.full B.Q.pos).bound_act i (Jet.hor_mu T t)

variable [Panel.PrincipalLaw]

lemma Readers.recovers (D : B.Readers A T E σ)
    (m : ι → ℤ) (w : ℕ)
    (fit : Fits m (q*A) w)
    (fp : Fits ((Warp.pair B.Q.pos).merge m) (q*A) w)
    (fg : Fits ((Warp.full B.Q.pos).merge m) (q*A) w) :
    Recovers (s.stage T w) (B.slot T m w E) (D.label m w) where
  E_ind := D.independent s fit
  recover := by
    intro input pairs full
    choose x inbd hex using fun i b => exists_tip m (input i b)
    have links := D.pair_links m w fit.lo fp x inbd (by
      intro i hi u t
      simp only [hex]
      exact pairs i hi u t t)
    have pos : ThinZero E x := by
      apply D.thin_last x m w fit.lo fg inbd links
      intro t
      have letter (i b j) : tip m w (D.factors x i b j) =
          if h : j = i then input i b else D.label m w (b ⟨j,h⟩) := by
        rw [factors]
        split
        · exact hex _ _
        · rfl
      simp only [contribution, letter, finalGraph,
        Warp.full_bandGraph _ (s.stage T w) rfl,
        Warp.full_rel _ (s.stage T w) rfl]
      rw [← stage_product s]
      exact full (fun _ => t)
    obtain ⟨c,hc⟩ := recovered s fit inbd links pos
    simp only [hex] at hc
    exact ⟨c,hc⟩

end Board

public instance recoveryLaw [Panel.PrincipalLaw] : RecoveryLaw where
  recovers := by
    intro _ k ι _ _ _ _ d q B A T w s E σ _ b m he ev fit fp fg
    classical
    obtain ⟨D,e⟩ := ev.readers he b
    have h := D.recovers s m w fit fp fg
    unfold Board.Readers.label at h
    rwa [e] at h

end OAI.AlgebraicGeometry.FunctionFieldBSD
