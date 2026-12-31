module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.FlameAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.KindleAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Light
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel
import OAI.NumberTheory.Langlands.RankHomScore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalCuts
import OAI.NumberTheory.Langlands.Profile.Pull

/-! From flame to kindle data with finite ignition -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections FundamentalCurve Tower Arith TimeGroup Filter
open scoped Ac _root_.Topology

variable {B : Base} {T : Tower B} {q : LieQuotient T.K}
  {r : ℝ} {t : Tape B.P r} {l : t.Label q.G} {w : ℝ}

variable [B.Valid] {F : GField} {μ : Type} {a : μ → ℝ}

/-- Initial data, before identification with canonical compact-sector pins. -/
structure First (T : Tower B) (q : LieQuotient T.K) (F : GField) (hw : 0 < w)
    (a : μ → ℝ) (t : Tape B.P 0.54) (l : t.Label q.G)
    (c : Cartridge μ (t.T w).Cut) : Prop extends Kindle T q w a t l c where
  le : Level.lie (LieQuotient.artin T.K F) ≤ Level.lie q
  van (v : FinPlace F) (d s : ℝ) (hs : 0 < s) (lt : s < d)
      (cap : v.toPlace.weight*d < w) :
    ∀ᶠ u in rays isTape hw 1,
      u.beam (B.place F v.toPlace) s ((c.pin (dot F v.toPlace d)).ge 1) = ⊥

/-- Artin reconfiguration input, not a new assumption in the final result. -/
def Adapt (T : Tower B) : Prop :=
  ∀ {F : GField} {r : ℝ} {t : Tape B.P r} {l : t.Label F.G}, l.Artin F →
    ∃ e : F.G →ₜ* (LieQuotient.artin T.K F).G,
      Function.Bijective e ∧ (Level.lie (LieQuotient.artin T.K F)).IsTape (l.post e)


section

variable {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]

private lemma move (m : RankHom L M) (c : Cartridge μ L) :
    ∃ y : Cartridge μ M, ∀ d τ, (y.eval d).ge τ = m ((c.eval d).ge τ) := by
  let y : Cartridge μ M :=
    ⟨fun i x => m.mapScore (c.site i x), fun p => m.mapScore (c.pin p)⟩
  have eq d : y.eval d = m.mapScore (c.eval d) := by
    induction d <;> simp only [Cartridge.eval, RankHom.mapScore_constant, RankHom.mapScore_inf,
      RankHom.mapScore_add, RankHom.mapScore_addConst, RankHom.mapScore_scale, *] <;> rfl
  exact ⟨y,fun d τ => by rw [eq,RankHom.ge_mapScore]⟩

end

variable (d : Mixed.DualSpindle B) [d.E.Valid]
  [B.R.Ambient] [LevelSourceAPI] [KernelAPI]
  [T.Valid] [SecondCountableTopology T.K] [HaveCanSpec]

private lemma build (adapt : Adapt T) (hw : 0 < w)
    (laws : d.Laws) (du : d.E.Dual B d.r)
    (c : Cartridge μ (d.s.X w).Cutᵒᵈ) (fl : Flame d.E w a d.s c) (F : GField) :
    ∃ t l y, First T (LieQuotient.artin T.K F) F hw a t l y := by
  have ar := laws.artin F
  obtain ⟨e,bij,hl⟩ := adapt ar
  let R : (d.s.X w).Cutᵒᵈ ≃o (d.tape.T w).Cut := (d.r.cutEquiv _).dual
  let m : RankHom (d.s.X w).Cutᵒᵈ (d.tape.T w).Cut :=

    ⟨R,1,zero_le_one,fun x => by
      rw [one_mul]
      change rk (d.r.cut x.ofDual) = rk (OrderDual.toDual x.ofDual)
      rw [d.r.rk_cut,rk_toDual,Ranked.dualOffset_eq,Sb.rk_bot,zero_add]⟩
  obtain ⟨y,ym⟩ := move m c
  have clean (x : (d.s.X w).Cutᵒᵈ) (h : (d.s.X w).Clear x.ofDual) :
      (d.tape.T w).Clear (m x) := by
    have de : (d.r.bundle (d.s.X w)).deg = 0 := (hl.tape.neutral hw.le).deg
    rw [d.r.deg_bundle, neg_eq_zero] at de
    unfold Bundle.Clear at h
    change (d.r.bundle (d.s.X w)).d (d.r.cut x.ofDual) = 0
    rw [d.r.d_cut,h,de,EReal.coe_zero]; simp
  have pin p τ : (y.pin p).ge τ = m ((c.pin p).ge τ) := ym (.pin p) τ
  have yp : Pristine y (d.tape.T w).Clear :=
    ⟨fun i x τ => ym (.site i x) τ ▸ clean _ (fl.pristine.site i x τ),
      fun p τ => pin p τ ▸ clean _ (fl.pristine.pin p τ)⟩
  refine ⟨_,_,_,⟨rfl,ar.uses,hl,yp,?_,?_⟩,le_rfl,?_⟩
  · intro a t
    rw [ym,m.rk_apply,show m.scale = 1 from rfl,one_mul,fl.tells]
  · intro f a t
    have eq : ((d.label F).post e).kernel w f =
        m (OrderDual.toDual (d.s.slot w F (f.pull e))) := by
      rw [ar.label.kernel_post ar.tape _ bij.2,laws.kernel _ hw.le]; rfl
    rw [ym,eq,m.gap_apply,show m.scale = 1 from rfl,one_mul,←f.mass_pull e bij.2]
    intro E z; exact fl.tellsAt F _ a t z

  · intro v D s hs lt cap
    rw [pin]
    have r := rat (yp.pin (dot F v.toPlace D) 1)
    rw [pin] at r
    exact light d laws du e bij hl hw v (HaveCanSpec.good _) s _ r (fl.ignition F v D s hs lt cap)

lemma first [Base.HaveDual] [Mixed.DualSpindleAPI] [FlameAPI]
    [Finite μ] [Nonempty μ] (adapt : Adapt T) (hw : 0 < w)
    (ha : ∀ i, 0 < a i) (rat : ∀ i, ∃ x : ℚ, (x : ℝ) = a i) (F : GField) :
    ∃ t l y, First T (LieQuotient.artin T.K F) F hw a t l y := by
  obtain ⟨E,hE,r,h⟩ := B.exists_dual
  obtain ⟨s,c,f⟩ := FlameAPI.exists_flame E hw ha rat
  let d : Mixed.DualSpindle B := ⟨E,r.symm,s⟩
  have : d.E.Valid := hE
  have g : d.Good := ⟨inferInstance,hE,h.symm,f.valid⟩
  exact build d adapt hw g.laws g.dual c f F

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
