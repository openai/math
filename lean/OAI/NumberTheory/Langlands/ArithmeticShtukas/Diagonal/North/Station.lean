module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North.Watches
public import OAI.NumberTheory.Langlands.LatticeModifications.SkySample.Sample
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ActiveValid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnWindow
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North.Sky
import OAI.NumberTheory.Langlands.PortraitTrial
import OAI.NumberTheory.Langlands.TrialBasic

/-!
# SkySample and lantern yield a prime-watching site
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North

open CategoryTheory.Langlands
open FundamentalCurve ArithmeticIntersections Arith LatticeModifications Ranked

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {κ : Type} {M : PackOn (Slots.book κ) B.R.N}
  {J : Type} [Finite J]
  {x : J} [RankQuotients.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]

variable (e : T.Active x) [e.Valid] [SlopeTensor e.base.R] (p : Nat.Primes)
  [(e.base.prime p).Central] [(e.base.prime p).canSpec.Good]
  (s : SkySample (e.base.prime p) C)

-- PortraitTrial over the neutral wire embedding; same proof as SkySample.readTrial.
omit [Wires.ExtensionKit.{0,0}] [Subsingleton (Eval C)] in
private theorem trial {V : B.R.N → Type} {I : Type} {X} (d : ℝ)
    (t : PPTrial V I X) (q : ∀ {Y}, V Y → (T.prod J).pred Y) (a : I → ℝ) :
    rk (t.read (S := ((e.neutral.seq s.projection).toAF.seq (win d)).rankPP.toRawPP)
      (fun i => genRed d (plate s (e.neutralEmb (q i)))) (fun i => (tau (a i) _).range)) =
    (e.primeRead ⟨p,s.e⟩ d).val t q a := by
  unfold Tower.Realization.primeRead Tower.Realization.evalRead
  rw [WinRead.chamber_val]

  apply Eq.trans _ (s.rk_pullRed d
    ((e.base.prime p).canSpec.trial (-d) 0 e.F.toAF t (fun i => e.emb (q i)) a))
  symm
  refine congrArg rk ?_
  refine ((s.pullRed d).pull e.F.toAF).app_read_of t ?_ ?_
  · intro Y i
    exact ((e.base.prime p).canSpec.genRed_spGen s.h.toLocalExact
      (e.F.bundle Y) (e.emb (q i)) d).symm
  · intro Y i
    exact s.pullRed_mark d (a i) (e.F Y)

theorem station [EvalRank] (l : Lantern M (e.neutral.seq s.projection))
    (f : (T.prod J).Spec (T.prod J)) :
    ∃ z : Site M (T.prod J), Watches e ⟨p,s.e⟩ f z := by
  have μ (X) : l.raw.W.rank (l.F X) = (T.prod J).mass X := by
    obtain ⟨g, _⟩ := windowSpec s e.neutralEmb one_pos
    have h := ((l.amp one_pos).base.spec.comp g)
    have t := h.rk_sp (⊤ : (T.prod J).pred X)
    rw [h.sp_top] at t
    rw [← l.raw.R.port_rank one_pos]
    exact ((Porthole.mass_eq _ X).symm.trans t)
  let z : Site M (T.prod J) := {
    C := C
    V := e.neutral.seq s.projection
    lamp := l
    picked := fun q => plate s (e.neutralEmb (f.sp q))
    scale := deltaPrime p
    pos := deltaPrime_positive p
    mass := μ }
  refine ⟨z, ?_, ?_⟩
  · intro d hd
    obtain ⟨g,h⟩ := windowSpec s e.neutralEmb (mul_pos z.pos hd)
    exact ⟨g.comp f, fun _ => h _⟩
  · intro V I X d hd t q a
    rw [← trial]
    rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.North
