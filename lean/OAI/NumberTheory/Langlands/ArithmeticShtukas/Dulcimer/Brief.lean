module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Viol.Reel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer.Glint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer.Tone
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer.Linen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Bellows

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Base} [B.Valid] [SlopeTensor B.R] [B.R.GroupingKit]
variable (T : Tower B) [T.Valid] [T.ProductLaws] [HasPicard T.K] [LevelPolicy T.K]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable {F : Type} [Field F] [NumberField F]
variable {f : Festival B P R} (hf : f.Headliner)
variable (g : Config F) {S : Finset Nat.Primes} (hs : g.S₀ ⊆ S)

open EN Compression Audition _root_.Filter Pulse FieldSetup

variable [HorizontalLockAPI] [AuthenticPolicy g T.K] [T.D.sub.sys.Complete] [EvalRank] [BT.AptAPI.{0}]
variable [ShellAPI] [SpliceAPI] [PlaceTower.LensAPI]
variable (sh : Shell g) [Reprise] [Pirouette] [Ledger.OrchestraAPI]

include hf hs

theorem brief (hsplit : ∃ n, g.split = P.K n) (ι : Type) [Fintype ι] [DecidableEq ι] : ∀ᶠ m in comap Micro.M atTop,
    (pit T f g sh S).clip (crowdK T f g sh S) (KF T.K g.i) m ι := by
  filter_upwards [striking ι] with m hf₀
  intro M k z hz b hb w
  have := hf.lift
  obtain ⟨x,h⟩ := (parallax T hf g hs hsplit w).rush (Viol.strip_valid hb) hz.valid
  have hx := (h 1).1
  obtain ⟨y,hy,fix⟩ := copper (allows T g hs) hx 1
  refine ⟨y, ⟨inferInstance, hy.foam (widen (allows T g hs) hx)⟩, fix, ?_⟩
  rintro _ ⟨d,hj,hv,hd,s,hc,r,hr⟩ t ht ht' hb'
  let l := scope g sh P d hj hv
  have hp' := pristine g sh hs d.p hd
  let X := P.lens _ l.v (hp'.unram l.v)

  obtain ⟨e,he,eq⟩ := ht.full
  have p : b.strip.path X = (b.traj e).M := Viol.strip_path rfl he X
  apply le_trans _ (mul_le_mul_of_nonneg_right (show tolerance m / 8 ≤ tolerance m by
    linarith [tolerance_pos m]) (Real.sqrt_nonneg (w : ℝ)))
  refine glint hf g hc hr hf₀ hz hy (Viol.traj_step hb) ?_ eq ht' hb'
  intro σ v q hv'
  obtain ⟨_,tw,resp⟩ := h σ
  refine ⟨_,tw,?_⟩
  change Kindles _ _ _ _ _ ⟨b.strip.Λ,(b.traj e).M⟩ _
  rw [← p]
  intro net τ hτ u hu he he'
  exact resp hv' (Viol.Reads.strip_good hp' ht) X net hz.peels m.smoke_pos.le
    q hτ m.soot_pos.le u hu he he'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer
