module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.BandHorizontal
public import OAI.NumberTheory.Langlands.LatticeModifications.Festival.Headliner.OnBill
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Concert.Lightshow
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Batten.Footage

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand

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
variable [Pulse.HitAPI] [ShellAPI] [SpliceAPI] [PlaceTower.LensAPI]
variable (hp : ∀ p ∉ S, g.setup.Pristine p)

include hf hs hp

theorem brief (hsplit : ∃ n, g.split = P.K n) : ∀ᶠ m in comap Micro.M atTop,
    (bandstand T f g S).audition.Brief (Pit.Mic.ear '' crowd T f g S) m := by
  filter_upwards [striking g.setup.Main] with m hf₀
  intro M k z hz b hb w
  have := hf.lift
  have film := (hf.production w _ hsplit).film (slot_horizontal T hf g hs w)
  obtain ⟨x,hx,h⟩ := film.response (Batten.strip_valid hb) hz.valid
  obtain ⟨y,hy⟩ := GLift.has_archive hx 1
  refine ⟨y, ⟨inferInstance, hy.foam hx⟩, ?_⟩
  rintro _ ⟨_, ⟨d, hj, hd, s, hc, r, hr⟩, rfl⟩ t ht ht' hb'
  let l := g.scope P d hj
  have hp' := hp d.p hd
  have q : B.sector d.p s.e g.split.toLField = l.v.val := by rw [hc.site]; rfl
  let X := P.lens _ l.v (hp'.unram l.v)

  have p : b.strip.path X = (b.traj l).M := Batten.strip_path rfl X
  apply le_trans _ (mul_le_mul_of_nonneg_right (show tolerance m / 8 ≤ tolerance m by
    linarith [tolerance_pos m]) (Real.sqrt_nonneg (w : ℝ)))
  refine Concert.flash hf g hc hr hf₀ hz hy (Batten.traj_step hb) ?_ ht.full ht' hb'
  change Kindles _ _ _ _ _ ⟨b.strip.Λ,(b.traj l).M⟩ _
  rw [← p]
  intro net τ hτ u hu he he'
  exact h X (Batten.Reads.strip_good hp' ht) net hz.peels m.smoke_pos.le
    q hτ m.soot_pos.le u hu he he'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand
