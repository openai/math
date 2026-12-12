module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Order.Shift
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Conclusion

/-!
# OrderBound output: a jet order inequality
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet.OrderBound

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Nonstandard Availability Grid ValuedLattice Matrix
variable [M : World] [Arith M] [BandRules M]

open Period
variable [AutWorld M]

def gap (b : ★ ℝ) := 1 - trim b

/-- If these ingredients are assembled, the inequality follows.
Think: q=size of an orbit basis; successive levels each witness it
inside a space of rank r. -/
def Rule (X : InternalSystem) (c : ℕ) : Prop :=
  ∀ {I B k α b₀ b₁ K x j} {e : ★ TensorExpr} [Finite (X.track e).E] {cost d w F},
    Availability.Question X I B k α b₀ b₁ K x j e cost d w F →
  ∀ {L n r : ℕ}
    {W E R Q : Type}
    [Fintype W] [DecidableEq W] [FrameIx W]
    [Fintype E] [DecidableEq E] [FrameIx E]
    [Fintype R] [FrameIx R]
    [Fintype Q] [DecidableEq Q] [FrameIx Q]
    {S : ModuleFlag (★ ℂ) (X.track e).E}
    {valve : Matrix (W ⊕ E) (X.track e).E (★ ℤ)}
    {p : Matrix W Unit (★ ℤ)},
    c*cost ≤ L →
    FlagInterpolation.Fits L (FlagInterpolation.std d : ModuleFlag (★ ℂ) _) →
    Peak L n S →
    FlagMaps k L n r R S valve p →
    (∀ v i (a : CardAt B i), NearFlags (sharp k v) S
      (Availability.awake X e (rotate K (cardAut a)) F (landing X (j i a)))) →
  ∀ {m : ★ ℤ} {reach : ★ ℝ},
    0 < level (sLog k) m → Limited reach →
    ∀ (A : Matrix W Q (★ ℤ_[2])) (pin : Q → I.E),
    (∀ i (a : CardAt B i),
      ∃ h, Shifts valve (jumpMove X e (j i a)) h ∧
        ∀ J D T : Band, J.Split D T → reach < J.right (sLog k) - D.right (sLog k) →
            Hit k m J D (h.val * A) p pin i) →
    (gap b₁ * n - 6*(L : ★ ℝ)) * Fintype.card Q ≤ n * r

omit [BandRules M] [AutWorld M] in
lemma gap_pos {b} (l : Limited b) (u : st b < 1) : 0 < gap b := by
  rw [gap,sub_pos,trim_of_limited l, ← map_one realEmbed]
  exact realEmbed.monotone'.strictMono_of_injective realEmbed.toRingHom.injective u

theorem rule {X : InternalSystem} (a : Availability.Available X) : ∃ c, Rule X c := by
  obtain ⟨c,v,N,a⟩ := a
  use c
  intro I B k α b₀ b₁ K x j e _ cost d w F q L n r W E R Q _ _ _ _ _ _ _ _ _ _ _
    S valve p cost_le fits peak glass near m reach life l A pin hit
  obtain ⟨Y⟩ := a q
  have bounds := q.call.interval
  have : Giant k := ⟨bounds.k⟩
  have : Nonempty I.E := q.call.book.packet
  obtain ⟨J,D,stg,deep⟩ := stage bounds.k (N (budget L n)) l
  refine focus (K := D) (Y.read stg.1.1) stg.1.1 life R valve p A pin ?_
  intro s
  let y := display X e d F (Y.pick s) (j s.2 (Y.pick s)) (Y.D s)
  let z := {y with F := S}
  have : Giant (swell k (Y.β s.1)) := ⟨(bounds.k.rpow_of_st (Y.meter s).pos).exp⟩
  have haze : z.NearCases k (Y.β s.1) v y :=
    ⟨near v _ _, ⟨1,one_pos,NearFlags.refl _⟩, GaugeClose.refl _⟩
  have prof : Profile k L n z :=
    ⟨peak,fits.push (Units.isUnit _),
      (Y.cost s).relax (.cost (by exact_mod_cast cost_le))⟩
  obtain ⟨h,move,land⟩ := hit s.2 (Y.pick s)
  obtain ⟨T,sp,-⟩ := stg.2
  refine ⟨_,_,_,Y.meter s,z,_,_,⟨prof,stg,glass,?_, (gap_pos bounds.b₁_lim bounds.upper).le,
    (sub_le_sub_left (trim_mono (Y.interval _).2) 1).trans (Y.meter s).η_lo⟩,
    move,congrArg _ ((Y.meter s).stable stg.1.1 prof.costs.good
      (prof.costs.good.of_haze haze) haze).symm,
    land _ _ _ sp deep⟩
  refine le_trans ?_ (Y.interval _).1
  have e : st (1/2 : ★ ℝ) < st b₀ := by simpa using LT.lt.trans (by norm_num : (1/2 : ℝ) < _) bounds.floor
  exact (Limited.lt_of_st_lt (by simpa using Limited.ratCast (M := M) (1/2)) bounds.b₀_lim e).le

end OAI.AlgebraicGeometry.ZilberPink.Jet.OrderBound
