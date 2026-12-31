module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Spark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.Kick

/-!
# Kicking
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack Photo Epoch Digit Drawer
open scoped SG _root_.Topology NNReal
open BX

namespace Physical

open ArithmeticGeometry.Langlands

variable {T : PlaceTower} {p : Nat.Primes} {A B : Lab finiteKit}
variable {E : Finset Nat.Primes} {sch : Story.Schedule}

variable {u : Basis} {d : DialWeight u.single}
variable {l : Look T u.U p} {t : PosReal}

open Card
variable [VerticalSystem] [CatalystAPI] [PacketAPI] [Pricing] [Digit.RowAPI]

def flash (k : Spark p A) : Card p A :=
  fun j => k.beam.sound j.ear.r j.m k.w.h

lemma spark (k : Spark p A) (l : Look T u.U p)
    (D : ALab finiteKit) [PPower p D] (d : D →+ DepthRing p (k.w.b*k.w.h))
    {U : DShell p D} (hu : IsShell U)
    (he : (physical p D).dSq U (catalyst k.w.a k.w.b k.w.h d) = 0)
    (z : A → D) (hz : ∀ i, d (z i) = depthMk p _ (k.y i))
    {goal : Card p A} (hg : Like l.f goal (flash k))
    {q} (hq : k.w.h ≤ q) :
    Kick u l.f D U z goal q := by
  obtain ⟨rs,h⟩ := plate d
  let x : Card p D.lab := fun j => j.ear.r.sketch (k.w.take j.m rs)
  have hx (j : Lantern p) : Button.Trace 1 1 (j.m:ℝ) (catalyst k.w.a k.w.b k.w.h d) (x j) := by
    refine ⟨catalyst_shell k.w.band _,?_⟩
    rw [← h.target, Button.image,Button.incline,div_one,Real.log_one,one_mul,
      rescale,show ∀ C : DShell p D, octSlide 0 C = C from fun _ => funext fun _ => by rw [octSlide,sub_zero],
      ← (show FPeriodic (k.w.target rs) from fPeriodic_periodize _ _).delta _ |>.eq_period _]
    exact k.w.etch _ _ (by positivity)

  refine ⟨x,flash k,.of_forall fun j => (hx j).etch.tame,
    .of_forall fun _ => (k.beam.glow _).tame (Nat.cast_nonneg _) k.w.nonneg,
    ?_,hg,.of_forall fun j => ?_⟩
  · exact l.sky ((match_sample hu).mono fun j hj =>
      ⟨by simpa [he] using hj.trace.curve zero_lt_one zero_lt_one (hx j),
       by simpa [(physical p D).dSq_comm _ U,he] using (hx j).curve zero_lt_one zero_lt_one hj.trace⟩)
  · unfold Card.push Card.pair Card.warm; rw [add_zero]
    exact k.collision _ h z hz (by positivity) hq

omit [VerticalSystem] [CatalystAPI] [PacketAPI] [Pricing] [Digit.RowAPI] in
lemma ignite_reading (x : Reading) (ι : x.F →+* Cp p) :
    Ignites (fun i => integerMap ι (x.y i)) 2 := by
  obtain ⟨_,_,e,h⟩ := x.active_pair ι
  exact ⟨_,_,inferInstance,inferInstance,e,by simp,h⟩


end Physical

lemma Look.region {U : UFrame ℕ} {p : Nat.Primes} {T : PlaceTower} (l : Look T U p)
    {F : GField} {n} (s : F ≤ T.K n) (e : AbovePrime (T.K n) p)
    (g : (Condition.sector _ e.1).holds l.v) :
    ∀ᶠ j in l.f, ∀ᶠ r in haze.f, (j.ear.e r).ang F = branchEmb T s e := by
  filter_upwards [l.level n e g] with j hj
  filter_upwards [hj] with r hr
  refine RingHom.ext fun x => ?_
  change algebraMap _ _ (j.ear.e r (F.emb x)) = _
  rw [← GField.emb_incl s, hr]
  rfl


namespace Physical

variable {T : PlaceTower} {p : Nat.Primes} {A B : Lab finiteKit}
variable {E : Finset Nat.Primes} {sch : Story.Schedule}

variable {u : Basis} {d : DialWeight u.single}
variable {l : Look T u.U p} {t : PosReal}

open Card
variable [VerticalSystem] [CatalystAPI] [PacketAPI] [Pricing] [Digit.RowAPI]

lemma kick_cat (l : Look T u.U p)
    (x : Reading) (h : ℝ≥0) (D : ALab finiteKit) [PPower p D]
    (r : D →+ DepthRing p (x.b*h)) (z : x.lab → D)
    {n} (s : x.F ≤ T.K n) (e : AbovePrime (T.K n) p) (q : ℝ)
    (g : (Condition.sector _ e.1).holds l.v) (_ : 0 < h)
    (hm : x.Match (branchEmb T s e) h r z) (hq : h ≤ q) :
    Kick u l.f D (catalyst x.a x.b h r) z (negative p x h) q := by
  have hf : x.b ≤ p * x.a := x.le.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast p.prop.two_le) x.a_pos.le)

  let k : Spark p x.lab :=
    ⟨⟨x.a,x.b,h,x.a_pos,x.lt,hf,h.2⟩,2,x.le,_,ignite_reading x (branchEmb T s e)⟩
  have hu := catalyst_shell k.w.band r
  refine spark k l D r hu ((physical p D).dSq_self hu) z hm (.inr ?_) hq
  filter_upwards [l.region s e g] with j hj
  filter_upwards [hj] with v hv
  unfold negative shot Epoch.physical
  rw [hv]
  rfl

end Physical
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
