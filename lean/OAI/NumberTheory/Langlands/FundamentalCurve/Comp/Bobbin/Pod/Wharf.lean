module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Carriage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod.Sail
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod.Sonar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Treasure
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod.Winter

/-! A buoy trial on one slot. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod
open ArithmeticIntersections Arith ArithmeticIntersections.Toric FundamentalCurve.Toric Ripple
open scoped Ac

variable {B : Base} [Venue B] {L : ℝ} {G : Type} [Fintype G] {Y : Yard B L}
  {σ : Shirt Y G} {b : Bobbin σ Unit} {p q : Nat.Primes}
  (z : b.Pod p q) (I : Box L)

variable {H : Axes B.R} {w : ℝ}


def pier (R : ℝ) := (bow+τ)*mainDepth R
def sonar (R : ℝ) := 1.00001*mainDepth R

variable (R : ℝ)
local notation "v" => pier R
local notation "a" => sonar R
local notation "T" => voyage R w

variable (p b w) in
/-- Scalar inequalities for loading one cargo. -/
structure Wharf : Prop extends Fit I w where
  deep : 0 < mainDepth R
  fits : σ.mass I ≤ v
  pays : bow*T ≤ I.lowerDepth p (v-σ.mass I)
  takes : I.upperDepth p v ≤ bow*T+tip*T/2
  signal : T ≤ I.lowerDepth p a
  berth : I.band.upper*(v+σ.rate I.band.len*I.age) ≤ bow*T+tip*T
  small : σ.quote I 1 w (drift w) w b.mesh ≤ tip*T/2
  wide : I.age ≤ v
  frost : I.band.upper*(I.age+σ.fare I.band.len*I.age) ≤ tip*T/2
  chill : w ≤ tip*T/2

abbrev trial := z.buoyTill I v a

variable {I R}
namespace Wharf
variable (f : Wharf b p I w R)
include f

omit [Venue B] [Fintype G] in
lemma pos : 0 < w := f.lo ▸ I.band.lower_pos
omit [Venue B] [Fintype G] in
lemma long : 0 < T := mul_pos f.deep f.pos
omit [Venue B] [Fintype G] in
lemma pier_pos : 0 < v := mul_pos (add_pos (by norm_num [bow]) t_pos) f.deep
omit [Venue B] [Fintype G] in
lemma loud : 0 ≤ a := mul_nonneg (by norm_num) f.deep.le

lemma clean : (z.trial I R).Clean :=
  ⟨z.tape.neutral f.pier_pos.le,z.clear_till _ _ f.pier_pos.le⟩

variable [ETape.DepthAPI] [B.Regular] [GroupingKit B.R]

lemma tiny : rk (z.trial I R).demand ≤ stamp*(z.hull I v).rank := by
  rw [z.hull_rank]
  apply le_of_mul_le_mul_left _ f.pier_pos
  apply (z.narrow I f.loud f.fits).trans
  rw [mul_comm stamp, mul_left_comm v]
  apply mul_le_mul_of_nonneg_left _ (z.tape.mass_pos I).le
  rw [pier,sonar,mul_right_comm,mul_right_comm _ _ stamp]
  exact mul_le_mul_of_nonneg_right (by norm_num [buoy,stamp,bow,τ]) f.deep.le

variable [ETape.StructureAPI] (h : Ferryboat H w) {c : ℝ}
local notation "N" => HB.twist (H w) σ.ray c

omit [B.Regular] [GroupingKit B.R] in
lemma stow {e} (cost : Comp.Bill ((z.hull I 0).tensor N) ((z.rig I 0 h).cone e)
    (σ.mass I * w * σ.quote I 1 w (drift w) w b.mesh)) :
    Net ((z.hull I v).tensor N) (bow*T) ((z.rig I v h).cone e)
      (tip*T*((z.hull I v).rank*w)) := by
  have l := add_le_add (le_refl b.base) f.pier_pos.le
  have d := z.law.damped I z.hp le_rfl f.pier_pos.le
  rw [z.good.stave_rad z.d z.wire p I f.pier_pos.le, sub_zero] at d
  have k := z.d.peel p l b.grid.index (Tax.tight I)
  have got := up_twin d k.cancel cost
  erw [k.cut_push h.sign e] at got
  refine net_weaken got f.takes
    (div_nonneg (mul_nonneg (by norm_num [tip]) f.long.le) (by norm_num)) ?_
  change _ + _ * ((z.hull I v).tensor N).rank ≤ _
  rw [show ((z.hull I v).tensor N).rank = (z.hull I v).rank*(H w).E.rank
    from B.R.rank_tensor .., h.rank,z.hull_rank]
  have m : 0 ≤ σ.mass I := (z.tape.mass_pos I).le
  linear_combination mul_le_mul_of_nonneg_left f.small (mul_nonneg m f.pos.le)

variable [PNT.DiscBound] [Nonempty G] [SectorTwist]

omit [B.Regular] [PNT.DiscBound] in
lemma berth_fee :
    Net (z.hull I v) (bow*T) ⊤ (tip*T*(z.hull I v).rank) := by
  apply bill_top.mpr
  rw [show rk (⊤ : (z.hull I v).Cut) = (z.hull I v).rank from Sb.rk_top _,z.hull_rank]
  apply (z.good.price z.d I f.pier_pos.le).trans
  have m : 0 ≤ σ.mass I := (z.tape.mass_pos I).le
  linear_combination mul_le_mul_of_nonneg_left f.berth m

include h
lemma load (fit : b.center = fun _ => c)
    (k : (H w).Translation σ.ray c)
    {D} (g : BrLaw (B:=B) H D)
    {y} (u : Admissible (H w) σ.ray p R c y) {r} (hp : r ∈ σ.split) (big : 5 ≤ r.val) :
    Cargo H w (z.keel I v) r (z.trial I R) y := by
  obtain ⟨e,⟨low,up⟩,cold,pay⟩ := z.shot h fit k f.toFit
  have hΔ : Ballast (H:=H) (w:=w) σ.ray p R c (z.keel I v)
      (z.trial I R) ((z.rig I v h).cone e) := {
    long := f.long
    mirror := k.mirror (z.d.away z.hp)
    neutral := k.neutral
    rate := z.tape.keelRate I k.neutral f.fits f.pays
    cheap := f.stow z h (pay 0 I.pos.le)
    slot := f.berth_fee z
    clean := f.clean z
    sound := z.hurt I a f.pier_pos.le ⟨rfl,neg_nonpos.mpr f.long.le,by
      change 0 - -T ≤ _
      rw [sub_neg_eq_add,zero_add]; exact f.signal⟩
  }
  have s := z.sound v h f.toFit
  refine hΔ.cargo (z.route v h f.toFit hp big) u ?_
    (s.launch _ (by norm_num [shape]) ((drift_fee f.pos).trans low))
    (f.tiny z) (fun _ n => s.edge (z.locale v h hp big n) up)
  refine z.spill_ok h f.toFit f.wide up f.frost f.chill (cold.weaken ?_) g ⟨r,hp,big⟩ f.long.le
  have nn : 0 ≤ tip*T := mul_nonneg (by norm_num [tip]) f.long.le
  exact mul_le_mul_of_nonneg_left (f.small.trans (half_le_self nn))
    (mul_nonneg (z.tape.mass_pos I).le f.pos.le)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod.Wharf
