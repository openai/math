module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.PulseEcho
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Console
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.FiniteAPI
public import OAI.NumberTheory.Langlands.Light
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
public import OAI.NumberTheory.Langlands.Base.Regular
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Eval
import OAI.NumberTheory.Langlands.EN.BatchOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Relay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.LightHouse
import OAI.NumberTheory.Langlands.EN.Solar

/-!
# Long tracking implies activation in every fiber of the sector
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Compression Traj _root_.Filter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
variable {A M : Lab finiteKit} {Λ : Period ι} {m : Msg ι Unit M}


variable {p : Nat.Primes} {N : ℝ → Fr p.val ι}
  {G : Geo finiteKit} {P : PhysicalModel p G} {e f : Env p ι} {w t T δ R ε H : ℝ}
open MeasureTheory EvalGood

variable {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
  {fiber : Ω → Geo finiteKit} {F : ∀ ω, PhysicalModel p (fiber ω)}
  {reg : ∀ {A}, State G A → Prop}
  {π : ∀ ω {A}, State G A → State (fiber ω) A}


private lemma batch_loom {I : Type} {G : I → Geo finiteKit} [∀ i, Split (G i)]
    (b : Batch G) (L : Loom finiteKit)
    {x : ∀ i, State (G i) L.reg} (hx : b.mark x) (T : ℝ) :
    b.mark (fun i => L.read T (x i)) :=
  let h := batch_heat b (batch_heat b (batch_heat b hx L.a T) L.u T) L.v T
  b.erase (b.push L.m.coord (b.warm (-T) (batch_heat b h L.n.compl T)))

section

variable (q : EvalSetup w G μ fiber reg π) (r : Relay P F reg π)
  (hp : Player P w) (hm : m.Valid)
  [Panel]
include q r hp hm

lemma eval_short [EvalAPI] (ht : 0 ≤ t) (b : Fr.Bounds e.g e.b N t) :
    reg (video N P m e t) ∧
    (∀ ω, π ω (video N P m e t) = video N (F ω) m e t) ∧
    Continuous (fun ω => bill N (F ω) m e t) := by
  obtain ⟨h,v⟩ := r.point e b ht
  have k := q.laws ((hp.play ι).ok e hm ht b) h
  simp_rw [video,bill,← v]
  exact ⟨k.regular,k.eval_compress,k.continuous_cost⟩

lemma eval_long [ThermalNaturalAPI] [RealAPI] [FiniteAPI] [BraidAPI]
    (ht : 0 ≤ t) (b : Fr.Bounds e.g e.b N t) (a : Bow ι) :
    reg (a.live (wheel N P e t) m) ∧
    ∀ ω, π ω (a.live (wheel N P e t) m) = a.live (wheel N (F ω) e t) m := by
  obtain ⟨h,v⟩ := r.point e b ht
  have : ∀ i, Split (family G fiber i) := fun i => (q.warm.good i).split
  have k := (hp.play ι).ok e (a.valid hm) ht b
  have ok : ∀ i, OK w (a.msg m) e.dest t (orbit π (e.point P N t) i)
    | none => k
    | some ω => q.fiber_ok k h ω
  have mark := q.warm.mark_observe ok (q.toEvalGood.mark_orbit h)
    (fun _ => (a.braid M).read _ t) (fun i => BraidAPI.probe _ _ (ok i).good t ht _)
    (fun hx => batch_loom _ ((a.braid M).loom _ _) hx t)
  simp only [Bow.live,Dial.YA,wheel,← v]
  exact mark

end

private lemma trim (q : EvalGood G μ fiber reg π) {f : Ω → ℝ} (c : Continuous f)
    (h : ∀ η > 0, ∃ (a : ℝ) (x y : State G M), 0 ≤ a ∧ reg x ∧ reg y ∧ a * dist x y ≤ η ∧
      ∀ ω, f ω ≤ a * dist (π ω x) (π ω y)) (ω) : f ω ≤ 0 := by
  let g := fun ω => max (f ω) 0 ^ 2
  have cg : Continuous g := (c.max continuous_const).pow _
  have ig : Integrable g μ := cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have p : 0 ≤ g := fun _ => sq_nonneg _
  have z : g = 0 := by
    apply Measure.eq_of_ae_eq (μ := μ) _ cg continuous_const
    apply (integral_eq_zero_iff_of_nonneg p ig).mp
    refine le_antisymm (le_of_forall_pos_le_add fun η he => ?_) (integral_nonneg p)
    obtain ⟨a,x,y,ha,hx,hy,d,k⟩ := h _ (Real.sqrt_pos.mpr he)
    have i := (((q.dist_continuous hx hy).pow 2).integrable_of_hasCompactSupport (μ := μ)
      (HasCompactSupport.of_compactSpace _)).const_mul (a^2)
    simp only [Pi.pow_apply] at i
    apply (integral_mono ig i fun ω => by
      rw [← mul_pow]
      unfold g
      gcongr
      exact max_le (k ω) (by positivity)).trans
    rw [integral_const_mul,q.integral_dist_sq hx hy, ← mul_pow,zero_add]
    exact (pow_le_pow_left₀ (by positivity) d 2).trans_eq (Real.sq_sqrt he.le)
  simpa [g] using congrFun z ω

variable [Panel] [ThermalNaturalAPI] [RealAPI] [FiniteAPI] [BraidAPI]
  [EvalAPI] [RayAPI] [StructuralAPI]

lemma eval_activation (q : EvalSetup w G μ fiber reg π) (r : Relay P F reg π)
    (hp : Player P w) (hf : ∀ ω, Player (F ω) w) (hm : m.Valid)
    (x : ℝ → State G M) (xr : ∀ T, reg (x T)) (xz : x 0 = 0)
    (ray : ∀ T, 0 < t → t ≤ T → interp 0 (x T) (t/T) = x t)
    (tracks : ∀ η > 0, ∀ S : ℝ, ∃ (a : Bow ι) (T : ℝ) (f : Env p ι),
      S ≤ T ∧ Fr.Bounds f.g f.b N T ∧ f.Λ = Λ ∧
      dist (x T) (a.live (wheel N P f T) m) ≤ η * T)
    (net : Netting Λ N R) (pe : m.Peels R ε H) (ep : 0 ≤ ε)
    (ht : 0 ≤ t) (hd : 0 ≤ δ)
    (he : e.Λ = Λ) (b : Fr.Bounds e.g e.b N t)
    {ω} (c : bill N (F ω) m e t ≤ δ * t * w) :
    dist (π ω (x t)) (played (F ω) m Λ N t) ≤ leeway ι M ε δ * t * √w := by
  rw [played_video (hf ω) hm ht b he]
  rcases ht.eq_or_lt with ht|ht
  · subst t
    rw [video_zero (hf ω) hm b,xz,q.eval_zero,dist_self,mul_zero,zero_mul]
  obtain ⟨g,u,s,hs,coarse,n⟩ := net
  obtain ⟨vr,ve,bc⟩ := eval_short q r hp hm ht.le b
  have pos := mul_pos ht hp.good.pos
  let d i := max δ (bill N (F i) m e t / (t*w))
  have cd : Continuous d := continuous_const.max (bc.div_const _)
  have ck : Continuous (leeway ι M ε) := by unfold leeway pairFactor; fun_prop
  have cg := (q.dist_continuous (xr t) vr).sub (((ck.comp cd).mul continuous_const).mul
    continuous_const : Continuous (fun i => leeway ι M ε (d i) * t * √w))
  have eq : d ω = δ := max_eq_left ((div_le_iff₀ pos).mpr (c.trans_eq (mul_assoc ..)))
  rw [← ve,← eq]
  apply sub_nonpos.mp
  apply trim (M := M) q.toEvalGood cg _ ω
  intro η he'
  obtain ⟨a,T,f,l,long,ef,k⟩ := tracks (η/t) (by positivity) (max t s)
  obtain ⟨le,le'⟩ := max_le_iff.mp l
  have hT := ht.trans_le le
  obtain ⟨lr,lv⟩ := eval_long q r hp hm hT.le long a
  refine ⟨t/T,_,_,by positivity,xr T,lr,
    ((mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ t/T))).trans_eq (by field_simp),?_⟩
  intro i
  have rc : interp 0 (π i (x T)) (t/T) = π i (x t) := by
    rw [← ray T ht le,q.eval_interp i _ (q.reg_zero _) (xr T),q.eval_zero]
  have di : 0 ≤ d i := hd.trans (le_max_left ..)
  have ci : bill N (F i) m e t ≤ d i * t * w := by
    rw [mul_assoc,← div_le_iff₀ pos]
    exact le_max_right ..
  simp only [Pi.sub_apply,ve,lv]
  rw [← rc,sub_le_iff_le_add']
  exact touch (hf i) hm ht b he (g := ⟨Λ,g,u⟩) hs coarse rfl n pe ep le le' long ef a _ di ci

variable {B : Base} {S : Sky finiteKit B.R} {U : House B S E}

theorem activate [LightAPI] [B.Regular] [S.Good] [S.Grouped]
    [B.R.Grouping] [B.R.GroupingEval]
    (l : U.Lit) : Activation U := by
  constructor
  intro _ _ _ _ j _ _ _ x hm tr _ _ _ n pe ep ω hv t _ ht hd e he b c
  have := l.good
  obtain ⟨ω,rfl⟩ := from_spot hv
  have k := spot_sector B j.2
  have br : Bright S U.w := ⟨Arena.Good.pos (D := U.D),l.rate⟩
  rw [← S.periscope_sun k]
  refine eval_activation (br.periscope k) (l.relay j) (Arena.Good.player (D := U.D) j)
    (fun _ => l.player _ _) hm (fun t => S.sun _ (dilate t x)) (fun _ => Sky.Good.reg_sun ..)
    (by rw [zero_dilate,Solar.map_zero]) ?_ ?_ n pe ep ht hd he b c
  · intro T ht le
    have h := ht.trans_le le
    have a : 0 ≤ t/T := by positivity
    rw [← Solar.map_interp_zero,interp_zero_left _ a ((div_le_one h).mpr le),
      dilate_dilate _ a h.le,div_mul_cancel₀ _ h.ne']
  · intro η hy s
    obtain ⟨_,_,_,le,v,p⟩ := tr η hy s
    exact ⟨_,_,_,le,v,rfl,p⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN ArithmeticIntersections LatticeModifications Compression

theorem House.thermal {B : Base} {S : Sky finiteKit B.R} [S.Good] {E : GField}
    {H : House B S E} (l : H.Lit) [LightAPI] [ThermalAPI] [ThermalNaturalAPI] : H.D.Thermal := by
  have := l.good
  have := Arena.Good.world (D := H.D)
  have br : Bright S H.w := ⟨Arena.Good.pos (D := H.D),l.rate⟩
  intro _ _ _ b u
  refine ⟨le_antisymm ((br.sun_transfer (B.prime ⟨2,Nat.prime_two⟩)).state b u zero_le_one).1
    (WorldLaw.height_nonneg _),fun j t ht => ?_⟩
  have e : dilate t (b.state S.gen u 1) = b.state S.gen u t := by
    rcases le_total t 1 with h|h
    · rw [← interp_zero_left _ ht h,← br.gen.thermal.ray _ _ zero_le_one ht h,mul_one]
    · have pos := zero_lt_one.trans_le h
      have a : 0 ≤ t⁻¹ := by positivity
      have k := br.gen.thermal.ray b u ht a (inv_le_one_of_one_le₀ h)
      rw [inv_mul_cancel₀ pos.ne',interp_zero_left _ a (inv_le_one_of_one_le₀ h)] at k
      rw [k,dilate_dilate _ ht a,mul_inv_cancel₀ pos.ne',one_dilate]
  exact (congrArg (fun x => S.sun (spot B j.2) x) e).trans ((br.sun_transfer _).state b u ht).2

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
