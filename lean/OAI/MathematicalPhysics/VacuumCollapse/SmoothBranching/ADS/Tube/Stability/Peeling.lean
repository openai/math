module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastTubeStabilityParade

/-!
# Peeling off aligned currents

In the negative-norm argument, even the low-frequency equations
see the waves. Their current can be replaced to requisite accuracy
by an aligned source along each sheet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Toll.Ring Toll.Tactic DecArith FilterAll RealArith

open Ultra Filter CEFE Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

open CEFE.FormCalc

variable [Setup]

open Toll Lines

variable [Ready] [Pick] [SlabAPI] [LocAPI]

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {d a b : ℝ} {f : HF E} {g : HF F} {L : E → F → G}

lemma thin_payment (hd : 0 < d) (h : IsBilinearMap ℝ L)
    (hf : Thin d a f) (hg : Cash 0 b g) :
    Cash 1 (d+(a+b)) (fun x => L (f x) (g x)) := by
  have hf₀ : Cash 0 (a+b) (fun x => L (f x) (g x)) := by toll [h,hf.peak,hg]
  refine cash_local hd hf₀.quiet hf₀.sea fun c _ hc => ?_
  toll [h,hf.out c hc,hg.sea.shrink (out_sub c),hc]

@[toll_rule]
lemma narrowCash : Times (narrow 1) (vault 0) (vault 1) (some 1) :=
  fun h hf hg => (thin_payment zero_lt_one h hf hg).mono (by simp only [bump]; darith)

lemma cold_payment (h : IsBilinearMap ℝ L) (hf : Cold a f) (hg : Cash 1 b g) :
    Cash 1 (a+b+0.1) (fun x => L (f x) (g x)) := by
  refine product_step h hf.peak.fine hg (fun z hz => ?_)
    (fun i z hz => (thin_payment (by norm_num : (0:ℝ) < 0.1) h (hf.pd i) hz).mono (by darith))
  change Cash 0 b z at hz
  change Cash 0 (a+b+0.1) _
  toll [h,hf,hz]

@[toll_rule]
lemma frostCash : Times frost (vault 1) (vault 1) (some 0.1) :=
  fun h hf hg => cold_payment h hf hg

end

/-! ## Regime -/

/-- Negative-norm argument context, used in two regimes:
β=0 and β>0. -/
structure Down (β : ℝ) (u v : HF Split) : Prop where
  low : 0 ≤ β
  hi : β ≤ 0.05
  backdrop : Backdrop u
  trial : Trial u v
  exactTest : ExactTest u v
  pot : Cash 0 β (Split.a ∘ v)

variable {u v : HF Split} {β : ℝ}

section
omit [LocAPI] [SlabAPI]

lemma crisp_beam (s : Bool) : Crisp 19 (beam s) :=
  firm_of_season (beam_spot s).fine (fun _ => beam_season s)

lemma crisp_optic (s : Bool) : Crisp 19 (optic s) :=
  firm_of_season (optic_spot s).fine (fun _ => optic_season s)

omit [Ready] in
lemma crisp_static {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : [UIdx] → [Load] → Fld E} (h : Static f) :
    Crisp 19 f :=
  firm_of_season h.spot.fine (fun _ => h.season)

namespace Down

lemma conn (h : Down β u v) :
    Cash 0 2 (Split.U ∘ v) :=
  Cash.of_sea h.trial.connection h.trial.loomU.quiet

lemma tractor (h : Down β u v) :
    Cash 0 2 (Split.I ∘ v) :=
  Cash.of_sea h.trial.tractor h.trial.loomI.quiet

lemma coframe (h : Down β u v) :
    Cash 0 2 (Split.e ∘ v) :=
  Cash.of_sea h.trial.coframe h.trial.tuneE.quiet

lemma neg (h : Down β u v) :
    Cash 1 2 v := by
  change Cash 1 2 (fun x => ((v x).I,(v x).U,(v x).b,(v x).a))
  toll [h.conn.up,h.tractor.up,h.trial.negA,h.trial.negB]

omit [Ready] in
lemma all (h : Down β u v) : Sea β v := by
  change Sea β (fun x => ((v x).I,(v x).U,(v x).b,(v x).a))
  toll [h.trial.tractor,h.trial.connection,h.trial.b,h.pot.sea,h.hi]

end Down
end

/-! ## Polarization in current interactions -/

variable {s : Bool} {w₀ : Hy Verse}

lemma Down.coupled (h : Down β u v) {a z : HF ℝ} (ha : Thin 1 0 a)
    (hz : Thin 1 2 z) (hd : Thin 1 1 (fun x => parts z x - a x • optic s x)) :
    Cash 1 (2+β) (fun x => a x • Wave.kin (frame x) (optic s x) (v x).a) := by
  let k : HF (Two HP) := fun x => kinetic (u x).e (v x).a
  have hk : Cash 0 β k := by unfold k; toll [h.pot,h.backdrop.coframe_even]
  have hdk : Cash 0 0 (extD alt₂ k) :=
    Cash.of_sea (h.trial.kinetic_bound h.backdrop) (filter_all _ => (¡hk.quiet).extD alt₂)
  have h₁ : Cash 0 (2+β) (fun x => z x • k x) := by toll [hk,hz.peak]
  have he : Cash 0 (1.9+β) (fun x => kinetic ((u x).e - (refSol x).e) (v x).a) := by
    have hn : Peak slab 1.9 (fun x => (u x).e - (refSol x).e) := h.backdrop.near
    toll [hn,h.pot]
  have hc : Cash 1 (2+β) (fun x => z x • extD alt₂ k x +
      wedge₂ (parts z x - a x • optic s x) (k x) +
      wedge₂ (a x • optic s x) (kinetic ((u x).e - (refSol x).e) (v x).a)) := by
    toll [hz,hdk,hd,hk,ha,(optic_spot s).peak,he,h.hi]
  refine ((h₁.edge alt₂).sub hc).congr ?_
  filter_upwards [hk.fine,hz.peak.fine] with _ hk hz
  rw [extD_latch _ hz hk]
  funext x
  rw [Pi.sub_apply, kin_edge,d₂_long]
  have ra : alt₂ (long4 (parts z x) (k x)) = _ := d₂_long ..
  rw [ra,show colegs (frame x) = (refSol x).e from rfl]
  dsimp only [k]
  tollring

omit [Ready] [SlabAPI] [LocAPI] in
lemma thin_array {f : HF (V 4)} {a : ℝ}
    (h : ∀ i, Thin 1 a (fun x => f x i)) : Thin 1 a f := by
  have hf : Ev (Fine f) := (eventually_all.mpr fun i => (h i).peak.fine).mono fun _ hi => .pi hi
  exact ⟨⟨hf, fun hx => Size.pi fun i => (h i).peak.val hx⟩,
    fun c hc => ⟨hf, fun hx => Size.pi fun i => ((h i).out c hc).val hx⟩⟩

lemma Down.hand (h : Down β u v) (hw : Sung s w₀)
    {L : Pot → ℝ} (hb : IsLinearMap ℝ L) :
    Cash 1 (2+β) (fun x => L (w₀.cymbal x) • Wave.kin (frame x) (optic s x) (v x).a) := by
  have hz := hw.potential.hummed hw.score
  refine h.coupled ((hw.potential.buzzed hw.score).map hb).thin (hz.map hb).thin
    (thin_array fun i => ((((hw.potential.hum_slide hw.score i).map hb).congr ?_).thin))
  filter_upwards [hz.peak.fine] with _ hf
  funext x
  rw [Pi.sub_apply,hb.map_sub,hb.map_smul,smul_eq_mul,mul_comm]
  rw [← congrFun (hf.pdMap hb i) x]
  rfl

variable [SymAPI]

attribute [local toll_rule] bi_eval

lemma Down.defect (h : Down β u v) (hw : Sung s w₀) :
    Cash 1 (2+β) (fun x => JC (refSol x).e (w₀.cymbal x)
      (clear s x (Wave.kin (frame x) (optic s x) (v x).a))) := by
  let b := Module.finBasis ℝ Pot
  let p : HF (Tri HP) := fun x => Wave.kin (frame x) (optic s x) (v x).a
  refine (Cash.sum (s := Finset.univ)
    (a := fun i x => JC (refSol x).e (b i) (clear s x ((b.coord i (w₀.cymbal x)) • p x)))
    (fun i _ => ?_)).congr (.of_forall ?_)
  · have hb : Cash 1 (2+β) (fun x => (b.coord i (w₀.cymbal x)) • p x) :=
      h.hand hw (b.coord i).isLinear
    have he := crisp_coframe.even.low (j := 1) (by decide)
    have hc := ((crisp_static (SymAPI.clear s)).even.low (j := 1) (by decide))
    unfold JC
    exact Cash.map (Rules.bi.pair12.toLinearMap (b i)).isLinear (by toll [he,hc,hb])
  · intro
    funext x
    simp only [Finset.sum_apply, map_smul, JC, Rules.bi.kinetic.smul_right,
      Rules.bi.pair12.smul_right, ← Rules.bi.pair12.smul_left]
    exact (map_sum (Rules.bi.pair12.toLinearMap.flip _) _ _).symm.trans
      (congrArg _ (b.sum_repr _))

def cropped [Load] (s : Bool) (a : Fld Pot) := fun x => polaroid s x (a x)

def ribbon [Load] (s : Bool) (w₀ : Verse) (v : Fld Split) :=
  fun x => JC (refSol x).e (cropped s w₀.cymbal x) (cropped s (Split.a ∘ v) x)

def pulse [Load] (s : Bool) (w₀ : Verse) (v : Fld Split) :=
  fun x => readPP s x (ribbon s w₀ v x)

def thread [Load] (s : Bool) (q : Fld ℝ) :=
  fun x => q x • whole s x

/-- Localization of the effective source coefficient. -/
structure Filament (s : Bool) (β : ℝ) (q : HF ℝ) : Prop where
  mass : Cash 0 β q
  supp : Ev (InTube s q)
  rapid (c : ℝ) : c < 1 → Ghost (Surf (outskirts s c)) q

section
omit [LocAPI]

omit [SlabAPI] in
lemma Sung.cropped_bound (hw : Sung s w₀) :
    Shrill s 0 (cropped s w₀.cymbal) := by
  have ha : Shrill s 0 w₀.cymbal := hw.verse false
  unfold cropped polaroid Wave.kin
  toll [ha,(SymAPI.clear s).spot.peak,spot_frame.peak,(optic_spot s).peak]

lemma Down.cropped_bound (h : Down β u v) (s : Bool) :
    Cash 0 β (cropped s (Split.a ∘ v)) := by
  unfold cropped polaroid Wave.kin
  toll [h.pot,(SymAPI.clear s).spot.peak,spot_frame.peak,(optic_spot s).peak]

omit [SlabAPI] in
lemma Sung.ribbon_eq (hw : Sung s w₀) (v : HF Split) :
    Ev (slab.EqOn (ribbon s w₀ v) (thread s (pulse s w₀ v))) := by
  filter_upwards [SymAPI.illuminates,hw.cropped_bound.supp,loaded] with _ hi hs hl x hx
  by_cases hm : x ∉ closure (tube s (r/2))
  · simp only [thread,pulse,ribbon,hs x hm,JC]
    tollring
  · have hu := hi s x ⟨hx,hl.closure_tube (by darith [Setup.r_pos]) (not_not.mp hm)⟩
    exact hu.JC_whole (polaroid_polar hu _) (polaroid_polar hu _)

lemma Down.ribbon_bound (h : Down β u v) (hw : Sung s w₀) :
    Cash 0 β (ribbon s w₀ v) := by
  unfold ribbon JC
  toll [hw.cropped_bound.peak,h.cropped_bound s,crisp_coframe.peak]

lemma Down.filament (h : Down β u v) (hw : Sung s w₀) :
    Filament s β (pulse s w₀ v) := by
  have hr := (SymAPI.readPP s).spot.peak
  constructor
  · unfold pulse; toll [h.ribbon_bound hw,hr]
  · filter_upwards [hw.cropped_bound.supp] with _ hh x hx
    simp only [pulse,ribbon,JC,hh x hx]
    tollring
  · intro c hc
    have inc : Ev (outskirts s c ⊆ slab) := .of_forall fun hx => hx.1
    unfold pulse ribbon JC
    toll [hw.cropped_bound.rapid c hc,crisp_coframe.peak.shrink inc,
      (h.cropped_bound s).sea.shrink inc,hr.shrink inc]

lemma thread_bound {q : HF ℝ} (hq : Cash 0 β q) (s : Bool) :
    Cash 0 β (thread s q) := by
  unfold thread
  toll [hq,(SymAPI.whole s).spot.peak]

end

lemma Down.shapes (h : Down β u v) (hw : Sung s w₀) :
    Cash 1 (2+β) (fun x => JC (refSol x).e (w₀.cymbal x) (v x).a - thread s (pulse s w₀ v) x) := by
  have hc : Shrill s 1 (fun x => Wave.kin (frame x) (optic s x) (w₀.cymbal x)) :=
    hw.verse_kin false
  have ha : Cash 1 (2+β) (fun x => JC (refSol x).e
      (clear s x (Wave.kin (frame x) (optic s x) (w₀.cymbal x)))
      (cropped s (Split.a ∘ v) x)) := by
    unfold JC
    toll [hc.thin,(SymAPI.clear s).spot.peak,h.cropped_bound s,crisp_coframe.peak]
  have hr : Cash 1 (2+β) (ribbon s w₀ v - thread s (pulse s w₀ v)) :=
    Cash.eqOn Bond.zero ((h.ribbon_bound hw).sub (thread_bound (h.filament hw).mass s)).quiet
      ((hw.ribbon_eq v).mono fun he _ hx => (sub_eq_zero.mpr (he hx)).symm)
  refine (((h.defect hw).add ha).add hr).congr (.of_forall (funext fun x => ?_))
  simp only [Pi.add_apply,Pi.sub_apply,ribbon,cropped,polaroid,Function.comp_apply,JC]
  tollring

/-! ## Reassembling the current -/

abbrev Strings := Bool → Fld ℝ

def harp [Load] (q : Strings) : Fld Current :=
  thread false (q false) + thread true (q true)

def firstJ (u v : Fld Split) :=
  fun x => J₁ (u x) (v x)

structure TunedHarp (β : ℝ) (u v : HF Split) (q : Hy Strings) : Prop where
  filament (s : Bool) : Filament s β (q s)
  error : Cash 1 (2+β) (firstJ u v - harp q)

section
omit [Ready] [SlabAPI] [LocAPI] [SymAPI]

lemma Backdrop.pot_thin (h : Backdrop u) : Thin 1 0 (Split.a ∘ u) := by
  obtain ⟨l,hl⟩ := h.waves
  obtain ⟨f,hf,he⟩ := hl.potential
  have hf : Thin 1 0 f := .of_peak hf.peak (by darith) le_rfl
  simp only [sum_pair _ false,Bool.not_false] at he
  have hw (s : Bool) : Thin 1 0 (l s).cymbal := ((hl.sung s).verse false).thin
  refine Thin.congr ?_ (.of_forall (show ∀ [UIdx], _ from
    fun {_} => (congrArg (· + f) (sub_add_cancel ((Split.a ∘ u) - f)
      ((l false).cymbal + (l true).cymbal))).trans (sub_add_cancel ..)))
  toll [he,hw false,hw true,hf]

end

omit [SymAPI] in
lemma Down.unmask (h : Down β u v) :
    Cash 1 (2+β) (fun x => firstJ u v x - JC (refSol x).e (u x).a (v x).a) := by
  have hd : Peak slab 1.9 (fun x => (u x).e - (refSol x).e) := h.backdrop.near
  have hk : Cash 0 2 (fun x => kinetic (v x).e (u x).a) := by
    toll [h.coframe,h.backdrop.peak]
  refine Cash.congr (f := fun x => JC ((u x).e - (refSol x).e) (u x).a (v x).a +
    waveCurrent (v x).e (u x).a) ?_ (.of_forall (funext fun x => ?_))
  · simp only [current_eq,JC]
    toll [h.backdrop.pot_thin,h.pot,hd,hk,h.hi]
  · unfold firstJ J₁ JC
    tollring

lemma Down.peelJ (h : Down β u v) :
    ∃ q : Hy Strings, TunedHarp β u v q := by
  obtain ⟨l,hl⟩ := h.backdrop.waves
  obtain ⟨f,hf,he⟩ := hl.potential
  simp only [sum_pair _ false,Bool.not_false] at he
  have hc : Cash 1 (2+β) (fun x => JC (refSol x).e (f x) (v x).a) := by
    unfold JC
    toll [hf,crisp_coframe.even.low (j := 1) (by decide),h.trial.negA,h.hi]
  have he : Cash 1 (2+β) (fun x => JC (refSol x).e
      ((Split.a ∘ u - f - ((l false).cymbal + (l true).cymbal)) x) (v x).a) := by
    unfold JC
    toll [he,h.pot,crisp_coframe.peak]
  refine ⟨fun s => pulse s (l s) v, fun s => h.filament (hl.sung s),
    ((((h.unmask.add he).add hc).add (h.shapes (hl.sung false))).add
      (h.shapes (hl.sung true))).congr (.of_forall (funext fun x => ?_))⟩
  simp only [Pi.add_apply,Pi.sub_apply,Function.comp_apply,harp,JC]
  tollring

section
omit [SymAPI]

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {a b : ℝ} {f : HF E} {g : HF F} {L : E → F → G}

structure Strand (a : ℝ) (f : HF E) : Prop where
  value : Cash 0 a f
  rapid (c : ℝ) : c < 1 → Ghost (Surf (outskirt c)) f

omit [Ready] [LocAPI] [SlabAPI] in
lemma Filament.strand {q : HF ℝ} (hq : Filament s β q) :
    Strand β q :=
  ⟨hq.mass, fun c hc a =>
    (hq.rapid c hc a).shrink (.of_forall fun hx => ⟨hx.1,hx.2 s⟩)⟩

omit [SlabAPI] in
lemma Strand.pays (hf : Strand a f) : Cash 1 (1+a) f :=
  cash_local zero_lt_one hf.value.quiet hf.value.sea fun c _ hc => hf.rapid c hc _

omit [LocAPI] in
lemma Strand.bi (h : IsBilinearMap ℝ L) (hf : Peak slab a f) (hg : Strand b g) :
    Strand (a+b) (fun x => L (f x) (g x)) :=
  ⟨by toll [h,hf,hg.value],
   fun c hc => by toll [h,hf.shrink (out_sub c),hg.rapid c hc]⟩

end

variable {q : Hy Strings}

omit [LocAPI] in
lemma TunedHarp.strand (hj : TunedHarp β u v q) : Strand β (harp q) :=
  ⟨(thread_bound (hj.filament false).mass false).add (thread_bound (hj.filament true).mass true),
   fun c hc => by
    have h (s) := (SymAPI.whole s).spot.peak.shrink (out_sub c)
    unfold harp thread
    toll [h false,h true,(hj.filament false).strand.rapid c hc,(hj.filament true).strand.rapid c hc]⟩

/-! ## Effective lower order -/

def bare (u v : Split) : Res :=
  (tAct u.U v.I, Fc u.U v.U + Fb u.I v.b, Gb u.U v.b, Hb u.U v.b)

def pairK (u : Split) (k : Two HP) : Res :=
  (0,Fℓ u.I k,Gℓ u.U k,Hℓ u.U k)

def rain (u : Split) (j : Current) : Res :=
  (0,0,GJ u.I j,HJ u.I j)

def handle (u : Split) : Split := (u.I,u.U,0,0)
def spine (u : Split) : Split := (u.I,u.U,u.b,0)

def steady (r v : Split) :=
  bare (handle v) (spine r) + bare (handle r) (spine v) + pairK (handle r) (kinetic r.e v.a)

section
open scoped PolyFamily
omit [Setup] [Ready] [Pick] [SlabAPI] [LocAPI] [SymAPI]

@[toll_rule] lemma bare_bi : IsBilinearMap ℝ bare := by poly_fam
@[toll_rule] lemma pairK_bi : IsBilinearMap ℝ pairK := by poly_fam
@[toll_rule] lemma rain_bi : IsBilinearMap ℝ rain := by poly_fam

lemma linger_eq (u v : Split) (k : Two HP) (j : Current) :
    linger u v k j = bare (handle u) (spine v) + pairK (handle u) k + rain (handle u) j := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change tAct u.U v.I = tAct u.U v.I + 0 + 0
    simp
  · exact (add_zero (Fc u.U v.U + Fb u.I v.b + Fℓ u.I k)).symm

def baseNote (r v : Split) := kinetic r.e v.a
def lowerFault (r u v : Split) (j : Current) :=
  low₁ u v - (steady r v + rain (handle r) j)

lemma lowerFault_eq (r u v : Split) (j : Current) :
    lowerFault r u v j =
      bare (handle v) (spine u - spine r) + bare (handle u - handle r) (spine v) +
      (pairK (handle v) u.ell + rain (handle v) u.J) +
      pairK (handle u - handle r) (baseNote r v) +
      pairK (handle u) (ell₁ u v - baseNote r v) +
      rain (handle u) (J₁ u v - j) + rain (handle u - handle r) j := by
  simp only [lowerFault,low₁,linger_eq,steady,baseNote]
  tollring

@[toll_rule] lemma handle_linear : IsLinearMap ℝ handle := by poly_fam
@[toll_rule] lemma spine_linear : IsLinearMap ℝ spine := by poly_fam

end

section
omit [SlabAPI] [LocAPI] [SymAPI]

lemma Down.cash_handle (h : Down β u v) :
    Cash 0 2 (Stability.handle ∘ v) := by
  change Cash 0 2 (fun x => ((v x).I,(v x).U,(0:Two LorAlg),(0:Pot)))
  toll [h.tractor,h.conn]

namespace Backdrop

omit [Ready]

lemma cold_frame (h : Backdrop u) :
    Cold 0 (fun x => (u x).e - (refSol x).e) :=
  (cold _).map Rules.linear.legs h.coldU

lemma cold_spine (h : Backdrop u) :
    Cold 0 (fun x => spine (u x) - spine (refSol x)) := by
  let a : HF Pot := fun _ => 0 - 0
  have ha : Cold 0 a := by
    simp only [a,sub_self]
    exact (cold _).gather.zero
  change Cold 0 (fun x => ((Split.I ∘ u - Split.I ∘ refSol) x,
    (Split.U ∘ u - Split.U ∘ refSol) x,(Split.b ∘ u - Split.b ∘ refSol) x,a x))
  toll [h.coldI,h.coldU,h.coldB,ha]

lemma cold_handle (h : Backdrop u) :
    Cold 0 (fun x => Stability.handle (u x) - Stability.handle (refSol x)) :=
  ((cold _).gather.congr ((cold _).map handle_linear h.cold_spine)
    (.of_forall (funext fun _ => handle_linear.map_sub ..)))

lemma peak_handle (h : Backdrop u) :
    Peak slab 1.9 (fun x => Stability.handle (u x) - Stability.handle (refSol x)) := by
  change Peak slab 1.9 (fun x => ((Split.I ∘ u - Split.I ∘ refSol) x,
    (Split.U ∘ u - Split.U ∘ refSol) x,(0:Two LorAlg)-0,(0:Pot)-0))
  toll [h.tractor,h.connection]

lemma thin_ell (h : Backdrop u) : Thin 1 0 (Split.ell ∘ u) := by
  unfold Function.comp Split.ell
  toll [h.peak,h.pot_thin]

lemma thin_J (h : Backdrop u) : Thin 1 0 (Split.J ∘ u) := by
  simp only [Function.comp_def,Split.J,current_eq,JC]
  toll [h.peak,h.pot_thin]

end Backdrop

lemma Backdrop.even_handle (h : Backdrop u) :
    Evenly 1 0 (handle ∘ u) := by
  have hc := h.cold_handle.even
  have hr : Evenly 1 0 (handle ∘ refSol) := by toll [crisp_ref.even.low (j:=1) (by decide)]
  exact ((mint _ _ _).gather.congr ((mint _ _ _).gather.add hc hr) (.of_forall (sub_add_cancel ..)))

end

namespace Down

omit [SymAPI] in
lemma offnote (h : Down β u v) :
    Cash 1 (2+β) (fun x => ell₁ (u x) (v x) - baseNote (refSol x) (v x)) := by
  refine Cash.congr (f := fun x => kinetic ((u x).e - (refSol x).e) (v x).a +
    kinetic (v x).e (u x).a) ?_ (.of_forall (funext fun x => ?_))
  · toll [h.backdrop.cold_frame,h.trial.negA,h.backdrop.pot_thin,h.coframe,h.hi]
  · unfold ell₁ baseNote; tollring

omit [SymAPI] [LocAPI] in
lemma note (h : Down β u v) :
    Cash 1 2 (fun x => baseNote (refSol x) (v x)) := by
  unfold baseNote
  toll [crisp_coframe.even.low (j := 1) (by decide),h.trial.negA]

lemma fault (h : Down β u v) (hj : TunedHarp β u v q) :
    Cash 1 (2+β) (fun x => lowerFault (refSol x) (u x) (v x) (harp q x)) := by
  have hp := h.backdrop
  have he : Cash 1 (2+β) (fun x => J₁ (u x) (v x) - harp q x) := hj.error
  have hb := (Strand.bi rain_bi hp.peak_handle hj.strand).pays
  have hd : Cash 1 (2+β) (fun x =>
      pairK (handle (v x)) (u x).ell + rain (handle (v x)) (u x).J) := by
    toll [h.cash_handle,hp.thin_ell,hp.thin_J,h.hi]
  simp only [lowerFault_eq]
  toll [hp.cold_spine,hp.cold_handle,h.neg,h.cash_handle.up,hp.even_handle,h.note,h.offnote,
    he,hb,hd,h.hi]

end Down

def drift [Load] (v : Fld Split) : Fld Res :=
  fun x => steady (refSol x) (v x)

def storm [Load] (j : Fld Current) : Fld Res :=
  fun x => rain (handle (refSol x)) (j x)

def faults [Load] (u v : Fld Split) (j : Fld Current) : Fld Res :=
  fun x => linT u v x - lowerFault (refSol x) (u x) (v x) (j x)

def response [Load] (u v : Fld Split) (j : Fld Current) :=
  faults u v j - (drift v + storm j)

omit [Setup] [Ready] [Pick] [SlabAPI] [LocAPI] [SymAPI] in
/-- Exact right-side formula for exterior derivatives. -/
lemma response_eq [Load] (u v : Fld Split) (j : Fld Current) :
    response u v j = dHigh v (fun x => ell₁ (u x) (v x)) := by
  funext x
  simp only [response,Pi.sub_apply,Pi.add_apply,faults,linT,lowerFault,drift,storm]
  abel

section
omit [Ready] [Pick] [SlabAPI] [LocAPI] [SymAPI]

lemma linT_quiet [UIdx] {u v : Fld Split} (hu : Fine u) (hv : Quiet v) :
    Quiet (linT u v) := by
  have h₁ : Quiet (fun x => low₁ (u x) (v x)) := by
    simp only [low₁_eq,delay,delay₁,Split.ell,Split.J,J₁,current_eq,JC]
    tollq [hu,hv]
  refine Quiet.add ?_ h₁
  have hk : Quiet (fun x => ell₁ (u x) (v x)) := by tollq [hu,hv]
  have hi : Quiet (Split.I ∘ v) := by tollq [hv]
  have hc : Quiet (Split.U ∘ v) := by tollq [hv]
  have hb : Quiet (Split.b ∘ v) := by tollq [hv]
  exact hi.parts.pair ((hc.extD alt₁).pair ((hb.extD alt₂).pair (hk.extD alt₂)))

end

namespace Down

omit [Ready] [SlabAPI] [LocAPI] [SymAPI] in
lemma source (h : Down β u v) : Ghost (Cash 0) (linT u v) :=
  fun _ => Cash.of_sea (h.exactTest _) (filter_all _ => linT_quiet ¡h.backdrop.peak.fine ¡h.trial.quiet)

lemma errors (h : Down β u v) (hj : TunedHarp β u v q) :
    Cash 1 (2+β) (faults u v (harp q)) :=
  (h.source _).up.sub (h.fault hj)

omit [LocAPI] [SymAPI] in
lemma calm (h : Down β u v) : Cash 1 2 (drift v) := by
  unfold drift steady
  toll [h.neg,crisp_ref.even.low (j := 1) (by decide)]

lemma wind (h : Down β u v) (hj : TunedHarp β u v q) :
    Cash 1 (1+β) (response u v (harp q)) := by
  unfold response storm
  toll [h.errors hj,h.calm,h.hi,crisp_ref.even.low (j := 1) (by decide),hj.strand.pays]

lemma curvature (h : Down β u v) :
    Cash 0 (1+β) (Split.b ∘ v) := by
  obtain ⟨q,hj⟩ := h.peelJ
  have hw := h.wind hj
  simp only [response_eq] at hw
  have hg := hw.map Rules.linear.Res.G
  exact h.trial.loomB.cash hg

end Down

def squall [Load] (j : Fld Current) := -(Res.H ∘ storm j)

def layer [Load] (u v : Fld Split) (j : Fld Current) :=
  Res.H ∘ (faults u v j - drift v)

def upper (u v : Fld Split) := fun x => ell₁ (u x) (v x)

section
omit [Setup] [Ready] [Pick] [SlabAPI] [LocAPI] [SymAPI]

lemma kinetic_response [Load] (u v : Fld Split) (j : Fld Current) :
    extD alt₂ (upper u v) = squall j + layer u v j := by
  change Res.H ∘ dHigh v (fun x => ell₁ (u x) (v x)) = _
  rw [← response_eq u v j]
  funext x
  simp only [Function.comp_apply,response,squall,layer,Pi.add_apply,Pi.neg_apply,Pi.sub_apply]
  tollring

def chimney [Load] (q : Fld ℝ) := fun x => (refSol x).I.Ω * q x

lemma harp_squall [Setup] [Load] (q : Strings) :
    squall (harp q) = ∑ s, hank s (chimney (q s)) := by
  rw [sum_pair _ false]
  funext x i
  change -((0 : V 4), -(refSol x).I.Ω • (q false x • whole false x i + q true x • whole true x i)) =
    ((0 : V 4), (_ * q false x) • _) + ((0 : V 4), (_ * q true x) • _)
  exact Prod.ext (by simp) (by simp [smul_add,mul_smul]; exact add_comm ..)

end

namespace Down

omit [LocAPI] [SymAPI] in
lemma upper_bound (h : Down β u v) : Cash 0 β (upper u v) := by
  unfold upper ell₁
  toll [h.backdrop.peak,h.pot,h.coframe,h.hi]

lemma kinetic_approx (h : Down β u v) (hj : TunedHarp β u v q) :
    Cash 1 1.8 (soundboard refSol v - squall (harp q)) := by
  let L : HF (Two HP) := fun x => baseNote (refSol x) (v x)
  have hd : Cash 0 1.8 (upper u v - L) := by
    have hn : Peak slab 1.9 (fun x => (u x).e - (refSol x).e) := h.backdrop.near
    refine Cash.congr (f := fun x => kinetic ((u x).e - (refSol x).e) (v x).a +
      kinetic (v x).e (u x).a) ?_ (.of_forall (funext fun x => ?_))
    · toll [hn,h.pot,h.backdrop.peak,h.coframe,h.low]
    · simp only [L,upper,Pi.sub_apply,ell₁,baseNote]
      tollring
  have hp : Cash 1 1.8 (layer u v (harp q)) := by
    unfold layer; toll [h.errors hj,h.calm,h.low]
  refine (hp.sub (hd.edge alt₂)).congr ?_
  filter_upwards [h.upper_bound.fine,h.note.fine] with _ hu hl
  change _ = extD alt₂ L - _
  rw [extD_sub _ hu hl,kinetic_response u v (harp q)]
  abel

end Down

lemma Trial.peeled (h : Backdrop u) (t : Trial u v) (ex : ExactTest u v) :
    ∃ q : Hy (Bool → Fld ℝ),
      Cash 1 1.8 (soundboard refSol v - ∑ s, hank s (q s)) ∧
      (∀ s, Sea 0 (q s)) ∧
      ∀ s, ∀ c : ℝ, c < 1 → Ghost (Surf (outskirts s c)) (q s) := by
  have hd : Down 0 u v := ⟨le_rfl,by norm_num,h,t,ex,Cash.of_sea t.pot t.negA.quiet⟩
  obtain ⟨q,hj⟩ := hd.peelJ
  refine ⟨fun s => chimney (q s), ?_, fun s => ?_, fun s c hc => ?_⟩
  · simpa only [harp_squall] using hd.kinetic_approx hj
  · unfold chimney; toll [crisp_ref.peak,(hj.filament s).mass.sea]
  · have inc : Ev (outskirts s c ⊆ slab) := .of_forall fun hx => hx.1
    unfold chimney; toll [crisp_ref.peak.shrink inc,(hj.filament s).rapid c hc]

omit [Ready] [SlabAPI] [LocAPI] [SymAPI] in
lemma Trial.located (t : Trial u v) : Held active 0 v :=
  ⟨t.all, t.known.mono fun h _ hx hh =>
    h ⟨hx,.inl ((le_of_not_ge (fun hg => hh ⟨hx,hg⟩)).trans zero_le_one)⟩⟩

/-! ## Source conservation law -/

def outlet [Load] (v : Fld Split) (j : Fld Current) :=
  fun x => -connJ (refSol x).U (j x) - pair22 (refSol x).b (baseNote (refSol x) (v x))

def tail₁ (u v : Split) (r s : Res) :=
  pair13 u.a (s.H + leakF u.a s + leakF v.a r) + pair13 v.a (r.H + leakF u.a r)

def tailFlow (u v : Fld Split) :=
  fun x => tail₁ (u x) (v x) (T u x) (linT u v x)

namespace Down

omit [Ready] [SlabAPI] [LocAPI] [SymAPI] in
lemma tail (h : Down β u v) :
    Ghost (Cash 0) (tailFlow u v) := by
  have hg : Ghost Sea (fun x => leakF (v x).a (T u x)) := by
    toll [h.trial.located,h.backdrop.residual]
  have hh : Ghost Sea (fun x => pair13 (v x).a ((T u x).H + leakF (u x).a (T u x))) := by
    have inc : Ev (active ⊆ slab) := .of_forall fun hx => hx.1
    toll [h.trial.located,h.backdrop.peak.shrink inc,h.backdrop.residual]
  have hs : Ghost Sea (linT u v) := h.exactTest
  refine fun a => Cash.of_sea ?_ ?_
  · unfold tailFlow tail₁
    toll [hg,hh,h.backdrop.peak,hs]
  · filter_upwards [h.backdrop.peak.fine,h.trial.quiet,(h.backdrop.residual 0).fine,
      (h.source 0).quiet] with _ hu hv hr hs
    unfold tailFlow tail₁
    tollq [hu,hv,hr,hs]

variable [EngineAPI]

lemma leak (h : Down β u v) (hj : TunedHarp β u v q) :
    Cash 1 (2+β) (extD alt₃ (firstJ u v) - outlet v (harp q)) := by
  have hp := h.backdrop
  have hu : Peak slab 1.9 (fun x => (u x).U - (refSol x).U) := hp.connection
  have hc : Evenly 1 0 (Split.U ∘ u) := by
    have hh : Evenly 1 0 (fun x => (handle (u x)).U) := by toll [hp.even_handle]
    exact hh
  have hb' := hp.coldB.even
  have hr : Evenly 1 0 (Split.b ∘ refSol) := by toll [crisp_ref.even.low (j := 1) (by decide)]
  have hb : Evenly 1 0 (Split.b ∘ u) :=
    (mint _ _ _).gather.congr ((mint _ _ _).gather.add hb' hr) (.of_forall (sub_add_cancel ..))
  have hcb : Cold 0 (fun x => (u x).b - (refSol x).b) := hp.coldB
  refine Cash.congr (f := fun x => -(
      connJ (u x).U ((firstJ u v - harp q) x) + connJ ((u x).U - (refSol x).U) (harp q x) +
      connJ (v x).U (u x).J + pair22 (u x).b (ell₁ (u x) (v x) - baseNote (refSol x) (v x)) +
      pair22 ((u x).b - (refSol x).b) (baseNote (refSol x) (v x)) +
      pair22 (v x).b (u x).ell + tailFlow u v x)) ?_ ?_
  · toll [hj.error,hc,(Strand.bi Rules.bi.connJ hu hj.strand).pays,h.conn,hp.thin_J,
      hb,h.offnote,hcb,h.note,h.curvature,hp.thin_ell,h.tail,h.hi]
  · filter_upwards [hp.peak.fine,h.trial.all.fine] with _ hu hv
    funext x
    have he : extD alt₃ (firstJ u v) x = _ := EngineAPI.d_J₁ (hu.diff x) (hv.diff x)
    simp only [Pi.sub_apply,he]
    unfold outlet leak₁ firstJ tailFlow tail₁
    tollring

lemma conservation (h : Down β u v) (hj : TunedHarp β u v q) :
    Cash 2 (2+β) (extD alt₃ (harp q) - outlet v (harp q)) := by
  refine ((h.leak hj).up.sub (hj.error.edge alt₃)).congr ?_
  filter_upwards [hj.error.fine,hj.strand.value.fine] with _ he hh
  have hf : Fine (firstJ u v) := by
    simpa only [sub_add_cancel] using he.add hh
  rw [extD_sub _ hf hh]
  abel

end Down

/-! ## Airbrushing the kinetic unknown

Smooth slightly beyond the w² scale. After the energy gain this
has negligible price in the negative norm, and allows discarding
the coframe variation in the principal part despite its potentially
dangerous product with waves.
-/

omit [LocAPI]

section
open scoped Ultra.Grow
omit [Pick] [SymAPI]

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def dotMode [UIdx] (p : ℝ) := Mode.point (w ^ p)

def blur [UIdx] (p : ℝ) (f : Fld E) := muff.act (dotMode p) f

variable (p : ℝ)

section
omit [Ready] [SlabAPI]

variable [UIdx]

lemma blur_extD (d : Frm E →ₗ[ℝ] F) {f : Fld E} (hf : Quiet f) :
    blur p (extD d f) = extD d (blur p f) := by
  have h : muff.act (dotMode p) (parts f) = parts (blur p f) := by
    funext x j
    exact (congrFun (muff_act_lin (dotMode p) (.proj j) hf.toFine.parts) x).symm.trans
      (congrFun (muff.act_pd _ hf j) x)
  exact (muff_act_lin (dotMode p) d.toContinuousLinearMap hf.toFine.parts).trans (by rw [h]; rfl)

lemma dotMode_nn : 0 ≤ (dotMode p).radius := (wppos _).le

lemma blur_quiet {f : Fld E} (hf : Quiet f) :
    Quiet (blur p f) :=
  muff.quiet_act (dotMode_nn _) hf

end
omit [SlabAPI] in
lemma loom_blur {d : Frm E →ₗ[ℝ] F} {W : Wavelet F E} {f : HF E} (h : Loom d W f) :
    Loom d W (blur p f) := by
  filter_upwards [h,span] with _ hf hs
  refine ⟨blur_quiet p hf.quiet, ?_⟩
  rw [← blur_extD _ _ hf.quiet, blur, ← Wavelet.act_send,
    W.act_muff (show 0 ≤ (Mode.range reach).radius from reach_pos.le)
      (dotMode_nn _) (hf.quiet.extD d)]
  exact muff.act_congr (dotMode_nn _) hs.start hf.reads

variable {f : HF E} {a : ℝ}

omit [Ready] [SlabAPI] in
lemma cash_blur (hf : Cash 0 a f) :
    Cash 0 a (blur p f) :=
  Cash.of_sea (hf.sea.skim muff (.of_forall (wppos _).le) hf.quiet)
    (filter_all _ => blur_quiet p ¡hf.quiet)

omit [Ready] [SlabAPI] in
lemma blur_pd (hf : Cash 0 a f) (i : Fin 4) :
    Cash 0 (a-p) (blur p (pd i f)) := by
  refine ⟨filter_all _ => blur_quiet p ((¡hf.quiet).pd i), ?_⟩
  have h := loss.of_bound (muff.bound_skim_pd (.of_forall le_rfl)
    (.of_forall (wppos p).le) hf.quiet i)
  change mass 0 (muff.skim (w^p) (pd i f)) ≲[loss] _
  have hp : Ev (w^p ≠ 0) := .of_forall (wppos _).ne'
  have he : Ev (w^(a-p) * w^p = w^a) := .of_forall (by intro; rw [← wp_add, sub_add_cancel])
  ugrow [he,hp,h,hf.sea.bound]

lemma blur_price (hf : Cash 0 a f) :
    Cash 1 (p+a) (f - blur p f) := by
  have hh (i : Fin 4) : Cash 0 (p+a) ((brick i).run (w^p) f) :=
    Cash.of_sea (hf.sea.run (brick i) (.of_forall (wppos _).le) (Size.wp _) hf.quiet)
      (filter_all _ => (brick i).quiet_act (m := Mode.range _) (wppos p).le ¡hf.quiet)
  refine (Cash.sum (s := Finset.univ) (fun i _ => (hh i).pd i)).eqOn
    (hf.sub (cash_blur p hf)).quiet (hf.quiet.mono fun hf x hx => ?_)
  rw [Finset.sum_apply]
  exact (Finset.sum_congr rfl (fun i _ =>
    congrFun ((brick i).act_pd (.range (w^p)) hf i).symm x)).trans
    (brick_run (wppos _).le hf hx)

omit [Ready] [SlabAPI] in
lemma blur_primitive {z : Hy (Fin 4 → Fld E)}
    (hz : ∀ i, Cash 0 (a+p) (z i)) (he : Cash 0 a (f - ∑ i, pd i (z i))) :
    Cash 0 a (blur p f) := by
  refine ((cash_blur p he).add (Cash.sum (s := Finset.univ)
    (fun i _ => (blur_pd p (hz i) i).mono (by rarith)))).congr ?_
  filter_upwards [eventually_all.mpr fun i => (hz i).fine,he.fine] with _ hf hh
  unfold blur
  rw [← muff.act_sum _ _ (fun i _ => (hf i).pd i),
    ← muff.act_add _ hh (.sum fun i _ => (hf i).pd i), sub_add_cancel]

lemma blur_comm {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {L : F → E → G} (h : IsBilinearMap ℝ L)
    {g : HF F} (hg : Crisp 1 g) (hf : Cash 0 a f) :
    Cash 0 (p+a) (blur p (fun x => L (g x) (f x)) -
      fun x => L (g x) (blur p f x)) := by
  have hu : Cash 0 a (fun x => L (g x) (f x)) := by toll [h,hg.peak,hf]
  have hv : Cash 0 a (fun x => L (g x) (blur p f x)) := by toll [h,hg.peak,cash_blur p hf]
  refine ⟨((cash_blur p hu).sub hv).quiet, (loss.of_bound ((SlabAPI.comm
    h.toContinuousBilinearMap).skim span (.of_forall le_rfl)
      (.of_forall (wppos p).le) hg.peak.fine hf.quiet (fun i _ => (hg.pd i).bound))).trans ?_⟩
  simp only [wp_add]
  ugrow [hf.sea.bound]

end

omit [SlabAPI] in
lemma Sung.primitive (hw : Sung s w₀) :
    ∃ z : Hy (Fin 4 → Fld Pot),
      (∀ i, Peak slab 2 (z i)) ∧ Peak slab 1 (w₀.cymbal - ∑ i, pd i (z i)) := by
  let a : Hy (Fin 4 → Fld ℝ) := fun i x => axis s x i
  have ha (i : Fin 4) : Crisp 1 (a i) := by
    unfold a
    tollq [(crisp_static (SymAPI.axis s)).low (j := 1) (by decide)]
  let b : HF Pot := hum w₀.l w₀.a
  have hb : Peak slab 2 b := (hw.potential.hummed hw.score).peak
  have hc : Shrill s 0 w₀.cymbal := hw.verse false
  let z : Hy (Fin 4 → Fld Pot) := fun i x => a i x • b x
  have hz (i : Fin 4) : Peak slab 2 (z i) := by unfold z; toll [(ha i).peak,hb]
  let e : Hy (Fin 4 → Fld Pot) := fun i x => (optic s x i * a i x) • w₀.cymbal x
  have he (i : Fin 4) : Peak slab 1 (e i - pd i (z i)) := by
    have hd : Peak slab 1 (fun x => pd i b x - optic s x i • w₀.cymbal x) :=
      (hw.potential.hum_slide hw.score i).peak
    have hd' : Peak slab 1 (fun x => -(a i x • (pd i b x - optic s x i • w₀.cymbal x) +
        pd i (a i) x • b x)) := by toll [(ha i).peak,((ha i).pd i).peak,hb,hd]
    refine peak_congr hd' ?_
    filter_upwards [(ha i).peak.fine,hb.fine] with _ h1 h2
    unfold z; rw [h1.pdBi h2 biSMul]
    funext x; simp only [Pi.sub_apply,Pi.add_apply,e]; tollring
  have he : Peak slab 1 (∑ i, (e i - pd i (z i))) := by
    simp only [Fin.sum_univ_four]
    exact (((he 0).add (he 1)).add (he 2)).add (he 3)
  simp only [Finset.sum_sub_distrib] at he
  refine ⟨z,hz,he.eqOn ?_ ?_⟩
  · exact filter_all _ => (¡hc.peak.fine).sub
      (Fine.sum fun i _ => ((¡(eventually_all.mpr fun i => (hz i).fine)) i).pd i)
  · filter_upwards [SymAPI.illuminates,hc.supp,loaded] with _ hi hs hl x hx
    rw [Pi.sub_apply,Pi.sub_apply,Finset.sum_apply]
    simp only [e,a,← Finset.sum_smul]
    by_cases hn : x ∉ closure (tube s (r/2))
    · rw [hs x hn,smul_zero]
    · have hu := hi s x ⟨hx,hl.closure_tube (by darith [Setup.r_pos]) (not_not.mp hn)⟩
      have hd (y z : V 4) : ∑ i, y i * z i = dot4 y z := by
        simp [dot4,dot,sum3,tail,Fin.sum_univ_four,add_assoc]
      rw [hd,hu.axis_dot,one_smul]

omit [SlabAPI] in
lemma Backdrop.primitive (h : Backdrop u) :
    ∃ z : Hy (Fin 4 → Fld Pot),
      (∀ i, Peak slab 2 (z i)) ∧ Peak slab 1 (Split.a ∘ u - ∑ i, pd i (z i)) := by
  obtain ⟨l,hl⟩ := h.waves
  obtain ⟨f,hf,he⟩ := hl.potential
  obtain ⟨x,hx,he₁⟩ := (hl.sung false).primitive
  obtain ⟨y,hy,he₂⟩ := (hl.sung true).primitive
  simp only [sum_pair _ false,Bool.not_false] at he
  refine ⟨fun i => x i + y i,fun i => (hx i).add (hy i),
    peak_congr (((he.peak.add (hf.peak.mono (by darith))).add he₁).add he₂) ?_⟩
  filter_upwards [eventually_all.mpr fun i => (hx i).fine,
    eventually_all.mpr fun i => (hy i).fine] with _ h1 h2
  have hd (i : Fin 4) : pd i (x i + y i) = pd i (x i) + pd i (y i) :=
    (h1 i).pdsAdd (h2 i) [i]
  simp only [hd,Finset.sum_add_distrib]
  abel

def fret (u v : Fld Split) :=
  fun x => kinetic (v x).e (u x).a

namespace Down

omit [SymAPI] in
lemma e_pd (h : Down β u v) (i : Fin 4) :
    Cash 0 β (pd i (Split.e ∘ v)) :=
  Cash.of_sea (h.trial.coframe_pd_at h.backdrop h.all i)
    (h.coframe.quiet.mono fun h => h.pd i)

omit [SymAPI] in
lemma fret_cash (h : Down β u v) :
    Cash 0 2 (fret u v) := by unfold fret; toll [h.coframe,h.backdrop.peak]

lemma fret_blur (h : Down β u v) :
    Cash 0 (2+β/2) (blur (2-β/2) (fret u v)) := by
  obtain ⟨z,hz,he⟩ := h.backdrop.primitive
  refine blur_primitive _ (z := fun i x => kinetic (v x).e (z i x))
    (fun i => by toll [h.coframe,hz i]) ?_
  have h₁ : Cash 0 (2+β/2) (fun x => kinetic (v x).e
      ((Split.a ∘ u - ∑ i, pd i (z i)) x)) := by toll [h.coframe,he,h.hi]
  have h₂ : Cash 0 (2+β/2) (∑ i, fun x => kinetic (pd i (Split.e ∘ v) x) (z i x)) :=
    Cash.sum fun i _ => by toll [h.e_pd i,hz i,h.low]
  refine (h₁.sub h₂).congr ?_
  filter_upwards [h.coframe.fine,eventually_all.mpr fun i => (hz i).fine] with _ hf hg
  have hp (i : Fin 4) : pd i (fun x => kinetic (v x).e (z i x)) = _ :=
    hf.pdBi (hg i) Rules.bi.kinetic i
  funext x
  simp only [hp,Fin.sum_univ_four,Pi.sub_apply,Pi.add_apply,Function.comp_apply,fret]
  tollring

omit [SymAPI] in
lemma high (h : Down β u v) :
    Cash 0 β (extD alt₂ (upper u v)) := by
  refine Cash.of_sea ?_ (h.upper_bound.quiet.mono fun hh => hh.extD alt₂)
  change Sea β (edge₂ (fun x => ell₁ (u x) (v x)))
  simp only [lawEll]
  toll [low₁_bound h.backdrop.peak h.all,(h.exactTest β)]

end Down

structure Solo (β : ℝ) (u v : HF Split) (e : HF Legs) (y : HF Pot) : Prop where
  sharp : Evenly 4 1.8 (e - Split.e ∘ refSol)
  crisp : Crisp 4 e
  loom : Loom alt₁ H₂ y
  close : Cash 1 (2+β/2) (Split.a ∘ v - y)
  agrees : Cash 1 (2+β/2) (extD alt₂ (upper u v) - drum e y)

lemma Down.soliloquy (h : Down β u v) :
    ∃ e y, Solo β u v e y := by
  obtain ⟨e,hs,hd⟩ := h.backdrop.sharp
  have hc : Crisp 4 e :=
    (firm _).gather.congr ((firm _).gather.add (crisp_gain ⟨_, by norm_num,hs⟩)
      (crisp_coframe.low (by decide))) (.of_forall (sub_add_cancel ..))
  let p := 2-β/2
  let y : HF Pot := blur p (Split.a ∘ v)
  have hr : 2+β/2 ≤ p+β := by unfold p; rarith
  refine ⟨e,y,hs,hc,loom_blur _ h.trial.tune,(blur_price p h.pot).mono hr,?_⟩
  let k : HF (Two HP) := fun x => kinetic (e x) (v x).a
  have hk : Cash 0 β k := by unfold k; toll [hc.peak,h.pot]
  have hrange : Cash 0 (2+β/2) (upper u v - k - fret u v) := by
    refine Cash.congr (f := fun x => kinetic ((Split.e ∘ u - e) x) (v x).a)
      (by toll [h.pot,hd,h.low]) (.of_forall (funext fun x => ?_))
    simp only [k,upper,fret,ell₁,Pi.sub_apply,Function.comp_apply]
    tollring
  have hdel : Cash 0 (2+β/2) (blur p (upper u v) - blur p k) := by
    refine ((cash_blur p hrange).add h.fret_blur).congr ?_
    filter_upwards [h.upper_bound.fine,hk.fine,h.fret_cash.fine] with _ hu hv hf
    unfold blur
    rw [muff.act_sub _ (hu.sub hv) hf, muff.act_sub _ hu hv]
    exact sub_add_cancel ..
  let g : HF (Two HP) := fun x => kinetic (e x) (y x)
  have hg : Cash 0 β g := by
    have hy : Cash 0 β y := cash_blur p h.pot
    unfold g; toll [hc.peak,hy]
  have hcomm : Cash 0 (2+β/2) (blur p k - g) :=
    (blur_comm p Rules.bi.kinetic (hc.low (by decide)) h.pot).mono hr
  have hdelta : Cash 0 (2+β/2) (blur p (upper u v) - g) :=
    (hdel.add hcomm).congr (.of_forall (sub_add_sub_cancel ..))
  refine (((blur_price p h.high).mono hr).add (hdelta.edge alt₂)).congr ?_
  filter_upwards [h.upper_bound.quiet,hg.fine] with _ hu hg
  rw [extD_sub _ (blur_quiet p hu).toFine hg,blur_extD _ _ hu,sub_add_sub_cancel]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability
