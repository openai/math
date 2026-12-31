module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability.Overture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileSynthesis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.EvolveAPI

/-!
# Final assembly for tube continuation

## Leading descriptions of fields close to the tube parametrix

This is the bridge from the expansion of the parametrix to the
stability hypotheses. We simply take all single-sheet charges in
the band and modulate, reading off the leading potential and
coframe waves. In the latter case we include i times frequency
in the wave. (Thus the coframe itself uses `hum` in our notation.)
No phase data is retained, just bounds including an approximate
differentiation rule. Mixed charges are lower order.

A smooth soft coframe correction is also extracted, for the one
place where stability uses it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix Toll.Tactic DecArith FilterAll Ultra.Grow

section
namespace Stability

open Ultra Filter CEFE Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

open CEFE.FormCalc

variable [Setup]

namespace Song
open scoped Toll.Ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {v : ℝ} {s : Bool}

open Broadcast (q0 q1)

/-! ## Single-sheet lists -/

open Classical in
def score [UIdx] (s : Bool) : Score where
  keys := roll.filter (Single s)
  freq k := winding s (k s)

def minors [UIdx] : Finset Charge :=
  open Classical in roll.filter Mixed

open Classical in
lemma key [UIdx] {k : Charge} : k ∈ (score s).keys ↔ Band k ∧ Single s k :=
  Finset.mem_filter.trans (and_congr mem_roll Iff.rfl)

lemma fromKey {k : Hy Charge} (hk : Ev (k ∈ (score s).keys)) :
    Ev (Band k) ∧ Ev (Single s k) :=
  ⟨filter_all _ => (key.mp ¡hk).1, filter_all _ => (key.mp ¡hk).2⟩

lemma few [Ready] {t : Hy (Finset Charge)} (h : Ev (t ⊆ roll)) :
    Size 0 (Nat.cast (R := ℝ) t.card) := by
  have i : Ev (‖(t.card : ℝ)‖ ≤ (roll.card : ℝ)) :=
    filter_all _ => (Real.norm_of_nonneg (Nat.cast_nonneg _)).le.trans
      (Nat.cast_le.mpr (Finset.card_le_card ¡h))
  apply roll_cost.smaller
  ugrow [i]

open Classical in
lemma scored [Ready] (s : Bool) : Scored (score s) :=
  ⟨few (.of_forall fun hk => (Finset.mem_filter.mp hk).1),
    fun _ hk => band_turns (fromKey hk).1 ((fromKey hk).2.mono fun h => h.1)⟩

lemma sift [UIdx] {F : Type} [AddCommMonoid F] (g : Charge → F) (h : g 0 = 0) :
    ∑ k ∈ roll, g k =
      (∑ s, ∑ k ∈ (score s).keys, g k) + ∑ k ∈ minors, g k := by
  classical
  simp only [score, minors, Finset.sum_filter, Finset.sum_comm (s := Finset.univ) (t := roll),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = 0
  · simp [hk, h]
  obtain ⟨s, hs⟩ := active_sheet hk
  rw [Fintype.sum_eq_single s]
  · rcases single_or_mixed hs with si | mi
    · simp [si, si.not_mixed]
    · simp [mi, show ¬Single s k from fun a => a.not_mixed mi]
  · exact fun t n => ite_eq_right (fun i => n (i.sheet hs))

/-! ## Singing on one sheet -/

def singles [Load] [UIdx] (c : Chord) (h : Hard E) : Hard E :=
  fun k => swirl c k (h k)

section
variable [Pick] [Ready] {c : Hy Chord}

section
variable {k : Hy Charge} {f : HF (CX E)}

omit [FiniteDimensional ℝ E] [Ready] in
lemma carried_of_key (hk : Ev (k ∈ (score s).keys)) (hf : Speck q s v f) :
    Ev (Carried k f) :=
  filter_all _ => carried_iff.mpr fun t ht => by
    rw [← (key.mp ¡hk).2.sheet ht]; exact ¡hf.supp

lemma shrill (hc : Tune c) (hk : Ev (k ∈ (score s).keys)) (hf : Speck q s v f) :
    Shrill s v (swirl c k f) := by
  have car := carried_of_key hk hf
  exact ⟨(hc.swirl_spot (fromKey hk).1 car (hf.spot q0 q1)).peak,
    filter_all _ => carried_iff.mp ((¡car).swirl c) s (key.mp ¡hk).2.1,
    fun d hd x => (hc.swirl_on (fromKey hk).1 (.of_forall fun hy => hy.1) car
      (hf.outer q0 q1 hd x)).peak⟩

end

lemma singing (hc : Tune c) {a : Hy (Hard E)}
    (ha : ∀ k : Hy Charge, Ev (k ∈ (score s).keys) → Speck q s 0 (a k)) :
    Singing s (optic s) (score s) (singles c a) := by
  refine ⟨fun k hk => shrill hc hk (ha k hk), fun k hk i => ?_⟩
  have h := ha k hk
  have r : Speck q s (-1) (fun x =>
      pd i (a k) x + kick c k x i • rotC (a k x)) := by
    toll [q0, h, h.pd q0 q1 i, hc.kickSpot k (fromKey hk).1]
  apply (shrill hc hk r).congr
  filter_upwards [hc.swirl_pd (carried_of_key hk h) h.fine i, (fromKey hk).2] with _ d hi
  unfold singles slide
  rw [d]
  funext x
  simp only [swirl, Tube.twist, Tube.tone, hi.moment, smul_smul, beat_norm,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, (spinC_lin _).map_add,
    (spinC_lin _).map_smul, spinC_rot, score]
  rw [add_smul, smul_eq_mul]
  unfold rotC
  abel

end

/-! ## Both instruments -/

abbrev send {F : Type} (L : Split → F) (h : Hard Split) : Hard F :=
  fun k => mapC L ∘ h k

def amplify [UIdx] (s : Bool) (k : Charge) (x : CX E) : CX E :=
  (score s).freq k • rotC x

def verse [UIdx] [Load] (c : Chord) (h : Hard Split) (s : Bool) : Verse where
  l := score s
  a := singles c (send Split.a h)
  e := singles c (fun k => amplify s k ∘ send Split.e h k)

lemma polarSpin [Load] (s : Bool) (x : V 4) (X : CX Split) (θ : ℝ) :
    spinC θ (polarLeak s x X) =
      mapC (Wave.kin (frame x) (optic s x)) (spinC θ (mapC Split.a X)) := by
  have lin : IsLinearMap ℝ (Wave.kin (frame x) (optic s x)) := by
    unfold Wave.kin; constructor <;> intros <;> tollring
  rw [← spinC_map lin]
  simp only [mapC, Wave.kin_eq]
  rfl

lemma torsionSpin [UIdx] [Load] {k : Charge} (hk : Single s k)
    (x : V 4) (X : CX Split) (θ : ℝ) :
    spinC θ (torsionLeak k x X) =
      mapC (wedgeK (optic s x)) (spinC θ (amplify s k (mapC Split.e X))) +
        (refSol x).I.Ω • mapC (Sym.torsionSrc (frame x)) (spinC θ (mapC Split.a X)) := by
  have lin : IsLinearMap ℝ (Sym.torsionSrc (frame x)) := by
    unfold Sym.torsionSrc; constructor <;> intros <;> tollring
  have wlin : IsLinearMap ℝ (wedgeK (E := V 4) (optic s x)) := by
    constructor <;> intros <;> tollring
  rw [← spinC_map lin, ← (spinC_lin θ).map_smul,
    ← spinC_map wlin, ← (spinC_lin θ).map_add]
  congr 1
  rw [torsionLeak, hk.moment, Pi.smul_apply]
  change (w^2)⁻¹ • rotC (leftC wedgeK _ _) + _ = _
  rw [(leftC_bi Rules.bi.wedgeK).smul_left, rotC_lin.map_smul, smul_smul, beat_norm,
    amplify, (mapC_lin wlin).map_smul, ← rotC_map wlin]
  rfl

variable [Pick] [Ready] {c : Hy Chord} {f : HF Split} {h : Hy (Hard Split)}

lemma chimeE (hf : Layers f h) : Chime q 2 (send Split.e h) :=
  hf.chimeU.map (L := legs) Rules.linear.legs

lemma sung (hc : Tune c) (hf : Layers f h) (s : Bool) :
    Sung s (verse c h s) := by
  refine ⟨scored s, singing hc (fun _ hk => hf.hardA s _ ((fromKey hk).2.mono fun e => e.1)),
    singing hc ?_, ?_, ?_⟩
  · intro k hk
    have e := chimeE hf s k ((fromKey hk).2.mono fun e => e.1)
    have r : Size (-2) ((score s).freq k) := turn_cost (fromKey hk).1 s
    unfold amplify
    toll [q0, e, r.crest q]
  · intro k hk
    apply (shrill hc hk (hf.polar s k (fromKey hk).2)).congr
    exact .of_forall (funext fun x => polarSpin ..)
  · intro k hk
    apply (shrill hc hk (hf.torsion s k (fromKey hk).2)).congr
    exact (fromKey hk).2.mono fun e => funext fun x => torsionSpin e ..

/-! ## Reading the profile estimates -/

/-- The expansion bounds for one component. -/
def Texture (j : ℕ) (v : ℝ) (f : HF E) : Prop :=
  ∃ x : HF E, Broadcast q j 2 1.95 v x ∧ Evenly 2 5 (f - x)

omit [Pick] [Ready] in
lemma even {a t p : ℝ} {f : HF E} (hf : Spot slab p a f)
    (k : ℕ) (hp : 0 ≤ p) (ht : t ≤ a-p*k) :
    Evenly k t f :=
  ⟨hf.fine, fun l hl x hx =>
    ((hf.est l x hx).mono (ht.trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) hp) _)))⟩

namespace Texture
open scoped RealArith
variable {j : ℕ} {x : HF E} {t : ℝ}

protected lemma pd (h : Texture j v x) (i : Fin 4)
    (ht : t+1 ≤ 2-j) (hc : t+1 ≤ 1.95) (hu : t+2 ≤ v) :
    Peak slab t (pd i x) := by
  obtain ⟨f, b, n⟩ := h
  have bt := b.pd q0 q1 ht hc hu i
  have ffin := (b.spot (t := t) q0 q1 (by rarith [ht]) (by rarith [hc]) (by rarith [hu])).fine
  refine peak_congr (((n.pd i).peak.mono (by darith [hc])).add bt.peak) ?_
  filter_upwards [n.fine, ffin] with _ hn hf
  funext z
  rw [Pi.add_apply, ← pd_add (hn.diff _) (hf.diff _), sub_add_cancel]

lemma slow (h : Texture 0 2 x) : Peak slab 1.9 x := by
  obtain ⟨f, b, n⟩ := h
  have t := b.spot (t := 1.9) q0 q1 (by rw [Nat.cast_zero]; darith) (by darith) (by darith)
  simpa only [sub_add_cancel] using (n.peak.mono (by darith)).add t.peak

omit [FiniteDimensional ℝ E] in
lemma cold_broadcast (hj : (j:ℝ) ≤ 1) (h : Broadcast q j 2 1.95 2 x) :
    Cold 0 x := by
  refine ⟨(h.spot q0 q1 (by darith [hj]) (by darith) (by darith)).peak, fun i =>
    ⟨(h.pd q0 q1 (by darith [hj]) (by darith) (by darith) i).peak, fun d hd => ?_⟩⟩
  have t := h.fringe (d := 0.1) (t := 1.9) q0 (by unfold q; darith) (by darith)
    (by darith [hj]) (by darith)
  exact ((t.pd i).peak.mono (by darith)).shrink (out_mono hd.le)

lemma cold (h : Texture j 2 x) (hj : (j:ℝ) ≤ 1) :
    Cold 0 x := by
  obtain ⟨f, b, n⟩ := h
  have k := Cold.of_even (v' := 0) (n.low (by decide)) (by darith)
  have s : Cold 0 (x-f+f) := by toll [k, cold_broadcast hj b]
  simpa only [sub_add_cancel] using s

lemma split (h : Texture 1 1 x) :
    ∃ f : HF E, Cold 0 f ∧ Thin 1 1 (x-f) := by
  obtain ⟨y, ⟨f, b, t, k⟩, n⟩ := h
  have u : Broadcast q 1 2 1.95 2 f :=
    ⟨f, b, by simp only [sub_self]; exact .zero, by simp only [sub_self]; exact fun _ _ _ => .zero⟩
  refine ⟨f, cold_broadcast (by simp) u, ?_⟩
  have tu : Thin 1 1 (y-f) := ⟨t.peak, fun d hd => (k d hd _).peak⟩
  have nu : Thin 1 1 (x-y) := .of_peak n.peak (by darith) (by darith)
  have : Thin 1 1 ((x-y) + (y-f)) := by toll [nu, tu]
  simpa only [sub_add_sub_cancel] using this

lemma second (h : Texture 0 2 x) : Evenly 2 (-2) x := by
  obtain ⟨y, ⟨f, b, t, _⟩, n⟩ := h
  have u := b.spot (a := 1.9) q0 q1 (by rw [Nat.cast_zero]; darith) (by darith)
  have r := even (t := -2) u 2 (by darith) (by push_cast; darith)
  have s := even (t := -2) t 2 (by darith) (by push_cast; darith)
  have : Evenly 2 (-2) (x-y+(y-f)+f) := by toll [n, r, s]
  simpa only [sub_add_sub_cancel, sub_add_cancel] using this

lemma sharp (h : Texture 0 2 x) :
    ∃ f : HF E, Evenly 4 1.8 f ∧ Peak slab 2 (x-f) := by
  obtain ⟨y, ⟨z, b, t, _⟩, n⟩ := h
  obtain ⟨g, i, f, hg, hi, hf, rfl⟩ := b.casesSum
  refine ⟨f, even hf _ (by unfold q; darith) (by unfold q; push_cast; darith), ?_⟩
  have u := ((hg.spot q0 q1).add (hi.spot q0 q1)).peak
  rw [Nat.cast_zero, sub_zero] at u
  exact peak_congr (((n.peak.mono (by darith)).add t.peak).add u)
    (.of_forall (by intro; beta_reduce; abel))

end Texture

structure Recording (c : Hy Chord) (f : HF Split) (h : Hy (Hard Split))
    (u : HF Split) : Prop where
  tune : Tune c
  layers : Layers f h
  error : Evenly 2 5 ((u - refSol) - (f + perform c h))

namespace Recording
variable {u : HF Split} {L : Split → E} {j : ℕ}

lemma texture (r : Recording c f h u) (hl : IsLinearMap ℝ L)
    (ff : Fog q j 2 1.95 (L ∘ f))
    (hh : Chime q v (send L h)) :
    Texture j v (L ∘ u - L ∘ refSol) := by
  refine ⟨L ∘ (f + perform c h),
    r.layers.broadcast hl r.tune (by simp only [sub_self]; exact fun _ => .zero) q0 q1 ff hh,
    (r.error.map hl).congr (.of_forall ?_)⟩
  intro; funext x; simp only [Pi.sub_apply, hl.map_sub, Function.comp_apply]

open Classical in
lemma stripped (r : Recording c f h u) (hl : IsLinearMap ℝ L)
    (ff : Fog q j 2 1.95 (L ∘ f))
    (mi : ∀ k : Hy Charge, Ev (Mixed k) → Speck q false v (send L h k))
    {W : Hy (Bool → Fld E)}
    (hw : ∀ s, Ev (W s = buzz (score s) (singles c (send L h)))) :
    Texture j v (L ∘ u - L ∘ refSol - ∑ s, W s) := by
  refine ⟨L ∘ (f + perform c h) - ∑ s, W s, ?_, (r.error.map hl).congr (.of_forall ?_)⟩
  case refine_2 =>
    intro; beta_reduce; rw [sub_sub_sub_cancel_right]
    funext x; simp only [Pi.sub_apply, hl.map_sub, Function.comp_apply]
  have fair : Fair (send L h) := r.layers.map hl
  have e : Ev ((∑ k ∈ minors, Prod.fst ∘ swirl c k (send L h k)) =
      L ∘ (f + perform c h) - (∑ s, W s) - L ∘ f) := by
    filter_upwards [hw false, hw true, r.layers.little.perform_map hl c,
      fair.mean, fair.little.perform c] with _ hw₀ hw₁ m z t
    have b : L ∘ (f + perform c h) = L ∘ f + L ∘ perform c h :=
      funext fun _ => hl.map_add _ _
    change perform c (send L h) = _ at m
    rw [b, ← m, t, sift, Fintype.sum_bool, Fintype.sum_bool, hw₀, hw₁]
    · unfold buzz singles
      simp only [Function.comp_def]
      abel
    · rw [z, swirl_zero]; rfl
  have cost : Size 0 (Nat.cast (R := ℝ) minors.card) :=
    few (.of_forall fun hk => (Finset.mem_filter.mp hk).1)
  have band (k : Hy Charge) (hk : Ev (k ∈ minors)) : Ev (Band k) :=
    filter_all _ => mem_roll.mp (Finset.mem_filter.mp ¡hk).1
  have both (k : Hy Charge) (hk : Ev (k ∈ minors)) : Ev (Mixed k) :=
    filter_all _ => (Finset.mem_filter.mp ¡hk).2
  exact ⟨_, ff,
    (Spot.hsum cost (fun k hk => (r.tune.swirl_spot (band k hk) (fair.carried k)
      ((mi k (both k hk)).spot q0 q1)).map linFst)).congr e,
    fun d hd a =>
      (Spot.hsum cost (fun k hk => (r.tune.swirl_on (band k hk) (out_sub d) (fair.carried k)
        ((mi k (both k hk)).away q0 q1 hd a)).map linFst)).congr e⟩

lemma crude (r : Recording c f h u) :
    Peak slab 0 u ∧ Evenly 1 (-2) u := by
  have t := (r.layers.envelope (t := 0) (by darith) (by darith) le_rfl).spot r.tune
  have ref1 := crisp_ref.even.low (j := 1) (by decide)
  let F : HF Split := f + perform c h
  have F1 : Evenly 1 (-2) F := even t _ (by darith) (by push_cast; darith)
  have e := r.error.low (j := 1) (by decide)
  have p : Peak slab 0 ((u-refSol-F)+F+refSol) := by unfold F; toll [ref1.peak, t.peak, e.peak]
  have s : Evenly 1 (-2) ((u-refSol-F)+F+refSol) := by unfold F at *; toll [ref1, F1, e]
  simpa only [sub_add_cancel] using And.intro p s

lemma e_fog (r : Recording c f h u) :
    Fog q 0 2 1.95 (Split.e ∘ f) :=
  r.layers.soft.uFog.map (L := legs) Rules.linear.legs

lemma hums (c : Hy Chord) (h : Hy (Hard Split)) (s : Bool) :
    Ev (hum (score s) (verse c h s).e = buzz (score s) (singles c (send Split.e h))) := by
  filter_upwards [(scored s).nonzero] with _ hn
  refine Finset.sum_congr rfl fun k hk => ?_
  funext x
  simp only [verse, singles, swirl, Function.comp_apply, amplify, (spinC_lin _).map_smul,
    spinC_rot, Prod.smul_snd, inv_smul_smul₀ (hn k hk)]
  rfl

omit [Pick] [Ready] [FiniteDimensional ℝ E] in
lemma play {x y : HF E} {W z : Hy (Bool → Fld E)} {m : Hy ℝ}
    {i : Fin 4} (hx : Ev (Fine x)) (hy : Ev (Fine y))
    (hw : ∀ s, Ev (Fine (W s)))
    (res : Peak slab v (m • pd i (x-y-∑ s, W s)))
    (hit : ∀ s, Peak slab v (m • pd i (W s) - z s)) :
    Peak slab v (m • pd i x - m • pd i y - ∑ s, z s) := by
  refine peak_congr (res.add ((hit true).add (hit false))) ?_
  filter_upwards [hx, hy, hw true, hw false] with _ hx hy h g
  rw [Fintype.sum_bool, Fintype.sum_bool]
  funext t
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  rw [pd_sub ((hx.sub hy).diff _) ((h.add g).diff _),
    pd_sub (hx.diff _) (hy.diff _), pd_add (h.diff _) (g.diff _)]
  tollring

lemma played (r : Recording c f h u) : Played u (verse c h) := by
  have v := sung r.tune r.layers
  have a : Texture 1 1 (Split.a ∘ u - Split.a ∘ refSol - ∑ s, (verse c h s).cymbal) :=
    r.stripped Rules.linear.Split.a r.layers.soft.aFog (r.layers.mixedA _) (fun _ => .of_forall rfl)
  have e := r.stripped Rules.linear.Split.e r.e_fog (r.layers.mixedE _) (hums c h)
  have z : Evenly 19 0 (Split.a ∘ refSol) := crisp_ref.even.map Rules.linear.Split.a
  refine ⟨v, ?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨g, k, t⟩ := a.split
    have zz : Peak slab 2 (Split.a ∘ refSol) :=
      Peak.zero.eqOn z.fine (filter_all _ => fun _ hx => ((¡Ready.atPick.exactHist).low _ hx).symm)
    have zz' : Thin 1 1 (Split.a ∘ refSol) := .of_peak zz (by darith) (by darith)
    exact ⟨g, k, ((thin 1 1).gather.add t zz').congr (.of_forall (by intro; beta_reduce; abel))⟩
  · have rt : Peak slab 1 (barLen • pd i (Split.a ∘ u - Split.a ∘ refSol -
        ∑ s, (verse c h s).cymbal)) := by
      toll [len_peak, a.pd (t := -1) i (by push_cast; darith) (by darith) (by darith)]
    have t := play (x := Split.a ∘ u) (r.crude.1.map Rules.linear.Split.a).fine z.fine
      (fun s => ((v s).potential.buzzed (v s).score).peak.fine)
      rt (fun s => ((v s).potential.buzz_slide (v s).score i).peak)
    have zz : Peak slab 1 (barLen • pd i (Split.a ∘ refSol)) := by
      toll [len_peak, (z.pd i).peak]
    exact ⟨1, by darith, peak_congr (t.add zz) (.of_forall (by intro; abel))⟩
  · refine ⟨0.9, by darith, ?_⟩
    simpa only [one_smul] using
      play (m := 1) (v := 0.9) (z := fun s x => optic s x i • (verse c h s).drum x)
        (x := Split.e ∘ u) (i := i) (r.crude.1.map Rules.linear.Split.e).fine crisp_coframe.even.fine
        (fun s => ((v s).coframe.hummed (v s).score).peak.fine)
        (by simp only [one_smul]; exact e.pd i (by push_cast; darith) (by darith) (by darith))
        (fun s => by
          simp only [one_smul]
          exact ((v s).coframe.hum_slide (v s).score i).peak.mono (by darith))

lemma backdrop (r : Recording c f h u)
    (residual : Ghost (Peak active) (T u))
    (residualGrad : Ghost (Peak active) (parts (T u))) :
    Backdrop u := by
  have i := r.texture Rules.linear.Split.I r.layers.soft.iFog r.layers.chimeI
  have a := r.texture Rules.linear.Split.U r.layers.soft.uFog r.layers.chimeU
  have b := r.texture Rules.linear.Split.b r.layers.soft.bFog r.layers.chimeB
  have e := r.texture Rules.linear.Split.e r.e_fog (chimeE r.layers)
  refine ⟨r.crude.1, Evenly.peak (k := 0) (mint_parts (by decide) r.crude.2),
    residual, residualGrad, i.slow, a.slow,
    i.cold (by simp), a.cold (by simp), b.cold (by simp), ?_, ?_, ⟨_, r.played⟩⟩
  · have x : Evenly 2 (-2) ((Split.e ∘ u - Split.e ∘ refSol) + Split.e ∘ refSol) := by
      toll [e.second, crisp_coframe.even.low (j := 2) (by decide)]
    simp only [sub_add_cancel] at x
    exact Evenly.peak (k := 0) (mint_parts (by decide) (mint_parts (j := 1) (by decide) x))
  · obtain ⟨g, hg, ht⟩ := e.sharp
    exact ⟨Split.e ∘ refSol + g, by simpa only [add_sub_cancel_left] using hg,
      by simpa only [← sub_add_eq_sub_sub] using ht⟩

end Recording
end Song

omit [Setup] in
theorem makeBackdrop : BackdropAPI where
  backdrop := by
    intro _ _ _ p u hp e r rg
    obtain ⟨c, f, h, t, l, g⟩ := hp.expansion
    have s : Song.Recording c f h u :=
      ⟨t, l, ((e 5).add (Song.even (t := 5) (g 9) _ (by darith) (by push_cast; darith))).congr
        (.of_forall (by intro; abel))⟩
    exact s.backdrop r rg

end Stability
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tube.Stability.makeBackdrop

/-! ## Completing the tube continuation

With the a priori estimate in hand:

* Choose the negligible threshold to dominate parametrix errors.
* For each finite high order, apply the no-exit theorem (at that
  threshold) and the regular evolution theorem to get a solution
  family. Hence we get an all-orders family by saturation.
* The corrections are negligible, so we have all required
  parametrix bounds; record the conclusion of full exact recovery
  in vacuum regions.
-/

section

open Ultra Filter CEFE Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

namespace Passage
open scoped PolyFamily

variable [Setup]

abbrev Stage := Par → Fld Split

omit [Setup] in
lemma cd (x : Split × Frm Split) :
    ContDiffAt ℝ ∞ (fun z : Split × Frm Split => z.1.resDiv (ofPartials z.2) 0) x := by
  poly_fam

omit [Setup] in
lemma fineT {u : Fld Split} (h : Fine u) : Fine (T u) :=
  (h.pair h.parts).post (fun _ => cd _)

lemma familyT {u : Stage} (h : Family u) : Family (fun p => T (u p)) :=
  (h.pair h.parts).post (fun _ _ => cd _)

structure Request (p : Hy Stage) (δ : Hy ℝ) : Prop where
  family : Ev (Family p)
  pad [Pick] : Pad (p param)
  pos : Ev (0 < δ)
  tiny : Tiny δ
  error [Pick] : Ghost (Spot slab 2) (δ⁻¹ • (T (p param) - target))
  control [Pick] : Ghost (Spot active 2) (δ⁻¹ • target)

def Test (p : Hy Stage) (n : ℕ) (δ : Hy ℝ) : Prop :=
  Ev (0 < δ) ∧ Size (n:ℝ) δ ∧ ∀ a : Hy Par,
    Spot slab 2 (n:ℝ) (δ⁻¹ • (T (p a) - vary target a)) ∧
    Spot (vary active a) 2 (n:ℝ) (δ⁻¹ • vary target a)

lemma testable (p : Hy Stage) (n : ℕ) : Plateau (Test p n) :=
  .and (.ev (fun x => 0 < x)) (.and (plateau_size id) (.all (.and
    (plateau_spot (fun _ => slab) (fun z : ℝ × Par => z.1⁻¹ • (T (p z.2) - vary target z.2)))
    (plateau_spot (fun z : ℝ × Par => vary active z.2) (fun z => z.1⁻¹ • vary target z.2)))))

lemma request [Ready] [Station] : ∃ p δ, Request p δ := by
  obtain ⟨p, f, h⟩ := Station.find_pad
  have test (m n : ℕ) (hn : n ≤ m) : Test p n (w ^ (m:ℝ)) := by
    refine ⟨.of_forall (wppos _), (Size.wp _).mono (Nat.cast_le.mpr hn), fun a => ?_⟩
    let : Pick := ⟨a⟩
    simp only [inv_wp]
    change Spot slab 2 n (w ^ (-(m:ℝ)) • (T (p param) - target)) ∧
      Spot active 2 n (w ^ (-(m:ℝ)) • target)
    constructor
    · toll [(Size.wp (-(m:ℝ))).crest 2, h.residual]
    · toll [Spot.const (s := active) (p := 2) (Size.wp (-(m:ℝ))),
        Ready.atPick.targetTiny.ghost (filter_all _ => (¡loaded).targetFine) 2]
  obtain ⟨δ, t⟩ := Plateau.diag (testable p) fun m => ⟨_, test m⟩
  refine ⟨p, δ, f, h, (t 0).1, tiny_nat.mpr fun n => (t n).2.1, ?_, ?_⟩
  · intro _ v
    obtain ⟨n, hn⟩ := exists_nat_ge v
    exact ((t n).2.2 param).1.mono hn
  · intro _ v
    obtain ⟨n, hn⟩ := exists_nat_ge v
    exact ((t n).2.2 param).2.mono hn

variable {p : Hy Stage} {δ : Hy ℝ}

namespace Request

section
variable [Pick]

lemma fine (h : Request p δ) : Ev (Fine (p param)) :=
  filter_all _ => (¡h.family).fine _

lemma onKnown (h : Request p δ) : Ev (known.EqOn (p param) history) :=
  filter_all _ => (¡h.pad.matchesHistory).mono known_past

lemma defect [Ready] (h : Request p δ) :
    Ev (known.EqOn (target - T (p param)) 0) := by
  filter_upwards [sound, h.onKnown, h.fine] with _ s m f x hx
  simp only [Pi.sub_apply, Pi.zero_apply, ← s.knownT hx, T, resDivAt, splitD]
  rw [m hx, s.startKnown.eq_parts f s.historyFine m hx, sub_self]

lemma safe (h : Request p δ) :
    Ev (∀ x ∈ slab, ∀ z : Split, ‖z‖ ≤ burdenC * δ →
      dist (p param x + z).cof (frame x) < sail) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  have t := (h.pad.bounds.low x hx).2.1
  have sz : Size 1.9 z := (h.tiny _).smaller (by ugrow [hz])
  have r : Size 1.9 ((p param x + z).cof - frame x) := by
    simp only [frame, ← Rules.linear.Split.cof.map_sub, add_sub_right_comm]
    change Size 1.9 (legsMat (legs (((p param - refSol) x).U + z.U)))
    toll [t, sz]
  simp only [dist_eq_norm]
  ugrow [r.test (c := 1) (by darith), wp_small (a := 1) (by darith), sail_pos]

variable [Ready] [RecoveryAPI] {v : HF Split} {s : Hy ℝ} {k : ℕ}

lemma recovered (h : Request p δ) (hk : 20 ≤ k)
    (hs : Ev (s ∈ Set.Icc 0 1))
    (hr : Ev (Repair (p param) (target - T (p param)) s v))
    (hb : Ev (burden k v ≤ δ)) :
    Tiny (burden k (δ⁻¹ • (T (p param + v) - T (p param)))) :=
  RecoveryAPI.through hk h.pad.bounds h.onKnown h.pos h.tiny h.error h.control hs
    (filter_all _ => (¡hr).quiet) (filter_all _ => (¡hr).knownZero)
    hb (filter_all _ => (¡hr).reduced)

lemma barrier [Stability.WallAPI] (h : Request p δ) (hk : 20 ≤ k) :
    Ev (∀ s ∈ Set.Icc 0 1, ∀ v, Repair (p param) (target - T (p param)) s v →
      burden k v ≠ δ) := by
  refine ev_forall.mpr fun s => ev_imp.mpr fun hs =>
    ev_forall.mpr fun v => ev_imp.mpr fun hr => ev_not.mpr fun hb => ?_
  have r := h.recovered hk hs hr (filter_all _ => (¡hb).le)
  exact ev_not.mp (Stability.WallAPI.wall hk h.pad h.pos h.tiny
    (filter_all _ => (¡hr).quiet) (filter_all _ => (¡hr).knownZero)
    (filter_all _ => (¡hr).reduced.gauge) r) hb

end

def Fixed [UIdx] (x : Stage) (d : ℝ) (k : ℕ) (v : Stage) : Prop :=
  Family v ∧ ∀ a, vary (Repair (x a) (target - T (x a)) 1 (v a)) a ∧ burden k (v a) ≤ d

variable [Ready] [RecoveryAPI]

lemma all_orders [Stability.WallAPI] [EvolveAPI] (h : Request p δ) :
    ∃ v : Hy Stage, ∀ k, Ev (Fixed p δ k v) := by
  refine sat (fun k => Fixed p δ k) ?_
  intro n
  let k := max n 20
  have hk : 20 ≤ k := le_max_right ..
  have d : Ev (∀ a, vary (known.EqOn (target - T (p a)) 0) a) := by
    refine ev_forall.mpr fun a => ?_
    let : Pick := ⟨a⟩
    exact h.defect
  have s : Ev (∀ a x, x ∈ slab → ∀ z : Split, ‖z‖ ≤ burdenC * δ →
      dist (p a x + z).cof (vary (frame x) a) < sail) := by
    refine ev_forall.mpr fun a => ?_
    let : Pick := ⟨a⟩
    exact h.safe
  have b : Ev (∀ a, ∀ s ∈ Set.Icc 0 1, ∀ v,
      vary (Repair (p a) (target - T (p a)) s v) a → burden k v ≠ δ) := by
    refine ev_forall.mpr fun a => ?_
    let : Pick := ⟨a⟩
    exact h.barrier hk
  filter_upwards [rackSound, h.pos, h.family, Ready.inputs, d, s, b]
    with _ g hd f y d s b
  obtain ⟨v, fv, r⟩ := EvolveAPI.finish g.2 hk hd f
    (y.targetFamily.sub (familyT f)) d s b
  exact ⟨v, fun j hj => ⟨fv, fun a => ⟨(r a).1,
    (burden.mono (hj.trans (le_max_left ..))).trans (r a).2⟩⟩⟩

omit [RecoveryAPI] in
lemma tiny_ghost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : HF E}
    (hu : Ev (Fine u)) (hb : ∀ k : ℕ, 20 ≤ k → Tiny (burden k u)) :
    Ghost (Spot slab 2) u :=
  fun _ => ⟨hu, fun l _ hx =>
    (peak_pds_of_burden hu (hb (max 20 (3+l.length)) (le_max_left ..) _)
      (le_max_right ..)).val hx⟩

lemma through [Pick] (h : Request p δ) {v : HF Split}
    (r : Ev (Repair (p param) (target - T (p param)) 1 v))
    (b : ∀ k, Ev (burden k v ≤ δ)) :
    ThroughAt (p param + v) := by
  have f : Ev (Fine v) := filter_all _ => (¡r).quiet.toFine
  have u : Ev (Fine (p param + v)) := filter_all _ => (¡h.fine).add ¡f
  have g := tiny_ghost f (fun k _ t => (h.tiny t).smaller (.of_le
    (.of_forall (norm_nonneg _)) (filter_all _ =>
      (Real.norm_of_nonneg burden.nonneg).le.trans ¡(b k))))
  constructor
  · filter_upwards [sound, u, h.safe, b 3, f, h.onKnown, r]
      with _ s hu safe hb hf y hr
    refine RecoveryAPI.exact s hu (fun x hx => s.inside _ _ hx ?_) ?_ ?_
    · exact (safe x hx _ ((burden_embed s.toSpan hf hx).trans
        (mul_le_mul_of_nonneg_left hb burdenC_nonneg))).le
    · intro x hx; rw [Pi.add_apply, y hx, hr.knownZero hx, Pi.zero_apply, add_zero]
    · simpa only [one_smul, sub_sub_sub_cancel_right] using hr.reduced.projected
  · obtain ⟨_, _, _, t, l, e⟩ := h.pad.expansion
    exact l.bounds t (fun a => ((e a).add (g a)).congr (.of_forall (by intro; abel)))
  · refine Ghost.negl (p := 2) (fun a => ?_)
    exact ((g a).shrink (.of_forall fun hx => hx.1)).eqOn
      (filter_all _ => (¡sound).startPast)
      (filter_all _ => (¡u).sub (¡loaded).historyFine)
      (filter_all _ => fun _ hx => by
        rw [Pi.sub_apply, Pi.add_apply, (¡h.pad.matchesHistory) hx, add_sub_cancel_left])
  · have d : Ghost (Spot slab 2) (δ⁻¹ • (T (p param + v) - T (p param))) :=
      tiny_ghost (filter_all _ => ((fineT ¡u).sub (fineT ¡h.fine)).smul _)
        (fun _ hk => h.recovered hk (.of_forall ⟨zero_le_one, le_rfl⟩) r (b _))
    have e : Ghost (Spot slab 2)
        (δ • δ⁻¹ • (T (p param + v) - T (p param))) := by
      toll [(h.tiny 0).crest 2, d]
    exact Ghost.negl (p := 2) (fun a => ((e a).add (h.pad.residual a)).congr
      (filter_all _ => by rw [smul_inv_smul₀ (¡h.pos).ne', sub_add_sub_cancel]))

end Request
end Passage

theorem makeContinuation [Station] [Stability.WallAPI] [RecoveryAPI] [EvolveAPI] :
    Continuation where
  solve := by
    intro _ _
    obtain ⟨p, _, h⟩ := Passage.request
    obtain ⟨v, e⟩ := h.all_orders
    exact ⟨p+v, filter_all _ => (¡h.family).add (¡(e 0)).1, fun [_] =>
      h.through (filter_all _ => ((¡(e 0)).2 param).1)
        (fun k => filter_all _ => ((¡(e k)).2 param).2)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tube.makeContinuation

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
