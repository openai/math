module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability.Peeling
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability.Tuning
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SlabRayPull

/-!
# Linearized stability, conclusion

We complete two parts of tube continuation:
* `NegativeAPI` (see also `Peeling`): improvement of negative norms,
  using almost-alignment of source errors, a retarded smoothing step,
  and particular solutions via spatial ray coordinates.
* `EnergyAPI`: using trilinear tests and flux positivity.

Logical order for the base estimates:
* peeling without gain;
* energy (first gain);
* return to peeling with gained exponents;
* negative estimates with a steep exponential time weight.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix Stability.Gather Toll.Ring Toll.Tactic DecArith FilterAll PolyFamily
  RealArith Ultra.Grow

open Ultra Filter CEFE Topology
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

open CEFE.FormCalc

variable [Setup]

section

/-!
# Weighted obstruction

Exponential estimates with steep time weight. σ (the reserve)
collects negative norms of v and of aligned sources. Each component
is little-o of the reserve if the latter isn't power small enough
already.
-/

open Lines

attribute [local toll_rule] bi_eval

variable [Ready] [SlabAPI]

variable {A : Hy ℝ}

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {a : HF E} {f : HF F} {L : E → F → G}

/-- Commutator of a retarded primitive with a coefficient. -/
def detour [UIdx] (i : Fin 4) (L : E → F → G) (a : Fld E) (f : Fld F) :=
  (brick i).send (fun x => L (a x) (f x)) -
    fun x => L (a x) ((brick i).send f x)

omit [Ready] [SlabAPI] in
lemma wire_detour [UIdx] (hs : Span) (h : IsBilinearMap ℝ L) {a : Fld E}
    (ha : Fine a) (i : Fin 4) : Wire (detour i L a) :=
  ((Wire.prod h ha).thenDo (Wire.send (brick i) hs)).sub
    ((Wire.send (brick i) hs).thenDo (Wire.prod h ha))

lemma detour_reserve (h : IsBilinearMap ℝ L) (ha : Crisp 2 a)
    (hf : Bond reserve 2 A f) (i : Fin 4) :
    Bond reserve 0 A (detour i L a f) := by
  have hw := filter_all _ => wire_detour ¡span h ¡ha.peak.fine i
  refine hf.test_twice hw (fun j k g hg => Bond.reserve_mk
    (filter_all _ => (¡hw).quiet (((¡hg.quiet).pd k).pd j))
    (((SlabAPI.comm h.toContinuousBilinearMap).second span reserve.nonneg ha.peak.fine
      hg.quiet (fun i _ => (ha.pd i).bound) (fun i j _ => ((ha.pd j).pd i).bound)
      i j k).trans ?_))
  simp only [one_mul]
  exact hg.reserve_bound

omit [Ready] [SlabAPI] in
lemma pd_detour [UIdx] (h : IsBilinearMap ℝ L) {a : Fld E} {f : Fld F}
    (ha : Fine a) (hf : Quiet f) (i j : Fin 4) :
    pd j (detour i L a f) = detour i L (pd j a) f + detour i L a (pd j f) := by
  have hs : Quiet (fun x => L (a x) (f x)) := hf.bilin h.toContinuousBilinearMap ha
  have hq := (brick i).quiet_send hf
  unfold detour
  have hh := ((brick i).quiet_send hs).toFine.pdsSub (ha.bi h hq.toFine) [j]
  simp only [pds_cons,pds_nil] at hh
  rw [hh]
  rw [← (brick i).send_pd hs j, ha.pdBi hf.toFine h j,
    (brick i).send_add ((ha.pd j).bi h hf.toFine)
      (ha.bi h (hf.pd j).toFine),
    ha.pdBi hq.toFine h j, (brick i).send_pd hf j]
  exact add_sub_add_comm ..

lemma detour_edge {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H]
    (h : IsBilinearMap ℝ L) (ha : Crisp 3 a)
    (hf : Bond reserve 1 A f) (i : Fin 4) (d : Frm G →ₗ[ℝ] H) :
    Bond reserve 0 A (extD d (detour i L a f)) := by
  have hp : Bond reserve 0 A (parts (detour i L a f)) :=
    Bond.pi (a := fun j => pd j (detour i L a f)) fun j =>
      ((detour_reserve h (ha.pd j) hf.up i).add
        (detour_reserve h (ha.low (by decide)) (hf.pd j) i)).congr
          (filter_all _ => (pd_detour h ¡ha.peak.fine ¡hf.quiet i j).symm)
  exact hp.map d.isLinear

omit [Ready] [SlabAPI] in
lemma detour_ext [UIdx] {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] (h : IsBilinearMap ℝ L) {a : Fld E} {f : Fld F}
    (ha : Fine a) (hf : Quiet f) (i : Fin 4) (d : Frm G →ₗ[ℝ] H) :
    extD d (fun x => L (a x) ((brick i).send f x)) =
      (brick i).send (extD d (fun x => L (a x) (f x))) -
      extD d (detour i L a f) := by
  have hu : Quiet (fun x => L (a x) (f x)) := hf.bilin h.toContinuousBilinearMap ha
  have he : (brick i).send (extD d (fun x => L (a x) (f x))) =
      extD d ((brick i).send (fun x => L (a x) (f x))) :=
    brick_extD d (.range reach) i hu
  rw [he,detour,extD_sub _ ((brick i).quiet_send hu).toFine
    (ha.bi h ((brick i).quiet_send hf).toFine), sub_sub_cancel]

end

/-! ## Transport -/

def travel (a : Fld (V 4)) (f : Fld ℝ) :=
  extD alt₃ (fun x => long4 (a x) (f x))

def car (i : Fin 4) (x : V 4) (c : ℝ) := x i * c

section
omit [Setup] [Ready] [SlabAPI]

@[toll_rule]
lemma car_bi (i : Fin 4) : IsBilinearMap ℝ (car i) := by poly_fam

lemma travel_law {a : Fld (V 4)} {f : Fld ℝ} (ha : Fine a) (hf : Fine f) :
    travel a f = advect a f + ∑ i, fun x => car i (pd i a x) (f x) := by

  funext x
  change sum4 (fun i => pd i (fun y => long4 (a y) (f y)) x i) = _
  simp only [ha.pdBi hf Rules.bi.long4, advect, Pi.add_apply,Finset.sum_apply]
  simp only [Fin.sum_univ_four,sum4,long4,car,smul_eq_mul]
  abel

end

structure CurrentRun (a : HF (V 4)) (k : ℕ) (A : Hy ℝ) (f : HF ℝ) : Prop where
  field : Bond reserve k A f
  costs : Bond reserve k A (travel a f)

namespace CurrentRun

variable {a : HF (V 4)} {f : HF ℝ}

lemma step₂ (ha : Crisp 3 a) (hr : CurrentRun a 2 A f) (i : Fin 4) :
    CurrentRun a 1 A ((brick i).send f) :=
  ⟨hr.field.take i,
   ((hr.costs.take i).sub ((detour_reserve Rules.bi.long4 (ha.low (by decide)) hr.field i).edge
     alt₃)).congr
      (filter_all _ => (detour_ext Rules.bi.long4 ¡ha.peak.fine ¡hr.field.quiet i alt₃).symm)⟩

lemma step₁ (ha : Crisp 3 a) (hr : CurrentRun a 1 A f) (i : Fin 4) :
    CurrentRun a 0 A ((brick i).send f) :=
  ⟨hr.field.take i, ((hr.costs.take i).sub (detour_edge Rules.bi.long4 ha hr.field i alt₃)).congr
    (filter_all _ => (detour_ext Rules.bi.long4 ¡ha.peak.fine ¡hr.field.quiet i alt₃).symm)⟩

lemma advection (ha : Crisp 3 a) (hr : CurrentRun a 0 A f) :
    Bond reserve 0 A (advect a f) := by
  have he : Bond reserve 0 A (∑ i, fun x => car i (pd i a x) (f x)) :=
    Bond.sum fun i _ => by tollq [ha.pd i,hr.field]
  exact (hr.costs.sub he).congr (filter_all _ => sub_eq_iff_eq_add.mpr (travel_law ¡ha.peak.fine ¡hr.field.fine))

lemma discount (ha : Crisp 3 a) (ht : Ev (∀ x ∈ slab, a x 0 = 1))
    (hr : CurrentRun a 0 A f) :
    Bond reserve 0 (reserve.scale * A) f := by
  refine Bond.reserve_mk hr.field.quiet ?_
  have hg : incline * mass incline f ≲ A :=
    (bound_advect span reserve.nonneg incline_big hr.field.quiet ha.peak.fine ht
      (fun i _ => (ha.pd i).bound)).trans (hr.advection ha).reserve_bound
  change mass incline f ≲ (1+incline)⁻¹ * A
  ugrow [hg,incline_big]

lemma paid (ha : Crisp 3 a) (ht : Ev (∀ x ∈ slab, a x 0 = 1))
    (hr : CurrentRun a 2 A f) :
    Bond reserve 2 (reserve.scale * A) f :=
  .step hr.field.quiet fun i => .step (hr.field.take i).quiet fun j =>
    ((hr.step₂ ha i).step₁ ha j).discount ha ht

end CurrentRun

def pickTri (L : V 4 →L[ℝ] ℝ) (j : Current) : Tri ℝ :=
  fun i => L (j i)

section
omit [Setup] [Ready] [SlabAPI]

@[toll_rule]
lemma pickTri_bi : IsBilinearMap ℝ pickTri := by
  constructor <;> intros <;> ext <;> simp [pickTri]

lemma pick_div {L : Fld (V 4 →L[ℝ] ℝ)} {j : Fld Current}
    (h : Fine L) (hj : Fine j) :
    extD alt₃ (fun x => pickTri (L x) (j x)) =
      (fun x => L x (extD alt₃ j x)) + ∑ i, fun x => pd i L x (j x i) := by
  funext x
  rw [Pi.add_apply,Finset.sum_apply]
  change sum4 (fun i => pd i (fun y => pickTri (L y) (j y)) x i) =
    L x (sum4 (fun i => pd i j x i)) + _
  simp only [h.pdBi hj pickTri_bi, Pi.add_apply, pickTri, Fin.sum_univ_four,sum4,map_add]
  abel

end

def tick (v : V 4) : V 4 := fun i => if i = 0 then 1 else v i

def wind [Load] (s : Bool) := tick ∘ beam s

variable [Pick]

omit [SlabAPI] in
lemma crisp_wind (s : Bool) : Crisp 19 (wind s) := by
  refine (crisp_beam s).post ?_
  unfold tick
  exact contDiff_pi.mpr fun i => by by_cases h : i = 0 <;> simp [h,contDiff_const,contDiff_apply]

omit [SlabAPI] [Ready] in
lemma wind_time (s : Bool) : Ev (∀ x ∈ slab, wind s x 0 = 1) :=
  .of_forall fun _ _ => rfl

omit [Setup] [Pick] [Ready] [SlabAPI] in
lemma wind_beam [Setup] [UIdx] [Load] (l : Loaded) {s : Bool} {x : V 4} (hx : x ∈ tube s (0.9*r)) :
    wind s x = beam s x := by
  funext i; simp only [wind,Function.comp_apply,tick]; split
  · subst i; exact (l.beam_time hx).symm
  · rfl

variable [SymAPI]
variable {β : ℝ} {q : Hy Strings} {u v : HF Split}

omit [SlabAPI] in
lemma TunedHarp.isolated (hj : TunedHarp β u v q) (s : Bool) :
    Ev (slab.EqOn (fun x => pickTri (isolate s x) (harp q x))
      (fun x => long4 (wind s x) (q s x))) := by
  filter_upwards [eventually_all.mpr fun t => (hj.filament t).supp,
    eventually_all.mpr fun t => SymAPI.dual s t,
    loaded] with _ h d l x hx
  funext i
  have e (t : Bool) :
      isolate s x ((thread t (q t) x) i) = if s=t then wind t x i * q t x else 0 := by
    simp only [thread,Pi.smul_apply,map_smul]
    by_cases hu : x ∉ closure (tube t (r/2))
    · simp [h t x hu]
    · have hc := not_not.mp hu
      rw [d t x ⟨hx,l.closure_tube (by darith [Setup.r_pos]) hc⟩ i,
        wind_beam l (l.closure_tube (by darith [Setup.r_pos]) hc)]
      split <;> simp [mul_comm]
  simp only [harp,Pi.add_apply,pickTri,map_add,e,long4,smul_eq_mul]
  cases s <;> simp

/-! ## Trying to stall -/

structure Stall (β : ℝ) (u v : HF Split) (q : Hy Strings) (A : Hy ℝ) : Prop where
  pos : 0 < β
  down : Down β u v
  tuned : TunedHarp β u v q
  lower : w^(2:ℝ) ≲[loss] A
  upper : Size 1 A
  stack : Bond reserve 1 A v
  strings (s : Bool) : Bond reserve 2 A (q s)

lemma bond_harp (hs : ∀ s, Bond reserve 2 A (q s)) :
    Bond reserve 2 A (harp q) := by
  unfold harp thread
  tollq [hs false,hs true, (crisp_static (SymAPI.whole false)).low (j := 2) (by decide),
    (crisp_static (SymAPI.whole true)).low (j := 2) (by decide)]

namespace Stall

lemma music (h : Stall β u v q A) :
    Bond reserve 2 A (harp q) := bond_harp h.strings

lemma cost [LocAPI] [EngineAPI] (h : Stall β u v q A) :
    Bond reserve 2 A (extD alt₃ (harp q)) := by
  have ho : Bond reserve 2 A (outlet v (harp q)) := by
    unfold outlet baseNote
    tollq [h.music,h.stack.up,crisp_ref.low (j:=2) (by decide)]
  have hd := deposit_gain ⟨_,by darith [h.pos],h.down.conservation h.tuned⟩ h.lower
  exact (hd.spend.add ho).congr (.of_forall (sub_add_cancel ..))

lemma ride [LocAPI] [EngineAPI] (h : Stall β u v q A) (s : Bool) :
    CurrentRun (wind s) 2 A (q s) := by
  have hi := (crisp_static (SymAPI.isolate s)).low (j := 3) (by decide)
  have hw := (crisp_wind s).low (j := 2) (by decide)
  have hp : Bond reserve 2 A (fun x => pickTri (isolate s x) (harp q x)) := by
    tollq [hi,h.music]
  have hk : Bond reserve 2 A (fun x => long4 (wind s x) (q s x)) := by
    tollq [hw,h.strings s]
  have hd : Bond reserve 2 A (extD alt₃ (fun x => pickTri (isolate s x) (harp q x))) := by
    refine Bond.congr ?_ (filter_all _ => (pick_div ¡hi.peak.fine ¡h.music.fine).symm)
    refine Bond.add ?_ (Bond.sum fun i _ => ?_)
    · tollq [hi,h.cost]
    · tollq [hi.pd i,h.music]
  exact ⟨h.strings s,hd.eqOn (filter_all _ => (¡hk.quiet).extD alt₃)
    (filter_all _ => extD_congr alt₃ ¡hp.fine ¡hk.fine (¡span).start.unique ¡(h.tuned.isolated s))⟩

lemma shrink_strings [LocAPI] [EngineAPI] (h : Stall β u v q A) (s : Bool) :
    Bond reserve 2 (reserve.scale * A) (q s) :=
  (h.ride s).paid ((crisp_wind s).low (by decide)) (wind_time s)

end Stall

/-! ## Kinetic equation -/

def Relieved (e : HF Legs) (A : Hy ℝ) (F : HF (Tri HP)) :=
  ∃ p : HF Pot, Bond reserve 0 (reserve.scale * A) p ∧ Bond reserve 0 A (F - drum e p)

variable {e : HF Legs} {y : HF Pot}

section
omit [Pick] [SymAPI]

section
omit [Setup] [Ready] [SlabAPI]

lemma drum_sub {e : Fld Legs} (he : Fine e) {f g : Fld Pot} (hf : Fine f) (hg : Fine g) :
    drum e (f-g) = drum e f - drum e g := by
  have hk : (fun x => kinetic (e x) ((f-g) x)) =
      (fun x => kinetic (e x) (f x)) - (fun x => kinetic (e x) (g x)) := by
    funext x; simp only [Pi.sub_apply]; tollring
  change extD alt₂ _ = _
  unfold kineticPair; rw [hk]
  exact extD_sub alt₂ (he.bi Rules.bi.kinetic hf) (he.bi Rules.bi.kinetic hg)

end

namespace Relieved
variable {F G : HF (Tri HP)}

omit [Ready] [SlabAPI]

lemma add (he : Ev (Fine e)) (hf : Relieved e A F) (hg : Relieved e A G) :
    Relieved e A (F+G) := by
  obtain ⟨f,hf,hF⟩ := hf
  obtain ⟨g,hg,hG⟩ := hg
  refine ⟨f+g,hf.add hg,(hF.add hG).congr ?_⟩
  filter_upwards [he,hf.fine,hg.fine] with _ he hf hg
  have h := drum_sub he (hf.add hg) hg
  rw [add_sub_cancel_right] at h
  rw [h]; abel

lemma adjust (hf : Relieved e A F) (h : Bond reserve 0 A (G-F)) :
    Relieved e A G :=
  let ⟨p,hp,hf⟩ := hf
  ⟨p,hp,(h.add hf).congr (.of_forall (sub_add_sub_cancel ..))⟩

end Relieved

lemma bond_gauge (hf : Bond reserve 0 A y) : Bond reserve 0 A (Maxwell.gauge y) :=
  Bond.pi (hf.pd_send H₁)

lemma quiet_after [EngineAPI] [MaxAPI]
    (he : Crisp 1 e) (hr : Ev (∀ x ∈ slab, legsMat (e x) ∈ port.range))
    (hf : Bond reserve 0 A y) (hs : Bond reserve 0 (reserve.scale * A) (Maxwell.gauge y))
    (hd : Bond reserve 0 A (drum e y)) :
    Bond reserve 0 (reserve.scale * A) y := by
  have hm : Crisp 1 (legsMat ∘ e) := by tollq [he]
  have he' : Crisp 0 (edge₁ e) := by
    unfold edge₁
    tollq [show Crisp 0 (parts e) from mint_parts Nat.zero_lt_one he]
  have hk : Bond reserve 0 A (maxwellSource e y) := by
    unfold maxwellSource
    tollq [he.post mirror_cd,hd,hf,he']
  have hw := Maxwell.bound span hm.peak.fine hr (fun i _ => (hm.pd i).bound)
    hf.quiet hk.fine (filter_all _ => maxwellSource_law ¡he.peak.fine ¡hr ¡hf.fine)
    (incline_huge.pos.mono fun h => h.le) incline_big
  have hg : mass incline (Maxwell.gauge y) ≲ (1+incline)⁻¹ * A := hs.reserve_bound
  have hh : incline * mass incline y ≲ A :=
    hw.trans (.add (by ugrow [hg,incline_big]) hk.reserve_bound)
  exact Bond.reserve_mk hf.quiet
    (show mass incline y ≲ (1+incline)⁻¹ * A by ugrow [hh,incline_big])

lemma Relieved.ease [EngineAPI] [MaxAPI] (he : Crisp 1 e)
    (hr : Ev (∀ x ∈ slab, legsMat (e x) ∈ port.range))
    (hf : Bond reserve 0 A y) (hl : Loom alt₁ H₂ y)
    (hj : Relieved e A (drum e y)) :
    Bond reserve 0 (reserve.scale * A) y := by
  obtain ⟨p,hp,hj⟩ := hj
  have h := hf.sub hp.spend
  have hd : Bond reserve 0 A (drum e (y-p)) :=
    hj.congr (filter_all _ => (drum_sub ¡he.peak.fine ¡hf.fine ¡hp.fine).symm)
  have hg : Bond reserve 0 (reserve.scale * A) (Maxwell.gauge (y-p)) := by
    refine (bond_gauge hp).neg.eqOn (bond_gauge h).quiet ?_
    filter_upwards [hl,span,hp.fine] with _ hl hs hp x hx
    have e : extD alt₀ (H₁.send y) x = 0 := hl.gauge hs hx
    change -(extD alt₀ (H₁.send p) x) = extD alt₀ (H₁.send (y-p)) x
    rw [H₁.send_sub hl.quiet.toFine hp,
      extD_sub _ (H₁.fine_send hl.quiet.toFine) (H₁.fine_send hp),
      Pi.sub_apply,e,zero_sub]
  exact ((quiet_after he hr h hg hd).add hp).congr (.of_forall (sub_add_cancel ..))

end

variable [LocAPI]

namespace Stall

lemma errors (h : Stall β u v q A) :
    Bond reserve 1 (reserve.scale * A) (faults u v (harp q)) :=
  deposit_gain ⟨_,by darith [h.pos],h.down.errors h.tuned⟩ h.lower

omit [LocAPI] [SymAPI] in
lemma mellow (hv : Bond reserve 1 A v) :
    Bond reserve 1 A (drift v) := by
  unfold drift steady
  tollq [crisp_ref.low (j := 1) (by decide),hv]

omit [LocAPI] [SymAPI] [SlabAPI] in
lemma offset (h : Stall β u v q A) (hs : Solo β u v e y) :
    Bond reserve 1 (reserve.scale * A) (Split.a ∘ v - y) :=
  deposit_gain ⟨_,by darith [h.pos],hs.close⟩ h.lower

omit [LocAPI] [SymAPI] [SlabAPI] in
lemma playing (h : Stall β u v q A) (hs : Solo β u v e y) :
    Bond reserve 1 A y :=
  ((h.stack.map Rules.linear.Split.a).sub (h.offset hs).spend).congr (.of_forall (sub_sub_cancel ..))

lemma plays (h : Stall β u v q A) (hs : Solo β u v e y) :
    Bond reserve 1 A (drum e y - squall (harp q)) := by
  have hk : Bond reserve 1 A (layer u v (harp q)) :=
    (h.errors.spend.sub (mellow h.stack)).map Rules.linear.Res.H
  have he := deposit_gain ⟨_,by darith [h.pos],hs.agrees⟩ h.lower
  refine (hk.sub he.spend).congr (.of_forall ?_)
  intro
  rw [kinetic_response u v (harp q)]
  abel

lemma notes (h : Stall β u v q A) (hs : Solo β u v e y) (i : Fin 4) :
    Bond reserve 0 A (drum e ((brick i).send y) - (brick i).send (squall (harp q))) := by
  have h₁ := detour_edge Rules.bi.kinetic (hs.crisp.low (by decide)) (h.playing hs) i alt₂
  have he := h.plays hs
  refine ((he.take i).sub h₁).congr ?_
  have hf := hs.crisp.peak.fine
  filter_upwards [hs.loom.quiet,he.fine,hf] with _ hy hd hf
  have hr : Fine (drum e y) := (hf.bi Rules.bi.kinetic hy.toFine).extD alt₂
  have hk := hr.sub hd
  rw [sub_sub_cancel] at hk
  have hp : drum e ((brick i).send y) = (brick i).send (drum e y) - _ :=
    detour_ext Rules.bi.kinetic hf hy i alt₂
  rw [hp,(brick i).send_sub hr hk]
  abel

lemma subdue [MaxAPI] [EngineAPI] (h : Stall β u v q A) (hs : Solo β u v e y)
    (hr : ∀ i, Relieved e A ((brick i).send (squall (harp q)))) :
    Bond reserve 1 (reserve.scale * A) (Split.a ∘ v) := by
  have hy : Bond reserve 1 (reserve.scale * A) y :=
    .step hs.loom.quiet fun i =>
      Relieved.ease (hs.crisp.low (by decide))
        (near_protected ⟨_,by norm_num,hs.sharp.peak⟩)
        ((h.playing hs).take i)
        (filter_all _ => (¡hs.loom).act ¡span i (m := .range reach) reach_pos.le)
        ((hr i).adjust (h.notes hs i))
  exact ((h.offset hs).add hy).congr (.of_forall (sub_add_cancel ..))

lemma subdue_all [MaxAPI] [EngineAPI] (h : Stall β u v q A) (hs : Solo β u v e y)
    (hr : ∀ i, Relieved e A ((brick i).send (squall (harp q)))) :
    Bond reserve 1 (reserve.scale * A) v := by
  have hm : Bond reserve 2 (reserve.scale * A) (response u v (harp q)) := by
    have hd := (mellow h.stack).up_scale
    have hj := bond_harp h.shrink_strings
    unfold response storm
    tollq [h.errors.up,hd,hj,crisp_ref.low (j := 2) (by decide)]
  simp only [response_eq] at hm
  have hI : Bond reserve 1 (reserve.scale * A) (Split.I ∘ v) := by
    have hi := hm.map Rules.linear.Res.E
    exact h.down.trial.loomI.reclaim hi
  have hU : Bond reserve 1 (reserve.scale * A) (Split.U ∘ v) := by
    have hi := hm.map Rules.linear.Res.F
    exact h.down.trial.loomU.reclaim hi
  have hb : Bond reserve 1 (reserve.scale * A) (Split.b ∘ v) := by
    have hi := hm.map Rules.linear.Res.G
    exact h.down.trial.loomB.reclaim hi
  change Bond reserve 1 (reserve.scale * A) (fun x => ((v x).I,(v x).U,(v x).b,(v x).a))
  tollq [hI,hU,hb,h.subdue hs hr]

end Stall

lemma Down.pardon (h : Down β u v) (hp : 0 < β)
    (hv : Gain (Cash 1) 2 v) : Wins v := by
  obtain ⟨q,hj⟩ := h.peelJ
  have hd : Gain (Cash 1) 2 (drift v) := by
    unfold drift steady
    toll [crisp_ref.even.low (j := 1) (by decide),hv]
  obtain ⟨c,hc,he⟩ : Gain (Cash 1) 2 (faults u v (harp q) - drift v) := by toll [hd,h.errors hj,hp]
  have hi : Cash 1 c (edge₀ (Split.I ∘ v)) := by
    refine (he.map Rules.linear.Res.E).congr (.of_forall ?_)
    intro
    change _ = Res.E ∘ dHigh v (fun x => ell₁ (u x) (v x))
    rw [← response_eq u v (harp q)]
    funext x
    unfold response; rw [Function.comp_apply,Pi.sub_apply,Pi.sub_apply,Pi.add_apply]
    have hz : (storm (harp q) x).E = 0 := rfl
    simp only [Rules.linear.Res.E.map_add,Rules.linear.Res.E.map_sub,hz,add_zero]
  have hc₁ : Cash 1 c (edge₁ (Split.U ∘ v)) := by
    refine (he.map Rules.linear.Res.F).congr (.of_forall ?_)
    intro
    change _ = Res.F ∘ dHigh v (fun x => ell₁ (u x) (v x))
    rw [← response_eq u v (harp q)]
    funext x
    unfold response; rw [Function.comp_apply,Pi.sub_apply,Pi.sub_apply,Pi.add_apply]
    have hz : (storm (harp q) x).F = 0 := rfl
    simp only [Rules.linear.Res.F.map_add,Rules.linear.Res.F.map_sub,hz,add_zero]
  exact ⟨⟨_,hp,h.pot.sea⟩,⟨_,by rarith [hp],h.curvature.sea⟩,
    ⟨_,hc,(h.trial.loomI.cash hi).sea⟩,⟨_,hc,(h.trial.loomU.cash hc₁).sea⟩,
    by toll [hv],by toll [hv]⟩

def merger [UIdx] (v : Fld Split) (q : Strings) :=
  folio 1 incline v + folio 2 incline (q false) + folio 2 incline (q true)

section

omit [Ready] [SlabAPI] [Pick] [SymAPI] [LocAPI] in
lemma merger_ge [UIdx] (v : Fld Split) (q : Strings) :
    folio 1 incline v ≤ merger v q ∧ ∀ s, folio 2 incline (q s) ≤ merger v q := by
  unfold merger
  have h₁ : 0 ≤ folio 1 incline v := folio_nonneg
  have h₂ : 0 ≤ folio 2 incline (q false) := folio_nonneg
  have h₃ : 0 ≤ folio 2 incline (q true) := folio_nonneg
  exact ⟨by rarith [h₁,h₂,h₃], fun s => by cases s <;> rarith [h₁,h₂,h₃]⟩

omit [SlabAPI] [Pick] [SymAPI] [LocAPI] in
lemma folio_size {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : HF E} {k : ℕ} {a : ℝ} (h : Cash k a f) : Size a (folio k incline f) :=
  Size.real.mpr ((folio_loss h.quiet).1.trans h.est)

omit [SymAPI] [SlabAPI] in
lemma Down.obtain_stall (h : Down β u v) (hp : 0 < β)
    (hj : TunedHarp β u v q) (hv : ¬Gain (Cash 1) 2 v) :
    Stall β u v q (merger v q) := by
  have hs : Bond reserve 1 (merger v q) v :=
    Bond.reserve_mk h.neg.quiet
      (.of_le (.of_forall folio_nonneg) (.of_forall (merger_ge _ _).1))
  refine ⟨hp,h,hj,?_,?_,hs,fun s => Bond.reserve_mk (hj.filament s).mass.quiet
    (.of_le (.of_forall folio_nonneg) (.of_forall ((merger_ge _ _).2 s)))⟩
  · apply val_not_gain.mp
    rintro ⟨a,ha,hm⟩
    exact hv ⟨_,ha,hs.release (Size.real.mp hm)⟩
  · have hq (s : Bool) := folio_size (hj.filament s).strand.pays.up
    unfold merger
    toll [folio_size h.neg,hq false,hq true,hp]

lemma Stall.absurd [EngineAPI] [MaxAPI] (h : Stall β u v q (merger v q)) (hs : Solo β u v e y)
    (hr : ∀ i, Relieved e (merger v q) ((brick i).send (squall (harp q)))) :
    False := by
  have hb := ((h.subdue_all hs hr).reserve_bound.add (h.shrink_strings false).reserve_bound).add
    (h.shrink_strings true).reserve_bound
  change merger v q ≲ reserve.scale * merger v q at hb
  have hn : Ev (merger v q ≠ 0) :=
    by ugrow [h.lower,show Ev (w^(2:ℝ) ≠ 0) from .of_forall (wppos _).ne']
  exact scale_small (by ugrow [hn,hb])

lemma Trial.reduce [EngineAPI] [MaxAPI] (h : Backdrop u) (t : Trial u v)
    (ex : ExactTest u v) (g : Gain Sea 0 (Split.a ∘ v))
    (relief : ∀ (β : ℝ) (q : Hy Strings) (A : Hy ℝ) (e : HF Legs) (y : HF Pot),
      Stall β u v q A → Solo β u v e y →
        ∀ i, Relieved e A ((brick i).send (squall (harp q)))) :
    Wins v := by
  obtain ⟨b,hb,g⟩ := g
  let β := min b 0.05
  have hp : 0 < β := lt_min hb (by norm_num)
  have hd : Down β u v := ⟨hp.le,min_le_right ..,h,t,ex,
    Cash.of_sea (g.mono (min_le_left ..)) t.negA.quiet⟩
  refine hd.pardon hp (by_contra fun hv => ?_)
  obtain ⟨q,hj⟩ := hd.peelJ
  obtain ⟨_,_,hs⟩ := hd.soliloquy
  have hk := hd.obtain_stall hp hj hv
  exact hk.absurd hs (relief _ _ _ _ _ hk hs)

end

/-! ## Reduction of the particular solution task

After commuting a primitive through the coefficient and writing
a scalar as divergence, sources are of the form `G ∂ᵢ f` where
the scalar f has useful transport properties.
-/

def theme [Load] (s : Bool) : Fld (Tri HP) :=
  fun x i => (0,(refSol x).I.Ω • whole s x i)

structure Rider (s : Bool) (A : Hy ℝ) (f : HF ℝ) : Prop where
  low : w^(2:ℝ) ≲[loss] A
  hi : Size 1 A
  weight : Bond reserve 0 (reserve.scale * A) f
  advected : Bond reserve 0 A (advect (wind s) f)
  deriv (i : Fin 4) : Cash 0 1 (pd i f)

variable [EngineAPI]

lemma Stall.rider (h : Stall β u v q A) (s : Bool) (i j : Fin 4) :
    Rider s A ((brick j).send ((brick i).send (q s))) := by
  have ha := (crisp_wind s).low (j := 3) (by decide)
  have hk := ((h.ride s).step₂ ha i).step₁ ha j
  exact ⟨h.lower,h.upper,hk.discount ha (wind_time s),hk.advection ha,
    fun k => (((h.tuned.filament s).strand.pays.take i).pd_send (brick j) k).mono
      (by darith [h.pos])⟩

/-- Sufficient condition for aligned relief. -/
def Tribute (e : HF Legs) (A : Hy ℝ) : Prop :=
  ∀ s, ∃ G : HF (Tri HP), Crisp 2 G ∧
    Ev ((slab ∩ closure (tube s (r/2))).EqOn G (theme s)) ∧
    ∀ i (f : HF ℝ), Rider s A f →
      Relieved e A (fun x => pd i f x • G x)

omit [SlabAPI] [Pick] [SymAPI] [LocAPI] [EngineAPI] in
lemma Relieved.replace {F G : HF (Tri HP)}
    (hf : Relieved e A F) (hq : Ev (Quiet F)) (hk : Ev (Quiet G))
    (eqn : Ev (slab.EqOn F G)) :
    Relieved e A G :=
  hf.adjust (Bond.zero.eqOn (filter_all _ => (¡hk).sub ¡hq)
    (eqn.mono fun h _ hx => (sub_eq_zero.mpr (h hx).symm).symm))

def anthem [Load] (s : Bool) (q : Fld ℝ) :=
  squall (thread s q)

omit [LocAPI] [EngineAPI] in
lemma Stall.anthemQuiet (h : Stall β u v q A) (s : Bool) :
    Ev (Quiet (anthem s (q s))) := by
  have hs : Bond reserve 2 A (anthem s (q s)) := by
    unfold anthem squall storm thread
    tollq [h.strings s,crisp_ref.low (j := 2) (by decide),
      (crisp_static (SymAPI.whole s)).low (j := 2) (by decide)]
  exact hs.quiet

lemma Stall.payTribute (h : Stall β u v q A) (he : Ev (Fine e)) (ht : Tribute e A)
    (s : Bool) (i : Fin 4) :
    Relieved e A ((brick i).send (anthem s (q s))) := by
  obtain ⟨G,hg,hc,hp⟩ := ht s
  let z : HF ℝ := (brick i).send (q s)
  have hz : Bond reserve 1 A z := (h.strings s).take i
  let g : HF (Tri HP) := fun x => z x • G x
  let v : Hy (Fin 4 → Fld ℝ) := fun j => pd j ((brick j).send z)
  have hm (j) : Relieved e A (fun x => v j x • G x) := hp j _ (h.rider s i j)
  have hall : Relieved e A (∑ j, fun x => v j x • G x) := by
    simp only [Fin.sum_univ_four]
    exact .add he (.add he (.add he (hm 0) (hm 1)) (hm 2)) (hm 3)
  have hv : Bond reserve 1 A (∑ j, fun x => v j x • G x) := by
    refine Bond.sum fun j _ => ?_
    have hv : Bond reserve 1 A (v j) := (hz.take j).pd j
    tollq [hv,hg]
  have hg1 : Bond reserve 1 A g := by unfold g; tollq [hz,hg]
  have hr : Relieved e A g := by
    refine hall.replace hv.quiet hg1.quiet ?_
    filter_upwards [hz.quiet,span] with _ h hs x hx
    simp only [v,g,Finset.sum_apply,← Finset.sum_smul,brick_div hs h hx]
  have bi : IsBilinearMap ℝ (fun (x : Tri HP) (c : ℝ) => c • x) := by poly_fam
  have hk : Relieved e A ((brick i).send (fun x => q s x • G x)) :=
    hr.adjust (detour_reserve bi hg (h.strings s) i)
  have hq : Bond reserve 2 A (fun x => q s x • G x) := by tollq [hg,h.strings s]
  refine hk.replace (hq.take i).quiet
    (filter_all _ => (brick i).quiet_send ¡(h.anthemQuiet s)) ?_
  filter_upwards [hc,(h.tuned.filament s).supp,span] with _ he hs h
  refine (brick i).send_congr h.start fun x hx => ?_
  funext j
  change q s x • G x j = -((0 : V 4), -(refSol x).I.Ω • q s x • whole s x j)
  by_cases hu : x ∈ closure (tube s (r/2))
  · rw [he ⟨hx,hu⟩]
    exact Prod.ext (by simp [theme]) (by simp [theme]; exact smul_comm ..)
  · rw [hs x hu]
    exact Prod.ext (by simp) (by simp)

lemma Stall.solves (h : Stall β u v q A) (hs : Solo β u v e y) (ht : Tribute e A)
    (i : Fin 4) :
    Relieved e A ((brick i).send (squall (harp q))) := by
  have he := hs.crisp.peak.fine
  have heq [UIdx] : squall (harp q) = anthem false (q false) + anthem true (q true) := by
    funext x
    simp only [anthem,squall,storm,harp,Function.comp_apply,Pi.add_apply,Pi.neg_apply]
    tollring
  have hh := Relieved.add he (h.payTribute he ht false i) (h.payTribute he ht true i)
  refine hh.adjust (Bond.zero.congr ?_)
  filter_upwards [h.anthemQuiet false,h.anthemQuiet true] with _ hf hg
  rw [heq,(brick i).send_add hf.toFine hg.toFine,sub_self]

end

section

/-!
# Dealing with the aligned source

Use a spatial-frequency multiplier in ray coordinates, so temporal
derivatives are cheap. This constructs a particular solution for
a critical aligned source in the kinetic equation, and completes
the negative estimates for tube continuation.
-/

open Lines

namespace Align

def warp [Load] (s : Bool) : DirMatrix :=
  fun i j x => (stampScale j)⁻¹ * across s j x i

section
open SmoothBranching.Extensions
variable [RayPullAPI] [UIdx] [Load] {s : Bool} {f : Fld ℝ} {x z : V 4}

lemma sent_eq (l : Loaded) (hf : Fine f) (hz : OnRay s x z) (hw : z ∈ disc (0.8*r)) :
    fromRay s f x = f (stamp.symm z) := by
  rw [hz.read (hf.fromRay s l).periodic]
  have h := (RayPullAPI.regular l s ℝ).from_eq hf (z := stamp.symm z)
  rw [stamp.apply_symm_apply] at h
  exact h hw

lemma moved_eq (l : Loaded) (hf : Fine f) (hx : x ∈ tube s (0.8*r)) (i : Fin 4) :
    pd i (fromRay s f) x = moved (fromRay s) (warp s) i f x := by
  obtain ⟨z,hw,ht⟩ := hx
  have hz : OnRay s x z := ⟨disc_mono (by darith [Setup.r_pos]) hw,ht⟩
  have e : fromRay s f =ᶠ[𝓝 x] f ∘ stamp.symm ∘ liftRay s z := by
    filter_upwards [hz.lift_on l,hz.lift_cont l ((disc_open _).mem_nhds hw)] with _ h hw
    exact sent_eq l hf h hw
  have hd := (hz.lift_cd l).differentiableAt (by simp)
  rw [(e.pd i).eq_of_nhds,pd_comp (hf.diff _) (stamp.symm.differentiableAt.comp x hd),
    pd_comp stamp.symm.differentiableAt hd,stamp.symm.fderiv,
    fderiv_apply_eq_sum_pd]

  simp only [Function.comp_apply,hz.lift l,moved,warp,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hw' : ‖transverse z‖ ≤ 0.9*r := (le_of_lt hw).trans (by darith [Setup.r_pos])
  rw [sent_eq l (hf.pd j) hz hw,hz.across_eq l hw', ← hz.jac_lift l,jacmat_apply]
  change stamp.symm _ j * _ = _
  rw [stamp_symm_apply,div_eq_inv_mul]

lemma moved_return (l : Loaded) (hf : Fine f) (hx : x ∈ tube s (0.8*r)) (i : Fin 4) :
    pd i f x = moved (fromRay s) (warp s) i (toRay s f) x := by
  have e : fromRay s (toRay s f) =ᶠ[𝓝 x] f := by
    filter_upwards [(l.open_tube s (by darith [Setup.r_pos])).mem_nhds hx] with y hy
    obtain ⟨z,hw,ht⟩ := hy
    have hz : OnRay s y z := ⟨disc_mono (by darith [Setup.r_pos]) hw,ht⟩
    have h := (RayPullAPI.regular l s ℝ).to_eq f (z := stamp.symm z)
    rw [stamp.apply_symm_apply] at h
    exact (sent_eq l (hf.toRay s l) hz hw).trans ((h hw).trans (hz.read hf.periodic).symm)
  exact (e.symm.pd i).eq_of_nhds.trans (moved_eq l (hf.toRay s l) hx i)

end

/-! ## Spatial kinetic symbol -/

section
omit [Setup]

def lead : Legs →L[ℝ] Detector Pot (Tri HP) :=
  (show IsBilinearMap ℝ (fun (e : Legs) (f : Frm Pot) => d₂ (fun i => kinetic e (f i)))
    by poly_fam).toContinuousBilinearMap

lemma lead_eq (r : Legs) (g : Frm Pot) : lead r g = d₂ (fun i => kinetic r (g i)) := rfl

lemma lead_symb (r : Split) (p : V 4) (a : Pot) :
    lead r.e (long4 p a) = Wave.kin (legsMat r.e) p a := by
  rw [kin_edge,lead_eq,show colegs (legsMat r.e) = r.e from rfl]
  exact congrArg d₂ (funext fun i => Rules.bi.kinetic.smul_right ..)

def unit (v : V 3) : V 3 :=
  if v = 0 then Pi.single 0 1 else ‖v‖⁻¹ • v

lemma unit_norm (v : V 3) : ‖unit v‖ = 1 := by
  rw [unit]
  split
  · rw [Pi.norm_single,norm_one]
  · rename_i h; simp [norm_smul,h]

lemma size_unit (v : V 3) : ‖v‖ • unit v = v := by
  by_cases h : v = 0
  · simp [h]
  · rw [unit,ite_eq_right h]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _

def adjust (v : V 3) : V 3 := fun j => (stampScale j.succ)⁻¹ * v j

end

section
variable [Load]

lemma spatial_pulled (s : Bool) (x : V 4) (v : V 3) :
    pull (warp s) x v =
      ‖adjust v‖ • spatialCov s (unit (adjust v)) x := by
  calc
    _ = spatialCov s (adjust v) x := by
      funext i
      simp only [pull,Fin.sum_univ_three,spatialCov,contract3,sum3,adjust,
        Pi.add_apply,Pi.smul_apply,smul_eq_mul,warp]
      ring
    _ = _ := by
      simp only [spatialCov,contract3,sum3,smul_add,smul_smul]
      have h (j) := congrFun (size_unit (adjust v)) j
      simp only [Pi.smul_apply,smul_eq_mul] at h
      simp only [h]

def cover (s : Bool) := viaRay s (rayCut (0.6*r) (0.7*r))

lemma cover_supp {s : Bool} {x : V 4} (h : cover s x ≠ 0) :
    x ∈ tube s (0.8*r) :=
  tube_mono (a := 0.7*r) (by darith [Setup.r_pos]) (by_contra fun hx =>
    h (via_rayCut_off (by darith [Setup.r_pos]) (by darith [Setup.r_pos]) hx))

def blank (j : Current) : Tri HP := fun i => (0,j i)

omit [Setup] [Load] in
@[toll_rule]
lemma blank_lin : IsLinearMap ℝ blank := by poly_fam

def vol (s : Bool) (x : V 4) := cover s x * (refSol x).I.Ω

def sheet (s : Bool) (x : V 4) := vol s x • blank (whole s x)

lemma sheet_cover {s : Bool} {x : V 4} (h : sheet s x ≠ 0) :
    x ∈ tube s (0.8*r) :=
  cover_supp (fun e => h (by simp [sheet,vol,e]))

lemma sheet_eq [UIdx] (l : Loaded) {s : Bool} {x : V 4}
    (hx : x ∈ closure (tube s (r/2))) :
    sheet s x = theme s x := by
  have e : cover s x = 1 := l.rayCut_inner (by darith [Setup.r_pos]) (by darith [Setup.r_pos])
    (by darith [Setup.r_pos]) (subset_closure (l.closure_tube (by darith [Setup.r_pos]) hx))
  simp only [sheet,vol,e,one_mul]
  exact funext fun i => Prod.ext (smul_zero _) rfl

def reed (s : Bool) (i : Fin 4) (k : V 3) (x : V 4) :=
  vol s x • (spatialCov s k x i • strike s k x)

lemma reed_cover {s : Bool} {x : V 4} {i k} (h : reed s i k x ≠ 0) :
    x ∈ tube s (0.8*r) :=
  cover_supp (fun e => h (by simp [reed,vol,e]))

end

variable [Ready] [Pick] [SymAPI]

lemma plays (s : Bool) (i : Fin 4) :
    Ev (∀ x ∈ slab, ∀ v : V 3,
        lead (refSol x).e (long4 (pull (warp s) x v) (reed s i (unit (adjust v)) x))
          = pull (warp s) x v i • sheet s x) := by
  filter_upwards [SymAPI.kin_strike s] with _ hs x hx v
  rw [spatial_pulled, reed, sheet]
  by_cases h : cover s x = 0
  · have e (k : V 4) : long4 k (0 : Pot) = 0 := funext fun _ => smul_zero _
    simp [vol,h,e]
  let k := unit (adjust v)
  have hi : lead (refSol x).e (long4 (spatialCov s k x) (strike s k x)) = blank (whole s x) :=
    (lead_symb ..).trans (hs k (unit_norm _) x ⟨hx,
      tube_mono (by rarith) (cover_supp h)⟩)
  have e (a b : ℝ) (p : V 4) (f : Pot) :
      long4 (a • p) (b • p i • f) = (a • p) i • b • long4 p f := by
    funext j; simp only [long4,Pi.smul_apply,smul_eq_mul,smul_smul]; ring_nf
  rw [e,map_smul,map_smul,hi]

section
omit [SymAPI]

lemma crisp_across (s : Bool) (i : Fin 4) : Crisp 19 (across s i) :=
  firm_of_season (across_spot s i).fine (fun _ => across_season s i)

lemma crisp_warp (s : Bool) (i j : Fin 4) : Crisp 19 (warp s i j) := by
  unfold warp
  tollq [crisp_across s j]

lemma crisp_vol (s : Bool) : Crisp 19 (vol s) := by
  have h₁ : 0 ≤ 0.6*r := by darith [Setup.r_pos]
  have h₂ : 0.6*r < 0.7*r := by darith [Setup.r_pos]
  have h₃ : 0.7*r < r := by darith [Setup.r_pos]
  have hc : Crisp 20 (cover s) :=
    firm_of_season (filter_all _ => (¡loaded).rayCut_fine s h₁ h₂ h₃)
      (fun _ => via_rayCut_season s h₁ h₂ h₃)
  unfold vol
  tollq [hc.low (j := 19) (by decide),crisp_ref]
end

lemma crisp_sheet (s : Bool) : Crisp 19 (sheet s) := by
  unfold sheet
  tollq [crisp_vol s,crisp_static (SymAPI.whole s)]

lemma crisp_reed (s : Bool) (i : Fin 4) {k : Hy (V 3)} (hk : Ev (‖k‖ = 1)) :
    Crisp 19 (reed s i k) := by
  have hu : Crisp 19 (fun _ => k) :=
    firm_of_season (p := 0) (.of_forall (.const _)) (fun _ _ => .const (by ugrow [hk]))
  have hp : Crisp 19 (spatialCov s k) := by
    unfold spatialCov contract3 sum3
    tollq [hu,crisp_across s (Fin.succ 0),crisp_across s (Fin.succ 1),crisp_across s (Fin.succ 2)]
  have hs : Crisp 19 (strike s k) :=
    firm_of_season (SymAPI.strike s hk).1 (SymAPI.strike s hk).2
  unfold reed
  tollq [crisp_vol s,hp,hs]

variable {A : Hy ℝ} {s : Bool} {f : HF ℝ}

section
omit [SymAPI]

variable [RayPullAPI]

lemma return_port (s : Bool) : Port (fromRay s) where
  quiet := filter_all _ => fun _ h => h.fromRay s ¡loaded
  repr := .of_forall fun _ => ⟨_,_,fun _ => rfl⟩
  cost _ hg := bound_fromRay s (filter_all _ => (¡hg).toFine)

lemma into (s : Bool) (h : Bond reserve 0 A f) : Bond reserve 0 A (toRay s f) :=
  .reserve_mk (filter_all _ => (¡h.quiet).toRay s ¡loaded)
    ((bound_toRay s h.fine).trans h.reserve_bound)

lemma temporal (h : Rider s A f) : Bond reserve 0 A (pd 0 (toRay s f)) := by
  refine (into s h.advected).congr ?_
  filter_upwards [loaded,h.weight.fine] with _ l hf
  symm
  refine (RayPullAPI.regular l s ℝ).time hf _ fun z hz => ?_
  rw [wind_beam l (chart_mem_tube s hz)]
  exact (onRay_chart s (disc_mono (by darith [Setup.r_pos]) hz)).beam_eq l (le_of_lt hz)

lemma all_pd (h : Rider s A f) (i : Fin 4) : Bond reserve 0 (w^(0.9:ℝ)) (pd i (toRay s f)) := by
  have h₁ : Bond reserve 0 (w^(0.9:ℝ)) f :=
    (h.weight.spend.release (Size.real.mp h.hi)).deposit (wp_strict (by norm_num))
  have h₂ : Bond reserve 0 (w^(0.9:ℝ)) (parts f) :=
    Bond.pi fun j => (h.deriv j).deposit (wp_strict (by norm_num))
  obtain ⟨_,_,hc⟩ := RayPullAPI.control s ℝ
  have hp : mass incline (pd i (toRay s f)) ≲ mass incline f + mass incline (parts f) :=
    le_bound (.of_forall mass_nonneg) (filter_all _ => (¡hc).pd_le ¡h₁.fine incline i)
  exact Bond.reserve_mk (filter_all _ => ((¡h₁.quiet).toRay s ¡loaded).pd i)
    (hp.trans (h₁.reserve_bound.add h₂.reserve_bound))

end

open Micro in
lemma play [SlabAPI] [RayPullAPI] (h : Rider s A f) (i : Fin 4) :
    ∃ a : HF Pot,
      Bond reserve 0 (reserve.scale * A) a ∧
      (∀ j, Bond reserve 0 (w^(0.9:ℝ)) (pd j a)) ∧
      Bond reserve 0 A (fun x => lead (refSol x).e (parts a x) - pd i f x • sheet s x) := by
  have hp : Ev (0 < |A|) := by
    exact filter_all _ => abs_pos.mpr ¡(show Ev (A ≠ 0) by
      ugrow [h.low,show Ev (w^(2:ℝ) ≠ 0) from .of_forall (wppos _).ne'])
  have hm : Crisp 19 (fun x => lead (refSol x).e) :=
    crisp_coframe.post lead.contDiff

  have hle : |A| ≲ w^(0.9:ℝ) := by
    have h' : A ≺ w^(0.9:ℝ) := fun g =>
      wp_strict (by norm_num) ((loss.of_bound g).trans (Size.real.mp h.hi))
    ugrow [h']
  obtain ⟨a,ha,had,hout⟩ := tune _ (return_port s) (warp s)
    (fun i j => (crisp_warp s i j).low (by decide)) _ (hm.low (by decide))
    _ ((crisp_sheet s).low (by decide)) i (fun k => reed s i (unit (adjust (freq k))))
    (fun k => (crisp_reed s i (.of_forall (unit_norm _))).low (by decide))
    (filter_all _ => fun _ _ _ hk j _ hf => moved_eq ¡loaded hf.toFine (reed_cover hk) j)
    (filter_all _ => fun x hx k => (¡(plays s i)) x hx (freq k))
    hp hle ((into s h.weight).relax (Budget.bound_base.mpr (by ugrow [])))
    ((temporal h).relax (Budget.bound_base.mpr (by ugrow []))) (all_pd h)
  refine ⟨a,ha.relax (Budget.bound_base.mpr (by ugrow [])),had,
    (hout.congr ?_).relax (Budget.bound_base.mpr (by ugrow []))⟩
  filter_upwards [loaded,h.weight.fine] with _ l hf
  funext x
  by_cases h : sheet s x = 0
  · simp [h]
  · rw [moved_return l hf (sheet_cover h)]

/-! ## Relief and conclusion -/

def react (p : Frm Legs) (a : Pot) := d₂ (fun i => kinetic (p i) a)

section
omit [SymAPI] [Ready] [Setup] [Pick]

@[toll_rule]
lemma react_bi : IsBilinearMap ℝ react := by poly_fam

lemma reacts {e : Fld Legs} {a : Fld Pot} (he : Fine e) (ha : Fine a) (x : V 4) :
    drum e a x = react (parts e x) (a x) + lead (e x) (parts a x) := by
  rw [lead_eq]
  change alt₂ (fun i => pd i (fun y => kinetic (e y) (a y)) x) =
    alt₂ (fun i => kinetic (parts e x i) (a x)) + alt₂ (fun i => kinetic (e x) (parts a x i))
  rw [← map_add]
  exact congrArg alt₂ (funext fun i =>
    congrFun (he.pdBi ha Rules.bi.kinetic i) x)

end

variable [SlabAPI] [RayPullAPI]

attribute [local toll_rule] bi_eval

lemma relieve {e : HF Legs} (he : Crisp 4 e) (hs : Evenly 4 1.8 (e - Split.e ∘ refSol))
    (h : Rider s A f) (i : Fin 4) :
    Relieved e A (fun x => pd i f x • sheet s x) := by
  obtain ⟨a,ha,had,hout⟩ := play h i
  have hr : Bond reserve 0 A (fun x => react (parts e x) (a x)) := by
    tollq [he.parts,ha.spend]
  have hq : Bond reserve 0 (w^(0.9:ℝ)) (parts a) :=
    Bond.pi had
  have hz : Peak slab 1.8 (lead ∘ (e - Split.e ∘ refSol)) :=
    hs.peak.map lead.isLinear

  have hQ : Cash 0 0.9 (parts a) := hq.release (.refl _)
  have hp : Gain (Cash 0) 2 (fun x => (lead ∘ (e - Split.e ∘ refSol)) x (parts a x)) := by
    toll [hz,hQ]
  refine ⟨a,ha,((hout.add hr).add (deposit_gain hp h.low).spend).neg.congr ?_⟩
  filter_upwards [he.peak.fine,ha.fine] with _ he ha
  funext x
  simp only [Pi.neg_apply,Pi.sub_apply,Pi.add_apply,Function.comp_apply,map_sub,
    sub_apply,reacts he ha]
  abel

lemma tribute {e : HF Legs} (he : Crisp 4 e) (hs : Evenly 4 1.8 (e - Split.e ∘ refSol)) :
    Tribute e A :=
  fun s => ⟨sheet s,(crisp_sheet s).low (by decide),
    filter_all _ => fun _ hx => sheet_eq ¡loaded hx.2,
    fun i _ h => relieve he hs h i⟩

end Align

omit [Setup] in
theorem makeNegative [SlabAPI] [RayPullAPI] [SymAPI] [EngineAPI] [LocAPI] [MaxAPI] :
    NegativeAPI where
  peeled := Trial.peeled
  improve h t ex g := Trial.reduce h t ex g fun _ _ _ _ _ hk hs =>
    hk.solves hs (Align.tribute hs.crisp hs.sharp)

end

/-!
# Energy argument

The trilinear tests give full control of divergence tested against
a weight. Flux positivity gives the desired gain.
-/

def Audible (A : Hy ℝ) : Prop := 1 ≲[loss] A

variable {A : Hy ℝ}

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedSpace ℝ E] in
lemma Audible.quiet (h : Audible A) {x : Hy E} (hx : Gain Size 0 x) :
    ‖x‖ ≲ A^2 := by
  have h' := gain_iff_strict.mp hx
  simp only [Real.rpow_zero] at h'
  by_contra hc
  have h'' : A^2 ≲[loss] ‖x‖ := loss.of_bound (show A^2 ≺ ‖x‖ from hc).bound
  have hh : 1 ≲[loss] A^2 := by unfold Audible at h; ugrow [h]
  exact h' (hh.trans h'')

lemma Audible.impossible (h : Audible A) {x : Hy ℝ}
    (hx : incline * x ≲ A^2) {c : ℝ} (hc : 0 < c) (hp : Favor (x - c * A^2)) :
    False := by
  obtain ⟨y,hy,he⟩ := hp
  have hq := h.quiet (show Gain Size 0 (incline * y) by toll [incline_size,hy])
  have hw : incline * (c * A^2) ≲ A^2 :=
    .trans (.of_le (incline_huge.pos.mono fun hn => by positivity)
      (filter_all _ => show _ ≤ incline * x + ‖incline * y‖ by
        have hh := mul_le_mul_of_nonneg_left ¡he (¡incline_huge.pos).le
        rw [mul_sub] at hh
        exact (sub_le_iff_le_add').mp (le_trans (by simpa only [neg_sub] using neg_le_neg hh) (neg_le_abs (incline * y)))))
      (hx.add hq)
  have hn : Ev (A ≠ 0) := by unfold Audible at h; ugrow [h]
  exact incline_big (by ugrow [hn, hw, hc.ne'])

structure Ledger (A : Hy ℝ) (f : HF E) : Prop where
  fine : Ev (Fine (damp lull f))
  est : tax (damp lull f) ≲ A^2

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
lemma heed_mass [UIdx] (f : Fld E) :
    mass 0 (damp heed f) = folio 0 incline f :=
  (sq_eq_sq₀ mass_nonneg mass_nonneg).mp (heed_sq f)

namespace Ledger

variable {f : HF E} {g : HF F} {L : E → F → G}

lemma pair [Ready] (hb : IsBilinearMap ℝ L)
    (hf : Bond reserve 0 A f) (hg : Bond reserve 0 A g) :
    Ledger A (fun x => L (f x) (g x)) := by
  let M := hb.toContinuousBilinearMap
  have fine := filter_all _ => damp_fine ¡spot_lull.fine ((¡hf.fine).bilin M ¡hg.fine)
  refine ⟨fine, .trans (.of_le (.of_forall tax_nn)
    (filter_all _ => let hn := ¡incline_huge.pos; tax_pair (damp_fine ¡spot_heed.fine ¡hf.fine).cont
      (damp_fine ¡spot_heed.fine ¡hg.fine).cont (¡fine).cont (norm_nonneg M)
      (fun x hx => ?_))) ?_⟩
  · simp only [damp,norm_smul]
    exact le_trans (mul_le_mul (lull_le hn.le hx)
      (M.le_opNorm₂ _ _) (norm_nonneg _) (sq_nonneg _))
        (by simp only [heed, Real.norm_of_nonneg (wt_pos ..).le]; exact (by ring : _ = _).le)

  · simp only [heed_mass]
    ugrow [hf.reserve_bound,hg.reserve_bound]

lemma bi {k : ℕ} (hb : IsBilinearMap ℝ L) (hf : Crisp k f) (hg : Ledger A g) :
    Ledger A (fun x => L (f x) (g x)) := by
  let M := hb.toContinuousBilinearMap
  obtain ⟨c,hc⟩ := hf.ceiling
  have eq [UIdx] : damp lull (fun x => L (f x) (g x)) = fun x => M (f x) (damp lull g x) :=
    funext fun x => ((M (f x)).map_smul ..).symm
  constructor
  · exact filter_all _ => eq ▸ (¡hf.peak.fine).bilin M ¡hg.fine
  simp only [eq]
  refine .trans (.of_le (.of_forall tax_nn)
    (filter_all _ => tax_le_mul (¡hg.fine).cont ((¡hf.peak.fine).bilin M ¡hg.fine).cont
      fun x hx => (M.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((¡hc) x hx) (norm_nonneg _)) (norm_nonneg _)))) ?_
  ugrow [hg.est]

lemma bound (h : Ledger A f) :
    ‖mean (damp lull f)‖ ≲ A^2 :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (filter_all _ => tax_mean (¡h.fine).cont)) h.est

end Ledger

variable [Pick]

def Counts (A : Hy ℝ) (f : HF E) := ‖parade f‖ ≲ A^2

namespace Counts

variable {f g : HF E}

lemma congr (hf : Counts A f) (e : Ev (f=g)) : Counts A g :=
  .trans (.of_ev_eq (filter_all _ => congrArg (fun f => ‖parade f‖) (¡e).symm)) hf

lemma add (hf : Counts A f) (hg : Counts A g) : Counts A (f+g) := by
  simp only [Counts,Receiver.add]
  exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..)))
    (Bound.add hf hg)

lemma neg (hf : Counts A f) : Counts A (-f) := by
  simp only [Counts,Receiver.neg,norm_neg]
  exact hf

lemma smul (hf : Counts A f) (c : ℝ) : Counts A (c • f) := by
  simp only [Counts,Receiver.smul,norm_smul]
  unfold Counts at hf
  ugrow [hf]

lemma paid (h : Audible A) (hf : Present f) : Counts A f :=
  h.quiet hf

variable [Ready]

lemma gain (h : Audible A) (hf : Gain Net 0 f) : Counts A f :=
  paid h (present_net hf)

lemma ledger (hf : Ledger A f) : Counts A f := by
  have h := Ledger.bi (L := fun c x => c • x)
    (by constructor <;> intros <;> tollring)
    crisp_det hf
  change ‖mean (fun x => (lull x * (frame x).det) • f x)‖ ≲ _
  simp only [mul_smul]
  exact h.bound

end Counts

/-! ## Divergence bound -/

variable {u v : HF Split}

lemma Trial.loud (t : Trial u v) :
    Bond reserve 0 (loudness v) (Split.a ∘ v) :=
  Bond.reserve_mk t.negA.quiet (.refl _)

variable [Ready] [SlabAPI]

lemma Trial.squeal [TestsAPI] (t : Trial u v) (h : Backdrop u)
    (ha : Audible (loudness v)) {f : HF (Tri HP)} (hs : Allow u (loudness v) @f) :
    Counts (loudness v) (fun x => pair13 (v x).a (f x)) := by
  induction hs with
  | small hf => exact .gain ha (by toll [t.pot,hf])
  | congr _ e ih => exact ih.congr (e.mono fun h => by beta_reduce; rw [h])
  | neg _ ih =>
    refine ih.neg.congr (.of_forall (funext fun x => ?_))
    simp only [Pi.neg_apply]
    tollring
  | add _ _ ih jh =>
    refine (ih.add jh).congr (.of_forall (funext fun x => ?_))
    simp only [Pi.add_apply]
    tollring
  | @comm z q hl i =>
    have hz : Bond reserve 0 (loudness v) (kineticGroup z) :=
      Bond.pi (fun j => (q.trial j).loud.relax (Budget.bound_base.mpr (hl j)))
    have he : Crisp 0 (pd i (Split.e ∘ refSol)) := mint_pd i (by decide) crisp_coframe
    have hf : Bond reserve 0 (loudness v) (fun x => pipe (pd i (Split.e ∘ refSol) x)
        (kineticGroup z x)) :=
      bank_firm pipe_bi he hz
    refine ((Counts.paid ha (TestsAPI.grad h t q i)).add
      (.ledger (.pair Rules.bi.pair13 t.loud hf))).congr (.of_forall (funext fun x => ?_))
    rw [Pi.add_apply,testGrad_eq]
    change _ = pair13 _ (pipe (pd i (Split.e ∘ u) x) (kineticGroup z x))
    tollring [pipe_bi]

def lowConn (u v : Split) : Tri HP :=
  Hb v.U v.b + Hℓ v.U (ell₁ u v) + HJ v.I (J₁ u v) +
  Hℓ u.U v.ell

section
omit [Setup] [Pick] [Ready] [SlabAPI]
lemma low₂_H (u v : Split) : (low₂ u v).H =
    lowConn u v + HJ u.I (J₂ u v) := by
  change (_ + _ + _) + (Hb u.U 0 + _ + _) = _
  unfold lowConn; tollring

lemma low₂_F (u v : Split) : (low₂ u v).F =
    Fc v.U v.U + Fb v.I v.b + Fℓ v.I (ell₁ u v) + Fℓ u.I v.ell := by
  change (_ + _ + _) + (Fc u.U 0 + Fb u.I 0 + _) = _
  tollring

end

def cell (e : Legs) (v : Split) := JC e v.a v.a
def now (u v : Fld Split) : Fld Current :=
  fun x => cell (u x).e (v x)

lemma Trial.cellValue (t : Trial u v) (h : Backdrop u) :
    Ledger (loudness v) (now u v) := by
  unfold now cell JC
  exact Ledger.pair Rules.bi.pair12 t.loud (bank_firm Rules.bi.kinetic h.coframe_crisp t.loud)

def diffHJ (u v r : Split) : Tri HP :=
  HJ u.I (JC v.e u.a v.a) +
    (2:ℝ)⁻¹ • (HJ (u.I - r.I) (cell u.e v) + HJ r.I (cell (u.e - r.e) v))

def scraps (u v r : Split) (p s : Res) :=
  connJ (u.U - r.U) (waveCurrent u.e v.a) +
  connJ u.U (JC v.e u.a v.a) +
  connJ v.U (J₁ u v) + pair22 u.b v.ell + pair22 v.b (ell₁ u v) +
  pair13 u.a (lowConn u v + diffHJ u v r + leakF u.a (low₂ u v) + leakF v.a s) +
  pair13 v.a (leakF u.a s + leakF v.a p)

omit [Setup] [Pick] [Ready] [SlabAPI] in
lemma leak₂_eq (u v r : Split) (p s : Res) (da : Two LorAlg) :
    leak₂ u v p s da =
    -( (2:ℝ)⁻¹ • connJ r.U (cell u.e v) +
       (2:ℝ)⁻¹ • pair13 u.a (HJ r.I (cell r.e v)) +
       pair13 v.a s.H +
       pair22 da v.ell +
       scraps u v r p s ) := by
  simp only [leak₂,low₂_H,scraps,J₂,diffHJ,current_eq,cell,JC]
  tollring

omit [SlabAPI] in
lemma Trial.scraps_cost (t : Trial u v) (h : Backdrop u) :
    Gain Net 0 (fun x => scraps (u x) (v x) (refSol x) (T u x) (linT u v x)) := by
  have hp : Gain Sea 0 (fun x => leakF (v x).a (T u x)) := by
    toll [t.located,h.residual]
  have hj : Sea 0 (fun x => J₁ (u x) (v x)) := by
    simp only [J₁,current_eq,JC]
    toll [t.coframe,t.pot,h.peak]
  unfold scraps lowConn diffHJ
  have hs : Ghost Net (fun x => leakF (v x).a (linT u v x)) := by
    unfold leakF
    toll [t.pot,t.cleanF]
  have hs' : Ghost Sea (fun x => leakF (u x).a (linT u v x)) := by
    unfold leakF; toll [h.peak,t.cleanF]
  have hc : Net 2 (fun x => leakF (u x).a (low₂ (u x) (v x))) := by
    simp only [leakF,low₂_F,Split.ell]
    toll [h.peak,t.all,t.pot,t.connection,t.tractor,t.coframe]
  simp only [current_eq,cell,JC,Split.ell]
  have h₁ : Peak slab 1.9 (fun x => (u x).I - (refSol x).I) := h.tractor
  have h₂ : Peak slab 1.9 (fun x => (u x).U - (refSol x).U) := h.connection
  have h₃ : Peak slab 1.9 (fun x => (u x).e - (refSol x).e) := h.near
  toll [h.peak,crisp_ref.peak,h₁,h₂,h₃,t.connection,t.tractor,t.b,
    t.pot,t.coframe,t.all,hj,hp,hs,hs',hc]

def balance (u v : Fld Split) :=
  fun x => leak₂ (u x) (v x) (T u x) (linT u v x) (edge₁ (Split.a ∘ u) x)

def TestLast (u v : HF Split) :=
  Present (fun x => pair22 (edge₁ (Split.a ∘ u) x) (v x).ell)

lemma Trial.balance_cost [TestsAPI] (t : Trial u v) (h : Backdrop u)
    (ha : Audible (loudness v))
    (hs : Allow u (loudness v) (Res.H ∘ linT u v))
    (hl : TestLast u v) :
    Counts (loudness v) (balance u v) := by
  have hu : Crisp 19 (Split.U ∘ refSol) := by tollq [crisp_ref]
  have hc := Counts.ledger (Ledger.bi Rules.bi.connJ hu (t.cellValue h))
  have ho := Counts.paid ha (TestsAPI.one h t)
  refine (((((hc.smul (2:ℝ)⁻¹).add (ho.smul (2:ℝ)⁻¹)).add (t.squeal h ha hs)).add
    (.paid ha hl)).add (.gain ha (t.scraps_cost h))).neg.congr (.of_forall (funext fun x =>
      (leak₂_eq _ _ (refSol x) _ _ _).symm))

/-! ## Weighted integration by parts -/

section
omit [SlabAPI]

def stamp [UIdx] := fun x => (frame x).det

def friction [UIdx] (f : Fld Current) :=
  damp lull (fun x => contract4 (parts stamp x) (f x))

def glint [UIdx] (f : Fld Current) :=
  fun x => (heed x ^ 2 * stamp x) • f x 0

section
omit [Ready]
variable [UIdx]

omit [Pick] in
lemma parts_lull (x : V 4) :
    parts lull x = (-2 * incline * heed x ^ 2) • Pi.single 0 1 := by
  funext i
  have hd : DifferentiableAt ℝ heed x := (fine_wt _).diff x
  change pd i lull x = _
  unfold lull
  simp only [sq,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  change pd i (heed * heed - (fun _ => wt incline topTime * wt incline topTime)) x = _
  rw [pd_sub (hd.mul hd) (differentiableAt_const _),pd_const,pd_mul hd hd]
  unfold heed
  rw [pd_wt]
  split <;> ring

lemma tempo_parts (hl : Fine lull) (hs : Fine stamp) (x : V 4) (j : Current) :
    contract4 (parts tempo x) j =
      (-2 * incline * heed x ^ 2 * stamp x) • j 0 +
        lull x • contract4 (parts stamp x) j := by
  have h : parts tempo x = stamp x • parts lull x + lull x • parts stamp x := by
    funext i
    change pd i (lull * stamp) x = stamp x * pd i lull x + _
    rw [pd_mul (hl.diff _) (hs.diff _),mul_comm _ (stamp x)]
    rfl
  have hz : j 0 = contract4 (Pi.single 0 1) j := by
    simp [contract4,sum4]
  rw [h,parts_lull,hz]
  tollring

omit [Setup] [Pick] [UIdx] in
lemma now_balance [EngineAPI] {u v : Fld Split} (hu : Fine u) (hv : Fine v) (hf : Fine (now u v)) :
    extD alt₃ (now u v) = (2 : ℝ) • balance u v := by
  have h : extD alt₃ ((2 : ℝ)⁻¹ • now u v) = balance u v := by
    rw [show (2 : ℝ)⁻¹ • now u v = (fun x => waveCurrent (u x).e (v x).a) from
      funext fun _ => (current_eq ..).symm]
    exact funext fun x => EngineAPI.energy (hu.diff x) (hv.diff x)
  rw [← h,extD_smul _ hf,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

lemma glint_ibp (hs : Span) {f : Fld Current} (hf : Quiet f) (ht : Fine tempo)
    (hl : Fine lull) (hd : Fine stamp) :
    (2 * incline) • mean (glint f) =
      mean (friction f) + parade (extD alt₃ f) := by
  have e := mean_ext_zero hs (damp_fine ht hf.toFine)
    (fun x => by rw [damp,hf.still (tx firstTime x) ⟨le_rfl,first_rest.le⟩,smul_zero])
    (fun x => by simp [damp,tempo,lull,heed]) alt₃
  unfold damp at e
  rw [extD_latch _ ht hf.toFine] at e
  change _ = _ + mean (damp tempo (extD alt₃ f))
  refine (sub_eq_zero.mp (Eq.trans ?_ e)).symm
  gather_into
  intro x _
  unfold friction damp glint
  have r : alt₃ (long4 (parts tempo x) (f x)) = _ := (d₃_long ..).trans (tempo_parts hl hd x (f x))
  rw [r]
  tollring

end

end

lemma Trial.glint_cost [EngineAPI] (t : Trial u v) (h : Backdrop u)
    (hs : Counts (loudness v) (balance u v)) :
    ‖(2 * incline) • mean (glint (now u v))‖ ≲ loudness v ^ 2 := by
  have hf : Ev (Quiet (now u v)) :=
    filter_all _ => Quiet.bilin Rules.bi.pair12.toContinuousBilinearMap ¡t.pot.fine
      (Quiet.bilin Rules.bi.kinetic.toContinuousBilinearMap ¡h.coframe_crisp.peak.fine ¡t.negA.quiet)
  have e : Ev ((2 * incline) • mean (glint (now u v)) =
      mean (friction (now u v)) + parade ((2:ℝ) • balance u v)) :=
    filter_all _ => (glint_ibp ¡span ¡hf ¡spot_tempo.fine ¡spot_lull.fine ¡spot_det.fine).trans
      (by rw [now_balance ¡h.peak.fine ¡t.all.fine (¡hf).toFine])
  have hd : Crisp 0 (parts stamp) := mint_parts (by decide) crisp_det
  refine .trans (.of_ev_eq (e.mono fun h => congrArg norm h))
    (.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..)))
      (.add ?_ (hs.smul 2)))
  exact (Ledger.bi Rules.bi.contract4 hd (t.cellValue h)).bound

lemma Trial.flare_cost [EngineAPI] (t : Trial u v) (h : Backdrop u)
    (ha : Audible (loudness v)) (hs : Counts (loudness v) (balance u v)) :
    incline * flare v ≲ loudness v ^ 2 := by
  have err : Gain Net 0 (fun x => heed x ^ 2 * (frame x).det *
      ttFlux (cell ((u x).e - (refSol x).e) (v x))) := by
    have hh : Peak slab 1.9 (fun x => (u x).e - (refSol x).e) := h.near
    unfold cell JC; simp only [sq]
    toll [hh,t.pot,spot_heed.peak,spot_det.peak]
  have he : Gain Size 0 (mean (glint (now u v)) 0 - flare v) := by
    refine gain_congr (reap err) (.of_forall ?_)
    intro
    rw [Receiver.apply]
    unfold flare
    gather_into
    intro x _
    change _ = (heed x ^ 2 * (frame x).det) * ttFlux (cell (u x).e (v x)) -
      heed x ^ 2 * ((frame x).det * ttFlux (cell (refSol x).e (v x)))
    unfold cell JC
    tollring
  have h₁ : (2 * incline) * mean (glint (now u v)) 0 ≲ loudness v ^ 2 :=
    .trans (.of_abs_le (.of_forall ((norm_le_pi_norm ((2 * incline) • mean (glint (now u v))) 0).trans (le_abs_self _))))
      (t.glint_cost h hs)
  have h₂ := ha.quiet (show Gain Size 0 (incline * (mean (glint (now u v)) 0 - flare v)) by
    toll [incline_size,he])
  simp only [mul_sub] at h₂
  ugrow [h₁,h₂]

variable [EngineAPI] [TestsAPI]

lemma Trial.wins_energy (t : Trial u v) (h : Backdrop u)
    (hs : Allow u (loudness v) (Res.H ∘ linT u v))
    (hl : TestLast u v) :
    Gain Sea 0 (Split.a ∘ v) := by
  have ha : ¬Audible (loudness v) := by
    intro ha
    obtain ⟨c,hc,hf⟩ := TestsAPI.positive h t
    exact ha.impossible (t.flare_cost h ha (t.balance_cost h ha hs hl)) hc hf
  have hm : Gain Size 0 (mass 0 (Split.a ∘ v)) := by
    rw [gain_iff_strict]; simp only [Real.rpow_zero]
    have hh : mass 0 (Split.a ∘ v) ≺[loss] 1 := fun hh => ha (hh.trans (folio_loss (k:=0) t.negA.quiet).2)
    ugrow [hh]
  obtain ⟨c,hc,hf⟩ := hm
  exact ⟨c,hc,t.pot.fine,hf⟩

omit [Setup] [Pick] [Ready] in
theorem makeEnergy : EnergyAPI where
  base h t ex :=
    t.wins_energy h (.small (by unfold ExactTest at ex; toll [ex])) (TestsAPI.two h t ex)
  top h t e s :=
    t.wins_energy h s (present_net (by
      rename_i u v
      have da : Peak slab (-2) (edge₁ (Split.a ∘ u)) := by
        have hp : Peak slab (-2) (parts (Split.a ∘ u)) :=
          ⟨filter_all _ => (¡h.pot_peak.fine).parts,fun hx => Size.pi fun i => (h.pot_pd i).val hx⟩
        exact hp.map Rules.linear.d₁
      unfold Split.ell
      toll [da,e,t.pot]))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tube.Stability.makeEnergy
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tube.Stability.makeNegative

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Stability
