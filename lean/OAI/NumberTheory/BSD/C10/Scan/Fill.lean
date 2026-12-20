module

public import OAI.NumberTheory.BSD.C10.Scan.Success
public import OAI.NumberTheory.BSD.C10.Outer.Provenance
public import OAI.NumberTheory.BSD.C10.Query.Finite
public import OAI.NumberTheory.BSD.C10.Query.API
public import OAI.NumberTheory.BSD.C10.DSL.Covariance
import OAI.NumberTheory.BSD.C10.Scan.Front
import OAI.NumberTheory.BSD.C10.Mold.Tensor
import OAI.NumberTheory.BSD.C10.Stage.RankTr
import OAI.NumberTheory.BSD.C10.Loss.System
import OAI.NumberTheory.BSD.Cat.NVol

/-!
# Successful scans

Proof of existence. We first construct a skim for any snapshot at
the doubly-extended stage (applicable to *all* observations of earlier
stages). We then pass to the outer index.
-/

noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Transport Filter Topology
open scoped Transport.External

/-!
## Montage

Make the site masks. Running this over a word of sites in fact
produces a direct sum of masks for the word's samples.
We need the exact slot compatibility (`panelSlot_sub`) on the cut of
each sample: the imposition is defined by intersections, and each
pin cut pulls across the corresponding site slot.
-/

namespace OAI.NumberTheory.BSD.C10.Scan

variable {G : PhaseGroup} {D : Deck G} {A : Actual D} {Ω : Sample}
  {s : XStage .unit Ω} {q : Ω.Quad} {B : A.engine.External}

def swatch (v : Snapshot A.engine s B q) (b : q.idx)
    (p : Pins s) (i : Ind) (x : Pulse) :
    Mold D ((v.part b).fin i) :=
  ((site v b).mask A p i (fun _ => x)).slot ((siteSlot v b).fin i)

variable (K : Keys s) (v : Snapshot A.engine K.h B q)
  {Y : Ind → D.A.N.Obj} (d : ∀ i, v.Split i (Y i))

def montage : Scan D Y where
  raw f x i j :=
    Mold.sum (d i)
      (payment A (K.pin f) i (fun _ => Pulse.plain f x i j))
      (fun b => swatch v b (K.pin f) i (Pulse.plain f x i j))

theorem raw_sum (f x i j) :
    ((montage K v d).raw f x i j).IsSum (d i)
      (fun b => swatch v b (K.pin f) i (Pulse.plain f x i j)) :=
  Mold.isSum _ _ _ (fun _ => (Spot.shift_mask ..).symm)

variable [A.Full] [FiniteQuery]

theorem one_sum (c : Pick G Ind) (i j) :
    ((montage K v d).one c i j).IsSum (d i)
      (fun b => swatch v b (K.pin c.mode) i (Pulse.asked c i j)) := by
  have h := (raw_sum K v d c.mode c.x i j).tr (fun _ =>
    (Spot.good_mask ..).slot _) (c.z i)
  simp_rw [swatch, (Spot.good_mask ..).tr_slot, Spot.tr_mask] at h
  exact h

theorem raw_zero (f i j) :
    (montage K v d).raw f 0 i j = Mold.blank D _ := by
  have h := raw_sum K v d f 0 i j
  have zero : (fun _ : Idx.unit => Pulse.plain f 0 i j) = 0 :=
    funext fun _ => Pulse.plain_zero ..
  simp_rw [swatch, zero, Spot.zero_mask, Mold.slot_blank] at h
  apply h.eq (Mold.isSum_blank _)
  exact h.shift (Classical.ofNonempty)

theorem raw_small [Mold.Laws] (f x) :
    Small ((montage K v d).raw f x) f 1 := by
  let u : QCol Idx.unit := QCol.ofFun fun _ => x
  rw [← q.sum_wt]
  exact Small.sum (raw_sum K v d f x) (fun b =>
    (site v b).small_place A (K.gate f)
      (drift_plain G f u) (pure_plain _ _) (siteWeighs v b))

variable {I : Idx}

section Panel

theorem qpart_slot {c d : Cfg} {f : c.Hom d} (hf : f.Separated)
    (i : Ind) (k : c.A) (w : WaveSum) :
    (D.A.nG.slot (A.engine.secSlotFin hf i)).cut (A.qpart c i k w) =
      A.qpart d i (f.anc k) w := by
  let e := (A.engine.split hf.block).fin i
  rw [Engine.secSlotFin, D.A.nG_slot_of, Slot.of_cut, ← A.qpart_split hf.block]
  change (D.A.nG.map e.symm.hom).map
    ((D.A.nG.map e.hom).map (A.qpart d i (f.anc k) w)) = _
  simp [← Obj.Hom.comp_map, ← AddFun.map_comp]

variable (v : Snapshot A.engine s B q) (a : I → q.idx)
  (p : I → Pins s) (i : Ind) (x : I → Pulse)

theorem panel_cut :
    ((panel v I a).mask A (Pins.word p) i x).cut =
      ⨅ j : I, (D.A.nG.slot (A.engine.secSlotFin (subcfg_sep v I a j) i)).cut
        ((site v (a j)).mask A (p j) i (fun _ => x j)).cut := by
  rw [Spot.cut_mask]
  refine iInf_congr fun j => ?_
  rw [Spot.cut_mask, iInf_unique, qpart_slot, subcfg_anc]

theorem panel_mask (E : A.engine.External) :
    ((panel v I a).mask A (Pins.word p) i x).slot ((panelSlot v I a E).fin i) =
      (Mold.tensor fun j => swatch v (a j) (p j) i (x j)).cyl (E.fin i) := by
  apply Mold.ext
  · rw [← Mold.slot_left, Mold.slot_cut, Mold.slot_cut, panel_cut, Mold.tensor_cut_eq_iInf,
      Slot.cut_iInf, Slot.cut_iInf]
    refine iInf_congr fun j => ?_
    rw [← Slot.comp_cut, ← D.A.nG_slot_comp, panelSlot_sub]
    rw [D.A.nG_slot_comp, D.A.nG_slot_comp, Slot.comp_cut, Slot.comp_cut]
    rfl
  · simp_rw [Mold.slot_shift, Spot.shift_mask, payment_word,
      Mold.cyl_shift, Mold.tensor_shift, swatch, Mold.slot_shift, Spot.shift_mask]

end Panel

variable {t : XStage I (Ω.pow I)} {E F : A.engine.External}
  (o : Observe s B E t F)

namespace Observe

/-- Panels placed for this observation. -/
def blocks (p : Pins (K.h.pow I)) (x : Ind → ℕ → I → Pulse)
    (a : I → q.idx) : Ribbon D (v.block I a E).fin :=
  (panel v I a).placedMasks A (o.slot K v a) p x

theorem mini_sum (c : I → Pick G Ind) (i j) :
    ((montage K v d).mini E c i j).IsSum (v.wordDirect I E i (d i))
      (fun a => o.blocks K v (K.word fun k => (c k).mode)
        (fun i j k => Pulse.asked (c k) i j) a i j) := by
  simp_rw [blocks, Spot.placedMasks, place_sweep, slot_left, place,
    Spot.masks, Keys.word, panel_mask]
  exact (Mold.IsSum.tensor (fun k => one_sum K v d (c k) i j)).cyl _

theorem mini_plain (f : Facet) (x : QCol I) (i j) :
    ((montage K v d).mini E (plains f x) i j).IsSum (v.wordDirect I E i (d i))
      (fun a => o.blocks K v (K.word fun _ => f) (plain f x) a i j) := by
  simpa only [plains, Pulse.asked_plain] using! o.mini_sum K v d (plains f x) i j

end Observe

variable [DSL] [Mold.Laws]

theorem read : (montage K v d).Read K v d o where
  pressure c l p := by
    rw [Observe.render_eq, Sample.Quad.mean_apply]
    refine WLim.sum (o.mini_sum K v d c) (fun a => ?_)
    exact (panel v I a).pressure_placed A (o.gate K (fun k => (c k).mode))
      (Pulse.drift_asked c) (o.weighs K v a) l p
  lifts c f hf b g hg := by
    rw [Observe.render_eq, Sample.Quad.mean_apply]
    refine Rec.sum (o.mini_sum K v d c) (fun a => ?_)
    exact (panel v I a).recovers_placed A (o.gate K (fun k => (c k).mode))
      (Pulse.drift_asked c) (o.weighs K v a) (Pulse.pure_asked c hf)
      (hg ((q.pow I).point a))
  shadow T := by
    rw [Observe.render_eq, Sample.Quad.mean_apply]
    refine ShLower.sum (o.mini_plain K v d .hor T.x) (o.mini_plain K v d .ver T.x)
      (fun a => ?_)
    exact T.shadow_placed (o.early K) (K.lateGate I) (panel v I a) (o.weighs K v a)

theorem skim : (montage K v d).Skim K v d where
  small := raw_small K v d
  zero := raw_zero K v d
  ver _ _ _ := rfl
  read o := read K v d o

end OAI.NumberTheory.BSD.C10.Scan

/-!
# Passage from slice assertions

Bundle successful skims across all slices and take limits through
quadrature and selections.
-/

namespace OAI.NumberTheory.BSD.C10.Scan

variable {Ω : Sample} {I : Idx}

section Seed
variable {G : PhaseGroup} {D : Deck G} {ι : Type}
  {Y : ι → D.A.N.Obj} {u : Ultrafilter ι} {σ : Scan D Y}

private theorem basic [Mold.Laws] (h : σ.Seed u) : σ.Basic u where
  toSeed := h
  good_many c i j := Mold.good_tensor _ (fun _ => h.good_one ..)
  zero_many c hc i j := by simp_rw [many, h.zero_one _ (hc _), Mold.tensor_blank]
  tr_many c z i j := by simp_rw [many, Mold.tr_tensor _ (fun _ => h.good_one ..), h.tr_one]
  hor_many c hc i := by
    simp_rw [many, Mold.len_tensor, Obj.vol_tensor]
    exact tendsto_finsetProd _ (fun _ _ => h.hor_one _ (hc _) i)
  len_many c := by
    simp_rw [many, Mold.len_tensor]
    simpa only [Finset.prod_const_one] using tendsto_finsetProd Finset.univ
      (fun j _ => h.len_one (c j))
  mom_many {I} _ c := by
    classical
    unfold many
    refine squeeze_zero
      (fun _ => Mold.mom_nonneg _ (Mold.good_tensor _ (fun _ => h.good_one ..)).good)
      (fun _ => Mold.mom_tensor_le _ (fun _ => h.good_one ..)) ?_
    simpa only [zero_mul, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => (h.mom_one (c i)).mul
      (tendsto_finsetProd (Finset.univ : Finset {j // j ≠ i})
        (fun j _ => h.len_one (c j))))

end Seed

section Integrand

variable {e : Engine} {s t : XStage I Ω} {E : e.External}

private theorem W_mean (s : XStage I Ω) (x : QCol I) (l : ℝ)
    (p : Penalty (Formula e s.cfg E)) :
    s.W 0 x l p = Ω.mean (pointW s l p x) := by
  simp only [XStage.W, XStage.varX_zero]
  rfl

private theorem mean_shadow (T : Test e s E) (k : Gate s t) :
    Ω.mean (T.shadow k) =
      sh (t.W 0 T.x) (t.rho 0) T.level T.l (T.penalty k) (T.target k) / T.l := by
  unfold Test.shadow sh
  rw [Sample.mean_div_const, Sample.mean_add, Sample.mean_sub, Sample.mean_add,
    Sample.mean_const_mul, Sample.mean_const_mul, W_mean, W_mean, W_mean,
    XStage.rho_zero]
  rfl

variable [e.Good] [e.N.Master] [e.Queryable] [QueryAPI]

private theorem continuous_pointW (s : XStage I Ω) (l : ℝ)
    (p : Penalty (Formula e s.cfg E)) :
    Continuous (fun z : QCol I × Ω => pointW s l p z.1 z.2) := by
  open scoped Matrix.Norms.Frobenius in
  exact (s.p.W_locallyLipschitz p).continuousOn.comp_continuous
    ((s.cont.comp continuous_snd).prodMk
      ((continuous_const.matrix_mul continuous_fst).prodMk continuous_const))
    (fun _ => s.ok _)

variable [DSL]

private theorem continuous_shadow (T : Test e s E) (k : Gate s t) :
    Continuous (T.shadow k) := by
  unfold Test.shadow sh
  have hw l p : Continuous (fun ω => t.p.W (t.X ω) (t.B*T.x) l
      (e := e) (E := E ⊗ₓ T.out k) p) :=
    (continuous_pointW t l p).comp (continuous_const.prodMk continuous_id')
  exact ((((hw _ _).add (hw _ _)).sub (continuous_const.mul (hw _ _))).add
    (continuous_const.mul (t.rank_continuous_zero _))).div_const _

end Integrand

section Observe
variable {e : Engine} (X : XSystem e Ω)

def rig (K : ∀ s, Keys (X.stage s)) : X.Rig :=
  ⟨fun s => (K s).h, fun s => (K s).ext⟩

open External.Slot in
def observe {s u : X.Sel} (h : s ≤ u) (I : Idx) (E : e.External) :
    Observe (X.stage u) (X.amp u) E (X.space s I) (X.total s I E) where
  step := X.stepPow h I
  amp := X.liftSlot h I E
  backed := by
    refine ⟨_, (X.slotPow h I).backed_aux.tens (backed_id E), ?_⟩
    have hvol := (X.slotPow h I).backed_aux.lim_vol
    rw [X.ampPow_vol, X.ampPow_vol, one_mul] at hvol
    rw [External.tens_lim, TensorVol.vol_tens, ← hvol]
    simp

variable [e.Good] [e.N.Master] [e.Queryable] [QueryAPI] [DSL]

private theorem lower_shadow [Nonempty I] {s u : X.Sel} (h : s ≤ u)
    (K : Keys (X.stage u)) {E : e.External}
    (T : Test e (X.space s I) (X.total s I E))
    (b : ℝ) (hb : ∀ s' (h : s ≤ s') (a : X.Tpl s' I E),
      b ≤ sh ((X.space s' I).W 0 T.x) ((X.space s' I).rho 0) T.level T.l
        (T.p.push (X.lift h)) a) :
    b ≤ (Ω.pow I).mean (T.shadow ((observe X h I E).early K)) := by
  let k := (observe X h I E).early K
  obtain ⟨w⟩ := X.widen k.step Prod.fst (K.v.split_pow I) (fun _ => rfl) (T.out k)
    (X.supply.out _) (by rw [T.out_lim_vol]; exact T.pos)
  have hp : (T.penalty k).push w.capture = T.p.push (X.lift w.le) := by
    rw [Test.penalty, Penalty.push_push]
    exact congrArg T.p.push (funext w.capture_under)
  refine (hb _ w.le (w.capture (T.target k))).trans_eq ?_
  have hz := (X.space w.j I).legal_zero
  rw [mean_shadow, ← hp, sh_amp (c := T.l⁻¹) (W := (K.v.pow I).W 0 T.x)
    (r := (K.v.pow I).rho 0)]
  · exact inv_mul_eq_div ..
  · intro l p
    rw [w.W_capture hz, T.out_lim_vol, inv_mul_eq_div]
  · intro a
    rw [w.rho_capture hz, T.out_lim_vol, inv_mul_eq_div]

end Observe

variable {G : PhaseGroup} {D : Deck G} {A : Actual D}
  {X : XSystem A.engine Ω} {K : ∀ s, Keys (X.stage s)}
  {M : Stage} [M.Tensor] {P : Carrier A.engine.L M}
  {U : Transport (fun _ : X.Index => D.A.N) M}
  {S : Spool X.forget A.engine.P P U}

/-- Bundle skims across slices of a spool. -/
structure Settle (v : Provenance (rig X K) S) where
  part (s : X.Sel) (n : ℕ) : Scan D (fun i => S.piece (s,n,i))
  skim (s n) : (part s n).Skim (K s) (v.snap s n) (v.direct s n)

namespace Settle

variable {v : Provenance (rig X K) S} (b : Settle v)

/-- Resulting scan. -/
def scan : Scan D S.piece where
  raw f x i := (b.part i.1 i.2.1).raw f x i.2.2

private def pool (c : I → Pick G X.Index) (p : Pair X.Sel) :
    I → Pick G Ind :=
  fun i => (c i).comp (atI p)

private theorem tendsto_pool (c : I → Pick G X.Index) :
    Tendsto (fun p => probes (pool c p) indFilter) (pu X.Sel) (𝓝 (probes c X.ultra)) :=
  tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mpr fun _ => probe_pu _

variable {s : X.Sel} {E : A.engine.External}

private theorem render {u : X.Sel} (h : s ≤ u) (n : ℕ) :
    (observe X h I E).render (K u) (v.snap u n) (v.direct u n) =
      fun i a => v.repr s a (u,n,i) :=
  funext fun _ => funext fun _ => (v.repr_apply h ..).symm

variable [U.Exact] [U.Monoidal]
  (hu : U.Ultra X.ultra) {O : Outer X P} (hv : v.Renders O)

include hu

omit [U.Monoidal] in
theorem seed (hP : P.piece.vol = 1) : b.scan.Seed X.ultra where
  vol := by simpa only [Pi.one_apply, one_mul, hP] using hu.tendsto_vol S.link
  good f x i := ((b.skim i.1 i.2.1).small f x).good i.2.2
  zero f i := (b.skim i.1 i.2.1).zero f i.2.2
  ver x i := (b.skim i.1 i.2.1).ver x i.2.2
  hor x i := ((b.skim i.1 i.2.1).small _ x).hor rfl i.2.2
  mom f x := via_slice tendsto_const_nhds (.of_forall fun p => ((b.skim p.1 p.2).small f x).mom_lim)
  tendsto_len f x := via_slice tendsto_const_nhds (.of_forall fun p => ((b.skim p.1 p.2).small f x).len_lim)

include hv

private theorem lifts [M.Full] (c : I → Pick G X.Index)
    (f : Facet) (hf : ∀ k, (c k).mode = f)
    {a : X.Tpl s I E} {d : QHerm I} (ha : (X.space s I).Sharp a d) :
    Liftable X.ultra (S.linkRaw I E) (b.scan.word S c E) f (O.embed s a) (d.eval (probes c X.ultra)) := by
  obtain ⟨g,hc,hi,hm,hl⟩ := ha.lift
  rw [← hm]
  refine liftable_via_quad (F := fun x ω => g ω x) hu (Ω.quad_limit_pow I) (tendsto_pool c)
    (hc.comp continuous_swap) (hi _) (hv s a) ?_
  filter_upwards [eventually_later s] with p h
  have ht := ((b.skim p.1 p.2).read (observe X h I E)).lifts (pool c p) f hf a _
      (fun x => hl x _)
  rw [render] at ht
  exact ht

variable [A.Full] [A.engine.Queryable] [QueryAPI]

private theorem pressure (c : I → Pick G X.Index) (l : ℝ) (p : Penalty (X.Tpl s I E))
    (r : ∀ i, X.Tpl s I E → (S.raw I E i).Cut)
    (hr : ∀ a, (S.linkRaw I E).relCut (fun i => r i a) (O.embed s a)) :
    Tendsto (fun ij : Joint X.Sel =>
        (b.scan.word S c E ij.1 ij.2).W l (p.push (r ij.1)))
      (joint X.Sel) (𝓝 ((X.space s I).W 0 (probes c X.ultra) l p)) := by
  rw [W_mean]
  refine pressure_move (M := b.scan.word S c E) (r := fun i a => v.repr s a i)
    hu p (hv s) hr ?_
  apply via_quad (Ω.quad_limit_pow I) (tendsto_pool c) (continuous_pointW (X.space s I) l p)
  filter_upwards [eventually_later s] with q h
  have ht := ((b.skim q.1 q.2).read (observe X h I E)).pressure (pool c q) l p
  rw [render] at ht
  exact ht

variable [DSL]

private theorem shadow [Nonempty I]
    (T : Test A.engine (X.space s I) (X.total s I E))
    (r : ∀ i, X.Tpl s I E → (S.raw I E i).Cut)
    (hr : ∀ a, (S.linkRaw I E).relCut (fun i => r i a) (O.embed s a))
    (w : ℝ) (hw : ∀ s' (h : s ≤ s') (a : X.Tpl s' I E),
      w ≤ sh ((X.space s' I).W 0 T.x) ((X.space s' I).rho 0) T.level T.l
        (T.p.push (X.lift h)) a) :
    TwoSh (b.scan.word S (plains .hor T.x) E) (b.scan.word S (plains .ver T.x) E)
      T.level T.l (fun i => T.p.push (r i)) w := by
  refine shadow_move (r := fun i a => v.repr s a i) hu T.p (hv s) hr ?_
  apply twoSh_via_quad (Ω.quad_limit_pow I)
  filter_upwards [(eventually_ge_atTop s).filter_mono (ExtInd.sel_le X.Sel)] with u h
  refine ⟨_, continuous_shadow T _, lower_shadow X h (K u) T w hw, fun n => ?_⟩
  have ht := ((b.skim u n).read (observe X h I E)).shadow T
  rw [render] at ht
  exact ht

theorem success [M.Full] (hb : b.scan.Basic X.ultra) :
    b.scan.Success S X.ultra O where
  toBasic := hb
  pressure := b.pressure hu hv
  liftable := b.lifts hu hv
  shadow x _ _ hl ht p r hr w hw := b.shadow hu hv ⟨x,_,_,hl,ht,p⟩ r hr w hw

end Settle
end OAI.NumberTheory.BSD.C10.Scan

namespace OAI.NumberTheory.BSD.C10.Scan

public theorem existence
    [Outer.Existence] [DSL] [QueryAPI] [FiniteQuery] [Mold.Laws] :
    Existence where
  exists_success := by
    intro G D A _ Ω X M _ _ _ _ _ U _ _ hu F _ _ _ sq hm
    let K (s : X.Sel) := Classical.choice (Keys.nonempty (X.stage s))
    obtain ⟨Y,S,O,hP,hS,hO,v,hv⟩ := Outer.Existence.exists_overRig (rig X K) hu hm
    let b : Settle v := {
      part s n := montage (K s) (v.snap s n) (v.direct s n)
      skim s n := skim _ _ _
    }
    have := A.queryable
    exact ⟨Y, S, O, b.scan, hP, hS, hO,
      b.success hu hv (basic (b.seed hu hP.vol_piece))⟩

end OAI.NumberTheory.BSD.C10.Scan
