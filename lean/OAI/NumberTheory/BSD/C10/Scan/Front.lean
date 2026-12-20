module

public import OAI.NumberTheory.BSD.C10.Query.Finite
public import OAI.NumberTheory.BSD.C10.DSL.Covariance
import OAI.NumberTheory.BSD.C10.Query.Slot
import OAI.NumberTheory.BSD.Cat.Ultra.LimitMore
public import OAI.NumberTheory.BSD.C10.Shadow.Basic
public import OAI.NumberTheory.BSD.C10.DSL.Formula
public import OAI.NumberTheory.BSD.C10.Scan.Skim
public import OAI.NumberTheory.BSD.C10.Mold.Slot
public import OAI.NumberTheory.BSD.C08.Slot.Action
public import OAI.NumberTheory.BSD.C08.Slot.Pair

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.C10.Scan

variable {G : PhaseGroup} {D : Deck G} {S O E F X Y : D.A.N.Obj}

abbrev withS (S : D.A.N.Obj) (p : Slot E F) : Slot (S ⊗ₒ E) (S ⊗ₒ F) :=
  (Slot.id S).tens p

theorem withS_backed (S : D.A.N.Obj) {p : Slot E F} (hp : p.Backed X) :
    (withS S p).Backed X :=
  ((Slot.backed_id S).tens hp).iso X.unitLeft

theorem slot_withS (M : Mold D S) (p : Slot E F) :
    (M.cyl E).slot (withS S p) = M.cyl F := by
  rw [← Mold.slot_left, ← Mold.slot_comp]
  simp [withS, Mold.slot_left]

open Slot

theorem withS_left (S E O : D.A.N.Obj) :
    withS S (left E O) = (iso (S.assoc E O)).comp (left _ _) := by
  apply ext_lr <;> simp [withS]

theorem incR_eq (O : D.A.N.Obj) (U : (S ⊗ₒ E).Cut) :
    U.incR O = (withS S (left E O)).cut U := by
  simp [Obj.Cut.incR, withS_left]

theorem slot_factor {p : Slot (S ⊗ₒ E) Y} (hp : p.Backed X) :
    ∃ f : S ⊗ₒ E ⊗ₒ X ≅ₒ Y, (iso f).comp (withS S (left E X)) = p := by
  obtain ⟨e,rfl⟩ := hp
  refine ⟨(S.assoc E X).symm.trans e, ?_⟩
  rw [withS_left, iso_trans, comp_assoc, iso_symm_comp_assoc, iso_comp_left]

theorem sh_slot [Mold.Laws] (M : Mold D X) (hm : M.Good)
    {s : Slot X Y} (hs : s.Backed E) (t l : ℝ) (p : Penalty X.Cut) (C : X.Cut) :
    sh (M.slot s).W len t l (p.push s.cut) (s.cut C) =
      sh M.W len t l p C * E.vol := by
  rw [mul_comm]
  exact sh_amp
    (fun _ _ => (M.W_slot hm.good s hs.vol _ _).trans (mul_comm ..))
    (fun _ => (hs.len_cut _).trans (mul_comm ..)) t l p C

/-- A uniform lower bound on a pair of shadows. -/
def Both (H V : Mold D X) (t l : ℝ) (p : Penalty X.Cut) (b : ℝ) : Prop :=
  ∀ C, b ≤ sh H.W len t l p C + sh V.W len t l p C

theorem Both.iso {H V : Mold D X} {t l p b} (h : Both H V t l p b) (f : X ≅ₒ Y) :
    Both (H.slot (.iso f)) (V.slot (.iso f)) t l (p.push (Slot.iso f).cut) b := by
  intro C
  obtain ⟨A, rfl⟩ : ∃ A, f.hom.map A = C := ⟨f.hom.comap C, by simp [Obj.Hom.map_comap]⟩
  rw [Mold.slot_iso, Mold.slot_iso, funext (Slot.iso_cut f)]
  have eq (M : Mold D X) :=
    sh_push (r := len) (r' := len) (M.W_via_push f.injective)
      (fun _ => by simp [Obj.Hom.len_map, gap_eq]) t l p A
  rw [eq, eq]
  exact h A

/-- Front projection identity (after choosing a query for `V` and front
of length `l` giving exterior object `O`). -/
structure Front (V : Mold D S) (O : D.A.N.Obj) (t l : ℝ) where
  project {E : D.A.N.Obj} (p : Penalty (S ⊗ₒ E).Cut) : (S ⊗ₒ E ⊗ₒ O).Cut
  pos : 0 < l
  vol : O.vol = l
  mask {E : D.A.N.Obj} (p : Penalty (S ⊗ₒ E).Cut) (C : (S ⊗ₒ E).Cut) :
    len (project p ⊓ C.incR O) =
      (V.cyl E).W t (Penalty.one l C + p) - (V.cyl E).W t (Penalty.one l ⊥ + p)
  natural {E F : D.A.N.Obj} (s : Slot E F) (p : Penalty (S ⊗ₒ E).Cut) :
    project (p.push (withS S s).cut) =
      (withS S (s.tens (.id O))).cut (project p)

namespace Front

variable {V : Mold D S} {t l : ℝ} (r : Front V O t l)

/-- Rank distance identity at the front. -/
theorem dist_project (p : Penalty (S ⊗ₒ E).Cut) (C : (S ⊗ₒ E).Cut) :
    dist (r.project p) (C.incR O) = sh (V.cyl E).W len t l p C := by
  have top := r.mask p ⊤
  rw [incR_eq, Slot.cut_top, inf_top_eq, (V.cyl E).ax.top t r.pos.le] at top
  rw [dist_eq_d1, d1_eq, gap_eq, gap_eq, inf_comm (C.incR O), r.mask, top,
    (V.cyl E).ax.bot t r.pos.le,
    incR_eq, (withS_backed S (backed_left E O)).len_cut, r.vol, sh]
  ring

/-- Shadow cost of project at the *other* reading, normalized by l. -/
def cost (H : Mold D S) (p : Penalty (S ⊗ₒ E).Cut) : ℝ :=
  sh (H.cyl (E ⊗ₒ O)).W len t l (p.push (·.incR O)) (r.project p) / l

variable [Mold.Laws] {H : Mold D S} (hH : H.Good)
include hH

/-- By shadow Lipschitz and the rank distance identity, this cost lower
bounds the sum of shadows at any target. -/
theorem both (p : Penalty (S ⊗ₒ E).Cut) :
    Both (H.cyl E) (V.cyl E) t l p (r.cost H p) := by
  intro C
  let back := withS_backed S (backed_left E O)
  rw [cost, div_le_iff₀ r.pos, add_mul, ← sub_le_iff_le_add', ← r.dist_project]
  have amp := sh_slot _ (hH.cyl E) back t l p C
  rw [slot_withS, r.vol, ← funext (incR_eq O)] at amp
  rw [← amp, mul_comm]
  apply sh_sub_le
  rw [gap_eq]
  exact Mold.ax _ |>.move t r.pos.le ..

/-- Project is natural in the coefficient slot, hence cost scales. -/
theorem cost_slot {s : Slot E F} (hs : s.Backed X) (p : Penalty (S ⊗ₒ E).Cut) :
    r.cost H (p.push (withS S s).cut) = r.cost H p * X.vol := by
  let s' := withS S (s.tens (.id O))
  have back : s'.Backed X :=
    withS_backed S ((hs.tens (backed_id O)).iso X.unitRight)
  have comm :
      (withS S (left F O)).comp (withS S s) =
        s'.comp (withS S (left E O)) := by
    simp [s', withS, ← tens_comp]
  have pe :
      (p.push (withS S s).cut).push (·.incR O) =
        (p.push (·.incR O)).push s'.cut := by
    simp_rw [Penalty.push_push, incR_eq, ← Slot.comp_cut, comm]
  rw [cost, cost, r.natural, pe]
  rw [← slot_withS H (s.tens (.id O)), sh_slot _ (hH.cyl _) back]
  ring

/-- In an arbitrary slot with spectator weight. -/
theorem both_slot {s : Slot (S ⊗ₒ E) Y} (hs : s.Backed X) (p : Penalty (S ⊗ₒ E).Cut) :
    Both ((H.cyl E).slot s) ((V.cyl E).slot s) t l (p.push s.cut)
      (r.cost H p * X.vol) := by
  obtain ⟨f,rfl⟩ := slot_factor hs
  rw [Mold.slot_comp, Mold.slot_comp, slot_withS, slot_withS, funext (Slot.comp_cut _ _),
    ← Penalty.push_push, ← r.cost_slot hH (backed_left E X)]
  exact (r.both hH _).iso f

end Front
end OAI.NumberTheory.BSD.C10.Scan

/-!
# Slots on ribbons

Placing raw molds (from a sample) under a spectator. Transfer of
pressure, lifts, and the front shadow bound.
-/

namespace OAI.NumberTheory.BSD.C10.Scan

open Filter Topology Transport
open scoped Transport.External

variable {G : PhaseGroup} {D : Deck G} {A : Actual D}
  {E F W : A.engine.External}

/-- Volume tends to the limiting volume also through the joint filter. -/
theorem tendsto_volume (E : A.engine.External) :
    Tendsto (fun ij : JInd => (E.fin ij.1).vol) ju.toFilter (𝓝 E.lim.vol) := by
  apply tendsto_plusJ_of_selections
  intro _
  simpa only [Pi.one_apply, one_mul] using A.engine.ultra.tendsto_vol E.link

/-- Apply a slot across Ind. -/
def place (p : E.Slot F) (r : Ribbon D E.fin) : Ribbon D F.fin :=
  fun i j => (r i j).slot (p.fin i)

def sweep (F : A.engine.External) (r : Ribbon D E.fin) : Ribbon D (E ⊗ₓ F).fin :=
  fun i j => (r i j).cyl (F.fin i)

theorem place_sweep {X : A.engine.External} (p : (E ⊗ₓ F).Slot X)
    (r : Ribbon D E.fin) :
    place p (sweep F r) = place (p.comp (.left _ _)) r := by
  funext i j
  simp [place, sweep, Mold.slot_comp, Mold.slot_left]

def Code (r : Ribbon D E.fin) : Prop :=
  ∀ i j, (r i j).Good

variable {r : Ribbon D E.fin}

theorem Code.sweep (h : Code r) (F : A.engine.External) : Code (sweep F r) :=
  fun i j => (h i j).cyl _

variable [Mold.Laws] {p : E.Slot F} (hp : p.Backed W) {f : Facet} {b : ℝ}

include hp

theorem Small.place (h : Small r f b) : Small (place p r) f (b * W.lim.vol) where
  good i j := (h.good i j).slot _
  hor hf i := by
    simp_rw [Scan.place, Mold.len_slot _ _ (hp.fin_vol i), hp.fin_vol i]
    exact (h.hor hf i).mul_const _
  len_lim := by
    simp_rw [Scan.place, Mold.len_slot _ _ (hp.fin_vol _)]
    exact h.len_lim.mul (tendsto_volume W)
  mom_lim := by
    simp_rw [Scan.place, Mold.mom_slot _ (h.good _ _).good _ (hp.fin_vol _)]
    simpa using h.mom_lim.mul (tendsto_volume W)

theorem Rec.place {a : ∀ i, (E.fin i).Cut} (h : Rec r f a b) :
    Rec (place p r) f (fun i => (p.fin i).cut (a i)) (b * W.lim.vol) := by
  obtain ⟨L⟩ := h
  have hd i := D.A.nG_slot_backed (hp.fin i)
  refine ⟨{
    cut i j := (D.A.nG.slot (p.fin i)).cut (L.cut i j)
    code i j := Mold.code_slot _ (L.code i j)
    le i j := Slot.cut_mono _ (L.le i j)
    ver hf i j := congrArg _ (L.ver hf i j)
    hor hf i := ?_
    close := ?_
    lower := ?_
  }⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    simp_rw [D.A.nG_cut_slot, (hd i).dist_cut]
    simpa using (tendsto_iff_dist_tendsto_zero.mp (L.hor hf i)).mul_const (W.fin i).vol
  · simp_rw [D.A.nG_cut_slot, (hd _).dist_cut]
    simpa using L.close.mul (tendsto_volume W)
  · simp_rw [Scan.place, Mold.d_slot _ _ (hp.fin_vol _) (L.code _ _).good]
    exact lower_mul L.lower (tendsto_volume W) (fun _ => Obj.vol_nonneg _)

theorem WLim.place (hr : Code r) {t : ℝ} {P : ∀ i, Penalty (E.fin i).Cut}
    (h : WLim r t P b) :
    WLim (place p r) t (fun i => (P i).push (p.fin i).cut) (b * W.lim.vol) := by
  unfold WLim at h ⊢
  simp_rw [Scan.place, Mold.W_slot _ (hr _ _).good _ (hp.fin_vol _)]
  exact h.mul (tendsto_volume W)

omit hp

variable {v : Ribbon D E.fin} {t l : ℝ} {O : Ind → D.A.N.Obj}
  (R : ∀ i j, Front (v i j) (O i) t l) {X : A.engine.External}

theorem shLower_place (hr : Code r) {q : (E ⊗ₓ F).Slot X} (hq : q.Backed W)
    {P : ∀ i, Penalty (E.fin i ⊗ₒ F.fin i).Cut}
    (h : Tendsto (fun ij : JInd => (R ij.1 ij.2).cost (r ij.1 ij.2) (P ij.1))
      ju.toFilter (𝓝 b)) :
    ShLower (place q (sweep F r)) (place q (sweep F v)) t l
      (fun i => (P i).push (q.fin i).cut) (b * W.lim.vol) := by
  intro C
  refine (RLim.Lower.of_tendsto (h.mul (tendsto_volume W))).mono ?_ le_rfl
  exact .of_forall fun ij => (R ij.1 ij.2).both_slot (hr _ _) (hq.fin _) _ _

end OAI.NumberTheory.BSD.C10.Scan

/-!
# Reading three quantities through a gate

We perform skimming at **one sample**, using the specific realization
(one model `r` at the sample point) that defines our representative renderings.

Take a gate from a stage to the stage of the realization. We can read
pressures and recover lifts from the earlier stage, even in a slot
placement with an assigned weight. We can also read shadow tests if
the gate factors as two gates, ver then hor.

The latter uses that the new formula target made with the vertical gate
indeed renders, at every finite index, a projection satisfying the
`Front` conditions.
-/

namespace OAI.NumberTheory.BSD.C10.Scan

open Filter Topology Transport
open scoped Transport.External

variable {G : PhaseGroup} {D : Deck G} {Ω : Sample} {I : Idx} {s t u : XStage I Ω}

section Payment

/-- Correction to wave cost. -/
def extra (A : Actual D) (p : Pins t) (a : I → Pulse) : ℝ :=
  A.engine.a * p.cost (Pulse.col a)

def payment (A : Actual D) (p : Pins t) (i : Ind) (a : I → Pulse) : ℝ :=
  waveCost i (fun k => (a k).wave) + extra A p a

theorem payment_word (A : Actual D) {t : XStage .unit Ω}
    (p : I → Pins t) (i) (a : I → Pulse) :
    payment A (Pins.word p) i a =
      ∑ k, payment A (p k) i (fun _ => a k) := by
  simp [payment, extra, Pins.cost, Pulse.col_apply, Pins.word, waveCost, Finset.mul_sum, Finset.sum_add_distrib]

end Payment

namespace Spot

variable (r : Spot t) (A : Actual D)

def mask (p : Pins t) (i : Ind) (a : I → Pulse) : Mold D ((r.sec A.engine).fin i) :=
  A.mold r.q.cfg i (r.route p a) (extra A p a)

def masks (p : Pins t) (a : Ind → ℕ → I → Pulse) :
    Ribbon D (r.sec A.engine).fin :=
  fun i j => r.mask A p i (a i j)

def placedMasks {E Z : A.engine.External} (b : (r.sec A.engine ⊗ₓ E).Slot Z)
    (p : Pins t) (a : Ind → ℕ → I → Pulse) : Ribbon D Z.fin :=
  place b (sweep E (r.masks A p a))

section Fixed

variable (p : Pins t) (i : Ind) (a : I → Pulse)

theorem shift_mask :
    (r.mask A p i a).shift = payment A p i a := by
  rw [mask, Actual.mold_shift, payment]
  rw [waveCost_of_injective i (r.anc p) (r.anc p).injective
    (Pulse.route_emb (r.anc p) a) (fun _ => Pulse.route_off _ _)]
  rfl

variable [FiniteQuery] [A.Full]

theorem zero_mask : r.mask A p i 0 = Mold.blank D _ := by
  simp [mask, route, Pulse.route_zero, extra, Pulse.col_zero, A.mold_zero]

theorem tr_mask (z : Z G) :
    (r.mask A p i a).tr z = r.mask A p i (fun k => (a k).tr z) := by
  rw [mask, mask, A.mold_tr, route, route, Pulse.route_tr, extra, extra,
    Pins.cost_col_tr, mul_left_comm]

theorem good_mask : (r.mask A p i a).Good :=
  A.mold_good ..

theorem qpart_zero (k : r.q.A) : A.qpart r.q.cfg i k 0 = ⊤ := by
  apply top_unique
  calc
    ⊤ = A.impose r.q.cfg i 0 := congrArg Mold.cut (A.mold_zero _ _).symm
    _ ≤ _ := iInf_le _ k

theorem cut_mask :
    (r.mask A p i a).cut =
      ⨅ k, A.qpart r.q.cfg i (r.anc p k) (a k).wave := by
  rw [mask, Actual.mold_cut, Actual.impose, route]
  apply le_antisymm
  · refine le_iInf fun k => iInf_le_of_le (r.anc p k) ?_
    rw [Pulse.route_emb]
  · refine le_iInf fun j => ?_
    by_cases h : j ∈ Set.range (r.anc p)
    · obtain ⟨k,rfl⟩ := h
      rw [Pulse.route_emb]
      exact iInf_le _ _
    · rw [Pulse.route_off _ _ h, qpart_zero]
      exact le_top

end Fixed

theorem Signal.route_eq {r : Spot t} {k : Gate s t} {a x}
    (h : r.Signal k a x) (i) :
    r.route k.pins (a i) = (h.shot.push r.view.anc).waves i :=
  h.wave i

variable {a : Ind → ℕ → I → Pulse}

private theorem hor (h : Pulse.Pure a .hor) (p : Pins t) (i) :
    Tendsto (fun j => r.route p (a i j)) free (massFilter r.q.A) :=
  tendsto_massFilter_iff.mpr <| h.mass_route (r.anc p) i

variable [A.Full] [FiniteQuery]

theorem code_masks (p : Pins t) (a : Ind → ℕ → I → Pulse) :
    Code (r.masks A p a) :=
  fun _ _ => r.good_mask ..

variable (k : Gate s t) {x : QCol I} (ha : Pulse.Drift a x)
  {E Z : A.engine.External} {f : Facet}

include ha

theorem small (h : Pulse.Pure a f) :
    Small (r.masks A k.pins a) f (r.sec A.engine).lim.vol where
  good := r.code_masks _ _ _
  hor hf i := by
    subst f
    have ht := continuous_len.continuousAt.tendsto.comp <|
      (A.tendsto_impose r.q.cfg i).comp (r.hor h k.pins i)
    exact ht
  len_lim := tendsto_plusJ_of_selections fun j => by
    obtain ⟨z⟩ := r.signal k ha j
    simp_rw [masks, mask, z.route_eq]
    exact A.tendsto_len_impose r.q _
  mom_lim := tendsto_plusJ_of_selections fun j => by
    obtain ⟨z⟩ := r.signal k ha j
    simp_rw [masks, mask, z.route_eq]
    exact A.tendsto_mom r.q _ (z.cost_floor.const_mul _)

theorem pressure (l : ℝ) (P : Penalty (Formula A.engine s.cfg E)) :
    WLim (sweep E (r.masks A k.pins a)) l (fun i => P.push (r.stare k.step i))
      (pointW s l P x r.x * (r.sec A.engine).lim.vol) := by
  apply tendsto_plusJ_of_selections
  intro j
  obtain ⟨z⟩ := r.signal k ha j
  have ht := A.tendsto_W_realize k.step.emb z.shot z.fresh r.view (t.ok _) r.model.cov
    (z.cost.const_mul _) l P
  rw [k.step.X, z.link] at ht
  simp_rw [sweep, masks, mask, z.route_eq]
  exact ht

theorem recovers (h : Pulse.Pure a f) {U : Formula A.engine s.cfg E} {d : ℝ}
    (hd : s.p.HasLift (s.X r.x) (s.B * x) U d) :
    Rec (sweep E (r.masks A k.pins a)) f (fun i => r.stare k.step i U)
      (d * (r.sec A.engine).lim.vol) := by
  rw [← k.step.X] at hd
  obtain ⟨R,hR⟩ := A.exists_realizer k.step.emb r.view (t.ok _) r.model.cov hd
  refine ⟨{
    cut i j := R.cut i (r.route k.pins (a i j))
    code i j := R.code ..
    le i j := R.le_impose ..
    ver hf i j := by rw [h.ver hf]
    hor hf i := by
      subst f
      exact (R.tendsto i).comp (r.hor h k.pins i)
    close := tendsto_plusJ_of_selections fun j => ?_
    lower := lower_plusJ_of_selections fun j => ?_
  }⟩
  · obtain ⟨z⟩ := r.signal k ha j
    simp_rw [z.route_eq]
    exact (hR z.shot z.fresh z.link).close
  · obtain ⟨z⟩ := r.signal k ha j
    simp_rw [sweep, masks, mask, z.route_eq]
    intro b hb
    obtain ⟨c,hbc,hc⟩ := exists_between hb
    have low := (hR z.shot z.fresh z.link).lower (z.cost_floor.const_mul _) _ (sub_pos.mpr hc)
    rw [sub_sub_cancel] at low
    exact low.mono fun _ h => hbc.trans_le h

section Placed
variable [Mold.Laws] {w : ℝ}

theorem small_place (h : Pulse.Pure a f) {c : (r.sec A.engine).Slot Z}
    (hc : Weighs (r.sec A.engine) c w) :
    Small (place c (r.masks A k.pins a)) f w := by
  obtain ⟨V,hV,rfl⟩ := hc
  exact (r.small A k ha h).place hV

variable {b : (r.sec A.engine ⊗ₓ E).Slot Z} (hb : Weighs (r.sec A.engine) b w)
include hb

theorem pressure_placed (l : ℝ) (P : Penalty (Formula A.engine s.cfg E)) :
    WLim (r.placedMasks A b k.pins a) l (fun i => P.push (placed r b k.step i))
      (w * pointW s l P x r.x) := by
  obtain ⟨V,hV,rfl⟩ := hb
  rw [mul_comm, ← mul_assoc]
  have h := (r.pressure A k ha l P).place hV ((r.code_masks A _ _).sweep _)
  simp_rw [Penalty.push_push] at h
  exact h

theorem recovers_placed (h : Pulse.Pure a f) {U : Formula A.engine s.cfg E} {d : ℝ}
    (hd : s.p.HasLift (s.X r.x) (s.B * x) U d) :
    Rec (r.placedMasks A b k.pins a) f (fun i => placed r b k.step i U) (w * d) := by
  obtain ⟨V,hV,rfl⟩ := hb
  rw [mul_comm, ← mul_assoc]
  exact (r.recovers A k ha h hd).place hV

end Placed

variable [DSL]

omit [FiniteQuery] ha in
private theorem tendsto_len (g : s.Emb t) (U : Formula A.engine s.cfg E) :
    Tendsto (fun ij : JInd => len (r.stare g ij.1 U)) ju.toFilter
      (𝓝 (s.p.rank (s.X r.x) U * (r.sec A.engine).lim.vol)) := by
  have he := s.p.len_eval (g.emb.view.trans r.model.view) U
  rw [PConfig.View.trans_cov, r.model.cov, PConfig.Emb.view_anc, g.X] at he
  rw [mul_comm]
  refine tendsto_plusJ_of_selections fun _ =>
    (A.engine.ultra.tendsto_len_one (U.eval (r.hom g)).link).trans ?_
  exact (congrArg nhds he).le

private theorem shadow_limit (w l : ℝ) (P : Penalty (Formula A.engine s.cfg E))
    (U : Formula A.engine s.cfg E) :
    Tendsto (fun ij : JInd =>
        sh (sweep E (r.masks A k.pins a) ij.1 ij.2).W len w l
          (P.push (r.stare k.step ij.1)) (r.stare k.step ij.1 U))
      ju.toFilter
      (𝓝 (sh (s.p.W (s.X r.x) (s.B * x)) (s.p.rank (s.X r.x)) w l P U *
          (r.sec A.engine).lim.vol)) := by
  have h := r.pressure A k ha (E := E)
  unfold WLim pointW at h
  have hp := h w (.one l U + P)
  simp only [Penalty.add_push, Penalty.one_push] at hp
  unfold sh
  rw [add_mul, sub_mul, add_mul, mul_assoc, mul_assoc]
  exact (((h w P).add (h (w-l) P)).sub (hp.const_mul 2)).add
    ((r.tendsto_len A k.step U).const_mul l)

end Spot

namespace Test

variable {A : Actual D} [A.Full] [FiniteQuery]
  {E : A.engine.External} (T : Test A.engine s E) (k : Gate s t) (g : Gate t u)
  (r : Spot u)

omit [A.Full] [FiniteQuery] in
private theorem vert_eq (i : Ind) (j : ℕ) :
    r.masks A (k.post g.step).pins (plain .ver T.x) i j =
      A.mold r.q.cfg i ((T.play k g.step r).waves i)
        (A.engine.a * k.pins.cost T.x) := by
  rw [Spot.masks, Spot.mask, extra, col_plain, T.route_ver]
  rfl

private def front (i : Ind) (j : ℕ) :
    Front (r.masks A (k.post g.step).pins (plain .ver T.x) i j)
      ((T.out k).fin i) T.level T.l where
  project P := A.engine.projectFin r.q.cfg (T.play k g.step r) (T.diag k) i P T.lenNN
  pos := T.pos
  vol := T.out_fin_vol k i
  mask P C := by
    rw [vert_eq, ← T.width k]
    exact A.projectFin_inf _ _ (T.diag_pos k) i P T.lenNN _ C
  natural _ _ := A.engine.projectFin_slot ..

variable [DSL]

private theorem tendsto_cost :
    Tendsto (fun ij : JInd =>
        (T.front k g r ij.1 ij.2).cost (r.masks A g.pins (plain .hor T.x) ij.1 ij.2)
          (T.p.push (r.stare (k.post g.step).step ij.1)))
      ju.toFilter (𝓝 (T.shadow k r.x * (r.sec A.engine).lim.vol)) := by
  rw [shadow, div_mul_eq_mul_div]
  have ht := r.shadow_limit A g (drift_plain G .hor T.x) T.level T.l (T.penalty k) (T.target k)
  refine (ht.div_const T.l).congr (fun ij => ?_)
  rw [stare_target, stare_penalty]
  rfl

theorem shadow_placed [Mold.Laws]
    {Z : A.engine.External} {b : (r.sec A.engine ⊗ₓ E).Slot Z}
    {w : ℝ} (hb : Weighs (r.sec A.engine) b w) :
    ShLower
      (r.placedMasks A b g.pins (plain .hor T.x))
      (r.placedMasks A b (k.post g.step).pins (plain .ver T.x)) T.level T.l
      (fun i => T.p.push (placed r b (k.post g.step).step i))
      (w * T.shadow k r.x) := by
  obtain ⟨V,hV,rfl⟩ := hb
  have h := shLower_place (T.front k g r) (r.code_masks A _ _) hV
    (P := fun i => T.p.push (r.stare (k.post g.step).step i)) (T.tendsto_cost k g r)
  simp_rw [Penalty.push_push] at h
  rw [mul_comm, ← mul_assoc]
  exact h

end Test
end OAI.NumberTheory.BSD.C10.Scan
