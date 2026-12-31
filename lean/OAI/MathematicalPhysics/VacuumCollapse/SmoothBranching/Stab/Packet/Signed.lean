module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet.Ascent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroLinearUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignEgPath
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The signed adjoint slab

Part of the packet estimate (Hg). Sign change and duality on the *full*
torus. For adjoint data it is convenient to evolve the fully conjugated
sign system (including all off-diagonal terms). Coupling then goes on
the RHS when we use just one sign. This works for a single medium, and
also with uniform estimates across media.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix FilterAll RealArith

open Micro Set Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Uniform operators and time reversal -/

abbrev Big {J : Type} (w : Wt J) (x : Hy (Arr J)) := OBall Budget.base w x 1
abbrev Tiny {J : Type} (w : Wt J) (x : Hy (Arr J)) := RBall Budget.base.Little w x 1
abbrev OBig {I J : Type} (u : Wt I) (w : Wt J) (T : Hy (Op I J)) :=
  OBd Budget.base u w T 1

lemma OBig.tiny {I J : Type} {u : Wt I} {w : Wt J} {T : Hy (Op I J)} {x : Hy (Arr I)}
    (h : OBig u w T) (hx : Tiny u x) : Tiny w (T x) := by
  simpa only [mul_one] using! h.ap_right hx

lemma OBig.adj {I J : Type} {u : Wt I} {w : Wt J} {T : Hy (Op I J)}
    (h : OBig u w T) : OBig (w⁻¹) (u⁻¹) (adj T) := by
  obtain ⟨C,hC,hb⟩ := h
  exact ⟨C, filter_all _ => Bd.adj (¡hC),hb⟩

lemma mapsOn_of_big {I J : Type} {s : Set ℝ} {u : Wt I} {w : Wt J} {A : ℝ → Op I J}
    (h : ∀ t : Hy ℝ, Ev (t ∈ s) → OBig u w (A t)) : MapsOn s u w A := by
  obtain ⟨n, hn⟩ := uniformize
    (fun n t => t ∈ s → Bd u w (A t) n)
    (filter_all _ => fun t _ _ hle hb ht => (hb ht).mono (Nat.cast_le.mpr hle)) (by
      intro t
      by_cases ht : Ev (t ∈ s)
      · obtain ⟨C, hb, hc⟩ := h t ht
        obtain ⟨c, he⟩ := bound_one_iff.mp (Budget.bound_base.mp hc)
        obtain ⟨n, hn⟩ := exists_nat_gt c
        exact ⟨n, filter_all _ => fun _ =>
          Bd.mono (¡hb) ((le_abs_self _).trans ((¡he).trans hn.le))⟩
      · exact ⟨0, filter_all _ => fun h => ((¡(ev_not.mpr ht)) h).elim⟩)
  exact ⟨_, ev_const.mp hn⟩

section
variable {I : Type} {P : ℝ}

structure Flat (P : ℝ) (G : Hy (Fam I I)) : Prop where
  pos : 0 < P
  cont : Ev (EntryContinuousOn (Slab P) G)
  skew (t : Hy ℝ) (ht : Ev (t ∈ Slab P)) : SkewGen .base (G t)

lemma Flat.all_wp [Fintype I] {G : Hy (Fam I I)} (h : Flat P G) (l : ℝ) :
    UWPOn .base (fixedQ (vsob l)) (Slab P) (instant G) :=
  SkewOn.uwpOn h.skew h.cont (ev_const.mpr h.pos.le) (Budget.base.of_bound (.const _)) l

lemma Flat.wp [Fintype I] {G : Hy (Fam I I)} (h : Flat P G) (l : ℝ) :
    ∃ c : ℝ, Ev (WP (fixedQ (vsob l)) 0 P (instant G) c) := by
  obtain ⟨c, _, hc⟩ := UWPOn.base_iff.mp (h.all_wp l)
  exact ⟨c, hc.mono fun hh => hh.wp h.pos.le (Subset.refl _)⟩

lemma Flat.regular [Fintype I] {G : Fam I I} (h : Flat P G) :
    Regular P G := fun _ => ⟨_, ev_const.mp (h.wp _).choose_spec⟩

lemma Flat.family {G : Fam I I} (h : Flat P G) : Family P 1 G :=
  ⟨ev_const.mp h.cont, orders_of_uniform fun t ht => (h.skew t ht).ord⟩

lemma flip_maps (P : ℝ) : MapsTo (P - ·) (Slab P) (Slab P) :=
  fun _ ht => ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

def mirror (P : ℝ) (g : Fam I I) : Fam I I := fun s => adj (g (P-s))

lemma Reg.turn {y : TV I} {l : ℝ} (h : Reg P l y) :
    Reg P l (fun t => y (P-t)) := by
  obtain ⟨⟨c,hc⟩,hy⟩ := wpg_mem_iff.mp h
  exact wpg_mem_iff.mpr
    ⟨⟨c, fun t ht => hc _ (flip_maps _ ht)⟩,
     hy.comp ((continuous_const.sub continuous_id).continuousOn) (flip_maps _)⟩

lemma eqn_turn {g k : Fam I I} {y : TV I}
    (he : Eqn P g y 0) (hk : ∀ t, k t = -g (P-t)) :
    Eqn P k (fun t => y (P-t)) 0 := by
  intro i t ht
  simpa only [Pi.add_apply, Pi.zero_apply, add_zero, instant_apply, hk t,
    LinearMap.neg_apply, Pi.neg_apply, neg_smul, one_smul] using!
    (he i _ (flip_maps _ ht)).scomp t
      (((hasDerivAt_id' t).hasDerivWithinAt).const_sub P) (flip_maps _)

lemma eqn_terminal {g : Fam I I} (hw : Regular P (mirror P g)) {l : ℝ} {x} (hx : Fits (vsob l) x) :
    ∃ y, Reg P l y ∧ Eqn P (negAdj g) y 0 ∧ y P = x := by
  obtain ⟨_,h⟩ := hw l
  obtain ⟨z,hz⟩ := h.ex hx h.pgValid.zero_mem
  exact ⟨_, Reg.turn hz.mem, eqn_turn hz.deriv (fun t => by simp [negAdj, mirror]),
    by rw [sub_self]; exact hz.init⟩

lemma terminal_bound {g : Fam I I} {l c : ℝ}
    (h : WP (fixedQ (vsob l)) 0 P (instant (mirror P g)) c)
    {y : TV I} (hr : Reg P l y) (he : Eqn P (negAdj g) y 0)
    {r : ℝ} (hx : Ball (vsob l) (y P) r) {t} (ht : t ∈ Slab P) :
    Ball (vsob l) (y t) (c*r) := by
  have := h.bound_zero
    ((eqn_turn he (k := mirror P g) (fun _ => by simp [negAdj, mirror])).sol hr.turn)
    (by rw [sub_zero]; exact hx)
  simpa only [sub_sub_cancel] using! this.bound _ (flip_maps _ ht)

lemma Flat.terminal [Fintype I] {g : Hy (Fam I I)} (h : Flat P (mirror P g))
    {l : ℝ} {y : Hy (TV I)} (hr : Ev (Reg P l y)) (he : Ev (Eqn P (negAdj g) y 0))
    {R} [GRel R Budget.base] (hx : RBall R (vsob l) (y P) 1)
    {t : Hy ℝ} (ht : Ev (t ∈ Slab P)) : RBall R (vsob l) (y t) 1 := by
  obtain ⟨a,ha,hb⟩ := hx
  obtain ⟨c,hc⟩ := h.wp l
  exact ⟨c*a, filter_all _ => terminal_bound (¡hc) (¡hr) (¡he) (¡ha) (¡ht),
    by simpa only [mul_one] using GRel.mul_right (Budget.base.of_bound (.const c)) hb⟩

/-! ## Wave system in a medium -/

abbrev Medium (I : Type) := ℝ → WC 3 I

variable [Fintype I]

def wave (w : Medium I) (c : ParaCfg 3) : Fam (Bool × I) (Bool × I) :=
  fun t => (w t).paraGen c c

/-- Baseline well-posedness input (no cost needed). -/
structure Studio (P : ℝ) (w : Medium I) (c : ParaCfg 3) : Prop where
  pos : 0 < P
  region : WC.Region univ 200000 w
  period : Function.Periodic w P
  cont : EntryContinuousOn (Slab P) (wave w c)
  wp (l : ℝ) : ∃ C, WP (fixedQ (waveWt l)) 0 P (instant (wave w c)) C

variable {w : Medium I} {c : ParaCfg 3}

def lap (P : ℝ) (w : Medium I) (c : ParaCfg 3) : DataOp I :=
  transfer P (instant (wave w c)) (waveWt 0)

lemma Studio.lap_eq (h : Studio P w c) (r : ℝ) :
    lap P w c = transfer P (instant (wave w c)) (waveWt r) :=
  transfer_indep (h.wp 0).choose_spec (h.wp r).choose_spec
    ((le_total 0 r).imp (waveWt_mono ·) (waveWt_mono ·))

lemma Studio.lap_maps (h : Studio P w c) (r : ℝ) :
    Maps (waveWt r) (waveWt r) (lap P w c) := by
  rw [h.lap_eq r]; exact (transfer_bd (h.wp r).choose_spec).maps

lemma Studio.solution (h : Studio P w c) {r : ℝ} {x : Data I} (hx : Fits (waveWt r) x) :
    ∃ y, TrajSol (fixedQ (waveWt r)) 0 P (instant (wave w c)) x 0 y ∧ y P = lap P w c x := by
  obtain ⟨_,hk⟩ := h.wp r
  obtain ⟨y,hy⟩ := hk.ex hx hk.pgValid.zero_mem
  exact ⟨y,hy,by rw [h.lap_eq r, transfer_end hk hy]⟩

structure Room (P : ℝ) (w : Hy (Medium I)) (c : ParaCfg 3) : Prop where
  studios : Ev (Studio P w c)
  limited : WC.Limited .base (Slab P) 200000 w

lemma Studio.room [SignRegionAPI] (h : Studio P w c) : Room P w c :=
  ⟨.of_forall h, h.region.limited isCompact_Icc (subset_univ _) _⟩

def ham (w : Medium I) (σ : Bool) (t : ℝ) := (w t).p σ

def rate [DecidableEq I] (w : Medium I) (s : ℝ) (σ : Bool) (t : ℝ) :=
  (w t).rate (Ground.dt w t) s σ

variable [SignChoice]

def fr (w : Medium I) (s : ℝ) : ℝ → SignFrame 3 I :=
  waveFrame 21 s w

lemma Studio.seam (h : Studio P w c) (s : ℝ) : fr w s P = fr w s 0 := by
  simpa only [zero_add,fr] using waveFrame_periodic h.period 21 s 0

def encode (w : Medium I) (s : ℝ) : DataOp I :=
  adj (fr w s 0).E

def decode (w : Medium I) (s : ℝ) : DataOp I :=
  adj (fr w s 0).D

def sys (w : Medium I) (c : ParaCfg 3) (s : ℝ) : Fam (Bool × I) (Bool × I) :=
  fun t => (fr w s t).signed (wave w c t)

def sty (w : Medium I) (s : ℝ) : Fam (Bool × I) (Bool × I) :=
  fun t => (fr w s t).signed (w t).modelGen

namespace Room

variable [SignStaticAPI]
variable {w : Hy (Medium I)} (h : Room P w c)
include h

omit [SignChoice] [SignStaticAPI] in
lemma pos : 0 < P := ev_const.mp (h.studios.mono (·.pos))

omit [SignChoice] in
lemma jets : WaveJetOn .base 21 (Slab P) (timeJet w) :=
  h.limited.waveJetOn (h.studios.mono (·.region)) (.of_forall (fun _ => trivial))
    (.of_forall isPreconnected_Icc) _ (by norm_num)

variable [SignAPI] [DecidableEq I]

lemma model (s : ℝ) {t : Hy ℝ} (ht : Ev (t ∈ Slab P)) :
    WaveModel .base 21 s (w t) (Ground.dt w t) (fr w s t) :=
  (h.jets.ok ht).model s

lemma seam_model (s : ℝ) :
    WaveModel .base 21 s (w 0) (Ground.dt w 0) (fr w s 0) :=
  h.model s (.of_forall (left_mem_Icc.mpr h.pos.le))

lemma encode_O (s l : ℝ) : OBig (D (s-l)) (vsob l) (encode w s) := by
  have ha := OBig.adj ((h.seam_model s).bdE (-l))
  rw [vsob_neg, inv_inv, show -l+s=s-l by ring] at ha
  exact ha

lemma decode_O (s l : ℝ) : OBig (vsob l) (D (s-l)) (decode w s) := by
  have ha := OBig.adj ((h.seam_model s).bdD (-l))
  rw [vsob_neg, inv_inv, show -l+s=s-l by ring] at ha
  exact ha

lemma sty_deep (s : ℝ) {t : Hy ℝ} (ht : Ev (t ∈ Slab P)) :
    DeepSigned .base 21 (w t) (fun σ => rate w s σ t) (sty w s t) :=
  (h.model s ht).signed

lemma diff (s : ℝ) {t : Hy ℝ} (ht : Ev (t ∈ Slab P)) :
    OrdOp .base (-10) (sys w c s t - sty w s t) :=
  (h.model s ht).diffPara (.standard ..) (.standard ..)

variable [QuantAPI]

lemma gen (s : ℝ) {t : Hy ℝ} (ht : Ev (t ∈ Slab P)) :
    MultiGen .base (fun σ => ham w σ t) (fun σ => rate w s σ t) (sys w c s t) :=
  ((h.sty_deep s ht).multi (by decide)).perturb (h.diff s ht)

end Room

/-! ## Entry continuity -/

omit [SignChoice] in
lemma cont_adj {A B : Type} {T : Set ℝ} {g : ℝ → Op A B}
    (hc : EntryContinuousOn T g) : EntryContinuousOn T (fun t => adj (g t)) := by
  intro i j; simpa only [mat_adj] using! (hc j i).star

omit [Fintype I] [SignChoice] in
lemma cont_mirror {g : Fam I I}
    (hc : EntryContinuousOn (Slab P) g) : EntryContinuousOn (Slab P) (mirror P g) :=
  cont_adj (g := fun t => g (P-t)) fun i j =>
    (hc i j).comp ((continuous_const.sub continuous_id).continuousOn) (flip_maps _)

variable [DecidableEq I] [SignStaticAPI] [SignAPI]

namespace Studio
variable (h : Studio P w c)
include h

omit [DecidableEq I] in
lemma frame (s : ℝ) : IsFrame (Slab P)
    (fun t => (fr w s t).D) (fun t => (fr w s t).Ddot) (fun t => (fr w s t).E) := by
  have hk := ev_const.mp (h.room.jets.regular s)
  exact ⟨hk.derivD, hk.contDdot, fun _ _ => SignFrame.E_D _, fun _ _ => SignFrame.D_E _⟩

lemma levels (s r : ℝ) :
    FrameMaps (Slab P) (waveWt (r+s)) (vsob r)
      (fun t => (fr w s t).D) (fun t => (fr w s t).Ddot) (fun t => (fr w s t).E) where
  change := mapsOn_of_big fun _ ht => (h.room.model s ht).bdD r
  rate := mapsOn_of_big fun _ ht => (h.room.model s ht).bdDdot r
  inv := mapsOn_of_big fun _ ht => (h.room.model s ht).bdE r

lemma orders_decode (s : ℝ) (g : Fam (Bool × I) (Bool × I))
    (hm : Orders P 1 (fun t => (fr w s t).signed (g t))) (r : ℝ) :
    MapsOn (Slab P) (waveWt (r+s)) (waveWt (r-1+s)) g := by
  let D := fun t => (fr w s t).D
  let D' := fun t => (fr w s t).Ddot
  let E := fun t => (fr w s t).E
  let b := inFrame g D D' E
  obtain ⟨M, hb⟩ := (h.levels s r).symm.gen (G := b) (h.levels s (r-1)).symm
    (vsob_mono (by rarith)) (hm r)
  exact ⟨M, fun t ht => by rw [← (h.frame s).reverse_gen (G := g) ht]; exact hb t ht⟩

lemma cont_sign (s : ℝ) {g : Fam (Bool × I) (Bool × I)}
    (hc : EntryContinuousOn (Slab P) g)
    (hm : Orders P 1 (fun t => (fr w s t).signed (g t))) :
    EntryContinuousOn (Slab P) (fun t => (fr w s t).signed (g t)) :=
  (h.frame s).cont_gen (convex_Icc ..) (h.levels s 0) (h.levels s (0-1))
    (waveWt_mono (by rarith)) (h.orders_decode s g hm 0) hc

variable [QuantAPI]

lemma sys_orders (s : ℝ) : Orders P 1 (sys w c s) :=
  orders_of_uniform fun _ ht => (h.room.gen s ht).ord

lemma sys_cont (s : ℝ) : EntryContinuousOn (Slab P) (sys w c s) :=
  h.cont_sign s h.cont (h.sys_orders s)

lemma sty_orders (s : ℝ) : Orders P 1 (sty w s) :=
  orders_of_uniform fun _ ht => ((h.room.sty_deep s ht).multi (by decide)).ord

lemma sty_cont (s : ℝ) : EntryContinuousOn (Slab P) (sty w s) :=
  h.cont_sign s (ev_const.mp h.room.jets.modelGen_cont) (h.sty_orders s)

/-- Exact primal solution in signed variables. -/
lemma signed_solution (s r : ℝ) {x : Data I} (hx : Fits (waveWt (r+s)) x) :
    ∃ y, Reg P r y ∧ Eqn P (sys w c s) y 0 ∧
      y 0 = (fr w s 0).D x ∧ y P = (fr w s 0).D (lap P w c x) := by
  obtain ⟨z,hz,he⟩ := h.solution hx
  have k := (h.frame s).sol (h.levels s r) (h.levels s (r-1))
    (waveWt_mono (by rarith)) (h.orders_decode s _ (h.sys_orders s) r) hz FitsOn.zero
  rw [map_zero] at k
  refine ⟨_, k.mem, k.deriv, k.init, ?_⟩
  rw [instant_apply, h.seam, he]

end Studio

variable [QuantAPI] [EgAPI]

lemma Room.mirror_flat {w : Hy (Medium I)} (h : Room P w c) (s : ℝ) :
    Flat P (mirror P (sys w c s)) where
  pos := h.pos
  cont := h.studios.mono fun hs => cont_mirror (hs.sys_cont s)
  skew _ ht := (h.gen s (ht.mono fun h' => flip_maps _ h')).adj.skew

/-! ## Adjoint seam -/

namespace Studio
variable (h : Studio P w c)
include h

omit [QuantAPI] [EgAPI] in
lemma born (s r : ℝ) :
    Maps (D (s-r)) (vsob r) (encode w s) ∧ Maps (vsob r) (D (s-r)) (decode w s) :=
  ⟨ev_const.mp (h.room.encode_O s r).maps, ev_const.mp (h.room.decode_O s r).maps⟩

omit [QuantAPI] [EgAPI] in
lemma recover (s : ℝ) {x : Data I} {k : ℝ} (hx : Fits (D k) x) :
    decode w s (encode w s x) = x := by
  have hf := h.levels s (k-s)
  rw [sub_add_cancel] at hf
  have ht : (0:ℝ) ∈ Slab P := left_mem_Icc.mpr h.pos.le
  have hd := hf.change.maps ht
  have he := hf.inv.maps ht
  funext i
  have hi := (FinSupp.unit i).fits (waveWt k)
  rw [← pair_unit_left (decode _ _ _), decode, encode, hd.pair_adj hi (he.adj.ap hx),
    he.pair_adj (hd.ap hi) hx, SignFrame.E_D, pair_unit_left]

omit [EgAPI] in
lemma dual_seam (s r : ℝ) {x : Data I} (hx : Fits (D (s-r)) x)
    {z} (hr : Reg P r z) (hz : Eqn P (negAdj (sys w c s)) z 0)
    (hp : z P = encode w s x) :
    z 0 = encode w s (adj (lap P w c) x) := by
  have ht : (0:ℝ) ∈ Slab P := left_mem_Icc.mpr h.pos.le
  have k := h.levels s (2-r)
  have hd := k.change.maps ht
  have he := k.inv.maps ht
  have hu := h.lap_maps (2-r+s)
  have hx' := hx.wmono (D_anti (show s-r ≤ 2-r+s by rarith))
  funext i
  have hi := (FinSupp.unit i).fits (vsob (2-r))
  obtain ⟨y,hyr,hy,h0,h1⟩ := h.signed_solution s (2-r) (he.ap hi)
  have eq := (convex_Icc 0 P).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun t ht => hy.duality (h.sys_orders s) hyr hz (hr.mono (by rarith))
      (wpg_valid ..).zero_mem (wpg_valid ..).zero_mem ht)
    (fun _ _ => by simp) ht (right_mem_Icc.mpr h.pos.le)
  rw [h1, hp, h0, SignFrame.D_E, encode, he.pair_adj (hd.ap (hu.ap (he.ap hi))) hx',
    SignFrame.E_D, zero_mul, norm_le_zero_iff, sub_eq_zero, pair_unit_left] at eq
  rw [← pair_unit_left (encode _ _ _), encode, he.pair_adj hi (hu.adj.ap hx'),
    hu.pair_adj (he.ap hi) hx', eq]

end Studio

structure Orbit (P : ℝ) (w : Medium I) (c : ParaCfg 3) (s : ℝ) (x : Data I)
    (y : TV (Bool × I)) : Prop where
  eqn : Eqn P (negAdj (sys w c s)) y 0
  term : y P = encode w s x
  init : y 0 = encode w s (adj (lap P w c) x)
  recov : decode w s (y P) = x

omit [DecidableEq I] [SignStaticAPI] [SignAPI] [QuantAPI] [EgAPI] in
lemma Orbit.jump {s : ℝ} {x y} (h : Orbit P w c s x y) (z : ℂ) :
    y 0 - starRingEnd ℂ z • y P =
      -encode w s (defect (lap P w c) z x) := by
  rw [h.init,h.term, defect, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_sub, map_smul, neg_sub]

lemma Studio.orbit (h : Studio P w c)
    (s r : ℝ) {x} (hx : Fits (D (s-r)) x) :
    ∃ y, Orbit P w c s x y ∧ Reg P r y := by
  obtain ⟨y,hr,he,hp⟩ := eqn_terminal (h.room.mirror_flat s).regular
    ((h.born s r).1.ap hx)
  exact ⟨y,⟨he,hp,h.dual_seam s r hx hr he hp,hp ▸ h.recover s hx⟩,hr⟩

lemma Room.weak_orbit {w : Hy (Medium I)} (h : Room P w c)
    (s : ℝ) {x : Hy (Data I)} (hh : Ev (Fits (D (s-2)) x))
    (hb : Big (D s) x) (hl : Tiny (D (s+1)) x)
    {z : Hy ℂ} (hd : Tiny (D s) (defect (lap P w c) z x)) :
    ∃ y : Hy (TV (Bool × I)), Ev (Orbit P w c s x y) ∧ Ev (Reg P 2 y) ∧
      (∀ t : Hy ℝ, Ev (t ∈ Slab P) → WeakSeq .base 0 (y t)) ∧
      Tiny (vsob 0) (y 0 - starRingEnd ℂ z • y P) := by
  obtain ⟨y,hy⟩ := ev_exists.mp (show Ev (∃ y, Orbit P w c s x y ∧ Reg P 2 y) from
    filter_all _ => (¡h.studios).orbit s 2 (¡hh))
  have e := h.encode_O s 0
  have el := h.encode_O s (-1)
  rw [sub_zero] at e
  rw [sub_neg_eq_add] at el
  refine ⟨y, hy.left, hy.right, fun t ht => ?_,
    (e.tiny hd).neg.congr (filter_all _ => ((¡hy).1.jump z).symm)⟩
  have he := hy.mono fun hz => hz.1.eqn
  have hm := h.mirror_flat s
  exact QuantTestAPI.weakSeq_of_lower
    (hm.terminal (hy.mono fun hz => hz.2.mono (by rarith)) he
      ((e.ap₁ hb).congr (filter_all _ => (¡hy).1.term.symm)) ht)
    (hm.terminal (hy.mono fun hz => hz.2.mono (by rarith)) he
      ((el.tiny hl).congr (filter_all _ => (¡hy).1.term.symm)) ht)

end

/-! ## Blocks in duality -/

variable {I J K : Type} {P : ℝ}

section

lemma binj_unit (k : K) (x : I × J) : binj k (unit x) = unit (x.1,k,x.2) := by
  classical
  rcases x with ⟨i,j⟩
  funext ⟨i',k',j'⟩
  rw [binj_apply]
  by_cases h : k' = k <;> simp [unit_apply, h]

lemma adj_inj {k : K} {w : Wt (I × J)} {z : Wt (I × K × J)}
    (h : Maps w z (binj k)) {y} (hy : Fits z⁻¹ y) :
    adj (binj k) y = bpr k y := by
  funext i
  rw [← pair_unit_left (adj _ _), h.pair_adj ((FinSupp.unit _).fits _) hy,
    binj_unit, pair_unit_left, bpr_apply]

lemma pair_binj {k : K} {w : Wt (I × J)} {z : Wt (I × K × J)}
    (h : Maps w z (binj k)) {x y} (hx : Fits w x) (hy : Fits z⁻¹ y) :
    pair (binj k x) y = pair x (bpr k y) :=
  adj_inj h hy ▸ (h.pair_adj hx hy).symm

lemma adj_sub {w : Wt I} {z : Wt J} {A B} (ha : Maps w z A) (hb : Maps w z B)
    {y} (hy : Fits z⁻¹ y) :
    adj (A-B) y = adj A y - adj B y := by
  funext i
  have hi := (FinSupp.unit i).fits w
  rw [← pair_unit_left (adj _ _), (ha.sub hb).pair_adj hi hy,
    LinearMap.sub_apply, pair_sub_left, ← ha.pair_adj hi hy, ← hb.pair_adj hi hy,
    pair_unit_left, pair_unit_left]
  rfl

lemma maps_col (k : K) (r : ℝ) :
    Maps (vsob r) (vsob r) (binj k : Op3 I (K × I)) :=
  (bd_binj (sob r) _).maps

lemma maps_row (k : K) (r : ℝ) :
    Maps (vsob r) (vsob r) (bpr k : Op3 (K × I) I) :=
  (bd_bpr (sob r) _).maps

lemma adj_col (k : K) {r s : ℝ} {a : Op3 (K × I) (K × I)} {b : Op3 I I}
    (ha : Maps (vsob r) (vsob s) a) (hb : Maps (vsob r) (vsob s) b)
    {y} (hy : Fits (vsob s)⁻¹ y) :
    adj (a ∘ₗ binj k - binj k ∘ₗ b) y = bpr k (adj a y) - adj b (bpr k y) := by
  rw [adj_sub (ha.comp (maps_col ..)) ((maps_col ..).comp hb) hy,
    ha.adj_comp (maps_col ..) hy, (maps_col ..).adj_comp hb hy,
    adj_inj (maps_col ..) (ha.adj.ap hy), adj_inj (maps_col ..) hy]

end

section

variable {a b : Fam I J} {d : ℝ}

lemma Family.add (ha : Family P d a) (hb : Family P d b) : Family P d (a+b) :=
  ⟨ha.cont.add hb.cont, fun l => (ha.orders l).add (hb.orders l)⟩

lemma Family.sub (ha : Family P d a) (hb : Family P d b) : Family P d (a-b) :=
  ⟨ha.cont.sub hb.cont, fun l => (ha.orders l).sub (hb.orders l)⟩

lemma Family.neg_adj (ha : Family P d a) :
    Family P d (fun t => -adj (a t)) := by
  refine ⟨(cont_adj ha.cont).neg, fun r => ?_⟩
  obtain ⟨c,hc⟩ := ha.orders (-(r-d))
  rw [show -(r-d)-d = -r by ring, vsob_neg, vsob_neg] at hc
  exact ⟨c,fun t ht => by simpa using (hc t ht).adj.neg⟩

lemma Family.binj (k : K) : Family P 0 (fun _ => (binj k : Op3 I (K×I))) := by
  refine ⟨.const _, fun l => ?_⟩
  rw [sub_zero]
  obtain ⟨c,hc⟩ := maps_col (I := I) k l
  exact ⟨c,fun _ _ => hc⟩

lemma Family.bpr (k : K) : Family P 0 (fun _ => (bpr k : Op3 (K×I) I)) := by
  refine ⟨.const _, fun l => ?_⟩
  rw [sub_zero]
  obtain ⟨c,hc⟩ := maps_row (I := I) k l
  exact ⟨c,fun _ _ => hc⟩

lemma cont_block (k l : K) {g : Fam (K×I) (K×J)}
    (h : EntryContinuousOn (Slab P) g) :
    EntryContinuousOn (Slab P) (fun t => bentry (g t) l k) := by
  intro ⟨j,y⟩ ⟨i,x⟩
  simp only [mat_bentry]
  exact h _ _

end

/-! ## Reading a single sign -/

section
variable [SignChoice] [Fintype I]

def part (y : TV (Bool × I)) (σ : Bool) : TV I :=
  fun t => bpr σ (y t)

def principal (w : Medium I) (s : ℝ) (σ : Bool) : Fam I I :=
  fun t => bentry (sty w s t) σ σ

def leak (w : Medium I) (c : ParaCfg 3) (s : ℝ) (σ : Bool) : Fam I (Bool × I) :=
  fun t => sys w c s t ∘ₗ binj σ - binj σ ∘ₗ principal w s σ t

namespace Studio

variable [DecidableEq I] [SignStaticAPI] [SignAPI] [QuantAPI]
variable {w : Medium I} {c : ParaCfg 3} (h : Studio P w c)
include h

lemma off (s : ℝ) {σ τ : Bool} (hne : τ ≠ σ) :
    Family P (-10) (fun t => bentry (sty w s t) τ σ) :=
  ⟨cont_block _ _ (h.sty_cont s), orders_of_uniform fun _ ht =>
    by convert ((h.room.sty_deep s ht).off hne).ord using 1; norm_num⟩

lemma loss (s : ℝ) : Family P (-10) (sys w c s - sty w s) :=
  ⟨(h.sys_cont s).sub (h.sty_cont s), orders_of_uniform fun _ ht => h.room.diff s ht⟩

lemma leakage (s : ℝ) (σ : Bool) : Family P (-10) (leak w c s σ) := by
  have he (u : Data I) : binj σ (bpr σ u) + binj (!σ) (bpr (!σ) u) = u := by
    have e := sum_binj_bpr u
    rw [Fintype.sum_bool] at e
    cases σ
    · rw [add_comm]; exact e
    · exact e
  have hd : leak w c s σ = compose (sys w c s - sty w s) (fun _ => binj σ) +
      compose (fun _ => binj (!σ)) (fun t => bentry (sty w s t) (!σ) σ) := by
    funext t
    refine LinearMap.ext fun x => ?_
    let u := sty w s t (binj σ x)
    change sys w c s t _ - binj σ (bpr σ u) =
      sys w c s t _ - u + binj (!σ) (bpr (!σ) u)
    rw [← sub_eq_iff_eq_add, sub_sub, he]
  rw [hd]
  exact (((h.loss s).comp (.binj _)).mono (by rarith)).add
    (((Family.binj _).comp (h.off s (by cases σ <;> decide))).mono (by rarith))

lemma principal_family (s : ℝ) (σ : Bool) : Family P 1 (principal w s σ) :=
  ⟨cont_block _ _ (h.sty_cont s), orders_of_uniform fun _ ht =>
    (((h.room.sty_deep s ht).multi (by decide)).single σ).ord⟩

lemma branch {s r : ℝ} {y : TV (Bool × I)} (hr : Reg P r y)
    (hy : Eqn P (negAdj (sys w c s)) y 0) (σ : Bool) :
    Reg P r (part y σ) ∧ ∃ f, Reg P (r+10) f ∧
      Eqn P (negAdj (principal w s σ)) (part y σ) f := by
  refine ⟨((Family.bpr σ).apply hr).mono (by rarith),
    _, ((h.leakage s σ).neg_adj.apply hr).mono (by rarith), ?_⟩
  intro i t ht
  have he := adj_col σ ((h.sys_orders s (1-r)).maps ht)
    (((h.principal_family s σ).orders _).maps ht) (y := y t)
    (by rw [← vsob_neg, show - (1-r-1)=r by ring]; exact hr.fits ht)
  rw [Pi.add_apply, instant_apply, instant_apply, LinearMap.neg_apply, leak,
    he, negAdj, part, LinearMap.neg_apply, neg_sub, neg_add_eq_sub]
  convert hy (i.1,σ,i.2) t ht using 1
  · funext s; rw [part, bpr_apply]
  · rw [sub_right_comm, sub_self, zero_sub, add_zero, instant_apply, negAdj,
      LinearMap.neg_apply, Pi.neg_apply, bpr_apply]
    rfl

lemma dual_gen [EgAPI] (s : ℝ) (σ : Bool) {t : Hy ℝ} (ht : Ev (t ∈ Slab P)) :
    SingleGen .base (ham w σ t) (fun z => -(rate w s σ t z)ᴴ)
      (negAdj (principal w s σ) t) true :=
  (((h.room.sty_deep s ht).multi (by decide)).single σ).dual

omit [QuantAPI] in
lemma branch_jump {s k : ℝ} {y : TV (Bool × I)} {x : Data I} {z : ℂ}
    (hy : Orbit P w c s x y) (hd : Fits (D k) (defect (lap P w c) z x)) (σ : Bool) :
    Fits (vsob (s-k)) (part y σ 0 - starRingEnd ℂ z • part y σ P) := by
  rw [part, part, ← map_smul, ← map_sub, hy.jump]
  exact (maps_row ..).ap (((h.born s (s-k)).1.ap
    (by rw [sub_sub_cancel]; exact hd)).neg)

end Studio

end

section

lemma maps_launch (v : Bool) (s : ℝ) :
    Maps (vsob (signLevel s v)) (waveWt s) (binj v : Op3 I (Bool × I)) := by
  cases v
  · exact (bd_wave_binj_false s).maps
  · exact (bd_wave_binj_true s).maps

lemma maps_extract (v : Bool) (s : ℝ) :
    Maps (waveWt s) (vsob (signLevel s v)) (bpr v : Op3 (Bool × I) I) := by
  cases v
  · exact (bd_wave_bpr_false s).maps
  · exact (bd_wave_bpr_true s).maps

lemma pair_split {w : Wt (I × Bool × J)} {z : Bool → Wt (I × J)}
    (hp : ∀ v, Maps w (z v) (bpr v)) (hi : ∀ v, Maps (z v) w (binj v))
    {x y} (hx : Fits w x) (hy : Fits w⁻¹ y) :
    pair x y = ∑ v, pair (bpr v x) (bpr v y) := by
  conv_lhs => rw [← sum_binj_bpr x]
  rw [pair_sum_left]
  exact Finset.sum_congr rfl fun v _ => pair_binj (hi v) ((hp v).ap hx) hy

lemma fits_term {s : ℝ} {x : Data I} (hx : Fits (D s) x) (v : Bool) :
    Fits (vsob (-signLevel s v)) (bpr v x) := by
  rw [vsob_neg, ← adj_inj (maps_launch v s) hx]
  exact (maps_launch v s).adj.ap hx

lemma fits_dual {s : ℝ} {x : Data I} (h : ∀ v, Fits (vsob (-signLevel s v)) (bpr v x)) :
    Fits (D s) x := by
  simp only [vsob_neg] at h
  suffices e : x = ∑ v : Bool, adj (bpr v) (bpr v x) from
    e ▸ Fits.sum (fun v _ => (maps_extract v s).adj.ap (h v))
  funext ⟨i,v,j⟩
  rw [← pair_unit_left (∑ _ : Bool, _), ← binj_unit v (i,j), pair_sum_right]
  have ht := (maps_launch v s).ap ((FinSupp.unit (i,j)).fits _)
  rw [Finset.sum_eq_single v]
  · rw [(maps_extract v s).pair_adj ht (h v), bpr_binj_self, pair_unit_left, bpr_apply]
  · intro w _ hne; rw [(maps_extract w s).pair_adj ht (h w), bpr_binj_ne hne, pair_zero_left]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

def twice (m : Op3 I I) : DataOp I := bdiag fun _ => m

lemma maps_twice {m : Op3 I I} (hm : Stable m) (r : ℝ) :
    Maps (waveWt r) (waveWt r) (twice m) := by
  have e : twice m = ∑ v, binj v ∘ₗ m ∘ₗ bpr v := by
    refine LinearMap.ext fun x => ?_
    conv_lhs => rw [← sum_binj_bpr (twice m x)]
    rw [LinearMap.sum_apply]
    rfl
  rw [e]
  exact Maps.sum fun v _ => (maps_launch v r).comp ((hm _).comp (maps_extract v r))

lemma adj_row {r s : ℝ} {a : DataOp I} (ha : Maps (waveWt s) (vsob r) a)
    {y} (hy : Fits (vsob r)⁻¹ y) (v : Bool) :
    bpr v (adj a y) = ∑ σ, adj (bentry a σ v) (bpr σ y) := by
  funext i
  have hi := (FinSupp.unit i).fits (vsob (signLevel s v))
  have hv := maps_launch v s (I := I)
  rw [← pair_unit_left (bpr _ _), ← pair_unit_left (∑ _ : Bool, _),
    ← pair_binj hv hi (ha.adj.ap hy), ha.pair_adj (hv.ap hi) hy,
    pair_split (fun σ => maps_row σ r) (fun σ => maps_col σ r) (ha.ap (hv.ap hi)) hy,
    pair_sum_right]
  exact Finset.sum_congr rfl fun σ _ =>
    (((maps_row σ r).comp (ha.comp hv)).pair_adj hi (by
      rw [← adj_inj (maps_col σ r) hy]; exact (maps_col σ r).adj.ap hy)).symm

end

lemma ps_maps [Fintype I] [Fintype J] [QuantAPI]
    {d} {a : Op3 I J} (ha : Ps .base d a) (r : ℝ) :
    Maps (vsob r) (vsob (r-d)) a := by
  obtain ⟨_, _, h⟩ := ha.ord (r-d)
  rw [sub_add_cancel] at h
  exact ev_const.mp (h.mono fun hh => hh.maps)

/-! ## Conjugated masks -/

section

def Paint [Fintype I] [DecidableEq I] (χ : V 3 → ℝ) (m : Hy (Op3 I I)) : Prop :=
  Quant .base 0 (99/100) (fun z => (χ z.1 : ℂ) • 1) m true

def patch [Fintype I] [SignChoice] (w : Medium I) (s : ℝ) (m : Op3 I I) : DataOp I :=
  adj ((fr w s 0).D ∘ₗ twice m ∘ₗ (fr w s 0).E)

variable [Fintype I] [DecidableEq I] [QuantAPI] {χ : V 3 → ℝ}

lemma Paint.adjoint {m : Hy (Op3 I I)} (hm : Paint χ m) :
    Paint χ (adj m) := by
  unfold Paint at *
  simpa using hm.adj

lemma Paint.ps {m : Hy (Op3 I I)} (hm : Paint χ m) : Ps .base 0 m :=
  Quant.ps hm

lemma Paint.stable {m : Op3 I I} (hm : Paint χ m) : Stable m :=
  fun r => by simpa only [sub_zero] using ps_maps hm.ps r

variable [SignChoice] [SignStaticAPI] [SignAPI] {m : Op3 I I} {c : ParaCfg 3}

lemma Room.patch_paint {w : Hy (Medium I)} (h : Room P w c)
    (hm : Paint χ m) (s : ℝ) : Paint χ (patch w s m) := by
  have hf := (h.seam_model s).toGoodFrame
  have hu := hf.mask hf (.of_forall rfl) hm
  have e : sdiag (fun _ : Bool => fun z : PS 3 => (χ z.1 : ℂ) • (1 : Matrix I I ℂ)) =
      fun z => (χ z.1 : ℂ) • 1 := by
    funext z
    ext ⟨v,i⟩ ⟨u,j⟩
    by_cases hv : v=u <;> simp [sdiag, mdiag, mbuild, hv, Matrix.one_apply]
  rw [e] at hu
  exact Paint.adjoint hu

lemma Studio.patch_term {w : Medium I} (h : Studio P w c) (hm : Paint χ m)
    {s r : ℝ} {x y} (hy : Orbit P w c s x y) (hr : Fits (vsob r) (y P)) :
    patch w s m (y P) = encode w s (adj (twice m) x) := by
  have ht : (0:ℝ) ∈ Slab P := left_mem_Icc.mpr h.pos.le
  have hf := h.levels s (-r)
  have hd := hf.change.maps ht
  have he := hf.inv.maps ht
  have hu := maps_twice hm.stable (-r+s)
  have hb : Fits (vsob (-r))⁻¹ (y P) := by rwa [vsob_neg, inv_inv]
  rw [patch, hd.adj_comp (hu.comp he) hb, hu.adj_comp he (hd.adj.ap hb), ← hy.recov]
  rfl

omit [QuantAPI] in
lemma Studio.read_row {w : Medium I} (h : Studio P w c)
    {s r : ℝ} {x y} (hy : Orbit P w c s x y) (hr : Fits (vsob r) (y P)) (v : Bool) :
    bpr v x = ∑ σ, adj (bentry (fr w s 0).D σ v) (part y σ P) := by
  rw [← hy.recov]
  exact adj_row ((h.levels s (-r)).change.maps (left_mem_Icc.mpr h.pos.le))
    (by rwa [vsob_neg, inv_inv]) v

lemma Room.patch_tiny {w : Hy (Medium I)} (h : Room P w c)
    (hm : Paint χ m) {s : ℝ} {x : Hy (Data I)} {y : Hy (TV (Bool × I))}
    (hy : Ev (Orbit P w c s x y)) (hr : Ev (Fits (vsob 0) (y P)))
    (hd : Tiny (D s) (adj (twice m) x)) :
    Tiny (vsob 0) (patch w s m (y P)) := by
  have hb := h.encode_O s 0
  rw [sub_zero] at hb
  exact (hb.tiny hd).congr (filter_all _ => ((¡h.studios).patch_term hm (¡hy) (¡hr)).symm)

end

/-- Exterior seam masks parameterized by an arbitrary family. -/
def Covered [Fintype I] [DecidableEq I] (cloth : (V 3 → ℝ) → Prop) (x : Data I) : Prop :=
  ∀ χ, cloth χ → ∃ m : Op3 I I, Paint χ m ∧ adj (twice m) x = 0

/-- Exterior regularity at a seam: after applying any rectangular Psi
operator, sufficiently many powers of any exterior mask make the output
arbitrarily regular. Threshold independent of the particular mask.
This formulation survives taking the conormal derivatives. -/
structure Safe [Fintype I] (cloth : (V 3 → ℝ) → Prop) (x : FSeq 3 I) : Prop where
  gains : ∀ {J : Type} [Fintype J] [DecidableEq J]
    (a : Op3 I J) (d : ℝ), Ps .base d a → ∀ r : ℝ,
      ∃ n : ℕ, ∀ χ, cloth χ → ∀ m : Op3 J J, Paint χ m →
        Fits (vsob r) ((m^n) (a x))

section

variable [Fintype I] [QuantAPI] {cloth : (V 3 → ℝ) → Prop}

lemma Safe.apply [Fintype J] {x : FSeq 3 I} (hx : Safe cloth x)
    {a : Op3 I J} {d : ℝ} (ha : Ps .base d a) : Safe cloth (a x) :=
  ⟨fun b _ hb => hx.gains (b ∘ₗ a) _ (hb.comp ha)⟩

lemma Safe.exterior [DecidableEq I] {x : FSeq 3 I} (hx : Safe cloth x) (r : ℝ) :
    ∃ n : ℕ, ∀ χ, cloth χ → ∀ m : Op3 I I, Paint χ m → Fits (vsob r) ((m^n) x) :=
  hx.gains _ _ Ps.id r

lemma safe_of_kill [DecidableEq I] {x : FSeq 3 I} {l : ℝ} (hx : Fits (vsob l) x)
    (hk : ∀ χ, cloth χ → ∃ m : Op3 I I, Paint χ m ∧ m x = 0) :
    Safe cloth x := by
  constructor
  intro J _ _ a d ha r
  obtain ⟨n,hn⟩ := exists_nat_gt ((r-l+d)/(99/100))
  refine ⟨n,fun χ hχ m hm => ?_⟩
  obtain ⟨k,hq,he⟩ := hk χ hχ
  induction n generalizing a d with
  | zero =>
    rw [pow_zero]
    exact ((ps_maps ha l).ap hx).vmono (by rw [Nat.cast_zero] at hn; rarith [hn])
  | succ n ih =>
    have hc := ha.comm (a := fun z => χ z.1) hm hq
    rw [Nat.cast_succ] at hn
    have hr := ih _ _ hc (by rarith [hn])
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, he, map_zero,
      sub_zero] at hr
    rw [pow_succ]
    exact hr

variable [DecidableEq I] [SignChoice] [SignStaticAPI] [SignAPI]
  {w : Medium I} {c : ParaCfg 3} {s r : ℝ} {x : Data I} {y : TV (Bool × I)}

lemma Studio.orbit_safe (h : Studio P w c)
    (hy : Orbit P w c s x y) (hr : Reg P r y) (hk : Covered cloth x) :
    Safe cloth (y P) := by
  have hp := hr.fits (right_mem_Icc.mpr h.pos.le)
  apply safe_of_kill hp
  intro χ hχ
  obtain ⟨m,hm,he⟩ := hk χ hχ
  exact ⟨_, h.room.patch_paint hm s, by rw [h.patch_term hm hy hp, he, map_zero]⟩

structure MonoWave (P : ℝ) (w : Medium I) (s : ℝ) (σ : Bool)
    (cloth : (V 3 → ℝ) → Prop) (z : ℂ) (y : TV I) : Prop where
  reg : Reg P (12/100) y
  force : ∃ f, Reg P 8 f ∧ Eqn P (negAdj (principal w s σ)) y f
  jump : Fits (vsob 8) (y P - z • y 0)
  safe : Safe cloth (y P)

lemma Studio.one (h : Studio P w c)
    (hy : Orbit P w c s x y) (hr : Reg P (12/100) y)
    {z : ℂ} (hz : ‖z‖ = 1) {k : ℝ} (hk : k ≤ s - 8)
    (hd : Fits (D k) (defect (lap P w c) z x))
    (hc : Covered cloth x) (σ : Bool) :
    MonoWave P w s σ cloth z (part y σ) := by
  obtain ⟨hu,f,hf,he⟩ := h.branch hr hy.eqn σ
  refine ⟨hu,⟨f,hf.mono (by rarith),he⟩,?_,?_⟩
  · have heq : z * starRingEnd ℂ z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
    have hj := ((h.branch_jump hy hd σ).smul z).neg
    rw [smul_sub, smul_smul, heq, one_smul, neg_sub] at hj
    exact hj.vmono (by rarith [hk])
  · exact (h.orbit_safe hy hr hc).apply (q_bpr σ (q := 0)).ps

end

/-! ## Ward reduction to smooth tests -/

lemma Ward.of_unit {s : ℝ} {T X : Hy (DataOp I)}
    (h : ∀ x : Hy (Data I), Big (D s) x → Tiny (D (s+1)) x →
      Tiny (D s) (T x) → Tiny (D s) (X x) → Tiny (D s) x) : Ward s T X := by
  intro R x hb hl ht hx
  have hsmall : R⁻¹ * R ≲ 1 :=
    ⟨1,zero_lt_one, filter_all _ => by by_cases hz : R = 0 <;> simp [hz]⟩
  have hle : R⁻¹ ≲[Budget.base] R⁻¹ := .refl _
  have hy := h (R⁻¹ • x) ((hb.rsmul hle).trans_base hsmall)
    ((hl.rsmul hle).trans_base hsmall)
    (((ht.rsmul hle).trans_base hsmall).congr (filter_all _ => (T.map_smul_of_tower _ _).symm))
    (((hx.rsmul hle).trans_base hsmall).congr (filter_all _ => (X.map_smul_of_tower _ _).symm))
  have hk := hy.rsmul (.refl R)
  simp only [mul_one] at hk
  obtain ⟨_,_,_,he⟩ := hb.out
  exact hk.congr (filter_all _ => by
    have e : Ball .. := ¡he
    by_cases h0 : R = 0
    · rw [h0, abs_zero, mul_zero] at e
      rw [h0, zero_smul, e.eq_zero]
    · rw [smul_smul, mul_inv_cancel₀ h0, one_smul])

lemma approx_pair {w : Wt I} {x : Arr I} (hx : Fits w x) {T X : Op I I}
    (ht : Maps w w T) (hk : Maps w w X) {d : ℝ} (hd : 0 < d) :
    ∃ y : Arr I, FinSupp y ∧ Ball w (x-y) d ∧ Ball w (T x-T y) d ∧ Ball w (X x-X y) d := by
  obtain ⟨a,ha⟩ := ht; obtain ⟨b,hb⟩ := hk
  have hp : 0 < max 1 (max a b) := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨t,h⟩ := hx.tail (div_pos hd hp)
  refine ⟨_, FinSupp.proj_finset t x, ?_⟩
  rw [← map_sub, ← map_sub, sub_eq_iff_eq_add'.mpr (projOp_add_compl t x).symm]
  have hle : ∀ c, c ≤ max 1 (max a b) → c * (d / max 1 (max a b)) ≤ d :=
    fun _ hc => (mul_le_mul_of_nonneg_right hc (div_pos hd hp).le).trans
      (mul_div_cancel₀ _ hp.ne').le
  exact ⟨h.mono (by simpa using hle _ (le_max_left ..)),
    (ha.ap h).mono (hle _ (le_max_of_le_right (le_max_left ..))),
    (hb.ap h).mono (hle _ (le_max_of_le_right (le_max_right ..)))⟩

lemma Ward.of_fin {s : ℝ} {T X : Hy (DataOp I)}
    (ht : Ev (Maps (D s) (D s) T)) (hx : Ev (Maps (D s) (D s) X))
    (h : ∀ x : Hy (Data I), Ev (FinSupp x) → Big (D s) x → Tiny (D (s+1)) x →
      Tiny (D s) (T x) → Tiny (D s) (X x) → Tiny (D s) x) : Ward s T X := by
  apply Ward.of_unit
  intro x hb hl hT hX
  obtain ⟨d,hd,hp,_⟩ := hl.out
  have hex : Ev (∃ y : Data I, FinSupp y ∧ Ball (D s) (x-y) d ∧
      Ball (D s) (T x-T y) d ∧ Ball (D s) (X x-X y) d) :=
    filter_all _ => approx_pair (¡hb.fits) (¡ht) (¡hx) (¡hp)
  obtain ⟨y,hy⟩ := ev_exists.mp hex
  have ha : Tiny (D s) (x-y) := ⟨_,hy.right.left,hd⟩
  have hla : Tiny (D (s+1)) (x-y) :=
    ⟨_, hy.mono fun hh => hh.2.1.wmono (D_anti (by rarith)), hd⟩
  have hy' := h y hy.left ((hb.sub ha.bound).congr (.of_forall (sub_sub_cancel ..)))
    ((hl.sub hla).congr (.of_forall (sub_sub_cancel ..)))
    ((hT.sub (y := T x-T y) ⟨_,hy.right.right.left,hd⟩).congr (.of_forall (sub_sub_cancel ..)))
    ((hX.sub (y := X x-X y) ⟨_,hy.right.right.right,hd⟩).congr (.of_forall (sub_sub_cancel ..)))
  exact (ha.add hy').congr (.of_forall (sub_add_cancel ..))

section
variable [Fintype I]

/-- Entering the rough contradiction argument: a weakly null family
of trajectories, tiny jump up to a twist and tiny terminal exterior. -/
structure Challenge (P : ℝ) (g : Hy (Fam I I)) (z : Hy ℂ) (m : Hy (Op3 I I))
    (y : Hy (TV I)) : Prop where
  eqn : Ev (Eqn P g y 0)
  reg : Ev (Reg P 2 y)
  weak {t : Hy ℝ} (ht : Ev (t ∈ Slab P)) : WeakSeq .base 0 (y t)
  jump : Tiny (vsob 0) (y 0 - starRingEnd ℂ z • y P)
  ext : Tiny (vsob 0) (m (y P))

variable [DecidableEq I] [SignChoice] [SignStaticAPI] [SignAPI]
variable [QuantAPI] [EgAPI]

lemma Room.ward {w : Hy (Medium I)} {c : ParaCfg 3} (h : Room P w c)
    (s : ℝ) {χ} {m : Op3 I I} (hm : Paint χ m) {z : Hy ℂ}
    (hc : ∀ y : Hy (TV (Bool × I)),
       Challenge P (negAdj (sys w c s)) z (patch w s m) y → Tiny (vsob 0) (y P)) :
    Ward s (defect (lap P w c) z) (adj (twice m)) := by
  apply Ward.of_fin (filter_all _ => maps_defect ((¡h.studios).lap_maps _) _)
    (.of_forall (maps_twice hm.stable s).adj)
  intro x hf hb hl hd hx
  obtain ⟨y,hy,hr,hw,hj⟩ := h.weak_orbit s (hf.mono (·.fits _)) hb hl hd
  have hp := (hw _ (.of_forall (right_mem_Icc.mpr h.pos.le))).bound.fits
  have ht := hc y ⟨hy.mono (·.eqn), hr, fun ht => hw _ ht, hj, h.patch_tiny hm hy hp hx⟩
  have hd := h.decode_O s 0
  rw [sub_zero] at hd
  exact (hd.tiny ht).congr (hy.mono (·.recov))

end

/-! ## Energy certificate -/

/-- Real pairing against a test operator. -/
def see (x : FSeq 3 I) (a : Op3 I I) := (pair x (a x)).re

lemma energy_deriv {g a d : Fam I I} {y : TV I}
    (hg : Orders P 1 g) (ha : Orders P 0 a) (hd : Orders P 0 d)
    (he : EntryDerivOn (Slab P) a d)
    (hy : Eqn P g y 0) (hr : Reg P 2 y)
    {t} (ht : t ∈ Slab P) :
    HasDerivWithinAt (fun s => see (y s) (a s))
      (see (y t) (d t + energyFlux (g t) (a t))) (Slab P) t := by
  unfold Eqn at hy
  rw [add_zero] at hy
  have hi := hr.mono (show 0 ≤ (2:ℝ) by norm_num)
  have g' := hg 1
  have a' := ha 0
  have d' := hd 0
  rw [sub_self] at g' a' d'
  have hf := g'.ap (wpg_fitsOn (hr.mono (by rarith)))
  have hf0 := wpg_fitsOn hi
  have hz := he.apply (convex_Icc ..) a' d' hy hf0 hf
  have hv : (vsob (I:=I) (n:=3) 0)⁻¹ = vsob 0 := by simp
  have hm := (a'.maps ht).ap (hi.fits ht)
  have hp := hy.pair (convex_Icc ..) hz (w := vsob 0) (hv.symm ▸ hf)
    ((d'.ap hf0).add (a'.ap hf)) ht (hv.symm ▸ hi.fits ht) hm
  rw [see, energyFlux, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, ← add_assoc, add_comm,
    pair_add_right, (g'.maps ht).pair_adj
      ((hr.mono (by rarith)).fits ht) (hv.symm ▸ hm)]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hp

lemma tiny_end {x r : Hy (ℝ → ℝ)} (hp : 0 < P)
    (hd : Ev (∀ t ∈ Slab P, HasDerivWithinAt x (r t) (Slab P) t))
    (ht : ∀ t : Hy ℝ, Ev (t ∈ Slab P) → r t ≺₀ 1) :
    x P - x 0 ≺₀ 1 := by
  have he : Ev (∃ t ∈ Slab P, x P - x 0 = r t * P) := by
    filter_upwards [hd] with _ h
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope x r hp
      (fun _ ht => (h _ ht).continuousWithinAt)
      (fun _ ht => (h _ (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    rw [sub_zero] at he
    exact ⟨t,Ioo_subset_Icc_self ht, ((eq_div_iff hp.ne').mp he).symm⟩
  obtain ⟨t,h⟩ := ev_exists.mp he
  have hm := (ht t h.left).mul_bound (.const P)
  simp only [mul_one] at hm
  exact Bound.trans_little (Bound.of_abs_le (h.mono fun hh => by rw [hh.2])) hm

lemma pair_tiny {x y : Hy (FSeq 3 I)} (hx : Big (vsob 0) x) (hy : Tiny (vsob 0) y) :
    (pair x y).re ≺₀ 1 := by
  obtain ⟨_,ha,hc⟩ := hx
  obtain ⟨_,hb,hd⟩ := hy
  have hm := (Budget.bound_base.mp hc).mul_little (Budget.little_base.mp hd)
  simp only [mul_one] at hm
  refine Bound.trans_little (Bound.of_abs_le ?_) hm
  exact filter_all _ => (Complex.abs_re_le_norm _).trans
    ((Ball.pair_le (by simpa only [vsob_zero, inv_one] using! (¡ha)) (¡hb)).trans
      (le_abs_self _))

lemma see_twist (x : FSeq 3 I) (a : Op3 I I) {z : ℂ} (hz : ‖z‖ = 1) :
    see (z • x) a = see x a := by
  unfold see
  rw [map_smul, pair_smul_right, pair_smul_left, ← mul_assoc,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  simp

lemma see_diff {x y : Hy (FSeq 3 I)} (hx : Big (vsob 0) x)
    (hd : Tiny (vsob 0) (x-y))
    {a : Hy (Op3 I I)} (ha : OrdOp .base 0 a) :
    see x a - see y a ≺₀ 1 := by
  obtain ⟨C,hc,he⟩ := ha 0
  rw [zero_add] at he
  have hg : OBig (vsob 0) (vsob 0) a := ⟨_,he,hc⟩
  have hy := (hx.sub hd.bound).congr (.of_forall (sub_sub_cancel ..))
  have hm := (pair_tiny hx (hg.tiny hd)).add (pair_tiny (hg.ap₁ hy) hd)
  refine Bound.trans_little (Bound.of_abs_le ?_) hm
  refine .of_forall ?_
  intro
  rw [← conj_pair (x-y) (a y), Complex.conj_re, pair_sub_left,
    map_sub, pair_sub_right, Complex.sub_re, Complex.sub_re, sub_add_sub_cancel]
  exact le_rfl

lemma tiny_of_diag {x : Hy (FSeq 3 I)} (hx : Big (vsob 0) x)
    (hd : (pair x x).re ≺₀ 1) : Tiny (vsob 0) x := by
  refine RBall.iff.mpr ⟨hx.fits, Budget.little_base.mpr (fun {c} hc => ?_)⟩
  filter_upwards [hd (sq_pos_of_pos hc),hx.fits] with _ hb hx'
  rw [vsob_zero] at hx' ⊢
  rw [hx'.pair_self, Complex.ofReal_re, abs_of_nonneg (sq_nonneg _), abs_one, mul_one] at hb
  rw [abs_of_nonneg (wnorm_nonneg ..), abs_one, mul_one]
  exact le_of_sq_le_sq hb hc.le

variable [Fintype I] [DecidableEq I]

/-- Escape observable certificate. A is fixed (not medium-dependent).
Flux-operator symbol is small wherever high frequency; we need neither small
derivatives of it nor a high-frequency cutoff on the solution. -/
structure GaugeTest (P : ℝ) (χ : V 3 → ℝ) (g : Hy (Fam I I))
    (a : ℝ → MSym 3 I I) (A D : Fam I I) (c : ℝ) : Prop where
  deriv : EntryDerivOn (Slab P) A D
  order : Orders P 0 D
  quant : Q P 0 (99/100) a A
  flux {t : Hy ℝ} (ht : Ev (t ∈ Slab P)) :
    ∃ b : Hy (MSym 3 I I),
      Quant .base 0 (98/100) b (D t + energyFlux (g t) (A t)) ∧
      ∀ ζ : Hy (PS 3), 1 ≺ brk ζ.2 → ‖b ζ‖ ≺₀ 1
  escape (ζ : PS 3) (hne : ζ.2 ≠ 0) (v : I → ℂ) :
    (star v ⬝ᵥ ((1 - (a 0 ζ - a P ζ + (c:ℂ) • (χ ζ.1 : ℂ) • 1)) *ᵥ v)).re ≤ 0

namespace GaugeTest
variable [QuantAPI] {χ : V 3 → ℝ} {g : Hy (Fam I I)} {a : ℝ → MSym 3 I I}
    {A D : Fam I I} {c : ℝ} (h : GaugeTest P χ g a A D c)
include h

lemma tiny_flux {t : Hy ℝ} (ht : Ev (t ∈ Slab P))
    {x : Hy (FSeq 3 I)} (hx : WeakSeq .base 0 x) :
    see x (D t + energyFlux (g t) (A t)) ≺₀ 1 := by
  obtain ⟨b,hb,hk⟩ := h.flux ht
  apply pair_tiny hx.bound
  exact hb.weak_tiny le_rfl hx hx.bound fun ζ hz => by
    simp only [sub_self, Real.rpow_zero]
    exact Budget.strict_base.mpr (little_one_iff.mp (hk ζ (Budget.strict_base.mp hz)))

lemma energy_upper (hp : 0 < P) {m : Hy (Op3 I I)} (hm : Paint χ m)
    {x : Hy (FSeq 3 I)} (hx : WeakSeq .base 0 x) :
    max 0 (see x (LinearMap.id - (A 0 - A P + (c:ℂ) • m))) ≺₀ 1 := by
  have h0 := h.quant.op 0 (.of_forall (left_mem_Icc.mpr hp.le))
  have hP := h.quant.op P (.of_forall (right_mem_Icc.mpr hp.le))
  have he := (Quant.id (g := 99/100)).sub ((h0.sub hP).add
    (Quant.smul hm (z := fun [UIdx] => (c:ℂ)) (Budget.base.of_bound (.const _))))
  apply little_one_iff.mpr
  apply Budget.strict_base.mp
  exact he.weak_upper le_rfl hx hx.bound (by rw [zero_div]; exact hx.bound.fits)
    (fun ζ hz v => by
      have hn : Ev (ζ.2 ≠ 0) := ev_not.mpr fun hb =>
        (Budget.strict_base.mp hz) (Bound.of_abs_le
          (filter_all _ => by rw [¡hb, brk_zero]))
      apply Budget.little_base.mpr
      intro C hc
      filter_upwards [hn] with _ hn
      have hk := h.escape ζ hn v
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      rw [max_eq_left hk, abs_zero]
      exact mul_nonneg hc.le (abs_nonneg _))

lemma eliminates (hp : 0 < P) (hg : Ev (Orders P 1 g)) {z : Hy ℂ} (hz : Ev (‖z‖ = 1))
    {m : Hy (Op3 I I)} (hm : Paint χ m)
    {y : Hy (TV I)} (hy : Challenge P g z m y) : Tiny (vsob 0) (y P) := by
  have hl : Ev (0 ∈ Slab P) := .of_forall (left_mem_Icc.mpr hp.le)
  have h0 := (hy.weak hl).bound
  have hP := hy.weak (.of_forall (right_mem_Icc.mpr hp.le))
  have he : see (y P) (A P) - see (y 0) (A 0) ≺₀ 1 := by
    apply tiny_end (x := fun t => see (y t) (A t))
      (r := fun t => see (y t) (D t + energyFlux (g t) (A t))) hp
    · exact filter_all _ => fun _ ht => energy_deriv (¡hg) h.quant.psi.family.orders h.order
        h.deriv (¡hy.eqn) (¡hy.reg) ht
    · exact fun _ ht => h.tiny_flux ht (hy.weak ht)
  have hj := see_diff h0 hy.jump (h.quant.op _ hl).ord
  have hc := (Bound.const c).mul_little (pair_tiny hP.bound hy.ext)
  rw [mul_one] at hc
  refine tiny_of_diag hP.bound (Bound.trans_little ?_ ((((h.energy_upper hp hm hP).sub
    he).sub hj).add hc))
  apply Bound.of_le
  · filter_upwards [hP.bound.fits] with _ hh
    rw [vsob_zero] at hh
    rw [hh.pair_self, Complex.ofReal_re]
    exact sq_nonneg _
  · filter_upwards [hz] with _ hz
    rw [see_twist _ _ (show ‖starRingEnd ℂ z‖ = 1 by simpa using hz)]
    simp only [see, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.smul_apply, pair_sub_right, pair_add_right, pair_smul_right,
      Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul]
    rw [← sub_le_iff_le_add, le_sub_iff_add_le, le_sub_iff_add_le]
    refine le_max_of_le_right ?_
    exact le_of_eq (by ring)

end GaugeTest

def dualRate (w : Medium I) (s : ℝ) (σ : Bool) (t : ℝ) : MSym 3 I I :=
  fun z => -(rate w s σ t z)ᴴ

/-- One escape observable (both signs). -/
def SignalTest (P : ℝ) (χ : V 3 → ℝ) (w : Hy (Medium I)) (s : ℝ) : Prop :=
  ∃ (c : ℝ) (a d : ℝ → Bool → MSym 3 I I)
    (A D : Fam (Bool × I) (Bool × I)),
    EntryDerivOn (Slab P) A D ∧
    Q P 0 (198/100) (sdiag ∘ a) A ∧ Q P 0 (98/100) (sdiag ∘ d) D ∧
    (∀ t : Hy ℝ, Ev (t ∈ Slab P) → ∀ σ : Bool,
      HighJet .base 1 0 0 2 (a t σ) ∧
      ∀ ζ : Hy (PS 3), 1 ≺ brk ζ.2 →
        ‖d t σ ζ + hamFlux (ham w σ t) (dualRate w s σ t) (a t σ) ζ‖ ≺₀ 1) ∧
    ∀ (ζ : PS 3), ζ.2 ≠ 0 → ∀ σ (v : I → ℂ),
      (star v ⬝ᵥ ((1 - (a 0 σ ζ - a P σ ζ + (c * χ ζ.1) • 1)) *ᵥ v)).re ≤ 0

omit [DecidableEq I] in
lemma tiny_mdiag {a : Hy (Bool → Matrix I I ℂ)} (h : ∀ σ, ‖a σ‖ ≺₀ 1) :
    ‖mdiag a‖ ≺₀ 1 := by
  intro c hc
  have h0 : 0 ≤ c * |1| := by positivity
  filter_upwards [h false hc, h true hc] with _ hf ht
  have hall : ∀ σ, ‖a σ‖ ≤ c * |1| := by
    rintro (_ | _) <;> simp only [abs_norm] at hf ht <;> assumption
  rw [abs_norm, Matrix.norm_le_iff h0]
  intro ⟨p,i⟩ ⟨q,j⟩
  by_cases he : p=q
  · simp only [mdiag, mbuild, Matrix.of_apply, ite_eq_left he]
    exact (Matrix.norm_le_iff h0).mp (hall q) i j
  · simpa [mdiag, mbuild, he] using h0

variable [SignChoice] [SignStaticAPI] [SignAPI] [QuantAPI] [EgAPI]

theorem Room.ward_of_test {w : Hy (Medium I)} {p : ParaCfg 3} (h : Room P w p)
    {s : ℝ} {χ} {m : Op3 I I} (hm : Paint χ m) {z : Hy ℂ} (hz : Ev (‖z‖ = 1))
    (test : SignalTest P χ w s) :
    Ward s (defect (lap P w p) z) (adj (twice m)) := by
  obtain ⟨c,a,d,A,D,hd,hA,hD,hf,he⟩ := test
  suffices htest : GaugeTest P χ (negAdj (sys w p s)) (sdiag ∘ a) A D c from
    h.ward s hm fun _ => htest.eliminates h.pos
      (h.studios.mono fun hs => (hs.sys_orders s).negAdj) hz (h.patch_paint hm s)
  refine ⟨hd, hD.psi.family.orders, hA.gain _, ?_, ?_⟩
  · intro t ht
    have hk := (h.gen s ht).dual.flux (a := a t) (hA.op t ht).lite (fun σ => (hf t ht σ).1)
    refine ⟨_, (hD.op t ht).lite.add_diag hk, fun ζ hζ => tiny_mdiag ?_⟩
    intro σ; exact (hf t ht σ).2 ζ hζ
  · intro ζ hζ v
    have mdiag_sub (u v : Bool → Matrix I I ℂ) : mdiag (u-v) = mdiag u - mdiag v :=
      (eq_sub_iff_add_eq).mpr (by rw [← mdiag_add, sub_add_cancel])
    simp only [Function.comp_apply, sdiag]
    rw [← mdiag_one, ← mdiag_smul, ← mdiag_smul, ← mdiag_sub, ← mdiag_add, ← mdiag_sub,
      mdiag_form, Complex.re_sum]
    apply Finset.sum_nonpos
    intro σ _
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Complex.coe_smul, ← mul_smul]
    exact he ζ hζ σ _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet
