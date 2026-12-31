module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Prism
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.LightLocal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonColors
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPURibbonJac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Full-bright passages

`Bright` certificates for matched sealed pages; sharp through estimates
on the resulting legs. For Ch, Ci, Cj. Used for the marked APIs as
well as on arbitrary connectors.

Given matching pages (`Matched.bright`), ReelAPI gives a local BVP.
Here is why the endpoint aperture suffices in its stability:

* At infinitesimal aims, the endpoints of the solution are known
  up to infinitesimals, in particular their spatial momenta match
  the face stamps.
* This ray floats over the sky and hits the limiting stills, so is
  a single-bridge stint. Any other floating trajectory agreeing
  with it at both ends agrees throughout, by spine interpolation.
* By spill using a unit-scale kick test, we can ensure the needed
  agreement throughout for comparison strings meeting the endpoint
  aperture (perhaps with a smaller fixed aperture and aim patch).

In turn, stability gives sharp passage estimates for a traveler with
fast kicks; normalize longitudinally, read off its aim, and compare.
See `Bright.tuned`. The endpoints may of course be at infinitesimal
time offsets from the nominal cuts.

Marked crossings (`BowAPI`): we can use this result canonically
on the whole circuit, as soon as we have pages for the marks
(`CabinAPI`). Includes a small choice argument for a single
echo-coherent family across all trials.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow Ultra.LocalTactic
  Ultra.LocalTools Ultra.UPar
open Ultra Param Code Set Filter Geometry Bichar Pass
open Hb hiding Phase
open Stab (Venue Bench Stock Station generic Scope factory)
open scoped Topology

local notation "ly" => Budget.level YY

open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## Locality of seals -/

@[local_rule] lemma locPeeler (e : End) :
    local_pred% YY (fun r x a => Peeler r e x a) := by
  local_fields; show_local

@[local_rule] lemma locPeels (e : End) :
    local_pred% YY (fun r x => Peels r e x) := by
  show_local

@[local_rule] lemma locFades : local_pred% YY Fades := by
  local_fields
  simp only [iffJetAt]
  show_local

section
variable [Scale]
@[local_rule] lemma locSpell : local_pred% YY Spell := by
  local_fields; show_local

@[local_rule] lemma locInbound : local_pred% YY Inbound := by
  local_fields; show_local

@[local_rule] lemma locSpellLaw : local_pred% YY SpellLaw := by
  local_fields; show_local

@[local_rule] lemma locSnapshot : local_pred% YY Snapshot := by
  local_fields; show_local

@[local_rule] lemma locFocused : local_pred% YY Focused := by
  show_local

@[local_rule] lemma locBoxLaw : local_pred% YY BoxLaw := by
  local_fields; show_local

end

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone]

@[local_rule] lemma locShows (e : End) : local_pred% YY (Shows e ) := by
  show_local

variable [Scope] [Scale]

@[local_rule] lemma locSmall : local_pred% YY Small := by
  show_local

@[local_rule] lemma locTicket (e : End) :
    local_pred% YY (fun τ n x => Ticket τ n e x) := by
  local_fields; show_local

@[local_rule] lemma locSeal (e : End) : local_pred% YY (Seal e ) := by
  local_fields; show_local

end

/-! ## Endpoint geometry -/

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Tiny at YY. -/
def Dim (x : Hy E) : Prop := Close .fine x 0

namespace Dim
variable {x : Hy E} {y : Hy F} {p : Hy (E × F)} {r a : Hy ℝ}

lemma close (h : Dim x) : Close .fine x 0 := h

lemma norm (h : Dim x) : ‖x‖ ≺[ly] 1 := h.close.zero
lemma of_norm (h : ‖x‖ ≺[ly] 1) : Dim x := .of_zero h

lemma real (h : Dim r) : r ≺[ly] 1 := by
  simpa only [sub_zero] using h.close.real.tiny

lemma of_real (h : r ≺[ly] 1) : Dim r :=
  Close.of_real (by simp only [sub_zero]; exact h)

lemma le (h : Dim x) (s : Std YY a) (p : Ev (0 < a)) : Ev (‖x‖ ≤ a) :=
  (Budget.infinitesimal_level_iff.mp h.norm a s p).mono
    fun e => (le_abs_self _).trans e.le

lemma fst (h : Dim p) : Dim p.1 := h.close.fst
lemma snd (h : Dim p) : Dim p.2 := h.close.snd
lemma pair (h : Dim x) (g : Dim y) : Dim (x, y) := h.close.pair g.close

variable {n : ℕ} {z : Hy (V n)} {w : Hy (V (n+1))}

lemma time (h : Dim w) : Dim (w 0) := h.close.time
lemma sp (h : Dim w) : Dim (sp w) := h.close.sp

lemma tx (h : Dim r) (g : Dim z) : Dim (tx r z) :=
  of_norm (FacePatch.small_tx h.real g.norm)

end Dim
end

variable {d : Dust} {r s t : Hy ℝ} {a : Hy Face} {f g : Hy Track}

lemma Close.fine {E : Type*} [NormedAddCommGroup E] {x y : Hy E}
    (h : Close d x y) : Close .fine x y := h.tiny

lemma Close.split {n : ℕ} {x y : Hy (V (n+1))}
    (h : Close d (x 0) (y 0)) (k : Close d (SmoothBranching.sp x) (SmoothBranching.sp y)) : Close d x y := by
  simpa only [tx_sp] using h.tx k

lemma Close.event (h : Close d t (a.center 0)) {x : Hy (V 3)}
    (k : Close d x (SmoothBranching.sp a.center)) : Close d (SmoothBranching.tx t x) a.center := by
  simpa only [tx_sp] using h.tx k

lemma Blur.pos (h : Blur s f t g) : Close .fine (f.x s) (g.x t) :=
  h.time.tx h.dir.fst

lemma Close.image {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] {x y z : Hy E} {u v : Hy F}
    (m : Close d x y) (c : Close .fine x z) (g : Hy (E → F))
    (gx : Ev (g x = u)) (gy : Ev (g y = v))
    (h : OnPatch YY z (fun w => JetAt ly 1 1 g w)) :
    Close d u v :=
  (Close.of_eq gx).symm.trans (Close.trans
    (m.val.down (halo_lipschitz (fun _ => h.halo) c (m.symm.fine.trans c)))
    (.of_eq gy))

/-- Spatial label gradient. -/
def shaft (a : Face) (x : V 4) := sp (a.slope x)

namespace Shaft
variable {x y : Hy (V 4)} (h : SharpFace a)
include h

lemma rep (c : Close .fine x a.center) :
    Ev (covGrad a (x 0) (sp x) = shaft a x) :=
  ((h.phase.halo c).of_le FacePatch.one_le_J).cd.mono
    fun e => a.covGrad_eq (e.differentiableAt (by simp))

lemma at_x (c : Close .fine (f.x t) a.center) :
    Ev (covGrad a t (f t).1 = shaft a (f.x t)) := by
  simpa only [Track.x, sp_tx, tx_zero] using rep h c

lemma size (c : Close .fine x a.center) : ‖shaft a x‖ ≐[ly] 1 := by
  uswap h.covGrad.halo c
  exact (rep h c).mono (congrArg _)

lemma nz (c : Close .fine x a.center) : Ev (shaft a x ≠ 0) :=
  nz_iff.mpr ((size h c).2.nz (.of_forall one_ne_zero))

lemma close (c : Close .fine x a.center) (m : Close d x y) : Close d (shaft a x) (shaft a y) :=
  m.image c (fun z => covGrad a (z 0) (sp z)) (rep h c) (rep h (m.symm.fine.trans c))
    (h.covGrad_k (by upar))

end Shaft

lemma Optic.lift [Scale] {m : Hy Met}
    (h : Optic m a) (mu : ∀ t : Hy ℝ, Medium t m) {x : Hy (V 4)}
    (c : Close .fine x a.center) :
    Ev (cov m (x 0) (sp x, shaft a x) = a.slope x) := by
  obtain ⟨ρ, s, op⟩ := h
  filter_upwards [op, (Dim.of_norm c.tiny).le s op.left,
    (mu _).regular (z := x) (.refl _)] with _ op i reg
  simp only [cov, tx_sp]
  exact (Wav.eq ⟨(op.2 _ i).1, (op.2 _ i).2⟩ reg.sliced).symm

section

lemma dir_lift {x y : Hy (V 3)} (h : Close d (dir x) (dir y))
    (nx : Ev (x ≠ 0)) (ny : Ev (y ≠ 0)) :
    ∃ r : Hy ℝ, Ev (0 < r) ∧ Like d (r • x) y := by
  have j := Like.of_close (unit_norm (nx.mono (fun n => rad_dir n))).2 h
  have p := ny.mono rad_pos_iff.mpr
  have k := j.smul_same (p.mono (·.ne'))
  refine ⟨rad y * (rad x)⁻¹,
    filter_all _ => mul_pos ¡p (inv_pos.mpr (rad_pos_iff.mpr ¡nx)), ?_⟩
  simp only [mul_smul]
  refine k.trans (.of_eq k.ne ?_)
  exact p.mono fun p => smul_inv_smul₀ p.ne' _

lemma Blur.alike (h : Blur s f t g) (ns : Ev ((f s).2 ≠ 0)) (nt : Ev ((g t).2 ≠ 0)) :
    ∃ r : Hy ℝ, Ev (0 < r) ∧ Alike .fine (rescale r (f s)) (g t) := by
  obtain ⟨r, p, k⟩ := dir_lift h.dir.snd ns nt
  exact ⟨r, p, h.dir.fst, k⟩

lemma Blur.gain (p : Ev (0 < r)) (s : Hy ℝ) (f : Hy Track) :
    Blur s (gain r f) s f :=
  ⟨.refl _, .of_eq (p.mono fun p => Prod.ext rfl (dir_smul p _))⟩

lemma squeeze {r : ℝ} (p : 0 < r) (x : V 4) :
    ‖r • x‖⁻¹ • (r • x) = ‖x‖⁻¹ • x := by
  rw [norm_smul, Real.norm_of_nonneg p.le, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ p.ne', mul_one]

variable {m : Hy Met}

lemma Glint.gain (p : Ev (0 < r)) (s : Hy ℝ) (f : Hy Track) :
    Glint d ((gain r f).beam m s) (f.beam m s) := by
  refine .mk (.refl _) (Dust.Has.axisErr (.of_eq_zero ?_))
  filter_upwards [p] with _ p
  rw [beam_k, beam_k, Geo.gain, cov_rescale _ _ _ _ p.le, dirErr, squeeze p, sub_self, norm_zero]

lemma blur_glint [Scale] {o : Hy ℝ} (M : Medium o m) (hs : NearTime o s)
    (ns : Ev ((f s).2 ≠ 0)) (nt : Ev ((g t).2 ≠ 0)) :
    Blur s f t g ↔ Glint .fine (f.beam m s) (g.beam m t) := by
  constructor
  · intro h
    obtain ⟨r, p, k⟩ := h.alike ns nt
    exact (Glint.gain p s f).symm.trans (k.glint M hs h.time)
  · intro h
    obtain ⟨r, p, k⟩ := Glint.restore M hs ns nt h
    refine Blur.trans ?_ (Blur.gain p t g)
    exact ⟨h.time, k.normed⟩

end

/-- The trajectory hits the face center in the limit. -/
def Spots (t : Hy ℝ) (f : Hy Track) (a : Hy Face) :=
  Blur t f (a.center 0) (glyph a)

lemma Spots.pos (h : Spots t f a) : Close .fine (f.x t) a.center :=
  h.time.event h.dir.fst

lemma stamp [Scale] {m : Hy Met} (op : Optic m a)
    (mu : ∀ t : Hy ℝ, Medium t m) :
    Ev ((glyph a).beam m (a.center 0) = a.stamp) :=
  (op.lift mu (.refl _)).mono fun k => Beam.ext (tx_sp _) k

lemma spots_glint [Scale] {m : Hy Met} (op : Optic m a) (sharp : SharpFace a)
    (mu : ∀ t : Hy ℝ, Medium t m) (nt : Ev ((f t).2 ≠ 0)) :
    Spots t f a ↔ Glint .fine (f.beam m t) a.stamp :=
  have eq := Glint.of_eq (d := .fine) (stamp op mu)
  (blur_glint (mu t) (.refl _) nt (Shaft.nz sharp (.refl _))).trans
    ⟨(·.trans eq), (·.trans eq.symm)⟩

/-! ## Accurate ends -/

variable {b : Hy Bow} {w : Hy Aim} {θ ρ δ E : Hy ℝ}

-- YY-standard aperture.

def Lamp (r : Hy ℝ) : Prop := Std YY r ∧ Ev (0 < r)

lemma Lamp.min (p : Lamp θ) (q : Lamp ρ) : Lamp (min θ ρ) :=
  ⟨by ustd [p.1, q.1], filter_all _ => lt_min ¡(p.2) ¡(q.2)⟩

lemma path_start (b : Bow) (w : Aim) : b.path w (b.l w) = b.start w := ray_self ..

-- A traveler endpoint with accurate spatial momentum (at unit scale).

structure Accurate (d : Dust) (t : Hy ℝ) (f : Hy Track) (a : Hy Face) : Prop where
  pos : Close .fine (f.x t) a.center
  tail : Close d (f t).2 (shaft a (f.x t))

lemma Accurate.spots (h : Accurate d t f a) (sharp : SharpFace a) : Spots t f a := by
  have k := h.tail.fine.trans (Shaft.close sharp h.pos h.pos)
  refine ⟨h.pos.time, Alike.normed ⟨?_,
    (Like.of_close (Shaft.size sharp (.refl _)).2 k.symm).symm⟩⟩
  simpa only [Track.x, sp_tx, glyph] using h.pos.sp

section
variable [Scale]

lemma overshoot_tiny (ok : Scale.Ok) : hh ^ (1 + overshoot) ≺[sub] 1 :=
  ok.strict_rpow (by upar) (by upar)

def pollen (ok : Scale.Ok) := Dust.fare (overshoot_tiny ok)

namespace Target
variable (h : OnTarget b δ E w) (ok : Scale.Ok)
include h ok

lemma dim_u (dw : Dim w) (c : δ ≺[ly] 1) : Dim (b.u w) := by
  have e : (pollen ok).Has (b.u w - (sp w.2 0 + δ)) := h.label
  apply Dim.of_real
  ugrow [e.tiny, dw.snd.sp.time.real, c]

lemma left (dw : Dim w) (c : δ ≺[ly] 1) (src : SharpFace b.src) :
    Accurate (pollen ok) (b.l w) (b.path w) b.src := by
  have p : Close .fine (Track.x (b.path w) (b.l w)) b.src.center := by
    refine .trans (.of_eq ?_) (src.loc_small (dw.fst.time.tx
      ((dim_u h ok dw c).tx dw.fst.sp)).norm)
    filter_upwards [h.atLeft] with _ x
    rw [Track.x, path_start, x, Face.loc_tx]
    rfl
  refine ⟨p, Close.trans ?_ (.of_eq (Shaft.at_x src p))⟩
  simp only [path_start]; exact h.left

lemma right (dw : Dim w) (dst : SharpFace b.dst) :
    Accurate (pollen ok) (b.r w) (b.path w) b.dst := by
  have p : Close .fine (Track.x (b.path w) (b.r w)) b.dst.center := by
    refine .trans (.of_eq ?_) (dst.loc_small dw.snd.norm)
    exact h.atRight.mono fun e => congrArg (tx _) e
  exact ⟨p, Close.trans h.right (.of_eq (Shaft.at_x dst p))⟩

end Target

lemma span_zero :
    SpanTime (b.l 0) (b.r 0) ↔ SpanTime (b.src.center 0) (b.dst.center 0) := by
  simp [Bow.l, Bow.r]

lemma span_aim (h : SpanTime (b.src.center 0) (b.dst.center 0)) (lim : Lim ‖w‖) :
    SpanTime (b.l w) (b.r w) := by
  apply h.move
  · simp only [Brief, Bow.l, add_sub_cancel_left]
    exact ((ly).of_bound (.of_abs_le (.of_forall
      ((norm_le_pi_norm _ _).trans ((norm_fst_le w).trans (le_abs_self _)))))).trans lim
  · simp only [Brief, Bow.r, add_sub_cancel_left]
    exact ((ly).of_bound (.of_abs_le (.of_forall
      ((norm_le_pi_norm _ _).trans ((norm_snd_le w).trans (le_abs_self _)))))).trans lim

end

-- Pure conditions: exact ray, in small tube.

structure Solo (b : Bow) (w : Aim) : Prop where
  lives : Lives b.g (b.l w) (b.start w) (b.r w)
  inside : ∀ t ∈ b.times w, rad (b.path w t).1 ≤ 0.1289

lemma Solo.ok {b : Bow} {w : Aim} (h : Solo b w) (t : ℝ) (ht : t ∈ b.times w) :
    Track.Ok (b.path w) t :=
  ⟨(h.lives.sub (Icc_subset_uIcc ht)).finish.2, (h.inside t ht).trans (by norm_num)⟩

lemma Solo.err {b : Bow} {w : Aim} (h : Solo b w)
    {s t : ℝ} (hs : s ∈ b.times w) (ht : t ∈ b.times w) :
    Track.err (b.path w) b.g s t = 0 := by
  have e : ray b.g s (b.path w s) t = b.path w t :=
    (h.lives.sub (Icc_subset_uIcc hs)).comp (h.lives.sub (Icc_subset_uIcc ht))
  simp [Track.err, e, phaseErr]

section
variable [Scale] {m : Hy Met}

lemma solo_dim (h : OnTarget b δ E w) (dw : Dim w) (i : Bow.Inner b 0.1289) :
    Ev (Solo b w) := by
  obtain ⟨_, s, j⟩ := i
  exact filter_all _ => ⟨¡(h.lives), (¡j).2 w ¡(dw.le s j.left)⟩

lemma solo_travels (h : Ev (Solo b w)) (ok : Scale.Ok)
    (sp : SpanTime (b.l w) (b.r w)) (eq : Ev (b.g = m)) :
    Travels m (b.l w) (b.r w) (b.path w) := by
  refine ⟨(sp.long ok).le.and (h.mono Solo.ok), sp.near ok, fun _ _ hs ht _ => ?_⟩
  have e : Ev (Track.err (b.path w) m _ _ = 0) := filter_all _ => by
    rw [← ¡eq]; exact (¡h).err ¡hs ¡ht
  ugrow [e]

lemma ratio_of_discount [Built] (ok : Scale.Ok)
    (disc : ∀ {s t : Hy ℝ} {f : Hy Track}, Travels m s t f → Discount s t f)
    (sol : LocalBVP b δ E) (inner : Bow.Inner b 0.1289)
    (eq : Ev (b.g = m)) (sp : SpanTime (b.src.center 0) (b.dst.center 0)) :
    Bow.Ratio b := by
  obtain ⟨ρ, sr, pr, good⟩ := sol
  obtain ⟨a, sa, i⟩ := inner
  have z := Lamp.min ⟨sr, pr⟩ ⟨sa, i.left⟩
  refine ⟨min ρ a, z.1, z.2, fun w r s t hs ht => ?_⟩
  have l := r.mono fun h => h.trans (min_le_left ..)
  have j := (good w l).1
  have p : Ev (Solo b w) := filter_all _ =>
    ⟨¡(j.lives), (¡i).2 _ ((¡r).trans (min_le_right ..))⟩
  have g := solo_travels p ok
    (span_aim sp ((Budget.Bound.of_le (.of_forall (norm_nonneg _)) l).trans sr.level_bound)) eq
  have n : Ev (1.2 / Splan ≤ 1) := by upar
  rcases ev_or.mp (.of_forall (le_total s t)) with e | e
  · refine (disc (g.mono hs.left e ht.right)).forward.trans
      ((Budget.Bound.refl _).mul (.of_le (.of_forall (Real.exp_pos _).le) ?_))
    filter_upwards [e, n] with _ e n
    exact Real.exp_le_exp.mpr ((mul_le_of_le_one_left (sub_nonneg.mpr e) n).trans
      (le_abs_self _))
  · refine (disc (g.mono ht.left e hs.right)).backward.trans
      ((Budget.Bound.refl _).mul (.of_le (.of_forall (Real.exp_pos _).le) ?_))
    filter_upwards [e, n] with _ e n
    rw [abs_sub_comm]
    exact Real.exp_le_exp.mpr ((mul_le_of_le_one_left (sub_nonneg.mpr e) n).trans
      (le_abs_self _))

end

/-! ## Brightening

In the local BVP the tube condition along the whole trajectory is
required for stability. For Floats, interpolation along a bridge
already works by endpoint matching. Use this on a smaller fixed patch,
by overspill.
-/

-- Internal radius choice.

lemma lamp (p : Hy (ℝ → Prop)) (h : ∀ r : Hy ℝ, Dim r → Ev (p r)) :
    ∃ r : Hy ℝ, Lamp r ∧ Ev (p r) := by
  obtain ⟨r, s, z, g⟩ := (OnPatch.of_ev (p := p) (k := YY) (x := 0) h)
  exact ⟨r, ⟨s, z⟩, g r (z.mono fun z => by simp [abs_of_pos z])⟩

lemma err_flip (b : Bow) (f : Track) (s t : ℝ) :
    f.err b.g s t =
      ‖(f t).1 - (ray b.g s (f s) t).1‖ +
      ‖(f t).2 - (ray b.g s (f s) t).2‖ / ‖(f s).2‖ := by
  rw [norm_sub_rev (f t).1, norm_sub_rev (f t).2]
  rfl

structure Echoes (b : Bow) (ρ : ℝ) (w : Aim) (f : Track) : Prop where
  aim : ‖w‖ ≤ ρ
  through : ∀ t ∈ b.times w, f.Ok t
  unit : ∀ s t, s ∈ b.times w → t ∈ b.times w → |t - s| ≤ 1 → |f.err b.g s t| ≤ ρ
  left : b.rayGap w f (b.l w) ≤ ρ
  right : b.rayGap w f (b.r w) ≤ ρ

section
variable [Scale] {ε v : Hy ℝ}

lemma echoes_of (h : Sighting b w ρ ε f v) (a : Ev (‖w‖ ≤ ρ)) (p : Lamp ρ) :
    Ev (Echoes b ρ w f) := by
  have j : Ev (∀ s t, s ∈ b.times w → t ∈ b.times w → |t-s| ≤ 1 → |f.err b.g s t| ≤ ρ) := by
    refine ev_forall.mpr fun s => ev_forall.mpr fun t => ev_imp.mpr fun hs =>
      ev_imp.mpr fun ht => ev_imp.mpr fun g => ?_
    have i : f.err b.g s t ≲[sub] ε := by
      simp only [err_flip]
      exact h.kick s t hs ht ((ly).of_bound (.of_abs_le (by simpa using g)))
    refine (Budget.infinitesimal_level_iff.mp ?_ ρ p.1 p.2).mono le_of_lt
    exact fun z => h.tiny ((z.mono level_le_sub).trans i)
  exact filter_all _ => ⟨¡a, fun t ht => ((¡(h.through)) t ht).symm, ¡j, ¡(h.left), ¡(h.right)⟩

lemma sight_enlarge (h : Sighting b w ρ ε f v) (l : Ev (ρ ≤ θ)) :
    Sighting b w θ ε f v :=
  { h with
    label := filter_all _ => (¡(h.label)).trans ¡l
    left := filter_all _ => (¡(h.left)).trans ¡l
    right := filter_all _ => (¡(h.right)).trans ¡l }

lemma upgrade (sol : LocalBVP b δ E)
    (h : ∀ {ρ : Hy ℝ} {w : Hy Aim} {f : Hy Track} {t : Hy ℝ},
      Dim ρ → Ev (Echoes b ρ w f) → Ev (t ∈ b.times w) → b.rayGap w f t ≺[ly] 1) :
    FullBVP b δ E := by
  obtain ⟨θ, s, p, k⟩ := sol
  obtain ⟨ρ, z, e⟩ := lamp (fun ρ => ρ ≤ θ ∧
      ∀ w f, Echoes b ρ w f → ∀ t ∈ b.times w, b.rayGap w f t ≤ θ) (by
    intro ρ d
    refine ((d.le s p).mono (fun a => (le_abs_self _).trans a)).and
      (ev_forall.mpr fun w => ev_forall.mpr fun f => ev_imp.mpr fun a =>
        ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_)
    exact (Budget.infinitesimal_level_iff.mp (h d a ht) θ s p).mono fun y =>
      (le_abs_self _).trans y.le)
  refine ⟨ρ, z.1, z.2, fun w a => ?_⟩
  obtain ⟨j, k⟩ := k w (filter_all _ => (¡a).trans (¡e).1)
  exact ⟨j, fun _ _ _ g _ => k _ _ _ (sight_enlarge g e.left)
    (fun _ => filter_all _ => (¡e).2 _ _ ¡(echoes_of g a z))⟩

lemma target {n : Bool} (sol : Bow.Solved b δ E n) (dw : Dim w) :
    OnTarget b δ E w := by
  obtain ⟨_, s, p, h⟩ := sol
  exact (h w (dw.le s p)).1

end

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone]
  [Scope] [Cal.Program] [Scale] {τ : Hy Trial}
  (mu : Cabin τ)
include mu

lemma Cabin.floats_echo (e : Ev (Echoes b ρ w f)) (d : Dim ρ)
    (sp : SpanTime (b.l w) (b.r w)) (eq : Ev (b.g = wind τ)) :
    Floats (b.l w) (b.r w) f := by
  have ok := (mu.medium 0).ok
  refine mu.floats_of (d := .fine) (Beats.of_unit _ ?_ (.refl _) (sp.near ok)
    ((sp.long ok).le.and (e.mono Echoes.through)) ?_)
  · change Local YY (fun x : Hy ℝ => x ≺[ly] 1)
    show_local
  intro s t hs ht a
  have tiny : Dust.fine.Has ρ := d.real
  refine tiny.of (.of_abs_le ?_)
  filter_upwards [e, hs, ht, a, eq] with _ e hs ht a eq
  rw [← eq]
  exact (e.unit _ _ hs ht a).trans (le_abs_self _)

variable [Sky] [Cal.DeviceOK] [EndAPI] [DAGAPI] [CellAPI] [ReelAPI]
  {n : Hy Node}

-- Upgrades local BVP when stamps have matching node.

lemma Cabin.bright
    (eq : Ev (b.g = wind τ)) (sp : SpanTime (b.src.center 0) (b.dst.center 0))
    (src : SharpFace b.src) (dst : SharpFace b.dst)
    (os : Optic (wind τ) b.src) (od : Optic (wind τ) b.dst)
    (head : Head (b.src.center 0) (glyph b.src) (some n))
    (tail : Tail (b.dst.center 0) (glyph b.dst) (some n))
    (tiny : δ ≺[ly] 1)
    (sol : LocalBVP b δ (hh ^ (Param.t * bridgeRate n))) (inner : Bow.Inner b 0.1289) :
    Bright n (wind τ) δ b := by
  have ok := (mu.medium 0).ok
  refine ⟨head.mem.mono keys_some.mp, eq, src, dst, os, od, tiny, span_zero.mpr sp,
    upgrade sol ?_, inner, ratio_of_discount ok
      (fun a => mu.discount a (mu.floats a)) sol inner eq sp⟩
  intro ρ w f t d e ht
  have x : Dust.fine.Has ρ := d.real
  have dw : Dim w :=
    .of_norm (x.of_le (.of_forall (norm_nonneg _)) (e.mono Echoes.aim))
  have span := span_aim sp dw.norm.bound
  have j := target sol dw
  have exact_ray := mu.floats (solo_travels (solo_dim j dw inner) ok span eq)
  have m : Mid (b.l w) (b.r w) (b.path w) (some n) :=
    ⟨span.long ok,
      head.blur (((Target.left j ok dw tiny src).spots src).symm),
      tail.blur (((Target.right j ok dw dst).spots dst).symm)⟩
  have other := mu.floats_echo e d span eq
  have mk {t : Hy ℝ} (a : Ev (b.rayGap w f t ≤ ρ)) : Blur t (b.path w) t f :=
    Blur.symm ⟨.refl _, x.of_le (.of_forall (norm_nonneg _)) a⟩
  exact (exact_ray.interpolate other m (mk (e.mono Echoes.left))
    (mk (e.mono Echoes.right)) ht ht (.refl _)).symm.dir

/-- Full brightness between any matched sealed pages. -/
lemma Matched.bright {p q : Hy Page}
    (h : Matched τ n p.still q.still)
    (l : Seal .stable τ n p) (r : Seal .unstable τ n q) :
    ∃ b : Hy Bow, Ev (b.src = p.face ∧ b.dst = q.face) ∧
      Bright n (wind τ) (p.sash.delta q.sash (reel τ n)) b := by
  have c := h.cross mu l r
  obtain ⟨z, f, sol, i⟩ := ReelAPI.flight (mu.raw l.ticket.mem) c
  let b : Hy Bow := ⟨p.face, q.face, wind τ, z.u, z.start⟩
  have e : Ev (z = b) := by
    filter_upwards [f] with _ f
    change z = ⟨p.sash.face, q.sash.face, (reel τ n).clamp, z.u, z.start⟩
    rw [← f.1, ← f.2.1, ← f.2.2]
  refine ⟨b, .of_forall ⟨rfl, rfl⟩, mu.bright (.of_forall rfl) (h.span mu l r)
    l.read.sharp r.read.sharp ?_ ?_ (l.ticket.tag l.shows) (r.ticket.tag r.shows)
    c.delta ?_ ?_⟩
  · obtain ⟨_, s, a, g⟩ := l.read.optical
    exact ⟨_, s, a.and g⟩
  · obtain ⟨_, s, a, g⟩ := r.read.optical
    exact ⟨_, s, a.and g⟩
  · uswap sol
    exact e.mono fun a => Prod.ext a rfl
  · uswap i; exact e

end

/-! ## Tight kicks give sharp ends

Normalize the initial longitudinal momentum to one and aim
with the traveler's own transverse data at the left and full
position at the right. Stability gives the estimates, with common
momentum unit.
-/

/-- Jacobian of inverse coordinates in space at a spacetime point. -/
def panelJac (a : Face) (x : V 4) : Mat 3 3 :=
  jacmat (a.pos (x 0 - a.center 0)) (a.uv x)

def dial (a : Face) (t : ℝ) (f : Track) : ℝ :=
  ((f t).2 ᵥ* panelJac a (f.x t)) 0

def arm : V 3 := Pi.single 0 1

lemma dial_gain (a : Face) (t r : ℝ) (f : Track) :
    dial a t (gain r f) = r * dial a t f := by
  change ((r • (f t).2) ᵥ* panelJac a (f.x t)) 0 = _
  rw [Matrix.smul_vecMul]
  rfl

lemma Close.mul_row {x y : Hy (V 3)} (c : Close d x y) {B : Hy (Mat 3 3)} (lim : Lim ‖B‖) :
    Close d (x ᵥ* B) (y ᵥ* B) := by
  let action : Mat 3 3 →L[ℝ] V 3 →L[ℝ] V 3 :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (Matrix.vecMulBilin ℝ ℝ).flip).toContinuousLinearMap
  have m := (FaceJac.clm_bound action).trans lim
  simp only [Close, ← Matrix.sub_vecMul]
  refine (c.val.mul m).of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
  intro; rw [mul_comm]; exact (action B).le_opNorm _

namespace Shaft
variable {x : Hy (V 4)} (h : SharpFace a)
include h

lemma panel_lim (p : Close .fine x a.center) : Lim ‖panelJac a x‖ := by
  let trim : Mat 4 4 →L[ℝ] Mat 3 3 := LinearMap.toContinuousLinearMap {
    toFun := FaceJac.blk
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have e := h.chart_small p
  refine Budget.Bound.trans (.of_ev_eq ?_)
    ((FaceJac.clm_bound trim).trans (h.bound_loc.halo_zero e))
  filter_upwards [h.loc_diff.halo_zero e] with _ k
  have e := a.loc_blk k
  rw [a.time_chart, a.sp_chart] at e
  exact congrArg norm e.symm

lemma panel (p : Close .fine x a.center) : Ev (shaft a x ᵥ* panelJac a x = arm) := by
  filter_upwards [rep h p, h.covGrad_jac.halo_zero (h.chart_small p), h.left_sp.halo p]
    with _ k j l
  rw [a.time_chart, a.sp_chart, l, add_sub_cancel, k] at j
  exact j

end Shaft

lemma Accurate.dial (h : Accurate d t f a) (sharp : SharpFace a) :
    Close d (dial a t f) 1 :=
  ((h.tail.mul_row (Shaft.panel_lim sharp h.pos)).trans
    (.of_eq (Shaft.panel sharp h.pos))).time.trans (.of_eq (.of_forall (Pi.single_eq_same ..)))

lemma Spots.dial_pos (p : Spots t f a) (sharp : SharpFace a) (nt : Ev ((f t).2 ≠ 0)) :
    Ev (0 < dial a t f) := by
  obtain ⟨r, pr, j⟩ := p.alike nt (Shaft.nz sharp (.refl _))
  have h : Accurate .fine t (gain r f) a :=
    ⟨p.pos,
      ((Shaft.close sharp p.pos p.pos).trans
        (j.2.symm.close (Shaft.size sharp (.refl _)).1)).symm⟩
  have z := (h.dial sharp).symm.lt (.const 1) (.of_forall one_pos)
  filter_upwards [pr, z] with _ pr k
  rw [dial_gain, sub_lt_self_iff] at k
  exact pos_of_mul_pos_right k pr.le

lemma Accurate.shift (h : Accurate d s f a) (sharp : SharpFace a)
    (e : Ev (t = s)) (c : Close d (g t) (f s)) :
    Accurate d t g a := by
  have q : Close d (g.x t) (f.x s) := (Close.of_eq e).tx c.fst
  exact ⟨q.fine.trans h.pos, c.snd.trans (h.tail.trans (Shaft.close sharp h.pos q.symm))⟩

-- Mixed data read off the string.

structure AimFits (b : Bow) (s t : ℝ) (f : Track) (w : Aim) (v : ℝ) : Prop where
  l : b.l w = s
  r : b.r w = t
  label : v = b.src.phase (f.x s)
  end_label : sp w.2 0 = b.dst.phase (f.x t)
  start : (f (b.l w)).1 = b.inPos w v
  pivot : b.cot w v (f (b.l w)).2 0 = dial b.src s f
  finish : (f (b.r w)).1 = b.outPos w

lemma aim_fits (src : SharpFace b.src) (dst : SharpFace b.dst)
    (l : Spots s f b.src) (r : Spots t f b.dst) :
    ∃ (w : Hy Aim) (v : Hy ℝ), Dim w ∧ Dim v ∧ Ev (AimFits b s t f w v) := by
  let x : Hy (V 4) := b.src.chart (f.x s)
  let y : Hy (V 4) := b.dst.chart (f.x t)
  have dx : Dim x := .of_norm (src.chart_small l.pos)
  have dy : Dim y := .of_norm (dst.chart_small r.pos)
  refine ⟨(tx (x 0) (sp (sp x)), y), sp x 0, (dx.time.tx dx.sp.sp).pair dy,
    dx.sp.time, ?_⟩
  filter_upwards [src.left_sp.halo l.pos, dst.left_sp.halo r.pos] with _ a b'
  constructor <;>
    simp only [Bow.inPos, Bow.outPos, Bow.cot, Bow.l, Bow.r, sp_tx, tx_zero, tx_sp,
      x, y, Face.time_chart, Face.sp_chart, ← Face.fst_uv,
      add_sub_cancel, a, b']
    <;> simp only [dial, panelJac, Track.x, tx_zero, sp_tx]

-- Unit-scale solution to the mixed constraints.

structure Chord (b : Bow) (w : Aim) (f : Track) (v : ℝ) : Prop where
  through : ∀ t ∈ b.times w, f.Ok t
  start : (f (b.l w)).1 = b.inPos w v
  unit : b.cot w v (f (b.l w)).2 0 = 1
  finish : (f (b.r w)).1 = b.outPos w

lemma gap_le (q : Lamp θ) (z : Blur t f t (b.path w)) :
    Ev (b.rayGap w f t ≤ θ) :=
  (Dim.of_norm z.dir.tiny).le q.1 q.2

lemma free_bound {x y : Hy ℝ} {p : Budget} (e : Ev (x = 0)) : x ≲[p] y := by
  ugrow [e]

section
variable [Scale] [Built]
variable {n : Hy Node} {m : Hy Met} {v ε : Hy ℝ}

lemma Bright.force (h : Bright n m δ b) (ok : Scale.Ok)
    (dw : Dim w) (dv : Dim v) (c : Ev (Chord b w f v))
    (l : Spots (b.l w) f b.src) (r : Spots (b.r w) f b.dst)
    (p : ε ≺[sub] 1)
    (k : ∀ s t : Hy ℝ, Ev (s ∈ b.times w) → Ev (t ∈ b.times w) → Brief s t →
      f.err b.g s t ≲[sub] ε) :
    v - b.u w ≲[sub] ε ∧
      ∀ t : Hy ℝ, Ev (t ∈ b.times w) → ‖f t - b.path w t‖ ≲[sub] ε := by
  obtain ⟨θ, s, a, i⟩ := h.full
  obtain ⟨j, e⟩ := i w (dw.le s a)
  have diff := dv.close.trans (Target.dim_u j ok dw h.delta).close.symm
  refine e _ _ _ ?_ (by simp)
  refine ⟨p, c.mono (fun c t ht => (c.through t ht).symm), ?_,
    (Dim.of_norm diff.tiny).le s a,
    gap_le ⟨s, a⟩ (l.trans (((Target.left j ok dw h.delta h.src).spots h.src).symm)),
    gap_le ⟨s, a⟩ (r.trans (((Target.right j ok dw h.dst).spots h.dst).symm)), ?_, ?_, ?_⟩
  · intro s t hs ht a
    simp only [← err_flip]
    exact k s t hs ht a
  · exact free_bound (c.mono fun c => by rw [c.start, sub_self, norm_zero])
  · exact free_bound (c.mono fun c => by rw [c.unit, sub_self])
  · exact free_bound (c.mono fun c => by rw [c.finish, sub_self, norm_zero])

end

-- Conclusion at a unit scale. Dial normalisation recovers the scale from
-- the initial spatial data.

structure Tight (d : Dust) (δ s t : Hy ℝ) (f : Hy Track) (a z : Hy Face) : Prop where
  label : d.Has (a.phase (f.x s) - (z.phase (f.x t) + δ))
  left : Accurate d s f a
  right : Accurate d t f z

def Tuned (d : Dust) (δ s t : Hy ℝ) (f : Hy Track) (a z : Hy Face) : Prop :=
  Ev (0 < dial a s f) ∧ Tight d δ s t (gain (dial a s f)⁻¹ f) a z

lemma Accurate.mono {d' : Dust} (h : Accurate d t f a)
    (k : ∀ {x : Hy ℝ}, d.Has x → d'.Has x) : Accurate d' t f a :=
  ⟨h.pos, k h.tail.val⟩

lemma Spots.time_eq (p : Spots t f a) (e : Ev (s = t)) : Spots s f a :=
  Blur.trans ⟨.of_eq e, .of_eq (e.mono (congrArg _))⟩ p

namespace Bright
variable [Scale] [Built]
  {n : Hy Node} {m : Hy Met} {x o : Hy ℝ}
  {M : Medium o m} {c : hh ^ x ≺[sub] 1}
  (h : Bright n m δ b) (k : Beats M (.fare c) s t f)
  (l : Spots s f b.src) (rr : Spots t f b.dst)
  (u : Ev (x ≤ 1))
include h k l rr u

lemma tight (unit : Ev (dial b.src s f = 1)) :
    Tight (.fare c) δ s t f b.src b.dst := by
  obtain ⟨w, v, dw, dv, i⟩ := aim_fits h.src h.dst l rr
  have ls := i.mono AimFits.l
  have rt := i.mono AimFits.r
  have times : Ev (b.times w = Icc s t) := by
    filter_upwards [ls, rt] with _ e g
    rw [Bow.times, e, g]
  have in_span {z : Hy ℝ} (a : Ev (z ∈ b.times w)) : Ev (z ∈ Icc s t) :=
    filter_all _ => (¡times) ▸ ¡a
  have chord : Ev (Chord b w f v) := by
    filter_upwards [times, k.follows, i, unit] with _ e fol i u
    exact ⟨by rw [e]; exact fol.2, i.start, i.pivot.trans u, i.finish⟩
  obtain ⟨label, all⟩ := h.force M.ok dw dv chord (l.time_eq ls) (rr.time_eq rt) c
    (fun a z ha hz br => Budget.Bound.trans (.of_ev_eq
      (h.metric.mono (congrArg fun g => f.err g a z)))
      (k.err (in_span ha) (in_span hz) br))
  have over : Ev (1 ≤ 1 + overshoot) := by upar
  have inc := M.ok.rpow_le (filter_all _ => (¡u).trans ¡over)
  have weaken : ∀ {y : Hy ℝ}, (pollen M.ok).Has y → (Dust.fare c).Has y :=
    fun z => Budget.Bound.trans z inc
  have near {a z : Hy ℝ} (ha : Ev (a ∈ Icc s t)) (e : Ev (z = a)) :
      Close (.fare c) (f a) (b.path w z) := by
    refine .trans (.of_eq (e.mono fun e => congrArg _ e.symm)) (all z ?_)
    exact filter_all _ => by rw [¡times, ¡e]; exact ¡ha
  have j := target h.full dw
  refine ⟨?_,
    ((Target.left j M.ok dw h.delta h.src).mono weaken).shift h.src
      (ls.mono Eq.symm) (near k.left ls),
    ((Target.right j M.ok dw h.dst).mono weaken).shift h.dst
      (rt.mono Eq.symm) (near k.right rt)⟩
  refine Budget.Bound.trans (.of_ev_eq ?_) (label.add (j.label.trans inc))
  filter_upwards [i] with _ i
  rw [i.label, i.end_label, sub_add_sub_cancel]

lemma tuned : Tuned (.fare c) δ s t f b.src b.dst := by
  have p := l.dial_pos h.src (k.nz k.left)
  have j := p.mono fun p => inv_pos.mpr p
  refine ⟨p, h.tight (k.rescale j)
    ((Blur.gain j _ _).trans l) ((Blur.gain j _ _).trans rr) u ?_⟩
  filter_upwards [p] with _ p
  rw [dial_gain, inv_mul_cancel₀ p.ne']

end Bright

/-! ## Choosing the family

We have constructed crossings existentially, whereas we need a single
internal function, operating simultaneously at all valid inputs (even
across scales), and with exact echo behavior.

For each aim, score all exact solutions inside the tube by endpoint
distance to the central aperture (including the label distance). Choose
a strict winner where available. On any bright example, infinitesimally
nearby aims see the given solution as strict winner: it has infinitesimal
score and anything competitive *equals* it, by stability with zero error.

Hence we have germ equality; thus the new family has the regularity
properties, etc., of the old. The exact scoring problem is also
echo-covariant, so we may run the selection just at echo zero.
-/

abbrev Seed := ℝ × Phase

def draw (b : Bow) (w : Aim) : Seed := (b.u w, b.start w)

/-- Replace the family. -/
def drawWith (b : Bow) (v : Aim → Seed) : Bow :=
  ⟨b.src, b.dst, b.g, fun w => (v w).1, fun w => (v w).2⟩

def lands (b : Bow) (w : Aim) (v : Seed) : Prop :=
  Through b.g (shell 0 0.1289) (b.l w) v.2 (b.r w) ∧
    v.2.1 = b.inPos w v.1 ∧
    b.cot w v.1 v.2.2 0 = 1 ∧
    (ray b.g (b.l w) v.2 (b.r w)).1 = b.outPos w

def miss (a : Face) (e : Phase) : Phase := normed e - Track.dir (glyph a) (a.center 0)

def penaltyVec (b : Bow) (w : Aim) (v : Seed) : ℝ × Phase × Phase :=
  (v.1, miss b.src v.2, miss b.dst (ray b.g (b.l w) v.2 (b.r w)))

def bestSeed (b : Bow) (w : Aim) (v : Seed) : Prop :=
  lands b w v ∧ ∀ z, lands b w z → ‖penaltyVec b w z‖ ≤ ‖penaltyVec b w v‖ → z = v

def winning (b : Bow) (w : Aim) : Seed := Classical.epsilon (bestSeed b w)

def canon (b : Bow) : Bow := drawWith b (winning b)

lemma won {b : Bow} {w : Aim} {v : Seed} (h : bestSeed b w v) :
    winning b w = v := by
  have k : bestSeed b w (winning b w) := Classical.epsilon_spec ⟨_, h⟩
  rcases le_total ‖penaltyVec b w (winning b w)‖ ‖penaltyVec b w v‖ with l | l
  · exact h.2 _ k.1 l
  · exact (k.2 _ h.1 l).symm

lemma Solo.through {b : Bow} {w : Aim} (h : Solo b w) (le : b.l w ≤ b.r w) :
    Through b.g (shell 0 0.1289) (b.l w) (b.start w) (b.r w) := by
  refine ⟨h.lives, fun t ht => ⟨rad_nonneg _, ?_⟩⟩
  rw [sp_tx]
  rw [uIcc_of_le le] at ht
  exact h.inside t ht

lemma land_ok {b : Bow} {w : Aim} {v : Seed} (h : lands b w v) :
    Solo (drawWith b (fun _ => v)) w ∧ Chord b w (ray b.g (b.l w) v.2) v.1 := by
  have j : Solo (drawWith b (fun _ => v)) w := by
    refine ⟨h.1.lives, fun t ht => ?_⟩
    have k := (h.1.mem t (Icc_subset_uIcc ht)).2
    rw [sp_tx] at k
    exact k
  exact ⟨j, j.ok, by rw [ray_self]; exact h.2.1, by rw [ray_self]; exact h.2.2.1, h.2.2.2⟩

lemma bound_zero {x : Hy ℝ} {p : Budget} (h : x ≲[p] 0) : Ev (x = 0) := by ugrow [h]

section
variable [Scale] [Built]
  {n : Hy Node} {m : Hy Met}

lemma Bright.wins (h : Bright n m δ b) (ok : Scale.Ok) (dw : Dim w) :
    Ev (winning b w = draw b w) := by
  have j := target h.full dw
  have i := solo_dim j dw h.inner
  have le := ((span_aim (span_zero.mp h.duration) dw.norm.bound).long ok).le
  have l := (Target.left j ok dw h.delta h.src).spots h.src
  have r := (Target.right j ok dw h.dst).spots h.dst
  have miss_l : Dim (miss b.src (b.start w)) := by
    apply Dim.of_norm
    have g := l.dir.tiny
    simp only [Track.dir, path_start] at g
    exact g
  have miss_r : Dim (miss b.dst (b.finish w)) := .of_norm r.dir.tiny
  have nice : Dim (penaltyVec b w (draw b w)) :=
    (Target.dim_u j ok dw h.delta).pair (miss_l.pair miss_r)
  refine Ev.mono ?_ won
  have lands₀ : Ev (lands b w (draw b w)) :=
    filter_all _ => ⟨(¡i).through ¡le, ¡(j.atLeft), ¡(j.unit), ¡(j.atRight)⟩
  refine lands₀.and (ev_forall.mpr fun v => ev_imp.mpr fun g => ev_imp.mpr fun c => ?_)
  have dv : Dim (penaltyVec b w v) := .of_norm
    ((nice.close.zero).of_le (.of_forall (norm_nonneg _)) c)
  have m := g.mono land_ok
  let f : Hy Track := ray b.g (b.l w) v.2
  have l' : Spots (b.l w) f b.src := by
    refine ⟨l.time, ?_⟩
    simp only [f, Track.dir, ray_self]
    exact dv.snd.fst.norm
  have r' : Spots (b.r w) f b.dst := ⟨r.time, dv.snd.snd.norm⟩
  obtain ⟨a, k⟩ := h.force ok dw (dv := dv.fst) m.right l' r'
    (ε := 0) (by ugrow []) (fun s t hs ht _ => free_bound (by
      filter_upwards [m, hs, ht] with _ m hs ht
      exact m.1.err hs ht))
  have z := k (b.l w) (le.mono left_mem_Icc.mpr)
  filter_upwards [bound_zero a, bound_zero z] with _ a z
  rw [ray_self, path_start, norm_eq_zero, sub_eq_zero] at z
  exact Prod.ext (sub_eq_zero.mp a) z

end

/-! ### Germ transfer -/

def Settled (b : Bow) (w : Aim) : Prop :=
  winning b =ᶠ[𝓝 w] draw b

namespace Settled
section
variable {b : Bow} {w : Aim} (h : Settled b w)
include h

lemma start_germ : (canon b).start =ᶠ[𝓝 w] b.start :=
  h.mono fun _ => congrArg Prod.snd

lemma u_germ : (canon b).u =ᶠ[𝓝 w] b.u :=
  h.mono fun _ => congrArg Prod.fst

lemma start : (canon b).start w = b.start w := h.start_germ.eq_of_nhds
lemma u : (canon b).u w = b.u w := h.u_germ.eq_of_nhds

lemma path : (canon b).path w = b.path w := by rw [Bow.path, h.start]; rfl
lemma finish : (canon b).finish w = b.finish w := by rw [Bow.finish, h.path]; rfl

lemma gap (f : Track) (t : ℝ) : (canon b).rayGap w f t = b.rayGap w f t := by
  rw [Bow.rayGap, h.path]; rfl

lemma ingress : (canon b).ingress =ᶠ[𝓝 w] b.ingress := by
  filter_upwards [h.u_germ, h.start_germ] with v e k
  rw [Bow.ingress, e, k]
  rfl

lemma jac : (canon b).jac w = b.jac w := by
  have c : Continuous (fun z : V 3 => (w.1, tx (w.2 0) z)) :=
    continuous_const.prodMk ((txCLE 3).continuous.comp (continuous_const.prodMk continuous_id))
  have p : Tendsto (fun z : V 3 => (w.1, tx (w.2 0) z)) (𝓝 (sp w.2)) (𝓝 w) := by
    simpa only [tx_sp] using c.tendsto (sp w.2)
  have e := (h.ingress.comp_tendsto p).fderiv_eq (𝕜 := ℝ)
  simp only [Function.comp_def] at e
  simp only [Bow.jac, jacmat, pd, e]

end

variable [Scale] (h : Ev (Settled b w))
include h

lemma sight {ε v : Hy ℝ} (k : Sighting (canon b) w θ ε f v) :
    Sighting b w θ ε f v := by
  refine ⟨k.tiny, k.through, k.kick, ?_, ?_, ?_, k.atLeft, k.unit, k.atRight⟩
  · exact filter_all _ => by rw [← (¡h).u]; exact ¡(k.label)
  · exact filter_all _ => by rw [← (¡h).gap]; exact ¡(k.left)
  · exact filter_all _ => by rw [← (¡h).gap]; exact ¡(k.right)

lemma stable (k : Stability b w θ false) :
    Stability (canon b) w θ false := by
  intro ε f v q _
  obtain ⟨l, g⟩ := k ε f v (sight h q) (by simp)
  refine ⟨Budget.Bound.trans (.of_ev_eq ?_) l,
    fun t ht => Budget.Bound.trans (.of_ev_eq ?_) (g t ht)⟩
  · filter_upwards [h] with _ j; rw [j.u]
  · filter_upwards [h] with _ j; rw [j.path]

lemma target (k : OnTarget b δ E w) :
    OnTarget (canon b) δ E w where
  lives := filter_all _ => by rw [(¡h).start]; exact ¡(k.lives)
  freq t a := by
    uswap k.freq t a
    filter_upwards [h] with _ j; rw [j.path]
  atLeft := filter_all _ => by rw [(¡h).start, (¡h).u]; exact ¡(k.atLeft)
  unit := filter_all _ => by rw [(¡h).start, (¡h).u]; exact ¡(k.unit)
  atRight := filter_all _ => by rw [(¡h).finish]; exact ¡(k.atRight)
  diff := filter_all _ => (¡(k.diff)).congr_of_eventuallyEq (¡h).start_germ
  diffLabel := filter_all _ => (¡(k.diffLabel)).congr_of_eventuallyEq (¡h).u_germ
  label := Budget.Bound.trans (.of_ev_eq (filter_all _ => by rw [(¡h).u])) k.label
  left := Budget.Bound.trans (.of_ev_eq (filter_all _ => by rw [(¡h).start]; rfl)) k.left
  right := Budget.Bound.trans (.of_ev_eq (filter_all _ => by rw [(¡h).finish]; rfl)) k.right
  jac := by
    uswap k.jac
    exact h.mono fun j => j.jac.symm

end Settled

lemma stability_less [Scale] (k : Stability b w θ false) (e : Ev (ρ ≤ θ)) :
    Stability b w ρ false := fun _ _ _ c _ => k _ _ _ (sight_enlarge c e) (by simp)

lemma Bright.canonical [Scale] [Built] {n : Hy Node} {m : Hy Met}
    (h : Bright n m δ b) (ok : Scale.Ok) : Bright n m δ (canon b) := by
  have a : OnPatch YY 0 (fun w : Hy Aim => Ev (Settled b w)) :=
    OnPatch.germ (p := fun w => winning b w = draw b w)
      (OnPatch.of_ev (p := fun w => winning b w = draw b w) fun _ e => h.wins ok e)
  obtain ⟨ρ, s, p, patch⟩ := a.radius_zero.out
  refine ⟨h.mem, h.metric, h.src, h.dst, h.opt_src, h.opt_dst,
      h.delta, h.duration, ?_, ?_, ?_⟩
  · obtain ⟨θ, v, z, i⟩ := h.full
    have l := Lamp.min ⟨s, p⟩ ⟨v, z⟩
    refine ⟨min ρ θ, l.1, l.2, fun w hw => ?_⟩
    have j := patch w (hw.mono fun e => e.trans (min_le_left ..))
    obtain ⟨t, k⟩ := i w (hw.mono fun e => e.trans (min_le_right ..))
    exact ⟨Settled.target j t,
      Settled.stable j (stability_less k (.of_forall (min_le_right ..)))⟩
  · obtain ⟨θ, v, i⟩ := h.inner
    have l := Lamp.min ⟨s, p⟩ ⟨v, i.left⟩
    refine ⟨min ρ θ, l.1, l.2.and (ev_forall.mpr fun w => ev_imp.mpr fun hw => ?_)⟩
    have j := patch w (hw.mono fun e => e.trans (min_le_left ..))
    filter_upwards [i, j, hw] with _ i j hw
    rw [j.path]
    exact i.2 _ (hw.trans (min_le_right ..))
  · obtain ⟨θ, v, z, i⟩ := h.ratio
    have l := Lamp.min ⟨s, p⟩ ⟨v, z⟩
    refine ⟨min ρ θ, l.1, l.2, fun w hw a b ha hb => ?_⟩
    have j := patch w (hw.mono fun e => e.trans (min_le_left ..))
    uswap i w (hw.mono fun e => e.trans (min_le_right ..)) a b ha hb
    filter_upwards [j] with _ j; rw [j.path]

lemma canon_same {b c : Bow} (s : b.src = c.src) (d : b.dst = c.dst) (g : b.g = c.g) :
    canon b = canon c := by
  rcases b with ⟨_, _, _, _, _⟩
  rcases c with ⟨_, _, _, _, _⟩
  dsimp only at s d g
  cases s; cases d; cases g
  rfl

/-! ### Echo covariance -/

def again (b : Bow) (s : ℝ) : Bow :=
  { b with src := b.src.echo s, dst := b.dst.echo s }

lemma slope_echo (a : Face) (s : ℝ) (x : V 4) :
    (a.echo s).slope (x + tx s 0) = a.slope x := by
  funext i
  simp only [Face.echo, Face.slope, pd, sub_eq_add_neg, fderiv_comp_add_right,
    add_neg_cancel_right]

lemma glyph_echo (a : Face) (s t u : ℝ) : glyph (a.echo s) t = glyph a u := by
  simp only [glyph, Face.sp_center_echo, Face.stamp]
  rw [Face.center_echo, slope_echo]

lemma miss_echo (a : Face) (s : ℝ) (v : Phase) : miss (a.echo s) v = miss a v := by
  rw [miss, Track.dir, glyph_echo _ _ _ (a.center 0)]
  rfl

lemma canon_echo {b : Bow} {s : ℝ} (per : Bichar.shift s b.g = b.g) :
    canon (again b s) = again (canon b) s := by
  have best (w : Aim) : bestSeed (again b s) w = bestSeed b w := by
    have l : (again b s).l w = b.l w + s := by
      simp only [Bow.l, again, Face.center_echo, Pi.add_apply, tx_zero]
      ring
    have r : (again b s).r w = b.r w + s := by
      simp only [Bow.r, again, Face.center_echo, Pi.add_apply, tx_zero]
      ring
    funext v
    simp only [bestSeed, lands, penaltyVec, l, r]
    have eq : ∀ z, z ∈ shell 0 0.1289 ↔ z + tx s 0 ∈ shell 0 0.1289 := by
      simp [shell, sp_add]
    simp only [again, miss_echo, ← ray_shift, ← through_shift s eq, per]
    rfl
  have eq : winning (again b s) = winning b := by
    funext w
    rw [winning, winning, best]
  rw [canon, eq]
  rfl

/-! ## Marked crossings -/

variable [Cal.Device] [Built] [Bench] [Stock] [Colors]

def socketFace [UIdx] (τ : Trial) : Socket → ℤ → Face := Colors.face (factory τ.req)

section
variable [Scope] [UIdx]

def slots (τ : Trial) (p : Span) : Bow where
  src := socketFace τ p.src 0
  dst := socketFace τ p.dst ⌊τ.N (p.node circuit).bank⌋
  g := wind τ
  u := default
  start := default

def flit (τ : Trial) (p : Span) (i : ℤ) : Bow :=
  again (canon (slots τ p)) (cal.time i)

end

@[instance_reducible] def makeRain [Scope] : Rain := ⟨flit⟩

variable [Venue] [Stone]

def motif [UIdx] (w : Cord) : Sight :=
  ⟨sky.p.time w, sky.p.ray w⟩

variable [Scope]

/-- A marked page. The still literally has the prescribed echo and title,
at the marked cord. The sash is also prescribed. -/
structure Mint [Scale] (e : End) (τ : Hy Trial) (n : Hy Node)
    (x : Hy Socket) (i : Hy ℤ) (p : Hy Page) : Prop where
  ok : Seal e τ n p
  socket : hasSocket n e x
  anchor : Ev (p.still.anchor = i)
  title : Ev (p.still.title e = i)
  motif : Ev (p.still.sight e = motif x.cord)
  sash : Ev (p.sash = (reel τ n).atMark (socketFace τ) x i)

@[local_rule] lemma locMint [Scale] (e : End) : local_pred% YY (Mint e) := by
  local_fields; show_local

variable [Cal.Program]

/-- Geometry available at each live trial. -/
class CabinAPI : Prop where
  cabin [Scale] {τ : Hy Trial} : Trial.Live τ → Cabin τ
  mint [Scale] {τ : Hy Trial} {n : Hy Node} {e : End} {x : Hy Socket} :
    Trial.Live τ → hasSocket n e x → ∀ i : Hy ℤ, ∃ p : Hy Page, Mint e τ n x i p

section
variable [Scale] {τ : Hy Trial} {n : Hy Node} {x y : Hy Socket} {i j : Hy ℤ} {p q : Hy Page}

omit [Cal.Program] in
lemma Mint.face {e : End} (h : Mint e τ n x i p) :
    Ev (p.face = socketFace τ x i) :=
  h.sash.mono (congrArg Sash.face)

omit [Cal.Program] in
lemma Mint.matched (l : Mint .stable τ n x i p) (r : Mint .unstable τ n y j q)
    (eq : Ev ((i : ℝ) + τ.N n.bank = j)) :
    Matched τ n p.still q.still ∧ Ev (p.sash.delta q.sash (reel τ n) = 0) := by
  constructor
  · exact fun z => ev_not.mp (z.nz (.of_forall one_ne_zero)) (by
      filter_upwards [l.title, r.title, eq] with _ l r e
      rw [l, r, ← e, add_sub_cancel_left, sub_self])
  · filter_upwards [l.sash, r.sash, eq] with _ l r e
    simp only [Sash.delta, l, r, Reel.atMark, ← e]
    rw [mul_add, add_sub_cancel_left]
    exact sub_self _

end

variable [Sky] [Cal.DeviceOK] [EndAPI] [DAGAPI] [CellAPI] [ReelAPI]
  [ColorsOK] [CabinAPI]

lemma bright_flit [Scale] {τ : Hy Trial} {p : Hy Span} {i j : Hy ℤ}
    (h : Trial.Live τ) (hp : Ev (p.Ok circuit))
    (n : Ev ((i : ℝ) + τ.N (p.node circuit).bank = j)) :
    Bright (p.node circuit) (wind τ) 0 (flit τ p i) ∧
    Ev ((flit τ p i).src = socketFace τ p.src i ∧ (flit τ p i).dst = socketFace τ p.dst j) := by
  have faces : Ev ((flit τ p i).src = socketFace τ p.src i ∧
      (flit τ p i).dst = socketFace τ p.dst j) := by
    filter_upwards [n, ColorsOK.face_add] with _ n k
    have e : τ.N (p.node circuit).bank = ((j-i : ℤ) : ℝ) := by rw [Int.cast_sub, ← n]; ring
    refine ⟨?_, ?_⟩
    · have x := k (factory τ.req) p.src 0 i
      rw [zero_add] at x
      exact x.symm
    · change (Colors.face _ _ ⌊τ.N (p.node circuit).bank⌋).echo (cal.time i) = _
      rw [e, Int.floor_intCast, ← k, sub_add_cancel]
      rfl
  have mu := CabinAPI.cabin h
  have src : hasSocket (p.node circuit) .stable p.src :=
    hp.mono fun a => ⟨a.src, rfl, a.enters⟩
  obtain ⟨_, l⟩ := CabinAPI.mint h src i
  have dst : hasSocket (p.node circuit) .unstable p.dst :=
    hp.mono fun a => ⟨a.dst, a.node, a.exits⟩
  obtain ⟨_, r⟩ := CabinAPI.mint h dst j
  obtain ⟨m, d⟩ := l.matched r n
  obtain ⟨b, a, bright⟩ := m.bright mu l.ok r.ok
  have e : Ev (canon b = flit τ p i) := by
    filter_upwards [mu.tilt, faces, l.face, r.face, a, bright.metric] with _ t f l r a g
    rw [flit, ← canon_echo (Echo.shift t.medium_periodic i)]
    exact canon_same (a.1.trans (l.trans f.1.symm)) (a.2.trans (r.trans f.2.symm)) g
  refine ⟨?_, faces⟩
  uswap bright.canonical h.ok
  exact filter_all _ => Prod.ext ¡d ¡e

theorem makeBowAPI : @BowAPI _ _ _ _ _ _ _ makeRain := by
  let := makeRain
  exact {
    discount := fun t q =>
      have h := CabinAPI.cabin t
      h.discount q (h.floats q)
    bright := bright_flit
    echo := .of_forall (fun _ _ _ => ⟨rfl, rfl⟩)
  }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Geo.makeRain SmoothBranching.CPU.Geo.makeBowAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
