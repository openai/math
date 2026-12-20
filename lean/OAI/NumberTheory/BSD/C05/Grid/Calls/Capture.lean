module

public import OAI.NumberTheory.BSD.C05.Grid.Calls.API
public import OAI.NumberTheory.BSD.C05.Grid.Calls.Resolution
public import OAI.NumberTheory.BSD.C05.Var.Border.Profiles
import OAI.NumberTheory.RankCircuits.Cash.Field

/-!
# Capturing calls by growing pencils

The conclusions needed for raising, from `Profiles` and `Art`.
We combine

* defect control,
* curve calculations,
* sharpness,

to get the call data for intervals on a lot, with the lot growing
along `stage`.
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Calls
open Term Paints ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR Filter Topology
open scoped Matrix

variable {M : MarkAlg} {C : Stage} [C.Tensor] {k : C.Scalars Kalg} {W : Ground M C}
variable {κ : Bool → Type} [∀ b, Fintype (κ b)] {P : Plot κ}
variable {ι : Bool → Type} [∀ b, Fintype (ι b)]
variable {X : Bundle W} {A B : X.Cut} {f : Base ι} {b : Bool} {v : ι b → ℝ}

/-! ## Profile identities on the normalized sequence -/

section
variable (m : Plot.Profiles W P) (s : P.Lot) (Z : DCols κ ι)
include m

private theorem len_point (ha : PP s.scope A) (hf : f.val.Point) (i) (T) :
    len (A ((stage s i).ap Z ⟨f,T⟩)) = f.val.b * s.center A := by
  have h := m.ap_point (s := stage s i) (ha.mono (le_stage s i)) Z ⟨f,T⟩ hf
  rw [stage_mult, one_mul, m.center (le_stage s i) ha] at h
  exact h

private theorem len_curve {t : P.Lot} (ha : PP t.scope A)
    (hf : f.val.Direction b v) {i} (le : t ≤ stage s i) (T) :
    len (A ((stage s i).ap Z ⟨f,T⟩)) =
      f.val.b * t.profile A b (Z b *ᵥ v) (sw v T) := by
  have h := m.ap_curve_dir (s := stage s i) (ha.mono le) Z ⟨f,T⟩ hf
  rw [stage_mult, one_mul, m.profile le ha] at h
  exact h

private theorem full (ha : PP s.scope A) :
    FullLengths (fun i => ((stage s i).cut Z (ha.mono (le_stage s i))).sub)
      Z (s.center A) where
  point i _ hf T := (vol_sub ..).trans (len_point m s Z ha hf i T)
  curve i _ _ _ hf hz T := by
    rw [vol_sub, len_curve m s Z ha hf (le_stage s i), hz, Plot.Lot.profile_zero]
    rfl
  profiles f b v hf := by
    have ht := m.tendsto_profile (s := s) ha b (Z b *ᵥ v) 0
    simp only [zero_add] at ht
    exact ⟨_, _, ht, fun i T => (vol_sub ..).trans
      (len_curve m s Z ha hf (le_stage s i) T)⟩

private theorem partial_lengths (ha : PP s.scope A) (hb : PP s.scope B) (hab : A ≤ B) :
    PartialLengths
      (fun i => ((stage s i).cut Z (ha.mono (le_stage s i))).interval
        ((stage s i).cut Z (hb.mono (le_stage s i))))
      Z (s.center B - s.center A) where
  point i _ hf T := by
    rw [vol_interval _ _ _ _ hab, len_point m s Z ha hf, len_point m s Z hb hf, mul_sub]
  curve i _ _ _ hf hz T := by
    rw [vol_interval _ _ _ _ hab, len_curve m s Z ha hf (le_stage s i),
      len_curve m s Z hb hf (le_stage s i), hz, Plot.Lot.profile_zero, Plot.Lot.profile_zero,
      flat, mul_sub, mul_sub]

end

/-! ## Growing brushes -/

section
variable (s : P.Lot) (Z : DCols κ ι) (f) (U : DWidth ι)
variable {p : Index → Brush M ι}
variable (g : Tendsto (fun i => sw v (p i).P) (u : Filter Index) atTop)

private def roll : Film M where
  sweep i := brushSweep (stage s i) Z f U (p i)
  valid σ := by
    obtain ⟨t,h⟩ := P.lot_exists σ
    filter_upwards [stage_eventually s t] with i hi
    exact (brushSweep_valid (stage s i) Z f U (p i)).mono (h.trans hi)
  t i := sw v (p i).P
  grow := g

variable (m : Plot.Profiles W P)
include m

private theorem read (hf : f.val.Direction b v) {t : P.Lot} (ha : PP t.scope A) :
    (roll f s Z U g).Reads A
      (fun x => f.val.b * t.profile A b (Z b *ᵥ v) (sw v U + x)) := by
  filter_upwards [stage_eventually s t] with i hi
  refine ⟨?_, (len_curve m s Z ha hf hi (U + (p i).P)).trans ?_,
    (len_curve m s Z ha hf hi (U + (p i).Q)).trans ?_⟩
  · rw [add_zero]
    exact len_curve m s Z ha hf hi U
  · rw [sw_add]
    rfl
  · rw [sw_add, ← (p i).add, sw_add, two_mul]
    rfl

private theorem read_tail {t : P.Lot} (ha : PP t.scope A)
    (b : Bool) (q : κ b → ℝ) (x r : ℝ) :
    Tail (fun y => r * t.profile A b q (x+y)) (r * t.center A) (r * t.intercept A b q x) :=
  ((m.tendsto_profile ha b q x).const_mul r).congr fun _ => by rw [mul_sub, mul_left_comm r _ (t.center A)]

private theorem euler_limit (hf : f.val.Direction b v) {t : P.Lot} (ha : PP t.scope A) :
    Tendsto (fun i => ((roll f s Z U g).sweep i).e A ⊥) (u : Filter Index)
      (𝓝 (f.val.b * t.intercept A b (Z b *ᵥ v) (sw v U))) :=
  (read f s Z U g m hf ha).euler (read_tail m ha ..)

/-- Availability of spectator scenes at every scope, hence sharpness. -/
private theorem scenes (hf : f.val.Direction b v)
    (hne : Z b *ᵥ v ≠ 0) (pos : 0 < f.val.b) :
    (roll f s Z U g).HasScenes W := by
  intro σ Y K hk
  obtain ⟨t,ht⟩ := P.lot_exists σ
  have h := hk.pp.mono ht
  let q := Z b *ᵥ v
  let z := sw v U
  let S : Side t.ax :=
    ⟨t.mass K,t.B.A,b,t.cross b q,t.tail b q z,f.val.b,pos⟩
  have orig : S.orig = fun x => f.val.b * t.profile K b q (z+x) := by
    funext x
    rw [Plot.Lot.profile, Plot.Lot.tail_add]
    rfl
  refine ⟨_, inferInstance, S, m.cont_mass h, m.mono_mass h, ?_, ?_, ?_⟩
  · rw [orig]
    exact ⟨_,_,read_tail m h ..⟩
  · rw [orig]
    exact read f s Z U g m hf h
  intro c d
  obtain ⟨E⟩ := m.spectator_exists t hne c d
  obtain ⟨w,hw⟩ := E.wall.exists_alt
  let r : Ray E.t.scope := ⟨E.wall,w,hw⟩
  refine ⟨_, r, ht.trans E.le, fun a ha => ?_⟩
  have upd : S.update c d a = fun x =>
      f.val.b * E.t.profile (K.pull (shiftWidth (a • E.wall.cost))) b q (z+x) := by
    have pos : 0 < 1 + a := by cash only [ha]
    funext x
    rw [E.profile h pos, Plot.Lot.tail_add]
    rfl
  rw [upd]
  exact read f s Z U g m hf ((h.mono E.le).pullWidth _)

end

/-! ## Art bridges -/

private theorem zero_call {P : Paint} (c : Variation.Canvas P) {L R : c.Cut} (h : L ≤ R)
    (i : P.I) (x : ℝ) :
    c.call L R (P.probe i 0) (-x) = flat (c.r 0 R - c.r 0 L) x := by
  simp only [Variation.Canvas.call, Paint.probe_zero, Paint.dot_zero_left,
    neg_mul, sub_neg_eq_add, zero_add, flat]
  apply IsGreatest.csSup_eq
  constructor
  · rcases le_total 0 x with hx|hx
    · exact ⟨R,⟨h,le_rfl⟩,by rw [max_eq_left hx]⟩
    · exact ⟨L,⟨le_rfl,h⟩,by simp only [max_eq_right hx, sub_self, mul_zero, zero_mul]⟩
  · rintro _ ⟨U,⟨hl,hr⟩,rfl⟩
    have m := c.r_mono c.zero_mem
    exact mul_le_mul (le_max_left _ _) (sub_le_sub_right (m hr) _)
      (sub_nonneg.mpr (m hl)) (le_max_right _ _)

variable {S : Setting W κ}
variable (m : Plot.Profiles W S.toPlot)
variable (a : S.Art) (s : S.Lot) {L R : S.Cut}

private theorem cut_range (A : S.carrier.Cut) :
    (∃ V : S.Cut, V.val = A) ↔ ∃ σ, PP σ A :=
  ⟨by rintro ⟨V,rfl⟩; exact V.pp, fun h => ⟨⟨A,h⟩,rfl⟩⟩

private def objective (L : S.Cut) (b) (q : κ b → ℝ) (z : ℝ) (R : S.Cut) : ℝ :=
  (Paint.pair κ).probe b q ⬝ₘ (a.d R - a.d L) - (-z) * (a.r 0 R - a.r 0 L)

private theorem objective_eq {t : S.Lot} (hl : L.Here t) (hr : R.Here t)
    (b) (q) (z) :
    objective a L b q z R = t.intercept R.val b q z - t.intercept L.val b q z := by
  rw [objective, Paint.dot_sub_right, Paint.probe_dot, Paint.probe_dot,
    a.intercept_eq _ _ hr, a.intercept_eq _ _ hl]
  cash only

include m

variable (G : CurveGeo ι) (reg : Regular W k) (poly : MonoReady W)
include G reg poly

private theorem growing
    (hl : L.Here s) (hr : R.Here s) (h : L ≤ R)
    (Z : DCols κ ι)
    (hf : f.val.Direction b v) (hne : Z b *ᵥ v ≠ 0)
    (U : DWidth ι) (p : Index → Brush M ι)
    (g : Tendsto (fun i => sw v (p i).P) (u : Filter Index) atTop) :
    Tendsto (fun i => ((roll f s Z U g).sweep i).h0 R.val L.val) (u : Filter Index)
      (𝓝 (f.val.b * a.canvas.call L R ((Paint.pair κ).probe b (Z b *ᵥ v)) (-(sw v U)))) := by
  have pos := G.b_pos f.val
  refine Film.tendsto_call Setting.Cut.val (fun {_ _} => .rfl) cut_range
    (x := L) (y := R)
    (Film.HasScenes.sharp (scenes f s Z U g m hf hne pos) reg.clean poly hl hr h) pos
    (objective a L b (Z b *ᵥ v) (sw v U)) ?_
  intro V hle
  obtain ⟨t,ht,hv⟩ := L.exists_here_pair V
  rw [objective_eq a ht hv, mul_sub]
  exact ((euler_limit f s Z U g m hf hv).sub (euler_limit f s Z U g m hf ht)).congr
    fun i => (Sweep.e_of_le _ hle).symm

/-- The input for raising. -/
theorem realize [C.Strict]
    (hl : L.Here s) (hr : R.Here s) (h : L ≤ R) (Z : DCols κ ι) :
    Rep.CallData k
      (fun i =>
        ((stage s i).cut Z (hl.ge (le_stage s i))).interval
        ((stage s i).cut Z (hr.ge (le_stage s i))))
      u (a.r 0 R - a.r 0 L) Z
      (fun b q t => a.canvas.call L R ((Paint.pair κ).probe b q) (-t)) := by
  obtain ⟨D,hd⟩ := resolution_exists hl hr
  have x := partial_lengths m s Z hl hr h
  rw [a.center_eq _ _ hl, a.center_eq _ _ hr] at x
  refine callData G ?_ x (full m s Z hd.watch_pp) ?_ ?_
  · intro i
    have le := le_stage s i
    exact (hd.mono le).control _ _ (hl.ge le) (hr.ge le) reg
  · exact fun _ => funext (zero_call a.canvas h _)
  · intro f b v hf hne U p g
    exact (growing m a s G reg poly hl hr h Z hf hne U p g).congr fun i =>
      (brushSweep_h0 (stage s i) Z f U (p i)
        (hl.ge (le_stage s i)) (hr.ge (le_stage s i))).symm

end OAI.NumberTheory.BSD.C05.Calls
