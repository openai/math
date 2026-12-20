module
public import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Farm
import OAI.NumberTheory.BSD.RADCOM.C05.Post.TermLength
import OAI.NumberTheory.BSD.RADCOM.C05.Probe.Support
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Lane rank update; lane shift dynamics

Along a rank-one line through positive lane rank, the rank profile is
explicit. For shifts this gives also the expected mass ratio, in terms of
the lane slope. Also continuity and resolvent.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult

open Energy

variable {T : Tower} {C : Sheet} {W : World T C} {v : Dims kindBlocks} {G : Grove C v}
variable {s : Finset ℕ} {l : Lane C}

/-- Capacity at the lane input. -/
def cap (s : Finset ℕ) (l : Lane C) (A : HMat ℕ) : ℝ :=
  (HMat.diagId s).capacity l.face.cost (l.offset + A)

/-- Tangent inverse at the lane input. -/
def H (s : Finset ℕ) (l : Lane C) (A : HMat ℕ) : HMat ℕ :=
  (HMat.diagId s).tinv l.face.cost (l.offset + A)

section
variable [C.Tensor] [C.Length]

public theorem lane_mass (W : World T C) (s) (l : Lane C) (b : Border) :
    b.mass s (l.full W) = b.μ * (l.X W s ∅ b.A).rk := by
  rw [Border.mass, Lane.full_apply, Sheet.Ob.len_full]

public theorem lane_pos {b : Border} (h : 0 < b.μ) (hp : 0 < b.mass s (l.full W)) :
    0 < (l.X W s ∅ b.A).rk :=
  (mul_pos_iff_of_pos_left h).mp <| by rwa [lane_mass] at hp
end

variable [HMat.RegionTheory]

section
variable {b : Border} {p : Finset ℕ}
  (hc : (HMat.diagId s).IsCost l.face.cost)
include hc

omit hc [HMat.RegionTheory] in
private theorem cont₂ {A B D : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D] {f : A → B → D} (hf : Continuous (fun p : A × B => f p.1 p.2))
    {a : HMat ℕ → A} {b : HMat ℕ → B} {X}
    (ha : ContinuousAt a X) (hb : ContinuousAt b X) :
    ContinuousAt (fun Y => f (a Y) (b Y)) X :=
  hf.continuousAt.comp (ha.prodMk hb)

theorem continuousAt_slope (h : b.Flowable p) {X} (hx : Input p X)
    (hp : 0 < cap s l (b.flow p X).A) :
    ContinuousAt (fun Y => (b.flow p Y).slope s l) X := by
  have ht :
      ContinuousAt (fun Y => (HMat.diagId s).tinv l.face.cost (l.offset + (b.flow p Y).A)) X :=
    ContinuousAt.comp (f := fun Y => l.offset + (b.flow p Y).A)
      (hc.continuousAt_tinv hp) (continuousAt_const.add (h.continuousAt_A hx))
  unfold Border.slope
  exact cont₂ (f := (· - ·)) continuous_sub (h.continuousAt_D hx)
    (cont₂ (f := HMat.pull) HMat.continuous_pull ht (h.continuousAt_C hx))

theorem slope_res (h : b.Flowable p) {X Y} (hx : Input p X) (hy : Input p Y)
    (hpx : 0 < cap s l (b.flow p X).A) (hpy : 0 < cap s l (b.flow p Y).A) :
    ((b.flow p X).slope s l).mat - ((b.flow p Y).slope s l).mat =
      ((b.flow p X).slope s l).mat * (Y.mat - X.mat) * ((b.flow p Y).slope s l).mat := by
  have e := hc.tinv_resolvent hpx hpy
  rw [HMat.mat_add, HMat.mat_add, add_sub_add_left_eq_sub, ← neg_sub (b.flow p X).A.mat,
    h.A_res hx hy] at e
  unfold Border.slope
  hmat [e, h.D_res hx hy, h.C_res hx hy, h.C_res hy hx]
end

variable [C.Tensor] [C.Length]
variable [C.Linear KB] [W.Good]
variable [C.Rectangle] [C.ProductLength]

section
variable (hl : l.Valid W s)
include hl

omit [HMat.RegionTheory] in
private theorem cap_pos {A} (ha : W.Valid s A) (hp : 0 < (l.X W s ∅ A).rk) :
    0 < cap s l A := by
  rw [hl.rk_base ha] at hp
  exact pos_of_mul_pos_right hp (Sheet.Ob.rk_nonneg _)

private theorem rank_update {A B} (ha : W.Valid s A) (hb : W.Valid s B)
    (hp : 0 < (l.X W s ∅ A).rk)
    {q : QCol ℕ} (hq : q.Rows s) {t : ℝ} (e : B = A + t • q.cov) :
    (l.X W s ∅ B).rk = (l.X W s ∅ A).rk * max (1 + t * (H s l A).quad q) 0 := by
  rw [hl.rk_base hb, hl.rk_base ha, e, ← add_assoc,
    hl.face.kcost.capacity_cov (cap_pos hl ha hp) (QMat.colLE_diagId.mpr hq),
    ← mul_assoc]
  rfl

/-- Lane length along a ray from positive starting value. -/
public theorem lane_profile {A} (ha : W.Valid s A) (hp : 0 < (l.X W s ∅ A).rk)
    {q : QCol ℕ} (hq : q.Rows s) :
    ∃ c : ℝ, ∀ (t : ℝ) {B}, W.Valid s B → B = A + t • q.cov →
      (l.X W s ∅ B).rk = (l.X W s ∅ A).rk * max (1 + t * c) 0 :=
  ⟨_, fun _ _ hb => rank_update hl ha hb hp hq⟩

private theorem rank_update_pos {A B} (ha : W.Valid s A) (hb : W.Valid s B)
    (hp : 0 < (l.X W s ∅ A).rk) (hp' : 0 < (l.X W s ∅ B).rk)
    {q : QCol ℕ} (hq : q.Rows s) {t : ℝ} (e : B = A + t • q.cov) :
    (l.X W s ∅ B).rk = (l.X W s ∅ A).rk * (1 + t * (H s l A).quad q) := by
  rw [rank_update hl ha hb hp hq e] at hp' ⊢
  rw [mul_pos_iff_of_pos_left hp, lt_max_iff, or_iff_left (lt_irrefl _)] at hp'
  rw [max_eq_left hp'.le]

theorem lane_update {b c : Border} {p} (hb : b.Valid W.k s p) (hc : c.Valid W.k s p)
    (hpb : 0 < (l.X W s ∅ b.A).rk) (hpc : 0 < (l.X W s ∅ c.A).rk)
    {q : QCol ℕ} {t : ℝ} (e : b.Update c q t) :
    c.mass s (l.full W) = b.mass s (l.full W) * (1 + t * (b.slope s l).quad q) := by
  have ea := e.A
  rw [sub_eq_add_neg, ← neg_smul] at ea
  rw [lane_mass, lane_mass, rank_update_pos hl hb.A hc.A hpb hpc (hb.C.rows.mul _) ea,
    e.μ, Border.slope, H]
  hmat [e.pos]
end

namespace Farm

variable (F : Farm W G) {X : Form v}

section
omit [C.Linear KB] [W.Good] [C.Rectangle] [C.ProductLength]

theorem wx (hx : X ∈ F.shift.dom) (a) :
    0 < ((G.carrier.lane a).X W G.root.axes ∅ (weather (G.first W) X).border.A).rk :=
  lane_pos (F.weather_valid (G.first W) hx.1).pos (F.w_pos hx a)

theorem lift_g (hx : X ∈ F.shift.dom) (a) :
    G.coords.lift (F.shift.g X a) =
      (weather (G.first W) X).border.slope G.root.axes (G.carrier.lane a) :=
  F.ok.coords.lift_drop ((F.weather_valid (G.first W) hx.1).border.slope
    (F.ok.carrier.lane a).support)
end

theorem cx (hx : X ∈ F.shift.dom) (a) :
    0 < cap G.root.axes (G.carrier.lane a) (weather (G.first W) X).border.A :=
  cap_pos (F.ok.carrier.lane a) (F.weather_valid (G.first W) hx.1).border.A (F.wx hx a)

set_option maxHeartbeats 800000 in
public theorem lanes : F.shift.Lanes where
  w_zero := F.w_zero
  g_zero := F.g_zero
  cont_g a X hx :=
    let h := continuousAt_slope (F.ok.carrier.lane a).face.kcost F.ok.root.flowable
      (F.push hx.1).input (F.cx hx a)
    (G.coords.drop.continuous.continuousAt.comp
      (h.comp G.coords.lift.continuous.continuousAt)).continuousWithinAt
  update {X} p hx hy a := by
    have e := F.ok.root.flowable.update (F.push hx.1).input (F.push hy.1).input
      (G.coords.col_rows p.idx p.vec) (t := 1)
      (by rw [map_add, Probe.sq, G.coords.lift_sq, one_smul])
    have m := lane_update (F.ok.carrier.lane a)
      (F.weather_valid (G.first W) hx.1).border (F.weather_valid (G.first W) hy.1).border
      (F.wx hx a) (F.wx hy a) e
    rw [one_mul, G.coords.quad_col, ← Form.sq_dot] at m
    exact m
  resolvent {X Y} hx hy a b := by
    change ((F.shift.g Y a - F.shift.g X a) b).mat =
      (F.shift.g Y a b).mat * ((X - Y) b).mat * (F.shift.g X a b).mat
    refine (G.coords.lift_eq_mul_mul_iff _ _ _ _).mp ?_ b
    simp only [map_sub, F.lift_g hx, F.lift_g hy, HMat.mat_sub]
    exact slope_res (F.ok.carrier.lane a).face.kcost F.ok.root.flowable
      (F.push hy.1).input (F.push hx.1).input (F.cx hy a) (F.cx hx a)

end Farm
end OAI.NumberTheory.BSD.RADCOM.C05.Post.Cult
