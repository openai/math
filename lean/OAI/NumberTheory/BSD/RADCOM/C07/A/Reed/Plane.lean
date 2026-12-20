module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Reed.Approx
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Jet
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Matches
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.WallDomain

/-!
# The horizontal plane
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Reed

open Coh Sheet

private lemma cover_det {C : Sheet} {J : Type} {R : WallRep C J}
    {q : C.LocLen} [q.Strict] {k : ℝ} (h : R.IsDet dom q pair k)
    {A} {p r} (hp : dom.Step p) (hr : dom.Step r) (alt : p.Alt r)
    (ha : PD (A - p.wt - r.wt)) :
    (R.X A).full ≤ R.im p A ⊔ R.im r A := by
  let B := A - p.wt - r.wt
  have e : B + r.wt = A - p.wt := sub_add_cancel ..
  have f : B + p.wt = A - r.wt := by unfold B; abel
  have g : B + r.wt + p.wt = A := by rw [e, sub_add_cancel]
  by_cases hk : k = 0
  · have v := closedDom.step (closedDom.step ha.toWidth hr) hp
    change dom.Valid (B + r.wt + p.wt) at v
    rw [g] at v
    exact le_trans (not_ne_iff.mp (fun ne => ((h.nonzero v).mp ne).1 hk)).le bot_le
  · have cov := h.cover (A := B) ha.toWidth hr hp alt.symm
      ((h.nonzero ha.toWidth).mpr ⟨hk, ha.pd⟩)
    rw [g,e,f] at cov
    exact cov.ge

private lemma canopy_det {C : Sheet} {J : Type} {R : WallRep C J}
    {q : C.LocLen} [q.Strict] {k : ℝ} (h : R.IsDet dom q pair k) :
    Canopy R where
  laws := h.laws
  cover {A v j l t u} ha hv ht hu ne :=
    cover_det h (ht.step hv j) (hu.step hv l) ⟨rfl,ne⟩
      (by rw [Wall.wt_mk,Wall.wt_mk]; exact ha)

variable {W : Coh} [W.Coords] {Ps : GoodSet}
  (s : CombStage W Ps) (E : Curve)

def plane : WallRep s.S E.dyadic :=
  match s with
  | .gen => W.hwalls E .E pair
  | .loc p h _ _ => W.hwallsAt E .E pair p h

def pkt (a c : ℝ) (i : ℕ) (j : E.dyadic) (t : ℝ) :=
  s.sp (W.horiz E (diag a c)) (W.hdy E .E (diag a c) i j t)

variable {a c : ℝ}

lemma obj (ha : Bulk a) (hc : Bulk c) :
    (plane s E).X (diag a c) = s.F.ob (W.horiz E (diag a c)) := by
  have h := (ha.both hc).toPD
  cases s with
  | gen => exact W.hwalls_X E .E pair h
  | loc p d _ _ => exact W.hwallsAt_X E .E pair p d h

lemma valuation [W.TorComplete] (ha : Bulk a) (hc : Bulk c) :
    IsRankOn ⊥ ((plane s E).X (diag a c)).full s.q := by
  rw [obj s E ha hc]
  exact s.rank _

variable (good : ∀ p ∈ Ps, E.Good p)
include good

lemma canopy [HWallsAPI] : Canopy (plane s E) := by
  cases s with
  | gen => exact canopy_det (C := W.G) (W.hwalls_det E .E pair)
  | loc p d hp hd => exact canopy_det (C := W.C) (W.hwallsAt_det E .E pair (good p hp) hd)

variable [HJetAPI]
  (ha : Bulk a) (hc : Bulk c)
include ha hc

lemma fans :
    CompatibleFans ⊥ ((plane s E).X (diag a c)).full a c (pkt s E a c 0) (pkt s E a c 2) := by
  rw [obj s E ha hc]
  have f := (stage_hdy s E good (ha.both hc) axes).compat
    (i := 0) (j := 2) (by simp [pair]) (by simp [pair]) (by decide)
  rw [diag_left,diag_right] at f
  exact f

private lemma axis {i : ℕ} (hi : i ∈ pair) (j : E.dyadic)
    {t : ℝ} (ht : Thin t) (lt : t < (diag a c).diagonal i)
    (pd : PD (diag a c - t • (QMat.unitRow i).sq)) :
    shade (plane s E) (diag a c) (QMat.unitRow i) j t = pkt s E a c i j t := by
  obtain ⟨r,rfl⟩ := ht.rat
  rw [Rat.cast_smul_eq_qsmul] at pd
  have h := ha.both hc
  have e := axes i hi
  have nn := Rat.cast_nonneg.mp ht.nn
  cases s with
  | gen =>
    refine (W.hwalls_im_mk E .E pair j pd).trans ?_
    rw [QMat.sq_unitRow]
    exact W.act_axis_im E h hi e (E.dyadic_le_tors j.property) nn lt
  | loc p d hp hd =>
    refine (W.hwallsAt_im_mk E .E pair p d j pd).trans ?_
    rw [QMat.sq_unitRow]
    exact W.actAt_axis_im E (good p hp) hd h hi e j.property nn lt

lemma axisX (j : E.dyadic) {t : ℝ} (ht : Thin t) (lt : t < a) :
    shade (plane s E) (diag a c) x j t = pkt s E a c 0 j t := by
  refine axis s E good ha hc (by simp [pair]) j ht (by rwa [diag_left]) ?_
  change PD (_ - t • x.sq)
  rw [sub_diagX]
  exact ((ha.sub ht lt).both hc).toPD

lemma axisY (j : E.dyadic) {t : ℝ} (ht : Thin t) (lt : t < c) :
    shade (plane s E) (diag a c) y j t = pkt s E a c 2 j t := by
  refine axis s E good ha hc (by simp [pair]) j ht (by rwa [diag_right]) ?_
  rw [QMat.sq_unitRow, show diag a c - t • HMat.diagId {2} = diag a (c-t) by
    rw [diag,diag,sub_smul,add_sub_assoc]]
  exact (ha.both (hc.sub ht lt)).toPD

lemma cell_eq (j : E.dyadic) {b d} (p : Spot a c b d) :
    cell (plane s E) (diag a c) j b d = pkt s E a c 0 j b ⊔ pkt s E a c 2 j d := by
  rw [cell, axisX s E good ha hc j p.thinX p.thanX,
    axisY s E good ha hc j p.thinY p.thanY]

private lemma hit (i : E.dyadic) {b d} (p : Spot a c b d) {v} {j : E.dyadic}
    (hj : (v = δ ∧ j = 0) ∨ (v = η ∧ j = i+i))
    {t} (ht : Thin t) (lt : b+d ≤ t)
    (room : PD (diag a c - t • v.sq)) :
    shade (plane s E) (diag a c) v j t ≤ cell (plane s E) (diag a c) i b d := by
  obtain ⟨r,rfl⟩ := ht.rat
  rw [Rat.cast_smul_eq_qsmul] at room
  let g : ℕ → (Color.E.curve E).Point KB := fun _ => i.val
  let f : ℕ → ℝ := fun k => if k = 0 then b else d
  have hx := E.hit (t := pair) 0 g (by simp [pair]) rfl
  have hy := E.hit (t := pair) 2 g (by simp [pair]) rfl
  have hitRow : Ray v ∧ E.Matches .E pair v j.val g := by
    rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have h := (hx.sub hy).matches axes
      rw [show g 0 = g 2 from rfl, sub_self] at h
      exact ⟨rayδ,h⟩
    · exact ⟨rayη,(hx.add hy).matches axes⟩
  have m : MatchedWall E .E pair pair v j.val r g f := {
    sub := Finset.Subset.refl _
    axes := axes
    ray := hitRow.1
    site := j.property
    nonneg := Rat.cast_nonneg.mp ht.nn
    sites := fun _ _ => i.property
    matched := hitRow.2
    depths := fun _ _ => by unfold f; split; exact p.thinX.nn; exact p.thinY.nn
    total := by simpa [pair,f] using lt
  }
  have join : pair.sup (fun k => pkt s E a c k i (f k)) = cell (plane s E) (diag a c) i b d := by
    rw [cell_eq s E good ha hc i p]
    simp [pair,f]
  rw [← join]
  cases s with
  | gen =>
    exact (W.hwalls_im_mk E .E pair j room).trans_le
      (W.act_wall_matched E (ha.both hc) room m)
  | loc q e hp hd =>
    exact (W.hwallsAt_im_mk E .E pair q e j room).trans_le
      (W.actAt_wall_matched E (good q hp) hd (ha.both hc) room m)

variable [HorizontalAPI]

omit s good ha hc [HJetAPI] in
lemma horiz_axis (W : Coh) [W.Coords] (i : ℕ) {a} (ha : Bulk a) :
    W.horiz E (a • HMat.diagId {i}) = W.unary i a := by
  obtain ⟨r,rfl⟩ := ha.rat
  rw [Rat.cast_smul_eq_qsmul,W.horiz_axis E i (Rat.cast_pos.mp ha.pos)]

omit s good [HJetAPI] in
lemma horiz_diag (W : Coh) [W.Coords] :
    W.horiz E (diag a c) = W.unary 0 a * W.unary 2 c := by
  rw [diag,W.horiz_add E (ha.axis 0).toPD (hc.axis 2).toPD (by simp),
    horiz_axis E W _ ha,horiz_axis E W _ hc]
  norm_num

omit good [HJetAPI] in
lemma q_plane :
    s.q ((plane s E).X (diag a c)).full = s.d * (a*c) := by
  rw [obj s E ha hc,horiz_diag E ha hc W,s.q_hi,W.r_mul,W.r_unary,W.r_unary,
    max_eq_left ha.pos.le,max_eq_left hc.pos.le]
  exact (W.bundle_unary ..).mul (W.bundle_unary ..)

variable [HWallsAPI] [W.TorComplete]

omit ha hc in
lemma geometry : Geometry (plane s E) s.q s.d where
  toCanopy := canopy s E good
  strict hu hv := (valuation s E hu hv).strict.mono (fun _ h => ⟨bot_le,h⟩)
  diag_hit hu hv i p _ _ hj _ ht lt room := hit s E good hu hv i p hj ht lt room
  cell_cost {u v b d} hu hv i p := by
    rw [cell_eq s E good hu hv i p,
      codim_rectangle (valuation s E hu hv).toIsValOn (fans s E good hu hv) i
        ⟨p.thinX.nn,p.thanX.le⟩ ⟨p.thinY.nn,p.thanY.le⟩,
      q_plane s E hu hv, s.q.zero, sub_zero]
    have := hu.pos
    have := hv.pos
    field_simp

lemma direct :
    Single.AxisDirect ⊥ ((plane s E).X (diag a c)).full s.q a c
      (pkt s E a c 0) (pkt s E a c 2) := by
  apply axisDirect (valuation s E ha hc).toIsValOn (fans s E good ha hc)
  intro t S b d ht lt trial j hj
  have sep := (geometry s E good).separate ha hc ht lt trial hj
  refine sep.mono (axisX s E good ha hc j ht lt).le (Finset.Subset.refl _) ?_
  intro i hi
  have p := trial.spot (sub_pos.mpr lt) hc.pos hi
  exact (cell_eq s E good ha hc i
    { p with thanX := p.thanX.trans_le (sub_le_self _ ht.nn) }).le

end OAI.NumberTheory.BSD.RADCOM.Cones.Reed
