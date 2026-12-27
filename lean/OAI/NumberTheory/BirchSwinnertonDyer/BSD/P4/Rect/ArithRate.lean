module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.ScaleCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Rate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Dilation

/-!
# Rates in arithmetic raw frames

The normalized prices. Take the actual spoke fee in physical units,
charging simultaneously for all primaries on the list, and put
it into displayed units. Margins too are physical, put into displayed units.
Guards can be taken independent of backdrop.

This has the consequence that all prices are identical even across
a change of scale, on any region where depth units have been uniformly
rescaled and displayed widths are unchanged. Crucially, this is true
even if spectator bases and scales change arbitrarily.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open CategoryTheory Limits
open P3.Stars

open Real Wide Filter

namespace Lens
variable (l : Lens)

@[instance_reducible]
def dilation (i : ℝ) : Dilation where
  s := l.factor i
  pos := l.pos _
  val := l.depth i
  down x := x / l.factor i
  pole := l.depths i
  val_eq := l.depth_eq i
  down_eq _ := rfl
  pole_eq _ := by ext; simp [l.depth_eq]

theorem dilation_val (i x) : (l.dilation i).val x = l.depth i x := rfl

end Lens


namespace Site
variable (p : Site)

def weight (C : Context) : ℝ :=
  ∑ Y ∈ p.list, C.model.cost (.plus Y)

theorem weight_nonneg (C : Context) : 0 ≤ p.weight C :=
  Finset.sum_nonneg fun _ _ ↦ C.model.cost_nonneg _

theorem Admits.le_weight {p : Site} {Y : Primary} (hy : p.Admits Y) (C : Context) :
    C.model.cost (.plus Y) ≤ p.weight C :=
  Finset.single_le_sum (f := fun Z ↦ C.model.cost (.plus Z))
    (fun _ _ ↦ C.model.cost_nonneg _) hy.mem

def charge (w : Spoke) := ∑ Y ∈ p.list, w.cost Y

def fullFee (w : Spoke) := Fee.shift (p.charge w) * w.shiftFee

theorem fullFee_apply (w v x) : p.fullFee w v x = w.shiftFee v x + p.charge w v := rfl

@[simp] theorem charge_zero : p.charge 0 = 0 := by simp [charge]

@[simp] theorem fullFee_zero : p.fullFee 0 = 1 := by simp [fullFee]

theorem Admits.le_charge {p : Site} {Y : Primary} (hy : p.Admits Y)
    {w} (hw : Spoke.Valid w) : w.cost Y ≤ p.charge w :=
  Finset.single_le_sum (f := w.cost) (fun _ _ ↦ hw.cost_nonneg _) hy.mem

theorem Admits.le_fullFee {p : Site} {Y : Primary} (hy : p.Admits Y)
    {w} (hw : Spoke.Valid w) : w.primaryFee Y ≤ p.fullFee w :=
  fun v _ ↦ add_le_add le_rfl (hy.le_charge hw v)


theorem fullFee_zoom {z w w'} (hw : Spoke.Zoom z w w') (v x) :
    p.fullFee w' v (z * x) = z * p.fullFee w v x := by
  have : p.charge w' = z • p.charge w := by simp [charge, hw.cost, Finset.smul_sum]
  rw [fullFee_apply, hw.shiftFee, this, Finsupp.smul_apply, smul_eq_mul,
    fullFee_apply, mul_add]

end Site

namespace Backdrop

variable {C : Context} (D : Backdrop C)

/-- Physical star connector. -/
abbrev via (s t : Scene) : Spoke :=
  (D.star s).uniform.connector (D.star t).uniform

theorem via_valid {s t : Scene} (st : s ≤ t) : (D.via s t).Valid :=
  (D.star t).arithmetic_uniform.connector
    ((Aster.uniform_le ..).mpr (D.toLens.star_le_star.mpr st))

/-- Scalar ribbon of a displayed star. -/
abbrev loom (s) := D.ribbon (D.star s)

/-- Primary ribbon of a displayed star and cutoff. -/
abbrev play (Y : Primary) (s : Scene) (c) :=
  (D.loom s).prim Y (D.cut s.root c)

theorem play_valid (Y : Primary) {s : Scene} (hs : Here C s.face) (c) :
    (D.play Y s c).Valid C :=
  D.deed_valid Y (s := D.star s) hs _

@[simp] theorem buffer_play (Y s c) :
    (D.play Y s c).buffer = (D.loom s).buffer := rfl

@[simp] theorem margin_play (Y s c) :
    (D.play Y s c).margin C = C.model.cost (.plus Y) * exp (D.cut s.root c) := by
  change (Wrd.ins ..).margin _ _ = _
  simp


variable (p : Site)

/-- Buffer plus margin at this cutoff. -/
def margin (s : Scene) (c : ℝ) : ℝ :=
  p.weight C * exp (D.cut s.root c) + (D.loom s).buffer

theorem margin_mono (s : Scene) : Monotone (D.margin p s) :=
  fun _ _ h ↦ add_le_add
    (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr ((D.cut_le_cut _).mpr h)) (p.weight_nonneg C)) le_rfl

theorem margin_le {Y} (hy : p.Admits Y) (s c) :
    (D.play Y s c).margin C + (D.play Y s c).buffer ≤ D.margin p s c := by
  simpa only [buffer_play, margin_play, margin] using
    add_le_add (mul_le_mul_of_nonneg_right (hy.le_weight C) (exp_pos _).le) le_rfl

def fee (s t : Scene) : Fee p.cfg.V where
  get v := ((p.fullFee (D.via s t)) v.val).rescale (D.dilation s.root) (D.dilation t.root)
  finite := Set.toFinite _

theorem fee_self {s t : Scene} (e : s.root = t.root) : D.fee p s t = 1 := by
  have : D.via s t = 0 := Aster.connector_same e
  ext v : 1
  simp [fee, this, e]


theorem depth_fee (s t) (v : p.cfg.V) (x) :
    D.depth t.root (D.fee p s t v x) =
    p.fullFee (D.via s t) v.val (D.depth s.root x) :=
  (D.dilation t.root).val_down _

theorem depth_fee_edge (s t) (v : p.cfg.V) (x) :
    D.depth t.root ((D.fee p s t v).edge x) =
    (p.fullFee (D.via s t) v.val).edge (D.depth s.root x) := by
  simp [Toll.edge, depth_fee]

/-- Linear lower bound up to additive constant, on the depth side. -/
theorem fee_speed {s t} (st : s ≤ t) (live : t.mask.Nonempty)
    (v : p.cfg.V) {d} (hd : s.Delay d t) :
    ∃ k, ∀ x, 0 ≤ x → exp d * x - k ≤ (D.fee p s t v).edge x := by
  let w := D.via s t
  let k := w.overhead v.val + p.charge w v.val
  refine ⟨(D.dilation t.root).down k, fun x hx ↦ ?_⟩
  rw [← D.depth_le_depth t.root, D.depth_sub,
    show D.depth t.root ((D.dilation t.root).down k) = k from (D.dilation t.root).val_down _,
    D.depth_eq t.root, D.depth_fee_edge, Toll.edge, p.fullFee_apply, D.depth_eq]
  have pos := mul_nonneg (D.pos s.root).le hx

  have shift := w.shiftFee_nonpos_le v.val (neg_nonpos.mpr pos)
  rw [← mul_assoc, ← D.exp_drift_mul s.root t.root d, mul_assoc]
  have lo := exp_le_exp.mpr (D.toLens.connector_lo st live hd)
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_right lo pos) le_rfl) ?_
  change exp w.lo * _ - (w.overhead _ + p.charge w v.val) ≤
    - (w.shiftFee v.val _ + p.charge w v.val)
  linarith

/-- Normalized prices of the arithmetic performance. -/
def rate : Rate p.cfg where
  ceil s c := (D.dilation s.val.root).down (D.margin p s c - D.width s.val.root)
  floor s c := (D.dilation s.val.root).down (-D.margin p s c - D.width s.val.root)
  mono s _ _ h :=
    (D.dilation _).down_mono (sub_le_sub (D.margin_mono p s h) le_rfl)
  fee s t := D.fee p s t
  free _ _ a := D.fee_self p a.root
  speed v st live d e hd he := by
    obtain ⟨k,lk⟩ := D.fee_speed p st live v hd
    filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop (k / (exp d - exp e)))]
      with h hh
    rw [exp_add]
    exact le_trans (by linarith [(div_le_iff₀
      (sub_pos.mpr (exp_lt_exp.mpr he))).mp hh]) (lk _ (exp_pos _).le)
  guard := bar p
  nonneg c := bar_nonneg c p


theorem depth_ceil (s : p.cfg.Plays) (c) :
    D.depth s.val.root ((D.rate p).ceil s c) =
    D.margin p s c - D.width s.val.root :=
  (D.dilation _).val_down _

theorem depth_floor (s : p.cfg.Plays) (c) :
    D.depth s.val.root ((D.rate p).floor s c) =
    -D.margin p s c - D.width s.val.root :=
  (D.dilation _).val_down _


variable {p} {Y : Primary}

theorem play_high (hy : p.Admits Y) {s c a} (ha : (D.rate p).High s c a) :
    (D.play Y s c).ceil C ≤ deg (D.pole s.val.root a) := by
  rw [Lens.deg_pole]
  have := (D.depth_le_depth s.val.root).mpr ha
  rw [D.depth_ceil] at this
  exact le_trans (sub_le_sub (D.margin_le p hy s c) le_rfl) this

theorem play_low (hy : p.Admits Y) {s c a} (ha : (D.rate p).Low s c a) :
    deg (D.pole s.val.root a) ≤ (D.play Y s c).floor C := by
  rw [Lens.deg_pole]
  have := (D.depth_le_depth s.val.root).mpr ha
  rw [D.depth_floor] at this
  exact this.trans (sub_le_sub (neg_le_neg (D.margin_le p hy s c)) le_rfl)

theorem via_no_cost (hy : p.Admits Y) {s t : p.cfg.Plays} (st : s ≤ t)
    {v} (hv : v ∉ Common.Splaces ℚ p.S) :
    (D.via s t).cost Y v = 0 := by
  cases v with
  | infinite => exact (hv p.arch.property).elim
  | finite q =>
    have hq : q ∉ p.S := fun m ↦ hv (Common.SPlace.rat q m).property

    exact Spoke.cost_good Y (hy.good q hq)
      ((D.toLens.connector_span st t.property).trans (p.guard q hq).le)

theorem play_fee (hy : p.Admits Y) {s t : p.cfg.Plays} (st : s ≤ t)
    (v : p.cfg.V) {x y} (pay : (D.rate p).fee s t v x ≤ y) :
    (D.via s t).primaryFee Y v.val (D.depth s.val.root x) ≤ D.depth t.val.root y :=
  (hy.le_fullFee (D.via_valid st) v.val _).trans <| by
    rw [← D.depth_fee, Lens.depth_le_depth]
    exact pay

theorem play_edge (hy : p.Admits Y) {s t : p.cfg.Plays} (st : s ≤ t)
    (v : p.cfg.V) {x y} (pay : y ≤ ((D.rate p).fee s t v).edge x) :
    D.depth t.val.root y ≤ ((D.via s t).primaryFee Y v.val).edge (D.depth s.val.root x) := by
  rw [← neg_le_neg_iff,Toll.edge,neg_neg,← Lens.depth_neg, ← Lens.depth_neg]
  apply D.play_fee hy st v
  simpa [Toll.edge] using neg_le_neg pay

theorem play_pay (hy : p.Admits Y) {s t : p.cfg.Plays} (st : s ≤ t)
    {a b} (pay : ((D.rate p).fee s t).pay a ≤ b) :
    ((D.via s t).primaryFee Y).pay (D.pole s.val.root a) ≤ D.pole t.val.root b := by
  intro v
  by_cases hv : v ∈ Common.Splaces ℚ p.S
  · let w : p.cfg.V := ⟨v,hv⟩
    change (D.via s t).primaryFee Y w.val (D.pole s.val.root a w.val) ≤
      D.pole t.val.root b w.val
    rw [Lens.pole_val, Lens.pole_val]
    exact D.play_fee hy st w (pay w)
  · simp [D.pole_off _ _ hv,D.via_no_cost hy st hv]


namespace Zoom

variable {D} {E : Backdrop C} {A : Set ℝ} {z : ℝ} (h : D.Zoom E A z) {s t : Scene}
include h

theorem buffer (hs : ↑s.face ⊆ A) :
    (E.loom s).buffer = z * (D.loom s).buffer := by
  unfold Ribbon.buffer
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have m : i ∈ s.face := (Finset.mem_erase.mp hi).2
  change Spoke.cash _ (E.factor s.root) (E.width i) = _
  rw [h.scale _ (hs s.root_mem), h.width _ (hs m)]
  exact (h.spoke hs m).cash _ _

theorem margin (p : Site) (hs : ↑s.face ⊆ A) (c) :
    E.margin p s c = z * D.margin p s c := by
  unfold Backdrop.margin
  rw [h.buffer hs, h.cut (hs s.root_mem), exp_add, exp_log h.pos]
  ring

theorem fee (p : Site) (st : s ≤ t) (ht : ↑t.face ⊆ A) :
    D.fee p s t = E.fee p s t := by
  ext v x
  apply (E.depth_strictMono t.root).injective
  rw [E.depth_fee, h.depth (ht t.root_mem), D.depth_fee,
    h.depth (ht (st.1 s.root_mem))]
  exact (p.fullFee_zoom (h.connector st ht) _ _).symm

theorem ceil {s : p.cfg.Plays} (hs : ↑s.val.face ⊆ A) (c) :
    (D.rate p).ceil s c = (E.rate p).ceil s c := by
  apply (E.depth_strictMono s.val.root).injective
  rw [E.depth_ceil, h.depth (hs s.val.root_mem), D.depth_ceil, h.margin p hs,
    h.width _ (hs s.val.root_mem), mul_sub]


theorem floor {s : p.cfg.Plays} (hs : ↑s.val.face ⊆ A) (c) :
    (D.rate p).floor s c = (E.rate p).floor s c := by
  apply (E.depth_strictMono s.val.root).injective
  rw [E.depth_floor, h.depth (hs s.val.root_mem), D.depth_floor, h.margin p hs,
    h.width _ (hs s.val.root_mem), mul_sub, mul_neg]

theorem rate_fee {s t : p.cfg.Plays} (st : s ≤ t) (ht : ↑t.val.face ⊆ A) :
    (D.rate p).fee s t = (E.rate p).fee s t :=
  h.fee p st ht

end Zoom
end Backdrop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
