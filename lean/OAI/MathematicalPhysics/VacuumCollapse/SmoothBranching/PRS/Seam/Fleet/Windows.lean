module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.FleetBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Gas through windows

PRS I.D.3–6. Consider a trial with freezing windows at every time.

* Chamber hypotheses paid uniformly.
* As a special case, we finish the verification at a station.
* Finite-duration flight limits.
* Backward control of populated rays. In particular,
  no exit through the left edge; and we get cone and duration estimates.
* C¹ limiting statement up through edges of closed deck (positive momenta).
* Low-momentum estimates through both edges.

This gives all individual-trial results (`Trial.arrival` up to load
continuity, `Window.shadow`) and prepares for the panel secant estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Fleet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff FastInstances

open Ultra
open Sphere Sphere.Adia Finish

open SmoothBranching.Extensions Ultra.Extensions
open scoped FilterAll RealArith

open Drift

/-! ## A few estimate tools -/

lemma sat (P : Hy (ℝ → Prop))
    (h : ∀ m : Hy ℝ, Ev (0 < m) → m ⇢ 0 → Ev (P m)) :
    ∃ m : ℝ, 0 < m ∧ Ev (P m) := by
  obtain ⟨s, hs, e⟩ := exists_set_of_near (l := 𝓝[>] (0:ℝ)) P
    fun m hm => h m hm.mem_of_within hm.of_within
  obtain ⟨m, hm, hm'⟩ := Filter.nonempty_of_mem (inter_mem hs self_mem_nhdsWithin)
  exact ⟨m, hm', filter_all _ => (¡e) m hm⟩

lemma tiny_pos : ∃ x : Hy ℝ, Ev (0 < x) ∧ x ⇢ 0 := by
  obtain ⟨x, hx⟩ := exists_near (𝓝[>] (0:ℝ))
  exact ⟨x, hx.mem_of_within, hx.of_within⟩

lemma either_le (u v : Hy ℝ) : Ev (u ≤ v) ∨ Ev (v ≤ u) :=
  ev_or.mp (filter_all _ => le_total ..)

section
variable {u v w : Hy ℝ}

lemma b_of_eq (h : v ≲ w) (he : Ev (u = v)) : u ≲ w := .trans (.of_ev_eq he) h

lemma b_of_le (h : v ≲ w) (he : Ev (0 ≤ u ∧ u ≤ v)) : u ≲ w :=
  .trans (.of_le (ev_and.mp he).1 (ev_and.mp he).2) h

lemma bdiv (h : u ≲ v) : u/v ≲ 1 := by
  simpa only [smul_eq_mul, div_eq_inv_mul] using h.rV.zoomV.rS

lemma of_bdiv (h : u/v ≲ 1) (hv : Ev (v ≠ 0)) : u ≲ v :=
  b_of_eq (h.mulLS (.refl v)) (filter_all _ => (div_mul_cancel₀ _ ¡hv).symm)

lemma of_bpow {n : ℕ} (h : u^n ≲ v^n) (hn : n ≠ 0) : u ≲ v := by
  by_contra hx
  change v ≺ u at hx
  exact StrictBound.not_bound (show v^n ≺ u^n by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp only [pow_succ']
    exact hx.mul_bound (hx.bound.pow m) (filter_all _ => pow_ne_zero _ ¡(hx.nz))) h

lemma of_sq (h : u^2 ≲ 1) : u ≲ 1 :=
  of_bpow (n := 2) (by simpa) (by decide)

lemma clear_tiny (h : u ≲ v) (hv : Ev (0 ≤ v)) (hw : w ⇢ 0) :
    Ev (|w*u| ≤ v) := by
  obtain ⟨C, -, hC⟩ := h
  have e : |w| * C ⇢ 0 := by simpa using hw.norm.mul (.const C)
  filter_upwards [hC, hv, e.ev_lt (.const 1) zero_lt_one] with i h hp he
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
  rw [← mul_assoc, abs_of_nonneg hp]
  exact mul_le_of_le_one_left hp he.le

end

/-! ## Trials -/

structure Trial (d : Deck) (b : Hy Drift) : Prop where
  nice : Ev b.Nice
  covers : ∀ c : Hy ℝ, ∃ T : Station d, Freezes b c T.S T.v

variable {d : Deck}

structure Window (b : Hy Drift) (c : Hy ℝ) (T : Station d) : Prop
    extends Trial d b where
  freezes : Freezes b c T.S T.v

/-- Limit in a window centered at c. -/
structure Seen (c : Hy ℝ) (p : Hy Phase) (P : Phase) : Prop where
  s : p.1.1 - c ⇢ P.1.1
  y : p.1.2 ⇢ P.1.2
  z : p.2 ⇢ P.2

variable {b : Hy Drift} {T : Station d}
  {c t x y z : Hy ℝ} {τ X Y Z : ℝ}
  {p : Hy Phase} {P : Phase}

lemma Trial.at_time (h : Trial d b) (c : Hy ℝ) :
    ∃ T : Station d, Window b c T := by
  obtain ⟨T, hT⟩ := h.covers c
  exact ⟨T, h, hT⟩

lemma Seen.unique {Q : Phase} (h : Seen c p P) (h' : Seen c p Q) : P = Q :=
  Prod.ext (Prod.ext (h.s.unique h'.s) (h.y.unique h'.y)) (h.z.unique h'.z)

lemma Seen.congr {q : Hy Phase} (h : Seen c p P) (he : Ev (p = q)) : Seen c q P :=
  ⟨h.s.congr (filter_all _ => by rw [¡he]),
   h.y.congr (filter_all _ => by rw [¡he]), h.z.congr (filter_all _ => by rw [¡he])⟩

lemma sub0 (c : Hy ℝ) : c-c ⇢ 0 :=
  (Near.const 0).congr (filter_all _ => (sub_self _).symm)

lemma add_center (c : Hy ℝ) (ht : t ⇢ τ) : c+t-c ⇢ τ :=
  ht.congr (filter_all _ => (add_sub_cancel_left ..).symm)

namespace Window
variable (h : Window b c T)
include h

lemma height (ht : t-c ≲ 1) :
    b.h t ⇢ T.S.h ∧ b.hd t ⇢ 0 := by
  simpa only [add_sub_cancel] using h.freezes.h _ ht

lemma y_lim (ht : t-c ⇢ τ) (hx : x ⇢ X) : b.y t x ⇢ T.S.y X :=
  (h.height ht.bS).1.mul (hx.sub (.const _))

lemma point (ht : t-c ⇢ τ) (hx : x ⇢ X) (hz : z ⇢ Z) :
    Seen c (b.point t x z) (T.b.point τ X Z) := ⟨ht, h.y_lim ht hx, hz⟩

lemma x_lim (ht : t-c ⇢ τ) (hy : y ⇢ Y) : b.x t y ⇢ T.b.x τ Y :=
  (Near.const 1).add (hy.div (h.height ht.bS).1 T.S.h_pos.ne')

lemma col (hp : Seen c p P) : b.col p ⇢ T.b.col P :=
  h.x_lim hp.s hp.y

lemma coords_lim (ht : t-c ⇢ τ) (hy : y ⇢ Y) :
    coords b.pot (t, y) ⇢ coords T.v (τ, Y) := by
  simpa only [add_sub_cancel] using h.freezes.pot _ _ (ht.prodMk hy)

/-! ## Chamber inequalities

MVT for q and k gives `alpha_err`. Then if displacement from horizon
is tiny, α is close to -k; otherwise it has a manifestly positive
limit. This pays the chamber hypotheses at any time by considering
a window there. Use saturation to get uniform standard constants.
-/

lemma alpha_err (hy : y ⇢ Y) :
    b.alpha c y + b.pot.k (c, y) ≲ b.gap c y := by
  obtain ⟨w, hw⟩ := ev_exists.mp (show Ev (∃ w ∈ uIcc (-b.h c) y,
      b.alpha c y = -b.pot.k (c, w)) from
    filter_all _ => (¡(h.nice)).alpha_eq ..)
  obtain ⟨u, hu⟩ := ev_exists.mp (show Ev (∃ u ∈ uIcc w y,
      b.pot.k (c, y) - b.pot.k (c, w) = b.pot.ky (c, u)*(y-w)) from
    filter_all _ => mvt _ _ _ _ fun _ _ => (¡(h.nice)).good'.dk ..)
  obtain ⟨_, -, hu'⟩ := (h.height (sub0 c).bS).1.neg.uIccS hy (w := u) (filter_all _ =>
    uIcc_subset_uIcc (¡hw).1 right_mem_uIcc (¡hu).1)
  have hd : y-w ≲ b.gap c y := .of_abs_le (filter_all _ => by
    rw [gap, ← sub_neg_eq_add]
    exact abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc (¡hw).1 right_mem_uIcc))
  have hk : b.pot.ky (c, u) ≲ 1 := (h.coords_lim (sub0 c) hu').snd.snd.bS
  exact b_of_eq (hk.mulLS hd) (filter_all _ => by rarith [(¡hw).2, (¡hu).2])

lemma alpha_pos (hy : y ⇢ Y) (hx : T.b.x 0 Y ∈ d.J) :
    ∃ a, 0 < a ∧ b.alpha c y ⇢ a := by
  obtain ⟨hh, hd⟩ := h.height (sub0 c).bS
  have hg : b.gap c y ⇢ Y + T.S.h := hy.add hh
  by_cases he : Y = -T.S.h
  · subst Y
    have hk : -b.pot.k (c, y) ⇢ -T.v.k (0, -T.S.h) :=
      (h.coords_lim (sub0 c) hy).snd.fst.neg
    rw [T.root_k, neg_neg] at hk
    rw [neg_add_cancel] at hg
    refine ⟨_, T.κ_pos, hk.of_diffV ?_⟩
    simp only [sub_neg_eq_add]
    exact ((h.alpha_err hy).trans_strict hg.tinyS).zeroS
  have hq : b.pot.q (c, y) ⇢ T.S.r.q Y := by
    rw [← (T.pot (p := ((0, Y), 0)) hx).1]
    exact (h.coords_lim (sub0 c) hy).fst
  refine ⟨T.S.r.q Y / (Y + T.S.h), ?_, ?_⟩
  · rcases Ne.lt_or_gt he with hn|hp
    · exact div_pos_of_neg_of_neg (T.S.q_neg hn) (by rarith [hn])
    · exact div_pos (T.S.q_pos hp (T.chart (p := ((0, Y), 0)) hx)) (by rarith [hp])
  · have hne : Y + T.S.h ≠ 0 := fun hh => he (by rarith [hh])
    have l := (hq.add hd).div hg hne
    rw [add_zero] at l
    exact l.congr (filter_all _ => (ite_eq_right ¡(hg.ev_ne (.const 0) hne)).symm)

lemma chamberAt {m : Hy ℝ} (hm : m ⇢ 0) (hm' : Ev (0 < m))
    (hx : Ev (b.x c y ∈ d.J)) :
    Ev (b.ChamberAt m m⁻¹ c y) := by
  obtain ⟨X, hX, l⟩ := d.compact.exists_near hx
  let Y := T.S.y X
  have hy : y ⇢ Y :=
    (h.y_lim (sub0 c) l).congr (filter_all _ => (¡(h.nice)).yx ..)
  have hxy : T.b.x 0 Y ∈ d.J := (T.nice.xy 0 X).symm ▸ hX
  obtain ⟨a, ha, hα⟩ := h.alpha_pos hy hxy
  have neg : Ev (b.gap c y ≤ 0 → m < -b.pot.k (c, y)) := by
    rw [ev_imp]
    intro hn
    have hg := hy.add (h.height (sub0 c).bS).1
    have e := hg.le (.const 0) hn
    have hk : -b.pot.k (c, y) ⇢ -T.S.r.k Y := by
      rw [← (T.pot (p := ((0, Y), 0)) hxy).2]
      exact (h.coords_lim (sub0 c) hy).snd.fst.neg
    exact hm.ev_lt hk (neg_pos.mpr (T.S.k_neg (by rarith [e])))
  have herr : b.alpha c y + b.pot.k (c, y) ≲ b.alpha c y * |b.gap c y| := by
    simpa only [one_mul] using
      (hα.ibS ha.ne').mul ((h.alpha_err hy).trans (abs_same _).2)
  have err := clear_tiny herr (filter_all _ =>
    mul_nonneg (¡(hα.ev_pos ha)).le (abs_nonneg _)) hm
  filter_upwards [hm', hm.ev_lt hα ha, neg, err] with i hp rate neg err
  refine ⟨rate, neg, ?_⟩
  rw [mul_assoc, le_inv_mul_iff₀ hp]
  rwa [abs_mul, abs_of_pos hp] at err

lemma collarAt {R m : Hy ℝ} (hR : R ⇢ d.right) (hm : m ⇢ 0)
    (hx : Ev (x ∈ Icc 1 R)) :
    Ev (m < b.speed c x ∧ 0 < b.q c x) := by
  obtain ⟨X, hX, l⟩ := (Near.const 1).rectS hR hx
  have hd : X ∈ d.J := ⟨d.one_mem.1.trans hX.1, hX.2⟩
  have q : b.q c x ⇢ T.S.r.q (T.S.y X) := by
    rw [← (T.ref_ok.pot 0 X hd).1]
    exact (h.coords_lim (sub0 c) (h.y_lim (sub0 c) l)).fst
  have qp : 0 < T.S.r.q (T.S.y X) := by
    apply T.S.q_pos _ (T.ref_ok.safe.mem hd)
    rw [← T.S.y_zero]
    exact T.S.y_strict (zero_lt_one.trans_le hX.1)
  obtain ⟨hh, hd'⟩ := h.height (sub0 c).bS
  have s := (q.sub (hd'.mul (l.sub (.const 1)))).div hh T.S.h_pos.ne'
  rw [zero_mul, sub_zero] at s
  exact ev_and.mpr ⟨hm.ev_lt s (div_pos qp T.S.h_pos), q.ev_pos qp⟩

end Window

namespace Trial
variable (h : Trial d b)
include h

lemma chamber : ∃ m L : ℝ, 0 < m ∧ Ev (b.Chamber d m L) := by
  obtain ⟨m, hp, he⟩ := sat (fun m => b.Chamber d m m⁻¹) fun m mp ml => by
    have hc : Ev (∀ c y, b.x c y ∈ d.J → b.ChamberAt m m⁻¹ c y) :=
      ev_forall.mpr fun c => ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
        (h.at_time c).choose_spec.chamberAt ml mp hx
    exact filter_all _ => ⟨¡(h.nice), ¡mp, inv_pos.mpr ¡mp, ¡hc⟩
  exact ⟨m, _, hp, he⟩

lemma collar {R : Hy ℝ} (hR : R ⇢ d.right) :
    ∃ m : ℝ, 0 < m ∧ Ev (b.Collar R m) :=
  sat _ fun m mp ml => by
    have hc : Ev (∀ c x, x ∈ Icc 1 R → m < b.speed c x ∧ 0 < b.q c x) :=
      ev_forall.mpr fun c => ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
        (h.at_time c).choose_spec.collarAt hR ml hx
    exact filter_all _ => ⟨¡(h.nice), ¡mp,
      fun _ _ hx => ((¡hc) _ _ hx).1, fun _ _ hx => ((¡hc) _ _ hx).2⟩

lemma height (c : Hy ℝ) : b.h c ≐ 1 := by
  obtain ⟨T, hT⟩ := h.at_time c
  have hh := (hT.height (sub0 c).bS).1
  exact ⟨hh.bS, hh.ibS T.S.h_pos.ne'⟩

lemma gap (p : Hy Phase) (t : Hy ℝ) : b.G p t ≐ b.X p t := by
  refine .trans (.of_ev_eq (filter_all _ => (¡(h.nice)).G_eq p t)) ?_
  simpa only [one_mul] using (h.height t).mul (.refl (b.X p t))

end Trial

/-! ## Application to the frozen station itself -/

namespace Station

variable (T : Station d)

lemma trial : Trial d T.b where
  nice := ev_const.mpr T.nice
  covers c := by
    refine ⟨T, ⟨fun _ _ => ⟨.const _, .const _⟩, ?_, ?_, ?_⟩⟩
    · intro x y hy
      have co : Continuous (coords T.v) :=
        T.good.cont_q.prodMk (T.good.cont_k.prodMk T.good.cont_ky)
      exact (hy.map_nhds co.continuousAt).congr (filter_all _ =>
        (T.ref_ok.stationary y.1 y.2).trans (T.ref_ok.stationary _ _).symm)
    · intro t z _
      exact (T.nice.feed.contDiffAt (x := (t, z))).tendsCAt
    · intro u z _ hz hp
      have m : Ev (Marked (T.S.r.q 0) z) :=
        filter_all _ => Marked.of_pop T.S.zero_mem ¡hp
      obtain ⟨w, -, l⟩ := isCompact_Icc.exists_near (x := z) (filter_all _ =>
        ⟨(¡hz).le, (¡m).upper⟩)
      have mw : Marked (T.S.r.q 0) w :=
        l.closed (Marked.closed continuous_const continuous_id) m
      exact ⟨_, l, mw.pos T.S.q_seam, mw⟩

lemma hit (hp : 0 < P.2) (hm : T.mark P) (hx : T.b.col P ∈ d.J) :
    ∃ t, T.b.Y P t = 0 := by
  obtain ⟨_, -, hc⟩ := T.trial.collar (.const _)
  obtain ⟨_, _, -, hg⟩ := T.trial.chamber
  exact T.hit_of_bounds (ev_const.mp hc) (ev_const.mp hg) hp hm hx

lemma root_eq (hx : T.b.col P ∈ d.J) :
    T.b.root P = T.S.r.f P.1.2 P.2 := by
  obtain ⟨_, -, hc⟩ := T.trial.collar (.const _)
  obtain ⟨_, _, -, hg⟩ := T.trial.chamber
  exact T.match_of_bounds (ev_const.mp hc) (ev_const.mp hg) hx

end Station

/-! ## Translated flight limits -/

def localPt (c : ℝ) (p : Phase) : Phase := ((p.1.1-c, p.1.2), p.2)

def absolute (c : ℝ) (p : Phase) : Phase := ((c+p.1.1, p.1.2), p.2)

lemma abs_local (c p) : absolute c (localPt c p) = p := by
  simp only [absolute, localPt, add_sub_cancel]

lemma Seen.localPt_lim (hp : Seen c p P) : localPt c p ⇢ P :=
  (hp.s.prodMk hp.y).prodMk hp.z

lemma seen_abs (c : Hy ℝ) (hp : p ⇢ P) : Seen c (absolute c p) P :=
  ⟨add_center c hp.fst.fst, hp.fst.snd, hp.snd⟩

lemma fderiv_absolute {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Phase → E) (c : ℝ) (p : Phase) :
    fderiv ℝ (fun q => f (absolute c q)) (localPt c p) = fderiv ℝ f p := by
  have e : absolute c = fun q => ((c, 0), 0) + q := by
    funext q
    rcases q with ⟨⟨s, y⟩, z⟩
    simp [absolute]
  rw [e, fderiv_comp_add_left, ← congrFun e, abs_local]

section Flight
variable [FlowAPI]

namespace Window
variable (h : Window b c T)
include h

lemma flight (w : Phase × ℝ) :
    At 1 (fun v : Phase × ℝ =>
      (b.Y (absolute c v.1) (c+v.2), b.age (absolute c v.1) (c+v.2)))
      (fun v => (T.b.Y v.1 v.2, T.b.age v.1 v.2)) w := by
  have hg : Ev (∃ K, b.pot.Good K) := filter_all _ => (¡(h.nice)).good
  have cs : ContDiffAt ℝ 1 (fun v : Phase × ℝ => (square v.1, v.2)) w :=
    (square_cd.comp contDiff_fst |>.prodMk contDiff_snd).contDiffAt
  exact cs.tendsCAt.andThen (FlowAPI.gain hg T.good h.freezes.pot _)

lemma momentum (w : Phase × ℝ) :
    At 1 (fun v : Phase × ℝ => b.Z (absolute c v.1) (c+v.2))
      (fun v => T.b.Z v.1 v.2) w :=
  tendsCAt_fst.snd.mul ((h.flight w).snd.post Real.contDiff_exp.contDiffAt)

lemma flight_lim (hp : Seen c p P) (ht : t-c ⇢ τ) :
    (b.Y p t, b.age p t) ⇢ (T.b.Y P τ, T.b.age P τ) :=
  ((h.flight _).near (hp.localPt_lim.prodMk ht)).congr
    (filter_all _ => by dsimp only; rw [abs_local, add_sub_cancel])

lemma seen_ray (hp : Seen c p P) (ht : t-c ⇢ τ) :
    Seen c (b.ray p t) (T.b.ray P τ) :=
  ⟨ht, (h.flight_lim hp ht).fst, hp.z.mul (h.flight_lim hp ht).snd.expS⟩

lemma X_lim (hp : Seen c p P) (ht : t-c ⇢ τ) : b.X p t ⇢ T.b.X P τ :=
  h.col (h.seen_ray hp ht)

lemma step (P : Phase) :
    At 1 (fun q => ((-c, 0), 0) + b.step (absolute c q)) T.b.step P := by
  have du : At 1 (fun q : Phase => q.1.1+1) (fun q => q.1.1+1) P :=
    tendsCAt_fst.fst.add tendsCAt_fixed
  have d := tendsCAt_id.prodMk du
  refine ((du.prodMk (d.andThen (h.flight _).fst)).prodMk
    (d.andThen (h.momentum _))).congr ?_ (.of_forall fun _ => rfl)
  refine .of_forall fun ⟨i, q⟩ => ?_
  simp [Drift.step, ray, absolute, add_assoc]

lemma jac (hp : Seen c p P) : b.jacStep p ⇢ T.b.jacStep P :=
  (((h.step P).fderiv_right (m := 0) (by decide)).near hp.localPt_lim).congr
    (filter_all _ => by rw [fderiv_const_add, fderiv_absolute]; rfl)

end Window

end Flight

/-! ## Long arcs

Work at a populated hit; `p` identifies the trajectory, `t` the hit
time, `s` a starting time on that trajectory. We do not assume the
arc stays in the deck. Our target for s in a given window and x
through the positive edge halo: `Land`, giving z*(t-s) bounded, x ≲ z,
and a marked limit (possibly z=0).

* `short`: finite-duration case. Hit end marked in limit by the
  feed hypothesis on this window. Thus pull back along the limiting
  trajectory, marked by energy conservation.
* `long`: if s≤t and the arc stays in the deck, chamber estimates,
  using a freezing window at t, show z*(t-s) bounded and x ≲ z.
  If duration huge then z and x tiny, so automatically marked in limit.
* `no_exit`: the trajectory going backwards from t stays in the deck:
  else at last crossing apply `long` to the truncated arc. But its
  marked limit can't have x equal to the left edge, contradiction.
* If s≥t, collar bounds reduce to `short`.

This verifies applicability of the smoothness criterion and also
tracks support in any window.
-/

variable {s : Hy ℝ}

/-- Up to and through right endpoint (no lower bound needed). -/
def Below (d : Deck) (x : Hy ℝ) : Prop :=
  ∃ R : Hy ℝ, R ⇢ d.right ∧ Ev (x ≤ R)

lemma Below.of_mem (hx : Ev (x ∈ d.J)) : Below d x :=
  ⟨d.right, .const _, filter_all _ => (¡hx).2⟩

lemma Below.of_lim (hx : x ⇢ X) (hX : X ≤ d.right) : Below d x :=
  ⟨max x d.right, by simpa only [max_eq_right hX] using hx.max (.const d.right),
    filter_all _ => le_max_left ..⟩

lemma Below.le (h : Below d x) (hx : x ⇢ X) : X ≤ d.right := by
  obtain ⟨_, hR, e⟩ := h
  exact hx.le hR e

lemma Below.congr (h : Below d x) (he : Ev (x = y)) : Below d y := by
  obtain ⟨R, hR, e⟩ := h
  exact ⟨R, hR, filter_all _ => (¡he).symm.trans_le ¡e⟩

structure Land (T : Station d) (b : Hy Drift) (c : Hy ℝ)
    (p : Hy Phase) (s t : Hy ℝ) : Prop where
  cost : b.Z p s * (t-s) ≲ 1
  cone : b.X p s ≲ b.Z p s
  shadow : ∃ P, Seen c (b.ray p s) P ∧ T.mark P

structure Loaded (b : Hy Drift) (p : Hy Phase) (t : Hy ℝ) : Prop where
  pop : Ev (b.root p ≠ 0)
  hit : Ev (b.Y p t = 0)

lemma Loaded.pos (g : Loaded b p t) : Ev (0 < p.2) :=
  filter_all _ => root_pos_z ¡(g.pop)

namespace Window

variable (h : Window b c T) (g : Loaded b p t)
include h g

lemma end_seen (ht : t-c ≲ 1) :
    ∃ P, Seen c (b.ray p t) P ∧ T.mark P ∧ 0 < P.2 := by
  obtain ⟨τ, lt⟩ := ht.nearS
  obtain ⟨z, lz, hz, m⟩ := h.freezes.marked (t-c) (b.Z p t) ht
    (filter_all _ => b.Z_pos ¡(g.pos) t) (filter_all _ => by
      rw [add_sub_cancel]
      exact (¡(h.nice)).pop_feed ¡(g.pop) ¡(g.hit))
  refine ⟨((τ, 0), z), ⟨lt, (Near.const 0).congr (filter_all _ => (¡(g.hit)).symm), lz⟩,
    ?_, hz⟩
  change Marked (T.v.q (τ, 0)) z
  rw [T.seam_q]
  exact m

lemma short [FlowAPI] (hs : s-c ≲ 1) (ht : t-s ≲ 1) :
    Land T b c p s t := by
  have htc : t-c ≲ 1 := by simpa only [sub_add_sub_cancel] using ht.add hs
  obtain ⟨P, lp, mp, pos⟩ := h.end_seen g htc
  obtain ⟨σ, ls⟩ := hs.nearS
  have l : Seen c (b.ray p s) (T.b.ray P σ) :=
    (h.seen_ray lp ls).congr (filter_all _ => (¡(h.nice)).ray_ray ..)
  exact
    ⟨l.z.bS.mulLS ht,
      (h.col l).bS.trans (l.z.ibS (T.b.Z_pos pos σ).ne'),
      _, l, (T.mark_ray pos σ).mpr mp⟩

end Window

namespace Trial

variable (h : Trial d b) (g : Loaded b p t)
include h

lemma bounded_G (hx : Ev (b.X p s ∈ d.J)) : b.G p s ≲ 1 := by
  obtain ⟨_, -, l⟩ := d.compact.exists_near hx
  exact (h.gap p s).1.trans l.bS

include g

lemma terminal : b.Z p t ≐ 1 := by
  obtain ⟨_, hT⟩ := h.at_time t
  obtain ⟨_, l, -, hp⟩ := hT.end_seen g (sub0 t).bS
  exact ⟨l.z.bS, l.z.ibS hp.ne'⟩

lemma stretch (hs : Ev (s ≤ t))
    (hi : Ev (∀ r ∈ Icc s t, b.X p r ∈ d.J)) :
    b.Z p s * (t-s) ≲ 1 ∧ b.X p s ≲ b.Z p s := by
  obtain ⟨m, L, mp, hc⟩ := h.chamber
  have zp : Ev (0 < b.Z p s) := filter_all _ => b.Z_pos ¡(g.pos) s
  have zt := h.terminal g
  have gt := h.bounded_G (s := t) (p := p)
    (filter_all _ => (¡hi) t ⟨¡hs, le_rfl⟩)
  constructor
  · obtain ⟨_, l⟩ := ((Bound.const L).mulLS gt.abs).nearS
    have rhs : b.Z p t * Real.exp (L * |b.G p t|) / m ≲ 1 := by
      simp only [div_eq_mul_inv]
      exact (zt.1.mulLS l.expS.bS).mulRS (.const _)
    refine b_of_le rhs ?_
    filter_upwards [hc, g.pos, hs, zp, hi] with i hh hp hs zp hi
    refine ⟨mul_nonneg zp.le (sub_nonneg.mpr hs), (le_div_iff₀ mp).mpr ?_⟩
    rarith [hh.growth hp hs hi, Real.add_one_le_exp (m*(t-s)) * zp, zp]
  obtain ⟨r, hr⟩ := ev_exists.mp (show Ev (∃ r ∈ Icc s t,
      |b.G p s| / b.Z p s ≤
        |b.G p r| / b.Z p r * Real.exp ((L+1)*|b.G p r|) ∧
      (r = t ∨ (|b.G p r| / b.Z p r)^2 ≤ (1+(L+1)*|b.G p r|) / 2 / m)) from
    filter_all _ => (¡hc).cone ¡(g.pos) ¡hs ¡hi)
  have gb := h.bounded_G (s := r) (p := p) (filter_all _ => (¡hi) _ (¡hr).1)
  obtain ⟨_, l⟩ := (gb.abs.const_mul (L+1)).nearS
  have u : |b.G p r| / b.Z p r ≲ 1 := by
    rw [ev_and, ev_and, ev_or] at hr
    rcases hr.2.2 with e|e
    · exact b_of_eq (bdiv (gt.abs.trans zt.2)) (filter_all _ => by rw [¡e])
    · apply of_sq
      exact b_of_le ((((Near.const 1).add l).div (.const 2) (by norm_num)).div
        (.const m) mp.ne').bS (filter_all _ => ⟨sq_nonneg _, ¡e⟩)
  refine (h.gap p s).2.trans ((abs_same _).2.trans (of_bdiv ?_ (filter_all _ => (¡zp).ne')))
  exact b_of_le (u.mulLS l.expS.bS) (filter_all _ =>
    ⟨div_nonneg (abs_nonneg _) (¡zp).le, (¡hr).2.1⟩)

end Trial

section Support
variable [FlowAPI]

lemma Window.long (h : Window b c T) (g : Loaded b p t)
    (hs : s-c ≲ 1) (hst : Ev (s ≤ t))
    (hi : Ev (∀ r ∈ Icc s t, b.X p r ∈ d.J)) :
    Land T b c p s t := by
  by_cases ht : t-s ≲ 1
  · exact h.short g hs ht
  obtain ⟨cost, cone⟩ := h.stretch g hst hi
  have tiny : b.Z p s ≺ 1 := by
    intro hn
    apply ht
    have step := hn.mul (.refl (t-s))
    simp only [one_mul] at step
    exact step.trans cost
  obtain ⟨σ, l⟩ := hs.nearS
  refine ⟨cost, cone, T.horizon σ, ?_, ?_⟩
  · rw [← T.point_horizon]
    exact (h.point l (cone.trans_strict tiny).zeroS tiny.zeroS).congr
      (filter_all _ => (¡(h.nice)).point_col (b.ray p s))
  · change Marked (T.v.q (σ, -T.S.h)) 0
    rw [T.root_q]
    norm_num [Marked]

omit [FlowAPI] in
lemma last_crossing {f : ℝ → ℝ} (hc : Continuous f)
    {s t x : ℝ} (hst : s ≤ t) (hs : f s ≤ x) (ht : x ≤ f t) :
    ∃ r ≤ t, f r = x ∧ ∀ v ∈ Icc r t, x ≤ f v := by
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc hst hc.continuousOn ⟨hs, ht⟩
  obtain ⟨r, ⟨hr, er⟩, mx⟩ := (isCompact_Icc.inter_right (isClosed_eq hc continuous_const))
    |>.exists_isMaxOn ⟨u, hu, e⟩ continuousOn_id
  change f r = x at er
  refine ⟨r, hr.2, er, ?_⟩
  intro v hv
  by_contra! hn
  obtain ⟨w, hw, ew⟩ := intermediate_value_Icc hv.2 hc.continuousOn ⟨hn.le, ht⟩
  have e : r = v := le_antisymm hv.1 (hw.1.trans
    (mx ⟨⟨hr.1.trans (hv.1.trans hw.1), hw.2⟩, ew⟩))
  exact hn.ne (e ▸ er)

namespace Trial

variable (h : Trial d b)
include h

lemma no_exit (g : Loaded b p t) :
    Ev (∀ s ≤ t, d.left < b.X p s) := by
  refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ?_
  by_contra hn
  have hs' := ev_not.mpr hn
  obtain ⟨r, hr⟩ := ev_exists.mp (show Ev (∃ r ≤ t, b.X p r = d.left ∧
      ∀ v ∈ Icc r t, d.left ≤ b.X p v) from
    filter_all _ => last_crossing ((¡(h.nice)).cont_X p) ¡hs (not_lt.mp ¡hs')
      (d.one_mem.1.trans ((¡(h.nice)).X_eq_one.mpr ¡(g.hit)).ge))
  obtain ⟨T, hT⟩ := h.at_time r
  obtain ⟨P, l, m⟩ := (hT.long g (sub0 r).bS (ev_and.mp hr).1 (filter_all _ =>
    fun v hv => ⟨(¡hr).2.2 v hv,
      (((¡(h.nice)).before ¡(g.hit)).mpr hv.2).trans d.one_mem.2⟩)).shadow
  exact T.avoids_left m ((hT.col l).eq_of_const (filter_all _ => (¡hr).2.1))

lemma stays (g : Loaded b p t) : Ev (∀ s ≤ t, b.X p s ∈ d.J) :=
  filter_all _ => fun s hs =>
    ⟨((¡(h.no_exit g)) s hs).le,
      (((¡(h.nice)).before ¡(g.hit)).mpr hs).trans d.one_mem.2⟩

lemma left_pop (g : Loaded b p t) : Ev (d.left ≤ b.col p) :=
  filter_all _ => by
    rcases le_total p.1.1 t with hst|hts
    · rw [← X_self]; exact ((¡(h.stays g)) _ hst).1
    · exact d.one_mem.1.trans (((¡(h.nice)).after' ¡(g.hit)).mpr hts)

lemma contains : Ev (b.Contains d) := by
  obtain ⟨_, -, hc⟩ := h.collar (.const _)
  unfold Contains
  refine ev_forall.mpr fun p => ev_forall.mpr fun t => ev_imp.mpr fun hx =>
    ev_imp.mpr fun hp => ev_imp.mpr fun ht => ?_
  have hl := h.stays (p := p) (t := t) ⟨hp, ht⟩
  filter_upwards [h.nice, hc, hx, ht, hl] with i hb hc hx ht hl
  rcases le_total (b.col p) 1 with h|h
  · exact hb.inside h ht fun _ hs => (hl _ hs.2).1
  · exact hc.inside ⟨h, hx.2⟩ hx ht

end Trial

lemma Window.land (h : Window b c T) (g : Loaded b p t)
    (hs : p.1.1-c ≲ 1) (hx : Below d (b.col p)) :
    Land T b c p p.1.1 t := by
  rcases either_le p.1.1 t with e|e
  · exact h.long g hs e (filter_all _ => fun _ hv => (¡(h.stays g)) _ hv.2)
  apply h.short g hs
  obtain ⟨R, hR, hr⟩ := hx
  obtain ⟨m, mp, hc⟩ := h.collar hR
  exact ((hR.sub (.const 1)).div (.const m) mp.ne').bS.transS (filter_all _ =>
    (¡hc).duration_hit ⟨((¡hc).nice.after' ¡(g.hit)).mpr ¡e, ¡hr⟩ ¡(g.hit))

lemma Window.support (h : Window b c T) (hp : Ev (b.root p ≠ 0))
    (hs : p.1.1-c ≲ 1) (hx : Below d (b.col p)) :
    b.col p ≲ p.2 ∧ ∃ P, Seen c p P ∧ T.mark P ∧ T.b.col P ∈ d.J := by
  obtain ⟨t, ht⟩ := ev_exists.mp (show Ev (∃ t, b.Y p t = 0) from
    filter_all _ => hits ¡hp)
  have g : Loaded b p t := ⟨hp, ht⟩
  have l := h.land g hs hx
  obtain ⟨P, e, m⟩ := l.shadow
  have seen := e.congr (filter_all _ => b.ray_self p)
  exact
    ⟨l.cone.congr (filter_all _ => b.X_self p) (filter_all _ => b.Z_self p),
      P, seen, m, (Near.const _).le (h.col seen) (h.left_pop g),
      hx.le (h.col seen)⟩

namespace Trial
variable (h : Trial d b)
include h

lemma support (hp : Ev (b.root p ≠ 0)) (hx : Below d (b.col p)) :
    b.col p ≲ p.2 ∧ p.2 ≲ 1 := by
  obtain ⟨_, hT⟩ := h.at_time p.1.1
  obtain ⟨cone, _, e, -⟩ := hT.support hp (sub0 _).bS hx
  exact ⟨cone, e.z.bS⟩

lemma patrol : ∃ R M : ℝ, d.right < R ∧ Ev (b.Patrol R M) := by
  obtain ⟨m, mp, hm⟩ := sat (fun m => b.Patrol (d.right + m) m⁻¹) fun m mp hm => by
    unfold Patrol
    refine ev_forall.mpr fun p => ev_forall.mpr fun t => ev_imp.mpr fun hx =>
      ev_imp.mpr fun hp => ev_imp.mpr fun ht => ?_
    obtain ⟨_, hT⟩ := h.at_time p.1.1
    have hx' : Below d (b.col p) :=
      ⟨d.right + m, by simpa using (Near.const d.right).add hm, filter_all _ => (¡hx).le⟩
    have he := (hT.land (t := t) ⟨hp, ht⟩ (sub0 _).bS hx').cost
    filter_upwards [hp, mp, clear_tiny he (ev_const.mpr zero_le_one) hm] with i h mpi e
    rw [abs_mul, abs_mul, abs_of_pos mpi, Z_self, abs_of_pos (root_pos_z h)] at e
    rwa [← one_div, le_div_iff₀' mpi]
  exact ⟨_, _, lt_add_of_pos_right _ mp, hm⟩

lemma smooth (hx : Below d (b.col p)) (hz : Ev (0 < p.2)) :
    Ev (ContDiffAt ℝ 1 b.root p) := by
  obtain ⟨_, hl, hx⟩ := hx
  obtain ⟨_, _, hR, e⟩ := h.patrol
  exact filter_all _ => (¡e).cd ¡(h.nice) ((¡hx).trans_lt ¡(hl.ev_lt (.const _) hR)) ¡hz

lemma diff (hx : Below d (b.col p)) (hz : Ev (0 < p.2)) :
    Ev (DifferentiableAt ℝ b.root p) :=
  filter_all _ => (¡(h.smooth hx hz)).differentiableAt one_ne_zero

lemma diff_deck :
    Ev (∀ p, b.col p ∈ d.J → 0 < p.2 → DifferentiableAt ℝ b.root p) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx => ev_imp.mpr (h.diff (.of_mem hx))

lemma arrival
    (hl : Ev (∀ s x, x ∈ d.J → ContinuousAt (Function.uncurry b.load) (s, x))) :
    Ev (Arrival d b) := by
  obtain ⟨_, _, hr, m⟩ := h.patrol
  exact filter_all _ => Drift.arrival ¡(h.nice) hr ¡m ¡(h.contains) ¡hl

end Trial

/-! ## Limits of the gas

We go through the closed deck (including both edges and their halos),
using the extension of the solution for the gradient limit. Two cases:
* At a limit point marked, with z>0: station hit, so use C¹ IFT.
* Unmarked: solution vanishes nearby by the contrapositive of our
  support statement.
-/

omit [FlowAPI] in
lemma congr_root {f : Hy (Phase → ℝ)} {g : Phase → ℝ}
    (hf : At 1 f g P)
    (he : ∀ q : Hy Phase, q ⇢ P → Ev (f q = b.root (absolute c q)))
    (he' : g =ᶠ[𝓝 P] T.b.root) :
    At 1 (fun q => b.root (absolute c q)) T.b.root P :=
  hf.congr ((eventually_prod_near (fun q => f q = b.root (absolute c q))).mpr he) he'

namespace Window

variable (h : Window b c T)
include h

lemma vacuum (hp : Seen c p P) (hx : T.b.col P ∈ d.J) (hm : ¬ T.mark P) :
    Ev (b.root p = 0) := by
  by_contra hn
  obtain ⟨-, _, l, m, -⟩ := h.support (ev_not.mpr hn) hp.s.bS (.of_lim (h.col hp) hx.2)
  exact hm (l.unique hp ▸ m)

lemma gas_vacuum (hx : T.b.col P ∈ d.J) (hm : ¬ T.mark P) :
    At 1 (fun q => b.root (absolute c q)) T.b.root P := by
  refine congr_root (tendsCAt_fixed (c := 0)) (fun q l => ?_) ?_
  · exact filter_all _ => (¡(h.vacuum (seen_abs c l) hx hm)).symm
  · filter_upwards [T.closed.isOpen_compl.mem_nhds hm] with y hy
    symm
    by_contra hn
    exact hy (T.mark_pop hn)

open ContinuousLinearMap in
lemma implicit_hit (ht : T.b.Y P τ = 0) :
    ∃ (u : Hy (Phase → ℝ)) (v : Phase → ℝ), At 1 u v P ∧ v P = τ ∧
      (∀ q : Hy Phase, q ⇢ P → Ev (b.Y (absolute c q) (c+u q) = 0)) ∧
      (∀ᶠ q in 𝓝 P, T.b.Y q (v q) = 0) := by
  have hi : (fderiv ℝ (T.b.Y P) τ).IsInvertible := by
    have ne := (T.nice.transverse ht).ne'
    rw [(T.nice.dY ..).hasFDerivAt.fderiv]
    refine .of_inverse (g := toSpanSingleton ℝ (T.b.Z P τ ^ 2 / 2 + T.b.pot.q (τ, T.b.Y P τ))⁻¹)
      (ContinuousLinearMap.ext fun x => ?_) (ContinuousLinearMap.ext fun x => ?_)
    · exact inv_mul_cancel_right₀ ne x
    · exact mul_inv_cancel_right₀ ne x
  obtain ⟨u, v, hu, hv, he, he', -⟩ :=
    (h.flight (P, τ)).fst.exists_implicit le_rfl ht hi
  exact ⟨@u, v, hu, hv, fun _ l => l.index_pair.ev he, he'⟩

lemma gas_hit (hp : 0 < P.2) (ht : T.b.Y P τ = 0) :
    At 1 (fun q => b.root (absolute c q)) T.b.root P := by
  obtain ⟨u, v, hu, -, he, he'⟩ := h.implicit_hit ht
  have a := (tendsCAt_fst.fst.sub hu).post Real.contDiff_exp.contDiffAt
  have z := (tendsCAt_id.prodMk hu).andThen (h.momentum _)
  have f := (hu.prodMk z).andThen (h.freezes.feed _ _ (T.b.Z_pos hp _))
  apply congr_root (a.mul f)
  · intro q l
    filter_upwards [h.nice, he q l, l.snd.ev_pos hp] with i hb eq hz
    rw [hb.root_hit _ eq,
      show (absolute c q).1.1 = c+q.1.1 from rfl, add_sub_add_left_eq_sub]
    exact hz
  · filter_upwards [he', continuous_snd.continuousAt.eventually (lt_mem_nhds hp)]
      with q eq hz
    exact (T.nice.root_hit hz eq).symm

lemma gas (hp : 0 < P.2) (hx : T.b.col P ∈ d.J) :
    At 1 (fun q => b.root (absolute c q)) T.b.root P := by
  by_cases hm : T.mark P
  · obtain ⟨_, ht⟩ := T.hit hp hm hx
    exact h.gas_hit hp ht
  · exact h.gas_vacuum hx hm

lemma value (hp : Seen c p P) (hz : 0 < P.2) (hx : T.b.col P ∈ d.J) :
    b.root p ⇢ T.S.r.f P.1.2 P.2 := by
  rw [← T.root_eq hx]
  exact ((h.gas hz hx).near hp.localPt_lim).congr
    (filter_all _ => by rw [abs_local])

lemma grad (hp : Seen c p P) (hz : 0 < P.2) (hx : T.b.col P ∈ d.J) :
    fderiv ℝ b.root p ⇢ fderiv ℝ T.b.root P :=
  (((h.gas hz hx).fderiv_right (m := 0) (by decide)).near hp.localPt_lim).congr
    (filter_all _ => fderiv_absolute ..)

lemma interior (hz : 0 < P.2) (hx : T.b.col P ∈ Ioo d.left d.right) :
    At 1 (fun q => b.root (absolute c q)) (fun q => T.S.r.f q.1.2 q.2) P :=
  (h.gas hz (Ioo_subset_Icc_self hx)).congr (.of_forall fun _ => rfl)
    ((T.nice.cont_col.continuousAt.eventually (Icc_mem_nhds hx.1 hx.2)).mono
      (fun _ hq => T.root_eq hq))

/-- Marked hits persist, including segment containment (the actual rays here
need not be populated). Times on the segment are given as offsets from c. -/
lemma lift_hit (hp : Seen c p P) (hx : Ev (b.col p ∈ d.J))
    (hz : 0 < P.2) (hm : T.mark P) (ht : T.b.Y P τ = 0) :
    ∃ t : Hy ℝ, t ⇢ τ ∧ Ev (b.Y p (c+t) = 0) ∧
      Ev (∀ r ∈ uIcc (p.1.1-c) t, b.X p (c+r) ∈ d.J) := by
  obtain ⟨u, v, hu, hv, e, -⟩ := h.implicit_hit ht
  let t : Hy ℝ := u (localPt c p)
  have lt : t ⇢ τ := hv ▸ hu.near hp.localPt_lim
  have et : Ev (b.Y p (c+t) = 0) := by
    simpa only [abs_local] using e _ hp.localPt_lim
  refine ⟨t, lt, et, ev_forall.mpr fun r => ev_imp.mpr fun hr => ?_⟩
  obtain ⟨ρ, -, l⟩ := hp.s.uIccS lt hr
  have lρ := h.X_lim hp (add_center c l)
  have lo := T.above_left hz hm ((h.col hp).closed d.compact.isClosed hx) ρ
  obtain ⟨_, -, hc⟩ := h.collar (.const _)
  filter_upwards [hx, et, hr, (Near.const _).ev_lt lρ lo, hc] with i hx et hr lo hc
  refine ⟨lo.le, ?_⟩
  rcases mem_uIcc.mp hr with e|e
  · exact ((hc.nice.before et).mpr (add_le_add_right e.2 _)).trans d.one_mem.2
  · have ha := (hc.nice.after' et).mpr (by rarith [e])
    exact (hc.upper ⟨ha, hx.2⟩ (by rarith [e.2])).trans hx.2

end Window

end Support

/-! ## Low-momentum estimates

Use a maximum principle from larger momenta. If the quantity to bound
is huge we are at tiny z; we can then advance to strictly larger z keeping
the quantity at least as high. This avoids following long trajectories
again. In `control` we ask for a gain factor greater than 1+ε for
any tiny ε; use such a factor in choosing a near-maximal z.
-/

lemma almost_max {A : Type} (P : A → Prop) (z : A → ℝ) {a : A} {ε : ℝ}
    (ha : P a) (hz : 0 < z a) (hh : ∀ v, P v → z v ≤ 1) (hp : 0 < ε) :
    ∃ u, P u ∧ ∀ v, P v → z v ≤ (1+ε)*z u := by
  let S := z '' {u | P u}
  have hb : BddAbove S := ⟨1, by rintro _ ⟨v, hv, rfl⟩; exact hh v hv⟩
  have hs : z a ∈ S := ⟨_, ha, rfl⟩
  have hm := hz.trans_le (le_csSup hb hs)
  have hp' := add_pos zero_lt_one hp
  obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := exists_lt_of_lt_csSup ⟨_, hs⟩ ((div_lt_iff₀' hp').mpr
    (show sSup S < (1+ε)*sSup S by rarith [hp * hm]))
  exact ⟨u, hu, fun v hv => (le_csSup hb ⟨v, hv, rfl⟩).trans ((div_lt_iff₀' hp').mp he).le⟩

lemma control {A : Type} (P : Hy (A → Prop)) (z E : Hy (A → ℝ))
    (step : ∀ (ε : Hy ℝ), ε ⇢ 0 → ∀ u : Hy A, Ev (P u) → (1 ≺ E u) →
      Ev (0 ≤ E u ∧ 0 < z u ∧ z u ≤ 1 ∧
        ∃ v, P v ∧ E u ≤ E v ∧ (1+ε)*z u < z v ∧ z v ≤ 1))
    (a : Hy A) (ha : Ev (P a)) : E a ≲ 1 := by
  by_contra hh
  change 1 ≺ E a at hh
  obtain ⟨ε, hp, l⟩ := tiny_pos
  have h₀ := step ε l a ha hh
  let Q : Hy (A → Prop) := fun v => P v ∧ E a ≤ E v ∧ z v ≤ 1
  obtain ⟨u, hu⟩ := ev_exists.mp (show Ev (∃ u, Q u ∧ ∀ v, Q v → z v ≤ (1+ε)*z u)
    from filter_all _ => almost_max Q z ⟨¡ha, le_rfl, (¡h₀).2.2.1⟩ (¡h₀).2.1
      (fun _ h => h.2.2) ¡hp)
  have huge : 1 ≺ E u := hh.trans_bound (.of_le (filter_all _ => (¡h₀).1)
    (filter_all _ => (¡hu).1.2.1))
  have h₁ := step ε l u (filter_all _ => (¡hu).1.1) huge
  refine ev_const.mp ?_
  filter_upwards [hu, h₁] with i hu h₁
  obtain ⟨v, hv, e, lt, hz⟩ := h₁.2.2.2
  exact lt.not_ge (hu.2 v ⟨hv, hu.1.2.1.trans e, hz⟩)

def rt (z : ℝ) := fifth.symm z
def wt (z : ℝ) := rt z ^ 4

lemma rt_fifth (x : ℝ) : rt (x^5) = x := fifth.symm_apply_apply _

lemma rt_pow (x : ℝ) : rt x ^ 5 = x := fifth.apply_symm_apply _

lemma rt_zero : rt 0 = 0 := fifth.symm_apply_eq.mpr fifth_zero.symm

lemma rt_pos {x : ℝ} (hp : 0 < x) : 0 < rt x := by
  simpa only [rt, show fifth.symm 0 = 0 from rt_zero] using fifth.symm.strictMono hp

lemma mono_rt : StrictMono rt := fifth.symm.strictMono

lemma wt_pos {x : ℝ} (hp : 0 < x) : 0 < wt x := pow_pos (rt_pos hp) _

lemma wt_rt (x : ℝ) : wt x * rt x = x := by rw [wt, ← pow_succ, rt_pow]

lemma cont_rt : Continuous rt := fifth.symm.continuous
lemma cont_wt : Continuous wt := cont_rt.pow _

lemma wt_fifth (x : ℝ) : wt (x^5) = x^4 := by rw [wt, rt_fifth]

lemma rt_exp (x a : ℝ) : rt (x * Real.exp a) = rt x * Real.exp (a/5) := by
  rw [rt, fifth.symm_apply_eq, fifth_apply, mul_pow, ← Real.exp_nat_mul, rt_pow]
  rw [show ((5:ℕ):ℝ)*(a/5) = a by push_cast; rarith]

lemma wt_exp (x a : ℝ) : wt (x * Real.exp a) = wt x * Real.exp (4*a/5) := by
  rw [wt, wt, rt_exp, mul_pow, ← Real.exp_nat_mul]
  rw [show ((4:ℕ):ℝ)*(a/5) = 4*a/5 by push_cast; rarith]

lemma brt (h : x ≲ y) : rt x ≲ rt y :=
  of_bpow (n := 5) (by simpa only [rt_pow]) (by decide)

lemma bwt (h : x ≲ y) : wt x ≲ wt y := (brt h).pow 4

lemma lim_rt (h : x ⇢ X) : rt x ⇢ rt X := h.map_nhds cont_rt.continuousAt
lemma lim_wt (h : x ⇢ X) : wt x ⇢ wt X := h.map_nhds cont_wt.continuousAt

/-! ### Advancing the estimate

We aim for bounded

    total = f/wt + ‖df‖ rt,

where rt=z^{1/5} and wt=rt^4. Advance one time unit from a candidate
bad point. That point has to be populated (since f nonnegative) and
has z tiny by our compact convergence, hence also x tiny by the cone.
Seen in a window, our advance tends to the station horizon step,
jump (age increment) converging to κ∈(0,1]; z grows by factor exp(jump).

* f gains a factor exp(1), beating the increase in wt.
* For df use the differential bound at the station: when estimating
  backwards one pays for the Jacobian (limiting norm ≤ exp(κ)), but has
  the factor exp(-1) and additionally the rt change (limiting backward
  ratio exp(-κ/5)).

Thus `total` doesn't decrease, allowing us to apply the maximum
principle.
-/

def slopeMap (b : Drift) (p : Phase) := fderiv ℝ b.root p

def ratio (b : Drift) (p : Phase) := b.root p / wt p.2

def slopeCost (b : Drift) (p : Phase) := ‖slopeMap b p‖ * rt p.2

def total (b : Drift) (p : Phase) := ratio b p + slopeCost b p

def jump (b : Drift) (p : Phase) := b.age p (p.1.1 + 1)

section

variable {b : Drift} {p : Phase}

lemma step_z (b : Drift) (p) : (b.step p).2 = p.2 * Real.exp (jump b p) := rfl

lemma ratio_nn (hb : b.Nice) (hp : 0 < p.2) : 0 ≤ ratio b p :=
  div_nonneg (hb.root_nonneg _) (wt_pos hp).le

lemma slope_nn (b : Drift) (hp : 0 < p.2) : 0 ≤ slopeCost b p :=
  mul_nonneg (norm_nonneg _) (rt_pos hp).le

lemma total_nn (hb : b.Nice) (hp : 0 < p.2) : 0 ≤ total b p :=
  add_nonneg (ratio_nn hb hp) (slope_nn b hp)

lemma slope_zero (hb : b.Nice) (h : b.root p = 0) : slopeMap b p = 0 :=
  (show IsLocalMin b.root p from
    Eventually.of_forall fun q => h.trans_le (hb.root_nonneg q)).fderiv_eq_zero

lemma total_zero (hb : b.Nice) (h : b.root p = 0) : total b p = 0 := by
  simp [total, ratio, slopeCost, h, slope_zero hb h]

lemma slope_step (hb : b.Nice) (hd : DifferentiableAt ℝ b.root (b.step p)) :
    ‖slopeMap b p‖ ≤ Real.exp (-1) * (‖slopeMap b (b.step p)‖ * ‖b.jacStep p‖) := by
  have e : b.root = Real.exp (-1) • (b.root ∘ b.step) := by
    funext q
    simpa only [sub_add_cancel_left] using! hb.flow q (q.1.1+1)
  have he := (hd.hasFDerivAt.comp p (hb.has_step p)).const_smul (Real.exp (-1))
  rw [← e] at he
  rw [slopeMap, he.fderiv, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ..) (Real.exp_pos _).le

lemma total_step (hb : b.Nice) (hp : 0 < p.2)
    (hd : DifferentiableAt ℝ b.root (b.step p))
    (ha : 4 * jump b p / 5 ≤ 1)
    (hj : Real.exp (-1) * ‖b.jacStep p‖ ≤ Real.exp (jump b p / 5)) :
    total b p ≤ total b (b.step p) := by
  apply add_le_add
  · have e : b.root (b.step p) = Real.exp 1 * b.root p := by
      rw [step, hb.root_ray, add_sub_cancel_left]
    rw [ratio, ratio, step_z, wt_exp, e]
    apply (div_le_div_iff₀ (wt_pos hp) (mul_pos (wt_pos hp) (Real.exp_pos _))).mpr
    rarith [Real.exp_le_exp.mpr ha * hb.root_nonneg p * wt_pos hp]
  · rw [slopeCost, slopeCost, step_z, rt_exp]
    refine (mul_le_mul_of_nonneg_right (slope_step hb hd) (rt_pos hp).le).trans ?_
    rarith [hj * norm_nonneg (slopeMap b (b.step p)) * rt_pos hp]

end

variable [FlowAPI]

namespace Window

variable (h : Window b c T)
include h

lemma total_bound (hp : Seen c p P) (hz : 0 < P.2) (hx : T.b.col P ∈ d.J) :
    total b p ≲ 1 :=
  ((h.value hp hz hx).div (lim_wt hp.z) (wt_pos hz).ne').bS.add
    ((h.grad hp hz hx).norm.mul (lim_rt hp.z)).bS

lemma huge_low (hs : p.1.1-c ⇢ τ) (hx : Below d (b.col p))
    (hh : 1 ≺ total b p) :
    Seen c p (T.horizon τ) := by
  have hp : Ev (b.root p ≠ 0) := filter_all _ =>
    mt (total_zero ¡(h.nice)) ¡(hh.nz)
  obtain ⟨cone, P, l, -, hX⟩ := h.support hp hs.bS hx
  have ez : P.2 = 0 := by
    have nn := (Near.const 0).le l.z (filter_all _ => (root_pos_z ¡hp).le)
    exact nn.eq_or_lt.elim Eq.symm fun hz => (hh (h.total_bound l hz hX)).elim
  have lz : p.2 ⇢ 0 := ez ▸ l.z
  have lx : b.col p ⇢ 0 := (cone.trans_strict lz.tinyS).zeroS
  rw [← T.point_horizon]
  exact (h.point hs lx lz).congr (filter_all _ => (¡(h.nice)).point_col p)

lemma low_ray (hp : Seen c p (T.horizon τ)) {σ}
    (ht : t-c ⇢ σ) :
    Seen c (b.ray p t) (T.horizon σ) ∧
    b.X p t ⇢ 0 ∧ b.age p t ⇢ T.κ*(σ-τ) := by
  have lr := h.seen_ray hp ht
  obtain ⟨er, ea⟩ := T.ray_horizon τ σ
  rw [er] at lr
  exact ⟨lr, T.col_horizon σ ▸ h.col lr, ea ▸ (h.flight_lim hp ht).snd⟩

lemma low_step (hp : Seen c p (T.horizon τ)) :
    (b.step p).2 ⇢ 0 ∧ b.col (b.step p) ⇢ 0 ∧ jump b p ⇢ T.κ := by
  have ht : p.1.1+1-c ⇢ τ + 1 := (hp.s.add (.const _)).congr (filter_all _ => by rarith)
  obtain ⟨lr, lx, a⟩ := h.low_ray hp ht
  rw [add_sub_cancel_left, mul_one] at a
  exact ⟨lr.z, lx, a⟩

lemma gain (hp : Seen c p (T.horizon τ)) (hz : Ev (0 < p.2))
    {ε : Hy ℝ} (he : ε ⇢ 0) :
    Ev ((1+ε)*p.2 < (b.step p).2) := by
  have e := (Near.const 1).add he
  rw [add_zero] at e
  have g := e.ev_lt (h.low_step hp).2.2.expS
    (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr T.κ_pos)
  filter_upwards [hz, g] with i hz g
  rw [step_z, mul_comm]
  exact mul_lt_mul_of_pos_left g hz

lemma grows (hp : Seen c p (T.horizon τ)) (hz : Ev (0 < p.2)) :
    Ev (total b p ≤ total b (b.step p)) := by
  obtain ⟨-, lx, la⟩ := h.low_step hp
  have hd := h.diff (p := b.step p) (.of_lim lx d.zero_mem.2)
    (filter_all _ => b.Z_pos ¡hz _)
  have ha := (((Near.const 4).mul la).div (.const 5) (by norm_num)).ev_lt
    (.const 1) (by rarith [T.κ_le])
  have hj := ((Near.const (Real.exp (-1))).mul (h.jac hp).norm).ev_lt
    (la.div (.const 5) (by norm_num)).expS (by
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (T.jac_bound τ) (Real.exp_pos _).le)
      rw [← Real.exp_add, Real.exp_lt_exp]
      rarith [T.κ_le])
  exact filter_all _ => total_step ¡(h.nice) ¡hz ¡hd (¡ha).le (¡hj).le

end Window

namespace Trial

variable (h : Trial d b)
include h

lemma total_bound (hx : Below d (b.col p)) (hz : Ev (0 < p.2)) :
    total b p ≲ 1 := by
  obtain ⟨R, l, hx⟩ := hx
  refine control (fun q => b.col q ≤ R ∧ 0 < q.2) (fun q => q.2) (total b) ?_ p
    (ev_and.mpr ⟨hx, hz⟩)
  intro ε he u hu hh
  obtain ⟨hx, hz⟩ := ev_and.mp hu
  obtain ⟨_, hT⟩ := h.at_time u.1.1
  have low := hT.huge_low (p := u) (sub0 _) ⟨R, l, hx⟩ hh
  obtain ⟨lz, lx, -⟩ := hT.low_step low
  have hi := lx.ev_lt l (zero_lt_one.trans d.right_gt)
  exact filter_all _ =>
    ⟨total_nn ¡(h.nice) ¡hz, ¡hz, (¡(low.z.ev_lt (.const 1) zero_lt_one)).le,
     b.step u, ⟨(¡hi).le, b.Z_pos ¡hz _⟩,
     ¡(hT.grows low hz), ¡(hT.gain low hz he), (¡(lz.ev_lt (.const 1) zero_lt_one)).le⟩

lemma tail (hx : Below d (b.col p)) (hz : Ev (0 < p.2)) :
    b.root p ≲ wt p.2 := by
  refine of_bdiv ?_ (filter_all _ => (wt_pos ¡hz).ne')
  exact b_of_le (h.total_bound hx hz) (filter_all _ =>
    ⟨ratio_nn ¡(h.nice) ¡hz, le_add_of_nonneg_right (slope_nn _ ¡hz)⟩)

lemma slope_cost (hx : Below d (b.col p)) (hz : Ev (0 < p.2)) :
    ‖slopeMap b p‖ * rt p.2 ≲ 1 :=
  b_of_le (h.total_bound hx hz) (filter_all _ =>
    ⟨slope_nn _ ¡hz, le_add_of_nonneg_left (ratio_nn ¡(h.nice) ¡hz)⟩)

lemma slope_z (hx : Below d (b.col p)) (hz : Ev (0 < p.2)) :
    ‖slopeMap b p‖ * p.2 ≲ wt p.2 :=
  b_of_eq ((h.slope_cost hx hz).mulLS (.refl (wt p.2)))
    (filter_all _ => by rarith [wt_rt p.2 * ‖slopeMap b p‖])

lemma slope_bound (hx : Below d (b.col p)) (hz : Ev (0 < p.2)) :
    p.2 * ‖slopeMap b p‖ ≲ 1 := by
  by_cases hp : Ev (b.root p = 0)
  · exact b_of_eq .zero (filter_all _ => by rw [slope_zero ¡(h.nice) ¡hp, norm_zero, mul_zero])
  obtain ⟨_, l⟩ := (h.support (ev_not.mpr hp) hx).2.nearS
  exact b_of_eq ((h.slope_z hx hz).trans (lim_wt l).bS) (filter_all _ => mul_comm ..)

omit [FlowAPI] in
lemma col_point (s x z : Hy ℝ) :
    Ev (b.col (b.point s x z) = x) :=
  filter_all _ => (¡(h.nice)).col_point ..

omit [FlowAPI] in
lemma below (s z : Hy ℝ) (hx : Below d x) :
    Below d (b.col (b.point s x z)) :=
  hx.congr (filter_all _ => (¡(h.col_point s x z)).symm)

lemma fit_tail (s : Hy ℝ) (hx : Below d x) (hz : Ev (0 < z)) :
    b.fit s x z ≲ wt z := h.tail (h.below s z hx) hz

lemma fit_support (hx : Below d x) (hp : Ev (b.fit s x z ≠ 0)) :
    Ev (0 < z) ∧ x ≲ z ∧ z ≲ 1 := by
  have he : Ev (b.root (b.point s x z) ≠ 0) := hp
  obtain ⟨cone, hz⟩ := h.support he (h.below s z hx)
  exact ⟨filter_all _ => root_pos_z ¡he,
    b_of_eq cone (filter_all _ => (¡(h.col_point s x z)).symm), hz⟩

end Trial

lemma Window.shadow (h : Window b c T) : Shadow d b c T.S where
  root t x z hx hz := h.interior (P := T.b.point t x z) hz
    (by rwa [T.nice.col_point])
  support x z hx hp := by
    obtain ⟨-, P, l, m, hP⟩ := h.support (p := b.point c x z) hp (sub0 _).bS
      (h.below c z (.of_mem hx))
    refine ⟨(h.fit_support (.of_mem hx) hp).2.1, _, _,
      (h.col l).congr (h.col_point c x z), l.z, ?_⟩
    rw [T.y_col]
    exact (T.mark_iff hP).mp m
  grad x z hx hz := h.slope_bound (h.below c z (.of_mem hx)) hz

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Fleet
