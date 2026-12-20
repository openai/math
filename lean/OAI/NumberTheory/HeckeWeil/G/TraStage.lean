module
public import OAI.NumberTheory.HeckeWeil.G.Focus
public import OAI.NumberTheory.HeckeWeil.G.Restart

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR Tra Filter
open scoped Topology

variable {P : Type} {ν : P → ℝ} {S : Stage ν}

namespace Stage

variable (S) {A : S.F} (v : P) {x d : S.X A}

lemma h_flow_le (hd : S.h d = 0) (x : S.X A) (t : ℝ) :
    S.h (flow (rad d) x t) ≤ S.h x := by
  rw [flow_eq_cadd]
  refine (S.h_cadd ..).trans ?_
  rw [rad_apply, S.arith.dil_clean hd, add_zero]

lemma clean_flow (hd : S.h d = 0) (hx : S.h x = 0) (t : ℝ) :
    S.h (flow (rad d) x t) = 0 :=
  ((S.h_flow_le hd x t).trans_eq hx).antisymm (S.h_nonneg _)

lemma R_flow (hd : S.h d = 0) (hx : S.h x = 0) (t : ℝ) :
    S.R v (flow (rad d) x t) = flow (S.dir v d) (S.R v x) t := by
  refine tail_id (((S.solar v).continuous.tendsto _).comp (tendsto_flow ..))
    (tendsto_flow ..) fun u => ?_
  rw [S.dir_apply]
  exact (S.solar v).chord_of_dist (S.clean_dist hx (S.arith.dil_clean hd u) v) _

end Stage

namespace Focus
variable (f : Focus S) (hd : S.Trimmed) {A : S.F}

variable [TransverseAPI.{1}]

include hd in
lemma R_project (v : P) {x : S.X A} (hx : S.h x = 0) :
    f.R v (f.gx.project x) = (f.ly v).project (S.R v x) := by
  refine (f.R_one v hd x).eq ((f.ly v).glim _) fun t => ?_
  rw [← R_D, ← S.R_flow v hx (f.clean A t)]
  change _ = flow (S.dir v (f.d A)) _ t
  rw [← S.R_flow v (f.cost A) hx, flow_eq_cadd, flow_eq_cadd,
    rad_apply, dil_one, cadd_comm]
  rfl

omit [TransverseAPI.{1}] in
lemma project_anchor (A : S.F) (t : ℝ) :
    f.gx.project (anchor t : S.X A) = anchor t := by
  simp [anchor, Horizon.project_shift]

/-- Every standard test comes from one on the original stage. -/
lemma testable_lift {A : (f.bare hd).F} {a : (f.bare hd).X A} (ha : (f.bare hd).Testable a) :
    ∃ m : S.X A, S.toBare.Testable m ∧ f.gx.project m = a := by
  induction ha with
  | anchor => exact ⟨_, .anchor .., f.project_anchor ..⟩
  | act g _ h =>
    obtain ⟨_, hm, rfl⟩ := h
    exact ⟨_, .act (S := S.toBare) g hm, Horizon.project_act ..⟩
  | ten _ _ h k =>
    obtain ⟨_, hm, rfl⟩ := h
    obtain ⟨_, hn, rfl⟩ := k
    exact ⟨_, .ten hm hn, Horizon.project_ten ..⟩
  | stack I _ h =>
    choose m hm he using h
    obtain rfl := funext he
    exact ⟨_, .stack I hm, Horizon.project_stack ..⟩
  | mix I g _ h =>
    obtain ⟨_, hm, rfl⟩ := h
    exact ⟨_, .mix I g hm, Horizon.project_mix ..⟩

lemma fee_glide (s : Finset P) (a b : f.X A) (u : ℝ) :
    (f.bare hd).fee s (f.gx.glide a u) b (fun v => f.R v b) =
      (f.bare hd).fee s a b (fun v => f.R v b) := by
  refine Finset.sum_congr rfl fun v _ => ?_
  let h := (S.solar (A := A) v).toIsSolar
  have hl := f.lit_dense (A := A) v hd
  let d := f.d A
  change ν v * (charge (sun h d) (slide a u) (sun h d b) - pair (slide a u) b) = _
  rw [charge_sun_slide h hl, pair_slide, longitude_sun h hl, add_sub_add_right_eq_sub]
  rfl

/-- Passage of fee, up to the correction for moving the origin (gain limit). -/
lemma tendsto_fee (s : Finset P) {x : S.X A} (hx : S.h x ≠ ⊤)
    {m : ℝ → S.X A} {b : f.X A}
    {w : ℝ → ∀ v, S.Y v A} {z : ∀ v, f.Y v A}
    (hm : Lim m b) (hw : ∀ v, Lim (fun t => w t v) (z v)) :
    Tendsto (fun t => S.fee s x (m t) (w t)) atTop
      (𝓝 ((f.bare hd).fee s (f.gx.project x) b z +
        ∑ v ∈ s, ν v * corr (S.R v) (f.d A) x)) := by
  rw [Bare.fee, ← Finset.sum_add_distrib]
  refine tendsto_finsetSum s fun v _ => ?_
  rw [← mul_add, sub_add_eq_add_sub]
  have g := Tra.tendsto_charge (S.solar v).toIsSolar (f.lit v hx) (hw v)
  exact ((g.sub (tendsto_pair_tra hm x)).const_mul (ν v)).congr
    (fun _ => by rw [sub_sub_sub_cancel_right])

lemma fee_le (s : Finset P) (x : S.X A) {b : f.X A} (hb : (f.bare hd).Testable b) :
    ((f.bare hd).fee s (f.gx.project x) b (fun v => f.R v b) : WithTop ℝ) ≤ S.h x := by
  by_cases hx : S.h x = ⊤
  · exact hx.symm ▸ le_top
  obtain ⟨m, hm, rfl⟩ := f.testable_lift hd hb
  have hz := hm.height S.isHeight
  have h : 0 ≤ ∑ v ∈ s, ν v * corr (S.R v) (f.d A) x :=
    Finset.sum_nonneg fun v _ => mul_nonneg (S.pos v).le
      (corr_nonneg (S.solar v).toIsSolar (f.lit v hx))
  apply (WithTop.coe_le_coe.mpr (le_add_of_nonneg_right h)).trans
  refine le_of_tendsto'
    (f.tendsto_fee hd s hx (f.gx.glim m) (w := fun t v => S.R v (flow (f.gx.D A) m t)) ?_).wt
    (fun t => S.arith.fee s x _ (S.clean_flow (f.cost A) hz t))
  · intro v
    rw [R_project _ hd _ hz]
    exact ((f.ly v).glim _).congr (.of_forall fun t => (S.R_flow v (f.cost A) hz t).symm)

/-- Quote all finite height upper bounds, at projections and their glides.
Formulated via gliding sufficiently far forward, handy for tensor compatibility. -/
def quotes : Quotes (f.bare hd) :=
  fun {A} a r => ∀ᶠ t in atTop, ∃ x : S.X A, S.h x ≤ ↑r ∧ f.gx.project x = f.gx.glide a t

lemma quotes_glide_project (x : S.X A) (u : ℝ) {r : ℝ} (hx : S.h x ≤ ↑r) :
    f.quotes hd (f.gx.glide (f.gx.project x) u) r := by
  filter_upwards [eventually_ge_atTop (-u)] with t ht
  refine ⟨_, (S.h_flow_le (f.cost A) x (u + t)).trans hx, ?_⟩
  rw [Horizon.glide, Horizon.glide, slide_slide]
  exact proj_flow _ _ (neg_le_iff_add_nonneg'.mp ht)

lemma quotes_project (x : S.X A) {r : ℝ} (hx : S.h x ≤ ↑r) :
    f.quotes hd (f.gx.project x) r := by
  simpa only [Horizon.glide, slide_zero] using f.quotes_glide_project hd x 0 hx

lemma quotes_testable {a : f.X A} (ha : (f.bare hd).Testable a) : f.quotes hd a 0 := by
  obtain ⟨_, hm, rfl⟩ := f.testable_lift hd ha
  exact f.quotes_project hd _ (hm.height S.isHeight).le

lemma feasible : Feasible (f.bare hd).tests (f.quotes hd) where
  zero _ := f.quotes_testable hd .zero
  ticks _ I _ := f.quotes_testable hd (.stack I fun _ => .anchor ..)
  ten := by
    intro A B a b r s ha hb
    filter_upwards [ha, hb] with t ht hu
    obtain ⟨x, hx, ex⟩ := ht
    obtain ⟨y, hy, ey⟩ := hu
    refine ⟨x ⊗ᵍ y, (S.h_ten ..).le.trans (add_le_add hx hy), ?_⟩
    rw [Horizon.project_ten, ex, ey, ← Horizon.glide_ten]
    rfl
  fee_le := by
    rintro A a r ha s - b _ ⟨hb, rfl⟩
    unfold quotes at ha
    obtain ⟨u, x, hx, ex⟩ := ha.exists
    have g := WithTop.coe_le_coe.mp ((f.fee_le hd s x hb).trans hx)
    rw [ex, fee_glide] at g
    exact g

variable [ResetAPI]

/-- The transverse stage. -/
@[implicit_reducible] def stage : Stage ν :=
  (f.feasible hd).reset

lemma h_glide_project (x : S.X A) (u : ℝ) :
    (f.stage hd).h (f.gx.glide (f.gx.project x) u) ≤ S.h x :=
  (f.feasible hd).reset_le_wt fun _ h => f.quotes_glide_project hd x u h.le

lemma h_project (x : S.X A) :
    (f.stage hd).h (f.gx.project x) ≤ S.h x :=
  (f.feasible hd).reset_le_wt fun _ h => f.quotes_project hd x h.le

lemma h_line (A : S.F) (u : ℝ) : (f.stage hd).h (f.gx.glide (f.X.o A) u) = 0 := by
  have h := f.h_glide_project hd (S.X.o A) u
  rw [Horizon.project_zero, S.h_zero] at h
  exact h.antisymm ((f.stage hd).h_nonneg _)

lemma h_glide (a : f.X A) (u : ℝ) :
    (f.stage hd).h (f.gx.glide a u) = (f.stage hd).h a := by
  have aux (a : f.X A) (u : ℝ) : (f.stage hd).h (f.gx.glide a u) ≤ (f.stage hd).h a := by
    have h := (f.stage hd).h_cadd a (f.gx.glide (f.X.o A) u)
    rw [f.h_line hd, add_zero] at h
    rw [Horizon.glide, slide_eq_cadd]
    exact h
  exact (aux a u).antisymm (by
    simpa [Horizon.glide, slide_slide] using aux (f.gx.glide a u) (-u))

end Focus

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.Tra.dense {X : Type*} [Cat X] {d : Tits X}
    {s : Set X} {u : Set (Tra d)} (hs : Dense s)
    (h : ∀ x ∈ s, ∀ t, slide (proj d x) t ∈ u) : Dense u := by
  intro a
  refine Tra.induction (P := fun a => a ∈ closure u) a isClosed_closure fun x t => ?_
  have c : Continuous (fun x => slide (proj d x) t) := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [NNReal.coe_one, one_mul, dist_slide] using dist_proj_le d x y
  have hm : Set.MapsTo (fun x => slide (proj d x) t) s u := fun x hx => h x hx t
  exact hm.closure c (hs x)

namespace Focus

variable (f : Focus S) (hd : S.Trimmed) [TransverseAPI.{1}] [ResetAPI]

lemma stage_trimmed : (f.stage hd).Trimmed := by
  intro A
  change Dense {a : Tra (f.gx.D A) | (f.stage hd).h a ≠ ⊤}
  exact Tra.dense (hd A) fun x hx t => ne_top_of_le_ne_top hx (f.h_glide_project hd x t)

lemma stage_robust : Robust (f.stage hd) := (f.feasible hd).robust

variable {A : S.F} {x : ℝ → S.X A} {a : f.X A}

lemma h_lim_le {r : WithTop ℝ} (hx : Lim x a)
    (h : ∀ᶠ t in atTop, S.h (x t) ≤ r) : (f.stage hd).h a ≤ r :=
  ((f.stage hd).arith.lsc.isClosed_preimage r).mem_of_tendsto hx.tendsto_slide_proj
    (h.mono fun _ ht => (f.h_glide_project hd ..).trans ht)

lemma clean_lim (hx : Lim x a)
    (h : ∀ᶠ t in atTop, S.h (x t) = 0) : (f.stage hd).h a = 0 :=
  (f.h_lim_le hd hx (h.mono fun _ ht => ht.le)).antisymm ((f.stage hd).h_nonneg _)

include hd in
omit [ResetAPI] in
lemma clean_lim_R (hx : Lim x a)
    (h : ∀ᶠ t in atTop, S.h (x t) = 0) (v : P) : Lim (fun t => S.R v (x t)) (f.R v a) := by
  have hg : Good ((f.ly v).D A) (fun t => S.R v (x t)) := by
    intro ε hε
    filter_upwards [h, hx.good _ hε] with s hs hgs t ht
    change dist (flow (S.dir v (f.d A)) _ _) _ < _
    rw [← S.R_flow v (f.cost A) hs]
    exact ((S.solar v).dist_le ..).trans_lt (hgs t ht)
  obtain ⟨b, hb⟩ := hg.lim
  have e : f.R v a = b := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (f.tendsto_R v hd hx.tendsto_slide_proj) hb.tendsto_slide_proj ?_
    filter_upwards [h] with t ht
    exact (f.R_glide v hd (f.gx.project _) _).trans
      (congrArg (fun z => (f.ly v).glide z _) (f.R_project hd v ht))
  rw [e]
  exact hb

end OAI.NumberTheory.HeckeWeil.G.Focus
