module

public import OAI.NumberTheory.BSD.C09.Width.API
public import OAI.NumberTheory.BSD.C09.Width.Diagram
public import OAI.NumberTheory.BSD.C08.Core.API
public import OAI.NumberTheory.BSD.C08.Gain.Focus
public import OAI.NumberTheory.BSD.C08.Diag.API
import OAI.NumberTheory.BSD.C09.Wave.Trim
import OAI.NumberTheory.BSD.C09.Width.Mesh
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section

namespace OAI.NumberTheory.BSD.C09.Width

open HeckeWeil.AR Filter Topology

variable {A : AC} [A.Tensor] {G : PhaseGroup} {T : Kernel A G}
variable {ι : Type}

section layer

/-! ## Layer projection -/

open Derivative

/-- Law of a slot layer in one tape. -/
def layer (T : Kernel A G) (W : ℝ) (p q : Profile G) :=
  (T.tape W).D.lawBetween (T.K W q) (T.K W p)

/-- Slope law for the base arm. -/
def armLaw (T : Kernel A G) [Fintype ι] [DecidableEq ι]
    (i : ι) (B : PGraph G ι) (w : ι → ℝ) :=
  let a : Arena T (Rest i) := Arena.std T (w ∘ Subtype.val)
  a.X.D.lawOn (arm a B)

variable [A.Ambient] [T.Sound] [SectionAPI]

lemma layer_moments (caps : Caps A) {p q : Profile G}
    (hp : T.cost.Regular p) (hq : T.cost.Regular q) (hpq : p ≤ q)
    {W : ℝ} (hW : q.mass < W) :
    LawMoments (layer T W p q).μ (q.mass - p.mass) (T.cost.h q W - T.cost.h p W) := by
  have c := (caps (T.neutral W) (T.neutral W)).cd
  refine ⟨Law.finite _, ?_, Law.int _, ?_⟩
  · change (layer T W p q).mass = _
    rw [layer, c.mass_lawBetween (T.good_K W hq) (T.K_anti W hpq) (T.good_K W hp),
        T.rank_K, T.rank_K]
    cash only [hW, Profile.mass_mono hpq]
  · change (layer T W p q).mean = _
    rw [layer, c.mean_lawBetween (T.good_K W hq) (T.K_anti W hpq) (T.good_K W hp)]
    change (T.tape W).price _ - (T.tape W).price _ = _
    rw [T.price_K W hp, T.price_K W hq, neg_sub_neg]

variable [VolumeAPI] [ArenaAPI]

section
variable [Fintype ι] [DecidableEq ι] {i : ι}

lemma armLaw_call (caps : Caps A) {B : PGraph G ι} (hB : B.Regular T.cost)
    (w : ι → ℝ) (d : ℝ) :
    (armLaw T i B w).call (-w i - d) = vol T B (w + Pi.single i d) := by
  let a : Arena T (Rest i) := Arena.std T (w ∘ Subtype.val)
  change (a.X.D.lawOn (arm a B)).call _ = _
  rw [(caps a.neutral a.neutral).cd.call_lawOn (arm_good a hB)]
  exact arm_call_shift a hB w rfl d

theorem layer_drop (caps : Caps A)
    {B P : PGraph G ι} (hB : B.Regular T.cost) (hP : (B+P).Regular T.cost)
    {p q : ι → Profile G} (hp : ∀ j, T.cost.Regular (p j)) (hq : ∀ j, T.cost.Regular (q j))
    (m : Move i p q P) (w : ι → ℝ) (W : ℝ) :
    probe T B w p W - probe T B w q W ≤
      (armLaw T i (B+P) w * layer T W (p i) (q i)).call (-w i) := by
  let a : Arena T (Rest i) := Arena.std T (w ∘ Subtype.val)
  rw [← fork_call a hB w rfl hp, ← fork_call a hB w rfl hq, m.new]
  exact (caps a.neutral (T.neutral W)).layer_step (arm_good a hP)
    (T.good_K W (hq i)) (T.good_K W (hp i)) (T.K_anti W m.le)
    (m.old a B W) (inf_le_left.trans ((grid _ _).box_le_right ..)) _

end

/-- Layer model for the numerical API. -/
theorem layerModel (caps : Caps A) {N : Numerics} (m : Model T N) :
    Nonempty (LayerModel N T.cost) := by
  refine ⟨⟨fun B k => probe T (B.profile G) (B.width k), ?_,
    fun W p q => (layer T W p q).μ, fun hp hq hpq => layer_moments caps hp hq hpq, ?_⟩⟩
  · intro ι _ B k P W
    rw [probe, ← Edges.profile_aug, ← model_vol m]
    congr 1
    funext j
    cases j <;> simp [Edges.eff_apply, Edges.width_apply]
    abel
  · intro ι _ _ B k i p q W hp hq hpq hoff _ P hz hr
    dsimp only
    have reg := m.regular_graph (B + P)
    rw [Edges.profile_add] at reg
    have move : Move i p q (P.profile G) :=
      ⟨hpq, hoff, fun j hj l hl => by simp [hz j hj l hl], hr⟩
    have val : (fun d => N.vol (B + P) (k + Pi.single i d - P.mass)) =
        fun d => (armLaw T i (B.profile G + P.profile G) (B.width k)).call
          (-B.width k i - d) := by
      funext d
      rw [armLaw_call caps reg, ← Edges.profile_add, ← model_vol m]
      congr 1
      rw [Edges.eff, Edges.width, Edges.mass_add]
      abel
    rw [val, ← Law.call_mul, mul_comm (layer ..)]
    exact ⟨Law.call_mul_int ..,
      layer_drop caps (m.regular_graph B) reg hp hq move _ _⟩

end layer

@[expose] public def CoreTape (T : Kernel A G) : Prop :=
  ∀ {pr : Set Nat.Primes} {V : PlaceEnv A pr}
    (R : Rot V G), T.Good R → ∀ (w : ℝ) (P : Profile G),
      R.CoreFamily (T.tape w) (fun z => T.K w (P.tr z))

section lower

variable [T.Sound]

/-! ## Supply and depletion of slots -/

/-- The common early filter for the two ends. -/
def early (G : PhaseGroup) : Early G where
  f := map Rot.τ Rot.up
  neBot := map_neBot
  tends := by
    rw [tendsto_map'_iff]
    simpa [Function.comp_def, Rot.τ] using tendsto_neg_atTop_atBot.mono_left Rot.up_le

section

variable [A.Ambient] [ArenaAPI] [SectionAPI] [CoreAPI]

lemma cyl_core [Finite ι] (a : Arena T ι) (i : ι)
    {pr : Set Nat.Primes} {V : PlaceEnv A pr} (R : Rot V G) [R.EqDist]
    {f} (hf : R.CoreFamily (T.tape (a.w i)) f) :
    R.CoreFamily a.X (fun z => a.cyl i (f z)) := by
  obtain ⟨b, e, -, he⟩ := a.exists_split i
  have htop : R.CoreFamily b.X (fun _ => ⊤) :=
    Rot.const_family_iff.mpr ⟨b.neutral, by simp [b.neutral.1]⟩
  simp_rw [← he]
  exact (hf.tens htop).map e.hom a.neutral

lemma port [Finite ι] (a : Arena T ι) (i : ι)
    (family : CoreTape T) :
    Port T.cost (early G) (a.K i) a.X.Good where
  inf hx hy := hx.inf hy
  zero := by rw [Arena.K, T.K_zero, a.cyl_top]
  sup p q := by rw [Arena.K, T.K_sup, a.cyl_inf]; rfl
  goodK hp := a.good_slot _ hp
  generic := by
    intro p x _ hx
    obtain ⟨pr, V, R, h⟩ := T.exists_good
    let := h.eqDist
    have hf : R.CoreFamily a.X (fun z => a.K i (p.tr z)) :=
      cyl_core a i R (family R h _ p)
    exact ⟨_, fun u => tendsto_map'_iff.mpr ((CoreAPI.laws R).tends_gap hf hx.visible u)⟩

end

/-- Right budget on the probe tape. -/
lemma budget_tape {P : Profile G} (hp : T.cost.Regular P) (W : ℝ) :
    Budget T.cost (T.K W) (T.K W P) (W - P.mass) := by
  refine ⟨P, hp, le_rfl, fun p _ le hm => ?_⟩
  rw [inf_eq_right.mpr (T.K_anti W le), ← len_eq_zero, T.rank_K]
  simpa using hm

variable [Fintype ι] {x : ι}

/-- Budget on an opposite cut by deletion. -/
lemma budget_opp [A.Ambient] [VolumeAPI]
    (a : Arena T ι) (y : ι)
    {B : PGraph G ι} (hB : B.Regular T.cost)
    {p : ι → Profile G} (hp : ∀ j, T.cost.Regular (p j)) :
    Budget T.cost (a.K y) (a.opp B p)
      (B.eff a.w y - (p y).mass) := by
  classical
  refine ⟨p y, hp y, inf_le_right.trans (a.slots_le _ _), ?_⟩
  intro q hq _ hm
  let r := Function.update p y q
  have hr (j) : T.cost.Regular (r j) := by
    simp only [r, Function.update_apply]
    split
    · exact hq
    · exact hp j
  have le : a.opp B p ⊓ a.K y q ≤ a.opp B r := by
    refine le_inf (inf_le_left.trans inf_le_left) (le_iInf fun j => ?_)
    by_cases h : j = y
    · subst j; simp [r]
    · rw [show r j = p j from Function.update_of_ne h ..]
      exact inf_le_left.trans (inf_le_right.trans (a.slots_le _ j))
  have zero : a.opp B r = ⊥ := by
    rw [← len_eq_zero, a.len_opp hB hr]
    apply (T.volume_boxed hB).eq_zero (i := y)
    simpa [r] using hm
  exact bot_unique (le.trans zero.le)

lemma budget_arm [A.Ambient] [VolumeAPI] [DecidableEq ι]
    (a : Arena T (Rest x)) (y : Rest x)
    {B : PGraph G ι} (hB : B.Regular T.cost)
    (w : ι → ℝ) (hw : a.w = w ∘ Subtype.val) :
    Budget T.cost (a.K y) (arm a B) (B.eff w y) := by
  rw [Edges.eff_apply, mass_rest B x y, ← sub_sub, ← show a.w y = w y from congrFun hw y]
  exact budget_opp a y (hB.sub _) (fun _ => hB _ _)

/-! ## Matching increments -/

section

variable [A.Ambient] [SectionAPI]

lemma increment_left (a : Arena T (Rest x)) (y : Rest x)
    (W : ℝ) (F : Profile G) :
    Increment T.cost (a.X.fiber.rect (T.tape W).fiber)
      (a.K y) (T.K W) (edge a W y F) F := by
  intro u v q _ _ _ h r
  have inc := edge_inc a W y r u 0
  rw [T.K_zero, add_tsub_cancel_of_le h, zero_add] at inc
  exact inc

lemma increment_right [ArenaAPI] (a : Arena T (Rest x)) (y : Rest x)
    (W : ℝ) (F : Profile G) :
    Increment T.cost (a.X.fiber.rect (T.tape W).fiber).swap
      (T.K W) (a.K y) (edge a W y F) (star F) := by
  intro u v p _ _ _ h r
  rw [Rect.swap_cross]
  have rr := r.star
  rw [star_star] at rr
  have inc := edge_inc a W y rr 0 u
  rw [Arena.K, T.K_zero, a.cyl_top, zero_add, add_tsub_cancel_of_le h] at inc
  exact inc

end

/-! ## The width comparison experiment, integrating at x -/

variable [DecidableEq ι] {y : ι}
variable [A.Ambient] [ArenaAPI] [SectionAPI] [VolumeAPI]
variable {B : PGraph G ι} {p : Profile G}

lemma probe_zero (h : x ≠ y) (hB : B.Regular T.cost) (hp : T.cost.Regular p)
    (w : ι → ℝ) (W : ℝ) (a : Arena T (Rest x)) (hw : a.w = w ∘ Subtype.val) :
    probe T B w (pair x y p 0) W =
      (a.X ⊗ᵦ T.tape W).D.callOn (arm a B ⊗ₛ T.K W p) (-w x) := by
  rw [← fork_call a hB w hw (pair_regular T.cost_good hp T.cost_good.regular_zero x y),
      fork_pair a B h, edge_zero, inf_top_eq]

lemma probe_insert (caps : Caps A) (h : x ≠ y)
    (hB : B.Regular T.cost) (hp : T.cost.Regular p)
    (w : ι → ℝ) {t E : ℝ} (ht : 0 < t) (hE : T.cost.energy p t ≤ E) :
    t * vol T B (w + Pi.single x (-p.comass - E / t)) ≤
      probe T B w (pair x y p 0) (t + p.mass) := by
  let a : Arena T (Rest x) := Arena.std T (w ∘ Subtype.val)
  rw [probe_zero h hB hp w _ a rfl, ← arm_call_shift a hB w rfl]
  have rank : len (T.K (t + p.mass) p) = t := by
    rw [T.rank_K, add_sub_cancel_right, max_eq_left ht.le]
  nth_rw 1 [← rank]
  refine (caps a.neutral (T.neutral (t + p.mass))).insert
    (arm_good a hB) (T.good_K _ hp) ?_ _
  rw [rank]
  change _ ≤ (T.tape _).price _
  rw [T.price_K _ hp]
  rw [Cost.energy, max_eq_left ht.le] at hE
  cash only [ht, hE]

lemma drop_lower [CoreAPI] (caps : Caps A) (core : CoreTape T)
    (h : x ≠ y) (hB : B.Regular T.cost) (hp : T.cost.Regular p)
    (w : ι → ℝ) {a t : ℝ} (e : B.eff w y = a) (ha : 0 < a) (ht : 0 < t)
    {F : Profile G} (hf : T.cost.Regular F) (pos : 0 < F.mass) :
    let v := fun F => probe T B w (pair x y p F) (t + p.mass)
    (a * F.mass + t * F.comass + F.comass * F.mass) * v 0 ≤
      (a + F.comass) * (t + F.mass) * (v 0 - v F) := by
  dsimp only
  let u : Arena T (Rest x) := Arena.std T (w ∘ Subtype.val)
  let j : Rest x := ⟨y, h.symm⟩
  let W := t + p.mass
  rw [probe_zero h hB hp w _ u rfl,
      ← fork_call u hB w rfl (pair_regular T.cost_good hp hf x y),
      fork_pair u B h]
  have left : Budget T.cost (u.K j) (arm u B) a := by
    rw [← e]
    exact budget_arm u j hB w rfl
  have right : Budget T.cost (T.K W) (T.K W p) t := by
    simpa only [W, add_sub_cancel_right] using budget_tape hp W
  have edge_reg := ((u.X ⊗ᵦ T.tape W).deg_eq_zero.mp (edge_clear u W j F).2).1
  exact (caps u.neutral (T.neutral W)).match_drop (N := T.K W)
    (port u j core) (port (Arena.single T W) () core) T.cost_good hf.lsc pos
    (increment_left u j W F) (increment_right u j W F) ha.le ht.le
    left right (arm_good u hB) (T.good_K W hp) edge_reg _

end lower

/-! ## Integrating at y -/

section upper

variable [T.Sound] [A.Ambient] {p r : Profile G}

lemma focus_regular [DiagTheory] :
    ∀ᶠ F in T.focus 1, T.cost.Regular F := by
  obtain ⟨_, _, _, h⟩ := T.exists_good
  exact (h.toBase.focus_eventually 1 zero_lt_one).mono fun _ hf => h.focus_regular hf

omit [T.Sound] [A.Ambient] [A.Tensor] in
lemma focus_rect (hr : r.Inside p) :
    ∀ᶠ F in T.focus 1, p.Rect (star r) F := by
  obtain ⟨_, he, hh⟩ := hr.star.rect
  filter_upwards [T.focus_thin 1 he] with F hf
  simpa using (hh hf).star

lemma focus_layer [Kernel.FocusAPI] (caps : Caps A) {W ε : ℝ}
    (hw : 0 < W) (he : 0 < ε) :
    ∀ᶠ F in T.focus 1,
      (layer T W 0 F).mass = F.mass ∧ (layer T W 0 F).call W ≤ ε * F.mass := by
  obtain ⟨_, _, _, h⟩ := T.exists_good
  filter_upwards [h.toBase.focus_codim 1 hw, h.focus_call 1 hw he, T.focus_good 1 hw]
    with F hm hc hg
  have c := (caps (T.neutral W) (T.neutral W)).cd
  rw [layer, T.K_zero, c.call_lawBetween hg le_top (T.tape W).D.reg_top,
      c.mass_lawBetween hg le_top (T.tape W).D.reg_top]
  constructor
  · rw [ShaFiniteness.Stage.Obj.len_top]
    simpa only [T.rho_eq_one, one_mul] using! hm
  · simpa [T.rho_eq_one] using hc

lemma drop_upper [SectionAPI] [ArenaAPI] [VolumeAPI] [DiagTheory] [Kernel.FocusAPI]
    [Fintype ι] [DecidableEq ι] {x y : ι} {B : PGraph G ι}
    (caps : Caps A)
    (h : x ≠ y) (hB : B.Regular T.cost) (hp : T.cost.Regular p)
    (hr : r.Inside p) (hP : (B + Edges.single x y r).Regular T.cost)
    (w : ι → ℝ) {W : ℝ} (hw : 0 < W)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ F in T.focus 1,
      probe T B w (pair x y p 0) W - probe T B w (pair x y p F) W ≤
        F.mass * vol T (B + Edges.single x y r) (w + Pi.single y W) +
          ε * F.mass * (armLaw T y (B + Edges.single x y r) w).mass := by
  filter_upwards [focus_rect hr, focus_layer caps hw he, focus_regular] with F rect lay hf
  refine (layer_drop caps hB hP
    (pair_regular T.cost_good hp T.cost_good.regular_zero x y)
    (pair_regular T.cost_good hp hf x y)
    (move_pair h rect) w W).trans ?_
  rw [pair_y h, pair_y h]
  apply (mul_upper _ _ _ W).trans
  rw [lay.1, armLaw_call caps hP]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right lay.2 (Law.mass_nonneg _))

end upper

/-! ## Combining the bounds -/

lemma combine_drop {G : PhaseGroup} {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    {f : Filter (Profile G)} [f.NeBot]
    (tm : Tendsto Profile.mass f (𝓝 0))
    (tn : Tendsto Profile.comass f (𝓝 0))
    (tr : Tendsto (fun F => F.comass / F.mass) f (𝓝 1))
    (pos : ∀ᶠ F in f, 0 < F.mass)
    {U V : ℝ} {D : Profile G → ℝ}
    (lower : ∀ᶠ F in f,
      (a * F.mass + t * F.comass + F.comass * F.mass) * U ≤
        (a + F.comass) * (t + F.mass) * D F)
    (R : ℝ)
    (upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ F in f, D F ≤ F.mass * V + ε * F.mass * R) :
    (a + t) * U ≤ a * t * V := by
  have lim : Tendsto (fun ε : ℝ => V + ε * R) (𝓝[>] 0) (𝓝 V) := by
    simpa using ((show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)
      from nhdsWithin_le_nhds).mul_const R).const_add V
  apply ge_of_tendsto (lim.const_mul _)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have lhs : Tendsto (fun F => a + t * (F.comass / F.mass) + F.comass) f (𝓝 (a + t)) := by
    simpa using ((tr.const_mul t).const_add a).add tn
  have rhs : Tendsto (fun F => (a + F.comass) * (t + F.mass)) f (𝓝 (a * t)) := by
    simpa using (tn.const_add a).mul (tm.const_add t)
  apply le_of_tendsto_of_tendsto (lhs.mul_const U) (rhs.mul_const _)
  filter_upwards [lower, upper ε hε, pos] with F Flo Fhi Fpos
  have c : 0 ≤ (a + F.comass) * (t + F.mass) :=
    mul_nonneg (add_nonneg ha F.comass_nonneg) (add_nonneg ht Fpos.le)
  apply le_of_mul_le_mul_right _ Fpos
  rw [mul_right_comm _ U, add_mul, add_mul a, mul_assoc t,
    div_mul_cancel₀ _ Fpos.ne', mul_assoc ((a + F.comass) * (t + F.mass))]
  apply Flo.trans
  apply mul_le_mul_of_nonneg_left _ c
  exact Fhi.trans (le_of_eq (by ring))

/-- Intermediate inequality with a slightly smaller added profile r.
Since the small difference in masses will ultimately go to zero,
we hold actual widths fixed (as r varies). -/
def TightCompare (T : Kernel A G) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι}, x ≠ y →
  ∀ {B : PGraph G ι}, B.Regular T.cost →
  ∀ {p r : Profile G}, T.cost.Regular p → r.Inside p →
    (B + Edges.single x y r).Regular T.cost →
  ∀ (w : ι → ℝ) {a t E : ℝ},
    B.eff w y = a → 0 < a → 0 < t → T.cost.energy p t ≤ E →
    vol T B (w + Pi.single x (-p.comass - E / t)) / a ≤
      vol T (B + Edges.single x y r) (w + Pi.single y (t + p.mass)) / (a + t)

lemma combine_insert {a t X U V : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hx : t * X ≤ U) (hu : (a + t) * U ≤ a * t * V) :
    X / a ≤ V / (a + t) := by
  apply (div_le_div_iff₀ ha (add_pos ha ht)).mpr
  apply le_of_mul_le_mul_left _ ht
  cash only [ha, ht, hx, hu]

theorem tight [A.Ambient] [T.Sound]
    [SectionAPI] [ArenaAPI] [VolumeAPI] [DiagTheory] [CoreAPI] [Kernel.FocusAPI]
    (caps : Caps A) (core : CoreTape T) : TightCompare T := by
  intro ι _ _ x y h B hB p r hp hr hP w a t E e ha ht hE
  obtain ⟨_, _, _, good⟩ := T.exists_good
  have := good.toBase.focus_neBot 1
  have hw := add_pos_of_pos_of_nonneg ht p.mass_nonneg
  let v := fun F => probe T B w (pair x y p F) (t + p.mass)
  refine combine_insert ha ht (probe_insert caps h hB hp w ht hE) ?_
  refine combine_drop (D := fun F => v 0 - v F)
    ha.le ht.le (T.focus_mass 1) (T.focus_comass 1)
    (by simpa using T.focus_ratio 1) (T.focus_pos 1)
    ?_ _ (drop_upper caps h hB hp hr hP w hw)
  filter_upwards [focus_regular, T.focus_pos 1] with F hf pos
  exact drop_lower caps core h hB hp w e ha ht hf pos

variable {N : Numerics}

/-! ## Exhaustion and specialization to waves -/

lemma tendsto_vol [A.Ambient] [T.Sound] [SectionAPI] [ArenaAPI]
    {ι : Type} [Fintype ι] {B : PGraph G ι} {p : ℕ → Profile G} {q : Profile G}
    {x y : ι}
    (hp : ∀ n, (B + Edges.single x y (p n)).Regular T.cost)
    (hq : (B + Edges.single x y q).Regular T.cost)
    (hm : Monotone p) (ht : ∀ z, Tendsto (fun n => p n z) atTop (𝓝 (q z))) (w : ι → ℝ) :
    Tendsto (fun n => vol T (B + Edges.single x y (p n)) w) atTop
      (𝓝 (vol T (B + Edges.single x y q) w)) := by
  classical
  have v (B : PGraph G ι) : vol T B w = HeckeWeil.AR.len ((Arena.std T w).sec B) := by
    rw [Arena.len_sec, Arena.std_w, vol]
  simp_rw [v]
  refine (HeckeWeil.AR.continuous_len.tendsto _).comp ?_
  refine Arena.tendsto_sec _ (fun n i j => (hp n i j).lsc) (fun i j => (hq i j).lsc) ?_ ?_
  · intro i j m n h
    simp only [Edges.add_apply, Edges.single_apply]
    apply add_le_add le_rfl
    split_ifs
    · exact le_rfl
    · exact hm h
    · exact Profile.star_mono (hm h)
    · exact le_rfl
  · intro i j z
    simp only [Edges.add_apply, Edges.single_apply, Profile.add_apply]
    apply Tendsto.const_add
    split_ifs
    · exact tendsto_const_nhds
    · exact ht z
    · exact (ht z⁻¹).const_mul z⁻¹.freq
    · exact tendsto_const_nhds

theorem TightCompare.compare [A.Ambient] [T.Sound] [SectionAPI] [ArenaAPI]
    (cmp : TightCompare T) (m : Model T N) : N.Compare := by
  constructor
  intro ι _ _ B P k x y h ha t ht
  let B' := B.profile G
  let p := P.profile G
  have reg (Q) : (B' + Edges.single x y (WaveSum.profile Q G)).Regular T.cost := by
    rw [← Edges.profile_single, ← Edges.profile_add]
    exact m.regular_graph _
  let w := B'.width (k + Pi.single x p.comass)
  have wy : B'.eff w y = k y := by simp [w, h.symm]
  have before : B'.eff (w + Pi.single x (-p.comass - N.E P / t)) =
      k - Pi.single x (N.E P / t) := by
    rw [Pi.single_sub, Pi.single_neg]
    unfold Edges.eff w Edges.width
    abel
  have after : (B' + Edges.single x y p).eff (w + Pi.single y (t + p.mass)) =
      k + Pi.single y t := by
    rw [Edges.eff, Edges.mass_add, Edges.mass_single h, Pi.single_add,
        show EdgeMass.val (star p) = p.comass from Profile.mass_star p,
        show EdgeMass.val p = p.mass from rfl]
    unfold w Edges.width
    abel
  rw [m.vol, m.vol, Edges.profile_add, Edges.profile_single, ← before, ← after]
  rw [← vol, ← vol]
  apply ge_of_tendsto' ((tendsto_vol (fun n => reg (P.trim n)) (reg P)
    (P.monotone_trim_profile G) P.tendsto_trim_apply _).div_const _)
  exact fun n => cmp h (m.regular_graph B) (m.regular P)
    (P.inside_trim G n) (reg _) w wy ha ht (m.bound P t ht).2

public theorem api
    [SectionAPI] [ArenaAPI] [VolumeAPI] [SilkAPI] [DiagTheory] [CoreAPI] [Kernel.FocusAPI]
    (caps : ∀ (A : AC) [A.Tensor] [A.Ambient], Caps A)
    (core : ∀ {A : AC} [A.Tensor] [A.Ambient] {G : PhaseGroup} (T : Kernel A G)
      [T.Sound], CoreTape T) :
    API where
  compare m := TightCompare.compare (tight (caps _) (core _)) m
  layer m := layerModel (caps _) m
  tri m s := Triple.triSlot (caps _) m s

end OAI.NumberTheory.BSD.C09.Width
