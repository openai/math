module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Landing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Output

/-!
# From vertical to horizontal

The launch at delay u pushes from width a = z u + μ to the
slot at width w via the dyadic radix, then the cubby quotient.
The destination is defined generically at w.

Two uses of the tape digit rule:
* On each pin over p, vertical clear containment lets us match the
  ink charge integrally (loss ≤ 2).
* At 2 we obtain an additional depth of cost about (w − a) / t.

And uses of the wall identity (besides the zero wall):
* pulse at w: rank of destination
* single branch at w: rank on projection
* partial height at w: rank meeting age (regularity)
* pulse at a: full rank at launch
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Eval

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
open BSD.SharedCat P2 H Filter

variable {A : Arith} {T : Tape A} {k : Knob} {s : Stage k} {K₀ K : Level}
  {h : K₀ ≤ K} {p : Nat.Primes} {V : A.C}

/-! ### Parameters -/

def q : Nat.Primes := ⟨2, Nat.prime_two⟩

def ε (s : Stage k) : ℝ := s.P ^ (-5 : ℝ)
def err (s : Stage k) : ℝ := s.P ^ (0.55 : ℝ) + 6
def rate (c : Cubby s h) : ℝ := c.w / c.t - 4

lemma eps_pos (s : Stage k) : 0 < ε s := by unfold ε; positivity

lemma tiny : s.α * ε s ≤ 1 := by
  rw [Stage.α, ε, ← Real.rpow_add s.P_pos]
  exact Real.rpow_le_one_of_one_le_of_nonpos s.one_lt_P.le (by norm_num)

lemma log_q : logPeriod q ≤ 1 := by
  unfold q logPeriod
  norm_num
  exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)

lemma q_ne (hp : s.P ≤ Real.log p.val) : q ≠ p := by
  rintro rfl
  exact s.one_lt_P.not_ge (hp.trans log_q)

section
variable {z : ℝ} {c : Cubby s h} (hc : z = c.t * s.α)

lemma dur (r : ℝ) : c.box.digitDur p r = r / c.t - logPeriod p / s.P := by
  rw [FreqBox.digitDur, c.exp_x, c.box_h]
  have := c.pos
  field_simp

lemma box_le : c.box.μ ≤ c.t := by
  rw [c.box_μ]
  exact (mul_le_of_le_one_right (div_nonneg c.pos.le s.P_pos.le)
    (s.β_le_half.trans (by norm_num))).trans (div_le_self c.pos.le s.one_lt_P.le)

include hc

lemma fit {d} (hd : d ≤ s.qWidth + ε s) : z*d ≤ c.w - c.box.μ := by
  rw [hc, Cubby.w, mul_assoc]
  have h' : s.α*d ≤ 5*s.P^(1.5 : ℝ) + 1 := by
    apply (mul_le_mul_of_nonneg_left hd s.α_pos.le).trans
    rw [mul_add, Stage.qWidth, mul_left_comm, s.α_mul_tint]
    exact add_le_add le_rfl tiny
  apply (mul_le_mul_of_nonneg_left h' c.pos.le).trans
  have hh := Real.one_le_rpow s.one_lt_P.le (show (0:ℝ) ≤ 1.5 by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hh c.pos.le, c.pos, box_le (c := c)]

lemma pay (u : ℝ) :
    rate c - z*(u-2*ε s)/c.t ≤ c.box.digitDur q (c.w - (z*u + c.μ)) := by
  have h₁ : c.μ/c.t ≤ 1 := (div_le_one c.pos).mpr (c.μ_le.trans box_le)
  have h₂ : logPeriod q / s.P ≤ 1 := (div_le_one s.P_pos).mpr (log_q.trans s.one_lt_P.le)
  have h₃ : z * ε s / c.t ≤ 1 := by
    rw [hc, mul_assoc, mul_div_cancel_left₀ _ c.pos.ne']
    exact tiny
  rw [rate, dur]
  linear_combination h₁ + h₂ + 2 * h₃

lemma depth_ok (hp : Real.log p.val ≤ 2*s.P) (b : ℝ) :
    -b ≤ c.box.digitDur p (z*((2-b)/s.α)) := by
  have : logPeriod p / s.P ≤ 2 := (div_le_iff₀ s.P_pos).mpr hp
  rw [dur, hc, mul_assoc, mul_div_cancel₀ _ s.α_pos.ne', mul_div_cancel_left₀ _ c.pos.ne']
  linarith only [this]

lemma margin_term : 2 * ε s * z * s.θ / c.μ ≤ 2*K₀.degree := by
  rw [hc, Cubby.μ, c.box_μ]
  have := c.pos
  have hβ := s.β_pos
  calc
    _ = 2*K₀.degree*(ε s*s.α*s.θ*s.P / s.β) := by field_simp
    _ ≤ _ := by
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [ε, Stage.α, Stage.θ, Stage.β, ← Real.rpow_add s.P_pos,
        ← Real.rpow_add s.P_pos, ← Real.rpow_add_one s.P_pos.ne',
        ← Real.rpow_sub s.P_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos s.one_lt_P.le (by linarith only [k.a_pos])

end

lemma margin (K₀ : Level) (k : Knob) :
    ∀ᶠ s in k.life, err s + 2*K₀.degree ≤ s.P^(0.56 : ℝ) := by
  filter_upwards [((tendsto_rpow_atTop (show (0:ℝ) < 0.01 by norm_num)).comp
    k.tendsto_P).eventually (eventually_ge_atTop (7+2*K₀.degree : ℝ))] with s hs
  rw [err, show (0.56:ℝ) = 0.55 + 0.01 by norm_num, Real.rpow_add s.P_pos]
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity))
  have h₁ := Real.one_le_rpow s.one_lt_P.le (show (0:ℝ) ≤ 0.55 by norm_num)
  linarith only [mul_le_mul_of_nonneg_right h₁ (show (0:ℝ) ≤ 6+2*K₀.degree by positivity)]

/-! ### Wall ranks -/

lemma pulse (B : FreqBox) (F : Level) (g : F.G) : (B.pulse F g).Regular F :=
  ⟨B.lsc_pulse _ _, B.bv_pulse _ _, B.atLevel_pulse _ _⟩

lemma pull_bot {X Y : A.C} (f : X ⟶ Y) (V : A.C) :
    pullCut (f ▷ V) ⊥ = cylL (pullCut f ⊥) V := by
  simpa only [bot_tensorCut, cylL] using pullCut_whiskerRight f ⊥ V

variable [Shifts A] {Q : Pins K p → SimpleScore (Cut V)} {D : Series T V}
  {c : Cubby s h}

/-- Destination prefix (on levels): wide lane projected to the slot. -/
def dest (c : Cubby s h) (Q : Pins K p → SimpleScore (Cut V)) (D : Series T V)
    (x : Cut V) : Cut (c.slot Q T : A.C) :=
  pullCut (c.slot Q T).arrow (pushCut (c.π T ▷ V) (D.lane c.w x))

variable (hd : Vertical Q s.qWidth (s.P ^ (-20:ℝ)) (ε s) D)
  (hc : D.z = c.t * s.α) (hq : s.InkOK Q)

section Ranks

include hd

lemma mono_dest (c : Cubby s h) {u u' : ℝ} (hu : u ≤ u') :
    dest c Q D (D.L u) ≤ dest c Q D (D.L u') :=
  pullCut_mono _ (pushCut_mono _ (hd.rules.mono_E hu _))

lemma rat_dest (c : Cubby s h) (u : ℝ) :
    Rational (dest c Q D (D.L u)) :=
  ((hd.rules.clear_E ..).rational.push _).pull _

variable [T.Base]

lemma size_E {u a : ℝ} (ha : D.z * min u s.qWidth ≤ a) :
    size (D.E u a) = a * size (D.L u) + D.toll (D.L u) := by
  simpa [cylL] using hd.size_wall (s := u) (a := a) .zero (by simpa)

lemma size_eval {Y : A.C} {u a : ℝ} (f : T.obj a ⟶ Y)
    {m : Profile} (hm : m.Regular K)
    (hf : pullCut f ⊥ = T.kernel a m)
    (ha : D.z * min u s.qWidth ≤ a - m.mu) :
    size (pushCut (f ▷ V) (D.E u a)) = m.mu * size (D.L u) := by
  have ha' := ha.trans (sub_le_self _ (Profile.mu_nonneg hm.nonneg))
  rw [size_pushCut, pull_bot, hf, hd.size_wall hm ha, size_E hd ha']
  ring

include hc
omit hd [T.Base] [Shifts A] in
lemma at_w (u : ℝ) {m : Profile} (hm : m.mu ≤ c.box.μ) :
    D.z * min u s.qWidth ≤ c.w - m.mu :=
  (fit hc ((min_le_right u _).trans (le_add_of_nonneg_right (eps_pos _).le))).trans
    (sub_le_sub_left hm _)

lemma meet_age (σ : Branch h) (u : ℝ) (i : unitInterval) :
    size (pushCut (c.fork T σ ▷ V) (D.E u c.w) ⊓ c.ageB T σ i ⊗ₖ ⊤) =
      (1 - i.val) * (c.μ * size (D.L u)) / Nat.card (Branch h) := by
  have hp := pulse c.box K σ.color
  have hm := c.μ_pulse_le K σ.color
  have ht : (i.val • c.box.pulse K σ.color).mu ≤ c.box.μ := by
    rw [Profile.mu_smul]
    exact (mul_le_of_le_one_left (Profile.mu_nonneg hp.nonneg) i.property.2).trans hm
  have hn : (Nat.card (Branch h) : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [← pushCut_inf_pullCut, size_pushCut, inf_assoc,
    inf_eq_right.mpr (pullCut_mono _ bot_le),
    pullCut_whiskerRight, c.pull_ageB, ← cylL,
    pull_bot, c.pull_fork_bot, hd.size_wall hp (at_w hc u hm),
    hd.size_wall (hp.smul i.property.1) (at_w hc u ht),
    Profile.mu_smul, FreqBox.mu_pulse, ← c.m_mul_card, Cubby.m,
    eq_div_iff hn]
  ring

variable [Neutral V]
include hq
open CategoryTheory.Limits

omit hd hc in
lemma push_dest (c : Cubby s h) (D : Series T V) (u : ℝ) :
    pushCut (c.slot Q T).arrow (dest c Q D (D.L u)) =
      pushCut (c.π T ▷ V) (D.E u c.w) := by
  rw [dest, pushCut_pullCut, pushCut_top, imageSubobject_mono,
    Subobject.mk_arrow, hq.liftCut_slot, top_inf_eq]
  rfl

lemma size_dest (u : ℝ) : size (dest c Q D (D.L u)) = c.μ * size (D.L u) := by
  rw [← size_pushCut_mono (c.slot Q T).arrow, push_dest hq,
    size_eval hd _ ((pulse ..).mono h) (c.pull_π_bot ..) (at_w hc u (c.μ_pulse_le ..)),
    FreqBox.mu_pulse, Cubby.μ]

lemma regular (u : ℝ) : c.Regular Q T (dest c Q D (D.L u)) := by
  intro σ
  dsimp only
  rw [pushCut_comp, push_dest hq, ← pushCut_comp, ← comp_whiskerRight, c.π_proj,
    size_dest hd hc hq]
  exact ⟨fun g hg =>
    ((hd.admits hg).preserves_E ..).push (g.hom_before _), meet_age hd hc σ u⟩

end Ranks

/-! ### Ink containment -/

omit [Shifts A] in
open scoped SimpleScore in
lemma le_tensor_modify {ι : Type*} [Fintype ι]
    {X : A.C} [Bundle X] [Bundle V]
    {R : Region A ι} {G : ι → SimpleScore (Cut V)} {Y : Subobject (X ⊗ V)}
    (hg : ∀ i, (G i).Rational) (hn : ∀ i, G i ≤ 0)
    (test : ∀ i b, b < 0 → Y ≤ sat (⊤ ⊗ₖ (G i).strict b) ⊔ (R.shift i (-b)).down _) :
    Y ≤ Subobject.tensor ⊤ (R.modify G) := by
  refine le_trans ?_ (Subobject.tensor_mono
    (show R.modify (fun _ => (0 : SimpleScore (Cut X))) ≤ ⊤ from le_top) le_rfl)
  rw [← R.modify_tensor (fun _ => SimpleScore.rational_zero) hg (fun _ => le_rfl) hn,
    R.le_modify]
  intro i
  have hi : (0 : SimpleScore (Cut X)) ⊠ₐ G i ≤ 0 := by
    simpa using SimpleScore.tensor_mono
      (show (0 : SimpleScore (Cut X)) ≤ 0 from le_rfl) (hn i)
  rw [Shift.le_patch _ (SimpleScore.rational_zero.tensor (hg i)) hi]
  intro b
  rcases lt_or_ge b 0 with hb|hb
  · rw [SimpleScore.zero_tensor, SimpleScore.strict_cylR]
    exact test i b hb
  · rw [Shift.of_nonpos _ (neg_nonpos.mpr hb)]
    simp

omit [Shifts A] in
lemma down_tensor {X : A.C} {Y : Subobject X} {d : Depth A} (hy : Y ≤ d.down X) :
    Y.tensor ⊤ ≤ d.down (X ⊗ V) := by
  refine (Subobject.tensor_mono hy le_rfl).trans ?_
  rw [← d.onSub_top, d.onSub_tensor, Subobject.tensor_top_top, d.onSub_top]

variable [Neutral V]

omit [Shifts A] in
lemma ink_test {X Y : A.C} [Neutral X] [Bundle Y] {f : X ⟶ Y}
    {E : Cut (X ⊗ V)} {P : Cut X} {W : Cut V} {d : Depth A}
    (he : Rational E) (hp : Clear P) (hw : Clear W)
    (pin : E ≤ P ⊗ₖ ⊤ ⊔ ⊤ ⊗ₖ W)
    (digit : (sat P).push f ≤ d.down Y) :
    (sat E).push (f ▷ V) ≤ sat (⊤ ⊗ₖ W) ⊔ d.down _ := by
  have hl := hp.tensor (clear_top V)
  have hr := (clear_top X).tensor hw
  apply (Subobject.push_mono _ (he.sat_mono (hl.sup hr).rational pin)).trans
  rw [hl.sat_sup hr, Subobject.push_sup,
    hp.rational.sat_tensor (rational_top _),
    (rational_top X).sat_tensor hw.rational,
    (rational_top Y).sat_tensor hw.rational,
    Subobject.push_tensor_whiskerRight, Subobject.push_tensor_whiskerRight,
    sat_top, sat_top, sat_top]
  exact sup_le (le_sup_of_le_right (down_tensor digit))
    (le_sup_of_le_left (Subobject.tensor_mono le_top le_rfl))

variable [T.Good]

lemma pin_digit (T : Tape A) [T.Good] (σ : Branch h) (v : Pins K p) {x d : ℝ}
    (hw : x ≤ c.w) (hdep : d ≤ c.box.digitDur p x) :
    (sat (T.cut c.w (x • (Cell.place K (σ.target v).val).pole))).push (c.fork T σ) ≤
      ((Region.pins A K p).shift v d).down _ := by
  apply Depth.spec_le_face
  rw [T.kernel_pulse]
  let r := Route.single K v.finite σ.color
  have hs : A.sector r.sec = (Region.pins A K p).shift v := by
    change A.shiftAt K (.finite v.finite) = _
    rw [v.finite_mk]
    rfl
  have ht : r.target.pole = (Cell.place K (σ.target v).val).pole := by
    rw [σ.target_val, ← v.finite_mk, Place.smul_finite]; rfl
  rw [← ht]
  refine T.spec_digit r c.box hw ?_
  rw [hs, show r.prime = p from v.finite_p]
  exact Shift.monotone _ hdep

variable (hp₁ : s.P ≤ Real.log p.val) (hp₂ : Real.log p.val ≤ 2*s.P)
  (clear : ∀ v, (Q v).Clear)

include hd hc hq hp₂ clear in
lemma integral (u : ℝ) : (sat (D.E u c.w)).push (c.π T ▷ V) ≤ c.slot Q T := by
  rw [Cubby.le_slot]
  intro σ
  rw [← Subobject.push_comp, ← comp_whiskerRight, c.π_proj]
  refine le_tensor_modify (fun v => hq.rational_ink (σ.target v))
    (fun v => hq.nonpos (σ.target v)) ?_
  intro v b hb
  let d := (2-b)/s.α
  have hd₀ : 0 < d := div_pos (by linarith only [hb]) s.α_pos
  rw [Stage.ink, SimpleScore.strict_shift, SimpleScore.strict_scale _ s.α_pos,
    show (b-2)/s.α = -d by unfold d; ring]
  rcases lt_or_ge s.qWidth d with hr|hr
  · have he : (Q (σ.target v)).strict (-d) = ⊤ := top_unique <|
      le_trans (by simpa using hq.lower (σ.target v) (-s.qWidth))
        (SimpleScore.level_le_strict _ (neg_lt_neg hr))
    simp [he]
  refine ink_test (hd.rules.clear_E ..).rational ?_ ((clear _).strict _)
    (hd.pin _ _ _ hd₀) (pin_digit T σ v ?_ (depth_ok hc hp₂ _))
  · exact T.clear_cut_pin _
      (smul_nonneg (mul_nonneg hd.rules.z_pos.le hd₀.le) (Cell.pole_nonneg _))
      (fun z => by rw [Pole.smul_apply, Cell.isPin_place, mul_zero])
  · exact (fit hc (hr.trans (le_add_of_nonneg_right (eps_pos _).le))).trans
      (sub_le_self _ c.box.μ_pos.le)

/-! ### Launch -/

omit [Shifts A] in
lemma combine {X : A.C} {S B : Subobject X} {d e : Depth A} (h : d.Coprm e)
    (hb : e.down X ≤ B) (hs : S ≤ B) (hs' : S ≤ d.down X) :
    S ≤ d.onSub B := by
  rw [← h.onSub_sup S]
  refine sup_le (d.onSub_mono hs) ((e.onSub_mono hs').trans ?_)
  rw [← d.onSub_top, ← Depth.add_onSub, add_comm, Depth.add_onSub, e.onSub_top]
  exact d.onSub_mono hb

def fire (T : Tape A) (c : Cubby s h) (a : ℝ) : T.obj a ⟶ c.S T :=
  T.radix q a c.w ≫ c.π T

def aim (A : Arith) [Shifts A] (c : Cubby s h) (a : ℝ) : Depth A :=
  A.shiftP q (c.box.digitDur q (c.w - a))

section Fire

variable {a : ℝ} (ha : 0 ≤ a) (hw : a ≤ c.w)
include ha hw

omit [Neutral V] in
lemma sharp (y : Subobject (T.obj a ⊗ V)) :
    y.push (fire T c a ▷ V) ≤ (aim A c a).down _ := by
  apply (Subobject.push_mono _ le_top).trans
  rw [← Subobject.tensor_top_top, Subobject.push_tensor_whiskerRight]
  apply down_tensor
  rw [fire, Subobject.push_comp, Subobject.push_top, T.image_radix _ hw]
  apply Depth.spec_le_face
  rw [T.kernel_pulse]
  exact T.spec_digit_whole q _ _ (sub_le_self _ ha) le_rfl

include hd hp₁

omit [Neutral V] [T.Good] in
lemma push_lane (u : ℝ) : pushCut (T.radix q a c.w ▷ V) (D.E u a) ≤ D.E u c.w := by
  rw [pushCut_le_iff, hd.rules.pull_E (q_ne hp₁) ha hw]

include hq

lemma fire_le (u : ℝ) :
    pushCut (fire T c a ▷ V) (D.E u a) ≤
      pushCut (c.slot Q T).arrow (dest c Q D (D.L u)) := by
  rw [fire, comp_whiskerRight, pushCut_comp, push_dest hq]
  exact pushCut_mono _ (push_lane hd hp₁ ha hw u)

include hc

lemma fire_eq {u : ℝ} (hu : a = D.z*u + c.μ) :
    pushCut (fire T c a ▷ V) (D.E u a) =
      pushCut (c.slot Q T).arrow (dest c Q D (D.L u)) := by
  apply eq_of_le_of_size_eq (fire_le hd hq hp₁ ha hw u)
  rw [size_eval hd _ ((pulse c.box K₀ 1).mono h),
    size_pushCut_mono, size_dest hd hc hq, FreqBox.mu_pulse, Cubby.μ]
  · rw [fire, pullCut_comp, c.pull_π_bot,
      T.pull_radix_kernel _ hw (FreqBox.pulse_nonneg _ _ _)]
  · rw [hu, FreqBox.mu_pulse, ← Cubby.μ, add_sub_cancel_right]
    exact mul_le_mul_of_nonneg_left (min_le_left ..) hd.rules.z_pos.le

include hp₂ clear in
lemma fire_deep (u : ℝ) :
    (sat (D.E u a)).push (fire T c a ▷ V) ≤ (aim A c a).onSub (c.slot Q T) := by
  refine combine ?_ (hq.down_le_slot c T) ?_ (sharp ha hw _)
  · exact A.shiftP_coprm (q_ne hp₁) _ _
  · rw [fire, comp_whiskerRight, Subobject.push_comp]
    apply le_trans _ (integral hd hc hq hp₂ clear u)
    apply Subobject.push_mono
    have hz := (hd.rules.clear_E u a).rational
    exact (hz.push_sat_le _).trans ((hz.push _).sat_mono
      (hd.rules.clear_E u _).rational (push_lane hd hp₁ ha hw u))

end Fire

include hd hc hq hp₁ hp₂ clear in
lemma landed (hv : mass V = 1) (under : c.Under Q T) :
    D.Landed (ε s) c.t (rate c) (err s) (c.slot Q T).arrow (dest c Q D) where
  mono := inferInstance
  mass_pos := by rw [hq.mass_slot c T hv]; exact c.μ_pos
  t_pos := c.pos
  err_nonneg := by unfold err; positivity
  degree := by
    apply under.trans
    rw [hq.mass_slot c T hv]
    exact le_of_eq (by
      rw [Series.credit, hd.toll_top, size_top, show len (A.η.obj V) = 1 from hv, hc,
        mul_assoc, mul_div_cancel_left₀ _ c.pos.ne', rate, err]
      ring)
  rational_dest := rat_dest hd _
  mono_dest := mono_dest hd _
  size_dest u := by rw [hq.mass_slot c T hv, size_dest hd hc hq]
  launch {u} act := by
    rw [hq.mass_slot c T hv]
    intro a
    have hs := hd.active (eps_pos _).le act
    have ha : 0 ≤ a := add_nonneg (mul_nonneg hd.rules.z_pos.le hs.1) c.μ_pos.le
    have hw : a ≤ c.w :=
      (add_le_add (fit hc hs.2.le) c.μ_le).trans (sub_add_cancel ..).le
    refine ⟨fire T c a, aim A c a, ?_, fire_eq hd hc hq hp₁ ha hw rfl,
      fire_le hd hq hp₁ ha hw _, fire_deep hd hc hq hp₁ hp₂ clear ha hw _⟩
    rw [aim, Shift.cost_apply', Arith.shiftP, A.weight_shiftBase, one_mul]
    exact (pay hc _).trans (le_max_left ..)

public theorem landing (K₀ : Level) {A : Arith} [Shifts A] (T : Tape A) [T.Good] :
    ∀ᶠ k in huge, ∀ᶠ s in k.life, Landing K₀ T s := by
  refine Eventually.of_forall fun k => ?_
  filter_upwards [margin K₀ k] with s hs
  intro K h p _ hp₁ hp₂ V _ hv Q hq clear D hd under
  let c : Cubby s h := ⟨D.z/s.α, div_pos hd.rules.z_pos s.α_pos⟩
  have hc : D.z = c.t * s.α := (div_mul_cancel₀ _ s.α_pos.ne').symm
  exact ⟨c, _, _, _, _, landed hd hc hq hp₁ hp₂ clear hv (under c), regular hd hc hq,
    (add_le_add le_rfl (margin_term hc)).trans hs⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Eval
