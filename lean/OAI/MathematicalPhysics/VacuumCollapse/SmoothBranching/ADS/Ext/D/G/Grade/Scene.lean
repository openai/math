module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade.Studio

/-!
# The correction stage in pocket coordinates

Continued from `Studio`. Geometry for simultaneous G correction. The
roof controls maximal activation, including where the demands may be
supported for each single-color transaction. We need

* radial masks and roof shutters;
* two kinds of angular partition per band: one giving coverage from a
  certain depth through the roof, one giving coverage down to the surface.

For a physical pass it's important that the partition is independent
of depth where we use it: we need quiet regions (quiet sectors stay
so while sweeping depth). For optical updates we can simply mix the
partitions.

We use rough/fuzzy regions (clopen in suitable price widths), but the
masks used for actual updates must lift. The thresholds controlling
their transitions include an angular aperture and several depths, all
moving with progress.

Also zero-extension and metric properties on this stage.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
namespace Studio

open ZoomCalc T.Glide Play Set Filter

/-- Three aspects of progress. -/
def alpha (u : Beat) : ℝ := 960 - 40*u

def base (u : Beat) : ℝ := (2+u)*1e-19

def rail (u : Beat) : ℝ := 3+u

def mid (u v : Beat) : Beat :=
  ⟨(u+v : ℝ)/2, by constructor <;> linarith only [u.property.1,v.property.1,u.property.2,v.property.2]⟩

variable [Request] [Design] [Forecast]

theorem exists_second (m : Menu) :
    ∃ i : Band m, i.scale = Band.scope (0 : Band m) := by
  rcases Band.next_band (0 : Band m) with ⟨i,-,e⟩ | ⟨-,e⟩
  · exact ⟨i,e⟩
  · rw [Band.scope_zero] at e
    exact False.elim ((Spice.first_lt_db m).ne e)

def second (m : Menu) : Band m := (exists_second m).choose

theorem scale_second (m : Menu) :
    (second m).scale = Band.scope (0 : Band m) :=
  (exists_second m).choose_spec

variable [Zoom] {y : Slip} (s : Studio y)

abbrev spanAt (i : Band y.page) (a : ℝ) : K := K.real a * s.diam i

abbrev basal (y : Slip) (u : Beat) : K := K.real (base u) * y.nextDial.Ldiam

abbrev railing (u : Beat) := s.spanAt (second _) (rail u)

def fromDepth (l : K) : Set Pt := {p | p ∈ s.zone ∧ Fuzzy l (p 2)}

def watch (u : Beat) := s.fromDepth (basal y u)

def long (u : Beat) := s.fromDepth (s.railing u)

def deep := s.fromDepth (s.spanAt 0 0.2)

def hot (u : Beat) : Set Pt := {p | s.ap (alpha u) p ∧ s.Down u 0 p}

def guard (r : Pass) (u v : Beat) :=
  s.fromDepth (match r with
    | .deep => s.spanAt 0 0.15
    | .shallow => s.railing (mid u v))

def edit (u v : Beat) := s.watch u ∩ s.hot v

abbrev Occupancy (y : Slip) := Beat → Band y.page → Seat → Pt → Prop

variable (occ : Occupancy y)

/-- Support permission for a single-color demand. -/
structure Slot (u v : Beat) (i) (k : Seat) (p) : Prop where
  watch : p ∈ s.watch u
  ap : s.ap (alpha v) p
  roof : s.Down v i p
  lit : s.Lit u i p
  occupied : occ v i k p

def lane (u v : Beat) (k : Seat) : Set Pt := {p | p ∈ s.long u ∧ s.Slot occ u v 0 k p}

def route (u v : Beat) (c : Band y.page × Seat) : Set Pt := {p | s.Slot occ u v c.1 c.2 p}

variable {s}

def Good.stage (h : s.Good) (occ : Occupancy y) : Stage Seat (Band y.page × Seat) where
  zone := s.zone
  w := h.window
  top := top y
  watch := s.watch
  long := s.long
  deep := s.deep
  hot := s.hot
  guard := s.guard
  lane := s.lane occ
  route := s.route occ
  edit := s.edit
  strip u v := s.strip u (basal y v) (s.railing v)

/-- Geometric inputs: aperture and roof shutters, sector coverage
between progress levels. -/
structure Coverage (s : Studio y) (occ : Occupancy y) : Prop where
  aperture : ∀ a ∈ Icc (550:ℝ) 960, ∀ b ∈ Icc (550:ℝ) 960, b < a →
    ∃ g : FilterGlass s y.nextDialPrices.Δ,
      (∀ p, s.ap a p → g.val (p 3) = 1) ∧ (∀ p, g.val (p 3) ≠ 0 → s.ap b p)
  shutter (i) {u v} : u < v → Nonempty (Shutter s i u v)
  sectors (i) {u v} : u < v → ∃ n m : Seat → FilterGlass s (ink y i),
    ∀ p ∈ s.zone, s.ap (alpha v) p →
      (∑ k, (n k).val (p 3)) = 1 ∧
      (∑ k, (m k).val (p 3)) = 1 ∧
      (∀ k, (n k).val (p 3) ≠ 0 → Fuzzy (s.spanAt i 0.08) (p 2) →
        s.Down u i p → occ v i k p) ∧
      (∀ k, (m k).val (p 3) ≠ 0 → Fuzzy (p 2) (s.spanAt i 0.5) → occ v i k p)

/-! ## Elementary inclusions -/

section
omit [Request] [Design] [Forecast] [Zoom]

theorem alpha_low (u) : 920 ≤ alpha u := by unfold alpha; linarith only [u.property.2]

theorem alpha_ok (u) : alpha u ∈ Icc (550:ℝ) 960 :=
  ⟨(by norm_num : (550:ℝ) ≤ 920).trans (alpha_low u), by unfold alpha; linarith only [u.property.1]⟩

theorem alpha_strict : StrictAnti alpha :=
  fun _ _ f => by unfold alpha; gcongr

theorem base_strict : StrictMono base :=
  fun _ _ f => mul_lt_mul_of_pos_right (by gcongr) (by norm_num)

theorem base_pos (u) : 0 < base u := by unfold base; have := u.property.1; positivity

theorem rail_strict : StrictMono rail := fun _ _ f => by unfold rail; gcongr

theorem rail_low (u) : 2 < rail u := by unfold rail; linarith only [u.property.1]

theorem rail_pos (u) : 0 < rail u := (by norm_num : (0:ℝ)<2).trans (rail_low u)

theorem mids {u v : Beat} (f : u < v) : u < mid u v ∧ mid u v < v := by
  change (u:ℝ) < v at f
  constructor
  · change (u:ℝ) < (u+v : ℝ)/2
    linarith
  · change (u+v : ℝ)/2 < (v:ℝ)
    linarith
end

namespace Good

variable (h : s.Good) {u v : Beat} {p : Pt}
include h

theorem ap_mono {a b} (g : s.ap b p) (k : a ≤ b) : s.ap a p :=
  Dial.Ap.mono g h.delta_pos.le (K.real_strictMono.monotone k)

theorem span_mono (i) : Monotone (s.spanAt i) :=
  fun _ _ e => mul_le_mul_of_nonneg_right (K.real_strictMono.monotone e) (h.pos i).le

theorem railing_mono : Monotone s.railing :=
  (h.span_mono _).comp rail_strict.monotone

theorem basal_mono : Monotone (basal y) := fun _ _ e =>
  mul_le_mul_of_nonneg_right (K.real_strictMono.monotone (base_strict.monotone e)) h.lpos.le

theorem basal_size (u) : Size (2*y.nextDialPrices.δ) (basal y u) :=
  h.lsize.scale (base_pos u)

theorem railing_size (u) : Size (2*ink' y 0) (s.railing u) := by
  have sz := h.size (second _)
  unfold ink at sz
  rw [scale_second] at sz
  exact sz.scale (rail_pos u)

theorem short_span {a} (ha : 0 < a) : s.railing u ≤ s.spanAt 0 a :=
  ((h.railing_size u).less ((h.size 0).scale ha)
    (by linarith only [h.stretch 0])).le

theorem basal_railing (u v) : basal y u < s.railing v :=
  (h.basal_size u).less (h.railing_size v) (by
    have e := (h.stretch (second _)).trans_le (h.ink_max _)
    unfold ink at e
    rw [scale_second] at e
    exact mul_lt_mul_of_pos_left e (by norm_num))

omit h in
theorem from_anti : Antitone s.fromDepth :=
  fun _ _ e _ hp => ⟨hp.1,hp.2.trans_left e⟩

theorem watch_anti : Antitone s.watch := from_anti.comp_monotone h.basal_mono

theorem long_anti : Antitone s.long := from_anti.comp_monotone h.railing_mono

theorem watch_sub (u) : s.long u ⊆ s.watch u := from_anti (h.basal_railing u u).le

theorem long_sub (u) : s.deep ⊆ s.long u := from_anti (h.short_span (by norm_num))

theorem long_lit (hp : p ∈ s.long u) : s.Lit u 0 p := by
  intro j e roof
  have : j = second _ := Band.scale_strict.injective (e.trans (scale_second _).symm)
  subst j
  have f := hp.2.trans (h.big roof)
  exact (f.lt_coeff (h.pos _) (show 1.2 < rail u by linarith only [rail_low u])).false

theorem hot_mono : Monotone s.hot := fun _ _ e _ hp =>
  ⟨h.ap_mono hp.1 (alpha_strict.antitone e),h.enlarge e hp.2⟩

theorem hot_slot {occ} {i k} (hp : s.Slot occ u v i k p) : p ∈ s.hot v := by
  refine ⟨hp.ap,?_⟩
  by_cases z : i = 0
  · subst i; exact hp.roof
  have g := h.big hp.roof
  refine h.small (g.trans_right (((h.size i).scale (by norm_num : (0:ℝ)<1.2)).less
    ((h.size 0).scale (by norm_num : (0:ℝ)<0.9)) ?_).le)
  exact mul_lt_mul_of_pos_left (h.inks (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm z))) (by norm_num)

/-! ## Wash (short strip) -/

variable {occ} (cov : s.Coverage occ)
include cov

theorem aperture (uv : u < v) :
    ∃ f : Mask (h.window u),
      (∀ p, s.ap (alpha u) p → f.val p = 1) ∧
      (∀ p, f.val p ≠ 0 → s.ap (alpha v) p) := by
  obtain ⟨g,one,sub⟩ := cov.aperture _ (alpha_ok u) _ (alpha_ok v) (alpha_strict uv)
  exact ⟨h.glass g h.fogΔ,one,sub⟩

variable [ElemTheory]

theorem wash [Cal.ZoomTheory] {c : Stakes} (hf : fee y ∈ Icc c.step c.b)
    (uv : u < v) : Nonempty ((h.stage occ).Wash c u v) := by
  obtain ⟨f,one,sub⟩ := h.aperture cov uv
  obtain ⟨bas⟩ := h.rise u h.lsize (base_pos _) (base_strict uv)
  obtain ⟨up⟩ := h.rise u (h.size (second _)) (rail_pos _) (rail_strict uv)
  refine ⟨{
    short := h.short (h.railing_size v)
    normal := rfl
    region := fun _ hp => h.watch_anti uv.le ⟨hp.1,hp.2.1⟩
    cross := fun _ hu => h.cross hu
    fee := hf
    cover := fun _ hp => ⟨hp.1.1,hp.1.2,opposite fun g => hp.2 ⟨hp.1.1,g⟩⟩
    source := bas.f * (up.f.flip * f)
    support := fun _ hp n => ⟨hp, bas.lower (Mask.factors n).1⟩
    one := ?_
    quiet := {p | p ∈ s.zone ∧ (s.ap (alpha v) p → Fuzzy (s.railing v) (p 2))}
    stable := fun _ g => (h.nearby g.1).mono fun _ hz =>
      ⟨hz.zone, fun ap => (g.2 (hz.ap.mpr ap)).trans hz.ge⟩
    through := fun _ hp g _ hx =>
      ⟨(slide hp hx).1,fun ap => (g.2 ap).trans (slide hp hx).2⟩
    off := ?_
    inlet := fun _ hp => ⟨hp.1.1,fun _ => .of_le hp.2.ge⟩
    long := fun _ hp => ⟨hp.1,fun _ => hp.2⟩
    hem := bas.f
    plate := fun _ hp => bas.high hp.1 hp.2.1
    edit := ?_ }⟩
  · intro p hp k g
    have sm : Fuzzy (p 2) (s.railing u) := opposite fun d => g ⟨hp.1,d⟩
    refine (h.nearby hp.1).mono fun q hz => ?_
    rw [Mask.mul_val,Mask.mul_val,bas.one (hp.2.1.trans hz.ge),
      up.flip_one (hz.le.trans sm),one _ (hz.ap.mp k.1),one_mul,one_mul]
  · intro p _ g
    by_contra n
    obtain ⟨half,fn⟩ := Mask.factors (Mask.factors n).2
    exact half (up.flip_zero (g.2 (sub p fn)))
  · intro p hp bn nq
    obtain ⟨ap,k⟩ := Classical.not_imp.mp (show ¬ (s.ap (alpha v) p → Fuzzy (s.railing v) (p 2))
      from fun g => nq ⟨hp,g⟩)
    exact ⟨⟨hp,bas.lower bn⟩,ap,h.small ((opposite k).trans_right (h.short_span (by norm_num)))⟩

/-! ## Shield (the two physical passes) -/

variable [ArcTheory]

/-- Common construction. First stencil the source region by a mask;
the lamp is a robust version of the angle partition (mask out the
lowest values). We want the quiet set to be clopen in our arena and
remain quiet when sliding toward deeper x, so we are careful about
the cutoff defining the quiet region: we can use aperture, roof or
an upper depth bound, and the angle mask being tiny.

We also take the lower height cutoff as the hem. -/
private theorem stencil (uv : u < v)
    (r : Pass)
    (guard_sub : s.guard r u v ⊆ s.watch u)
    (goal_sub : (h.stage occ).goal r v ⊆ s.guard r u v)
    (lower top : Mask (h.window u))
    (lam : Seat → FilterGlass s (ink y 0)) (P : Pt → Prop)
    (move : ∀ {p q}, Nearby s p q → P q → P p)
    (retreat : ∀ {p x}, Fuzzy (p 2) x → P (Window.setX p x) → P p)
    (top_sat : ∀ p, top.val p ≠ 0 → P p)
    (long : ∀ p ∈ s.zone, lower.val p ≠ 0 → p ∈ s.long u)
    (bot_one : ∀ p ∈ s.guard r u v, ∀ᶠ q in nhdsZ p, lower.val q = 1)
    (top_one : ∀ p ∈ s.guard r u v, p ∈ s.hot u → p ∉ (h.stage occ).prior r →
      ∀ᶠ q in nhdsZ p, top.val q = 1)
    (sum : ∀ p ∈ s.zone, s.ap (alpha v) p → (∑ i, (lam i).val (p 3)) = 1)
    (entry : ∀ p ∈ s.zone, s.ap (alpha v) p → P p → lower.val p ≠ 0 →
      ∀ i, (lam i).val (p 3) ≠ 0 → s.Down v 0 p ∧ occ v 0 i p) :
    Nonempty ((h.stage occ).Shield r u v) := by
  obtain ⟨f,one,sub⟩ := h.aperture cov uv
  let m : Seat → Mask (h.window u) := fun i => h.glass (lam i) fun j =>
    (h.stretch 0).le.trans ((h.ink_min j).trans (h.hazy j).le)
  refine ⟨{
    guard_sub := guard_sub
    goal_sub := goal_sub
    source := lower * top * f
    support := fun p hp n => long p hp (Mask.factors (Mask.factors n).1).1
    one := ?_
    lamp := Mask.robust m
    sum := ?_
    quiet := fun i => {p | p ∈ s.zone ∧ (s.ap (alpha v) p → P p → High 0 ((m i).val p))}
    mute := ⟨?_, fun _ _ hp g _ hx =>
      ⟨(slide hp hx).1,fun ap d => g.2 ap (retreat (slide hp hx).2 d)⟩⟩
    off := ?_
    hem := lower
    plate := bot_one
    lane := ?_ }⟩
  · intro p hp k n
    filter_upwards [h.nearby (guard_sub hp).1,bot_one _ hp,top_one _ hp k n] with q hz l t
    rw [Mask.mul_val,Mask.mul_val,l,t,one _ (hz.ap.mp k.1),one_mul,one_mul]
  · intro p hp n
    exact (h.nearby hp).mono fun q hz =>
      Mask.robust_sum (sum q hz.zone (hz.ap.mp (sub _ (Mask.factors n).2)))
  · intro i p g
    by_cases hi : High 0 ((m i).val p)
    · exact ((h.nearby g.1).and (Mask.still_high g.1 hi)).mono fun _ k =>
        ⟨k.1.zone,fun _ _ => k.2⟩
    exact (h.nearby g.1).mono fun _ hz =>
      ⟨hz.zone,fun ap d => (hi (g.2 (hz.ap.mpr ap) (move hz d))).elim⟩
  · intro i p hp n g
    obtain ⟨k,l⟩ := Mask.factors n
    exact (Mask.still_high hp (g.2 (sub _ l) (top_sat _ (Mask.factors k).2))).mono
      fun _ hz => Mask.robust_off hz
  · intro i p hp bot g
    have no : ¬ (s.ap (alpha v) p → P p → High 0 ((m i).val p)) := fun k => g ⟨hp,k⟩
    push Not at no
    have n : (m i).val p ≠ 0 := fun e => no.2.2 (by rw [e]; exact .zero)
    obtain ⟨down,j⟩ := entry p hp no.1 no.2.1 bot i n
    have l := long _ hp bot
    exact ⟨l,h.watch_sub _ l,no.1,down,h.long_lit l,j⟩

theorem shield (uv : u < v) (r) : Nonempty ((h.stage occ).Shield r u v) := by
  obtain ⟨lo,hi⟩ := mids uv
  obtain ⟨near,other,cover⟩ := cov.sectors 0 hi
  cases r
  case deep =>
    obtain ⟨bot⟩ := h.rise u (h.size 0) (by norm_num : (0:ℝ)<0.08)
      (by norm_num : (0.08:ℝ)<0.15)
    obtain ⟨top⟩ := cov.shutter 0 lo
    refine h.stencil cov uv .deep
      ((from_anti (h.short_span (by norm_num))).trans (h.watch_sub u))
      (from_anti (h.span_mono 0 (by norm_num)))
      bot.f (h.shutter top) near (s.Down (mid u v) 0)
      (fun hz => hz.roof.mpr) (fun f g => h.lower g f)
      top.roof
      (fun _ hp n => ⟨hp,(bot.lower n).trans_left (h.short_span (by norm_num))⟩)
      (fun _ hp => bot.high hp.1 hp.2)
      (fun _ hp g _ => (h.nearby hp.1).mono fun _ hz => top.one _ (hz.roof.mp g.2))
      (fun _ hp ap => (cover _ hp ap).1)
      (fun _ hp ap d bn i n => ⟨h.enlarge hi.le d,
        (cover _ hp ap).2.2.1 i n (bot.lower bn) d⟩)
  case shallow =>
    obtain ⟨bot⟩ := h.rise u (h.size (second _)) (rail_pos _) (rail_strict lo)
    obtain ⟨top⟩ := h.rise u (h.size 0) (by norm_num : (0:ℝ)<0.2)
      (by norm_num : (0.2:ℝ)<0.5)
    refine h.stencil cov uv .shallow
      ((h.long_anti lo.le).trans (h.watch_sub u))
      (h.long_anti hi.le)
      bot.f top.f.flip other (fun p => Fuzzy (p 2) (s.spanAt 0 0.5))
      (fun hz g => hz.ge.trans g) (fun f g => f.trans g)
      (fun _ => top.upper)
      (fun _ hp n => ⟨hp,bot.lower n⟩)
      (fun _ hp => bot.high hp.1 hp.2)
      ?_
      (fun _ hp ap => (cover _ hp ap).2.1)
      (fun _ hp ap f _ i n => ⟨h.small (f.trans_right (h.span_mono 0 (by norm_num))),
        (cover _ hp ap).2.2.2 i n f⟩)
    intro p hp _ g
    exact (h.nearby hp.1).mono fun _ hz =>
      top.flip_one (hz.le.trans (opposite fun d => g ⟨hp.1,d⟩))

/-! ## Scroll (optical correction) -/

omit [ArcTheory] in
/-- Split a mask by angular sector within one band. -/
private theorem seat {w : Beat} (wv : w < v) (i : Band y.page)
    (f : Mask (h.window u)) (prop : ∀ p, f.val p ≠ 0 → s.Down w i p)
    (inlet : ∀ p ∈ s.zone, f.val p ≠ 0 →
      p ∈ s.watch u ∧ s.ap (alpha v) p ∧ s.Lit u i p) :
    ∃ g : Seat → Mask (h.window u),
      (∀ p ∈ s.zone, (∑ k, (g k).val p) = f.val p) ∧
      (∀ k, ∀ p ∈ s.zone, (g k).val p ≠ 0 → s.Slot occ u v i k p) := by
  obtain ⟨near,other,cover⟩ := cov.sectors i wv
  obtain ⟨b⟩ := h.rise u (h.size i) (by norm_num : (0:ℝ)<0.08)
    (by norm_num : (0.08:ℝ)<0.5)
  let g k :=
    b.f * h.tint (near k) f prop + b.f.flip * h.tint (other k) f prop
  have val (k p) : (g k).val p =
      f.val p * (b.f.val p * (near k).val (p 3) + b.f.flip.val p * (other k).val (p 3)) := by
    simp only [g,Mask.add_val,Mask.mul_val,tint]
    ring
  refine ⟨g,?_,?_⟩
  · intro p hp
    simp only [val, ← Finset.mul_sum, Finset.sum_add_distrib]
    by_cases e : f.val p = 0
    · rw [e,zero_mul]
    obtain ⟨a,c,-⟩ := cover p hp (inlet p hp e).2.1
    rw [a,c,mul_one,mul_one,Mask.flip_val]
    ring
  · intro k p hp n
    rw [val,mul_ne_zero_iff] at n
    obtain ⟨z,ap,l⟩ := inlet p hp n.1
    have d := prop p n.1
    refine ⟨z,ap,h.enlarge wv.le d,l,?_⟩
    obtain ⟨-,-,r,t⟩ := cover p hp ap
    by_cases e : b.f.val p * (near k).val (p 3) = 0
    · rw [e,zero_add,mul_ne_zero_iff] at n
      exact t k n.2.2 (b.upper n.2.1)
    exact r k (mul_ne_zero_iff.mp e).2 (b.lower (mul_ne_zero_iff.mp e).1) d

omit [ArcTheory] in
theorem scroll (uv : u < v) : Nonempty ((h.stage occ).Scroll u v) := by
  obtain ⟨lo,hi⟩ := mids uv
  obtain ⟨a,one,sub⟩ := h.aperture cov uv
  obtain ⟨b⟩ := h.rise u h.lsize (base_pos _) (base_strict uv)
  let c i := (cov.shutter i lo).some
  let m i := h.shutter (c i)
  let f i := a * b.f * Mask.priority m i
  have prop i p (n : (f i).val p ≠ 0) : s.Down (mid u v) i p :=
    (c i).roof p (Mask.prefer (Mask.factors n).2).1
  have inlet i p (hp : p ∈ s.zone) (n : (f i).val p ≠ 0) :
      p ∈ s.watch u ∧ s.ap (alpha v) p ∧ s.Lit u i p := by
    obtain ⟨k,z⟩ := Mask.factors n
    obtain ⟨ap,bn⟩ := Mask.factors k
    refine ⟨⟨hp,b.lower bn⟩,sub p ap,?_⟩
    intro j e d
    have ij : i < j := Band.scale_strict.lt_iff_lt.mp (e.symm ▸ Band.scale_lt_scope i)
    exact (Mask.prefer z).2 j ij ((c j).one p d)
  choose g sum slot using fun i => h.seat cov hi i (f i) (prop i) (inlet i)
  refine ⟨⟨fun r => g r.1 r.2, ?_, fun _ _ hp n =>
    ⟨(slot _ _ _ hp n).watch,slot _ _ _ hp n⟩⟩⟩
  intro p hp k
  rw [Fintype.sum_prod_type]
  have total := Mask.select (show (m 0).val p = 1 from (c 0).one p k.2)
  simp only [sum _ p hp.1,f,Mask.mul_val,one p k.1,b.one hp.2,one_mul,total]

theorem ok [Cal.ZoomTheory] {c : Stakes} (hf : fee y ∈ Icc c.step c.b)
    (hw : broad y ≤ c.b / 4) : (h.stage occ).Ok c where
  zone _ := rfl
  watch _ := fun _ hp => hp.1
  long := h.watch_sub
  deep := h.long_sub
  watch_anti := h.watch_anti
  long_anti := h.long_anti
  slides := h.slides
  width _ := hw
  shield r _ _ f := h.shield cov f r
  wash := h.wash cov hf
  scroll := h.scroll cov

end Good
end Studio
end

section
namespace Window

open ZoomCalc
variable [Zoom] {X R : Type} [Arcs X] [Reps X R]

def free (w : Window) : Window :=
  { w with deck := fun _ _ _ => False, move := fun _ _ _ h => h.elim }

theorem Reg.release {w : Window} {f : Sky → Pt → X} (h : w.Reg f) : w.free.Reg f :=
  ⟨h.lifts, fun _ hs => h.hol hs, fun _ _ _ z => False.elim z⟩

end Window
end

section
namespace Studio

open ZoomCalc T.Glide Play Set Filter

variable [Request] [Design] [Forecast] [Zoom]
  {y : Slip} (s : Studio y)

/-! ## Zero extension to the whole pocket coordinate space

This will let us use globally defined demands in transactions.
For lifts we exploit that the allowed support is insulated from
the boundary (with the top of the arena strictly deeper than the
biggest activation roof). -/

def out {X : Type} [Zero X] (f : Sky → Pt → X) : Sky → Pt → X :=
  fun a => s.zone.indicator (f a)

def Local {X : Type} [Zero X] (U : Set Pt) (f : Sky → Pt → X) : Prop :=
  ∀ a, ∀ x ∈ s.zone, x ∉ U → f a x = 0

variable {s} {X : Type} [Zero X] {f : Sky → Pt → X} {a : Sky} {p : Pt}

theorem here (hp : p ∈ s.zone) : s.out f a p = f a p :=
  indicator_of_mem hp _

theorem away (hp : p ∉ s.zone) : s.out f a p = 0 :=
  indicator_of_notMem hp _

theorem location (n : s.out f a p ≠ 0) : p ∈ s.zone :=
  by_contra fun k => n (away k)

theorem Local.inside {U} (h : s.Local U f) (n : s.out f a p ≠ 0) : p ∈ U :=
  by_contra fun k => n ((here (location n)).trans (h _ _ (location n) k))

namespace Good

variable (h : s.Good)
  {u v : Beat} {i : Band y.page} {q : Pt}

include h

theorem patchBack (hq : q ∈ patch y i p) (l : s.Lit u i q) :
    patch y i q = patch y i p := by
  have dp : depth y p ≤ 2*fog y i := by
    by_contra! k
    have di := h.tight l
    have z : High (depth y q) (p 2-q 2) := by
      rw [← neg_sub]
      exact ((mem_box.mp hq 2).mono
        (show depth y q ≤ fog y i + depth y p/2 by linarith only [k,di])).neg
    exact k.not_ge ((Wx.kappa_congr y z).le.trans di)
  have e : depth y q = depth y p := Wx.kappa_congr _ (high dp hq)
  unfold patch span
  rw [e]
  exact box_eq hq

theorem deck_zone {a b v} (d : s.deck a b v) : p + v ∈ s.zone ↔ p ∈ s.zone := by
  refine ⟨fun g => ?_,fun g => (h.window 0).move d g⟩
  obtain ⟨e,z,t,eq⟩ := h.deck_note d
  have tn : Turn (-z) := by simpa only [Turn,neg_div] using t.neg
  exact ⟨by simpa only [Pi.add_apply,e,add_zero] using g.1,
    by simpa only [ap,Pi.add_apply,eq,mul_neg,add_neg_cancel_right] using Dial.Ap.turn g.2 tn⟩

variable {R : Type} [Arcs X] [Reps X R]

theorem per (hf : (h.window u).Reg f) {b v} (d : s.deck a b v) (p) :
    s.out f b (p+v) = s.out f a p := by
  by_cases k : p ∈ s.zone
  · rw [here ((h.deck_zone d).mpr k), here k, hf.per d k]
  rw [away (mt (h.deck_zone d).mp k), away k]

/-- Holomorphy on a patch, when lit or when actual support requires that
band to be lit. -/
theorem pose (hf : (h.window u).free.Reg f) (a)
    (ok : s.Lit u i p ∨ s.Local {q | s.Lit u i q} f) :
    Hol (fun z => s.out f z.1 z.2) (s.sky a ×ˢ patch y i p) := by
  by_cases nz : ∃ b q, q ∈ patch y i p ∧ s.out f b q ≠ 0
  · obtain ⟨_,q,z,n⟩ := nz
    have l : s.Lit u i q := ok.elim
      (fun hi => h.still ((h.patch_zone hi z).mp (location n)) hi z)
      (fun k => k.inside n)
    rw [← h.patchBack z l]
    exact (hf.hol (h.test (location n) l a)).congr fun _ hz =>
      (here (h.patch_subset (location n) l hz.2)).symm
  push Not at nz
  exact (Hol.const 0).congr fun _ hz => (nz _ _ hz.2).symm

theorem broad_hol (hf : (h.window u).free.Reg f) (a p) :
    Hol (fun z => s.out f z.1 z.2) (disc (broad y) (a,p)) := by
  rw [disc_prod]
  exact (h.pose hf a (.inl (h.last p))).mono (prod_mono (h.wy _) (h.broad_patch _ _))

theorem lifts {occ} (cov : s.Coverage occ)
    (height : s.spanAt 0 1.3 < top y)
    (hf : (h.window u).free.Reg f) (loc : s.Local (s.edit u v) f) :
    Lifts (fun z : Sky × Pt => s.out f z.1 z.2) := by
  obtain ⟨g,one,sub⟩ := cov.aperture 920 (by constructor <;> norm_num) 550
    (by constructor <;> norm_num) (by norm_num)
  let e := K.real 1.6e-19 * y.nextDial.Ldiam
  let P (z : Sky × Pt) :=
    g.val (z.2 3) ≠ 0 ∧ lip y < z.2 2 ∧ z.2 2 < top y
  let Q (z : Sky × Pt) :=
    g.val (z.2 3) ≠ 1 ∨ z.2 2 < e ∨ s.spanAt 0 1.3 < z.2 2
  have a : Lifts (fun z : Sky × Pt => g.val (z.2 3)) :=
    LiftsOn.comp g.lifts (.apply (.snd .id) _) fun _ _ => trivial
  have b : Lifts (fun z : Sky × Pt => z.2 2) := LiftsOn.apply (.snd .id) _
  have dp : DetectOn univ P :=
    .and (.neK a (.const _)) (.and (.lt (.const _) b) (.lt b (.const _)))
  have dq : DetectOn univ Q :=
    .or (.neK a (.const _)) (.or (.lt b (.const _)) (.lt (.const _) b))
  refine LiftsOn.glue₂ dp dq ?_ ?_ ?_
  · intro z _
    apply or_iff_not_imp_right.mpr
    unfold Q
    push Not
    rintro ⟨a1,lo,hi⟩
    have k : lip y < e :=
      mul_lt_mul_of_pos_right (K.real_strictMono (by norm_num)) h.lpos
    exact ⟨a1.symm ▸ one_ne_zero,k.trans_le lo,hi.trans_lt height⟩
  · have area {z} (p : P z) : z.2 ∈ s.zone :=
      ⟨⟨.of_le p.2.1.le,.of_le p.2.2.le⟩,sub _ p.1⟩
    exact (hf.lifts.mono fun _ hz => ⟨trivial,area hz.2⟩).congr fun _ hz =>
      (here (area hz.2)).symm
  · refine (LiftsOn.const 0).congr fun z hz => ?_
    symm
    by_contra n
    obtain ⟨w,ap,d⟩ := loc.inside n
    rcases hz.2 with no|lo|hi
    · exact no (one _ (h.ap_mono ap (alpha_low v)))
    · exact lo.asymm (w.2.coeff_lt h.lpos (by unfold base; linarith only [u.property.1]))
    · exact hi.asymm ((h.big d).lt_coeff (h.pos 0) (by norm_num))

end Good

end Studio
end

/-!
## The two metrics in G correction

Window tools, and analysis of two soft metrics in the chamber.

* The wrench (partitioning physical demands) uses the reference metric
  of the pocket. Its connection and first derivatives are very cheap,
  which is important since we are integrating in depth over a relatively
  long scale.
* The short radial solve uses the actual current soft metric. Its difference
  from reference is very expensive (and is regular in our window).

This supports also the use of divergence recovery for both metrics:
it suffices to have it for one of them.

-/

section

open Play Cal ZoomCalc EE.Spot Set
open scoped Matrix

variable [Zoom]

namespace Window

variable {w : Window} {f g : Tensor} {p : Pt}

/-! ## Window tools -/

namespace Reg

theorem mm (hf : w.Reg f) (hg : w.Reg g) : w.Reg (fun a p => f a p * g a p) := by
  exact .matrix fun i j => .sum fun k => (hf.entry i k).mul (hg.entry k j)

theorem neg {u : Sky → Pt → K} (hu : w.Reg u) : w.Reg (fun a p => -u a p) := by
  simpa using (.const 0 : w.Reg (fun _ _ => (0:K))).sub hu

theorem prod {ι : Type} {u : Sky → Pt → ι → K}
    (h : ∀ i, w.Reg (fun a p => u a p i)) (t : Finset ι) :
    w.Reg (fun a p => ∏ i ∈ t, u a p i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | insert k t hk ih =>
    simp only [Finset.prod_insert hk]
    exact (h k).mul ih

theorem det (hf : w.Reg f) : w.Reg (fun a p => (f a p).det) := by
  simp only [Matrix.det_apply']
  exact .sum fun _ => .mul (.const _) (.prod (fun _ => hf.entry ..) _)

theorem adj (hf : w.Reg f) : w.Reg (fun a p => (f a p).adjugate) := by
  refine .matrix fun i j => ?_
  simp only [Matrix.adjugate_apply]
  refine .det (.matrix fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases e : k = j
  · simp only [ite_eq_left e]; exact .const _
  · simp only [ite_eq_right e]; exact hf.entry ..

theorem inv [ArcTheory] {u : Sky → Pt → K} {r : ℝ} (hu : w.Reg u)
    (h : ∀ a p, p ∈ w.zone → ExactPrice r (u a p)) :
    w.Reg (fun a p => (u a p)⁻¹) :=
  hu.map (S := {z | ExactPrice r z}) h (.inv .id fun _ hz => ExactPrice.ne_zero hz)
    (.inv .id fun _ hz => hz)

theorem invM [ArcTheory] (hf : w.Reg f) {r : ℝ}
    (h : ∀ a p, p ∈ w.zone → ExactPrice r (f a p).det) :
    w.Reg (fun a p => (f a p)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (hf.det.inv h).smul hf.adj

theorem sqrt [ElemTheory] {u : Sky → Pt → K} {r : ℝ} (hu : w.Reg u)
    (h : ∀ a p, p ∈ w.zone → ExactPrice r (u a p)) :
    w.Reg (fun a p => K.sqrt (u a p)) :=
  hu.map (S := {z | ExactPrice r z}) h (.sqrt .id)
    (fun _ hg m =>
      have z := show ExactPrice r _ from m zero_mem_delta
      hg.sqrt z.low fun _ ht => (show ExactPrice r _ from m ht).price.sub z.price)

end Reg

/-! ## Near Minkowski bounds -/

abbrev M := Matrix I I K

open Room.Radial

def normal (A : M) := A⁻¹ 2 2

theorem sq (A : M) : Strip.sq A (Pi.single 2 1) = normal A := by
  simp [Strip.sq,normal]

structure Mink (A : M) : Prop where
  pay : Price 0 A
  inv : Price 0 A⁻¹
  det : ExactPrice 0 A.det
  sign : A.det < 0
  sq : ExactPrice 0 (normal A)

namespace Mink

theorem fee {A} (h : Mink A) : ExactPrice 0 (rt A.det) := by
  change ExactPrice _ (K.sqrt |A.det|)
  rw [abs_of_neg h.sign]
  simpa using h.det.neg.sqrt (neg_nonneg.mpr h.sign.le)

theorem half : Price 0 (EE.half : K) := by
  have h := Price.real (1/2)
  unfold EE.half
  simpa only [one_div,map_inv₀,map_ofNat] using h

theorem reverse {A F : M} {p} (h : Mink A) (b : Price p F) :
    Price p (EE.rev A A⁻¹ F) := by
  have k : Price (0+p) (EE.pair A⁻¹ F) := Price.sum fun _ _ => Price.sum fun _ _ =>
    (price_matrix_iff.mp h.inv _ _).mul (price_matrix_iff.mp b _ _)
  exact b.sub (by simpa using (half.mul k).smul h.pay)

end Mink

structure Legal (w : Window) (g : Tensor) : Prop where
  reg : w.Reg g
  ok : ∀ a p, p ∈ w.zone → Mink (g a p)
  symm : ∀ a p, p ∈ w.zone → (g a p).IsSymm

namespace Legal

theorem invM [ArcTheory] (h : w.Legal g) :
    w.Reg (fun a p => (g a p)⁻¹) :=
  h.reg.invM fun _ _ hp => (h.ok _ _ hp).det

theorem vol [ElemTheory] (h : w.Legal g) :
    w.Reg (fun a => EE.Spot.vol (g a)) :=
  (h.reg.det.neg.sqrt fun _ _ hp => (h.ok _ _ hp).det.neg).congr fun a p hp => by
    change K.sqrt (-(g a p).det) = K.sqrt |(g a p).det|
    rw [abs_of_neg (h.ok _ _ hp).sign]

/-- At a near Minkowski metric, impulse costs no price. -/
theorem impulse_ok [ArcTheory] [ElemTheory] (h : w.Legal g) (s : Strip)
    (e : ∀ p, s.c p = Pi.single 2 1)
    {q q'} (b : Partition.Data w q f) (le : q' ≤ q) :
    Partition.Data w q' (impulse s g f) := by
  have z (a : Pt) : EE.sym a 0 = 0 := Matrix.ext fun _ _ => by simp [EE.sym]
  rw [show impulse s g f = fun a p => s.impulse (g a) (f a) 0 p from rfl]
  simp only [Strip.impulse,e,sq,Pi.zero_apply,z,add_zero]
  refine ⟨?_,?_,?_⟩
  · have up := (h.reg.mm b.reg).mm h.reg
    exact ((h.invM.entry 2 2).inv fun _ _ hp => (h.ok _ _ hp).sq).smul
      (((h.vol.inv fun _ _ hp => (h.ok _ _ hp).fee).neg).smul
        (up.sub (.smul (.mul (.const _) (.sum fun _ => .sum fun _ =>
          (h.invM.entry ..).mul (up.entry ..))) h.reg)))
  · intro a p hp
    have k := h.ok a p hp
    have up : Price q (EE.raise (g a p) (f a p)) := by
      simpa [EE.raise] using (k.pay.mul (b.paid a p hp)).mul k.pay
    apply Price.mono _ le
    simpa only [EE.Spot.vol, neg_zero, zero_add] using k.sq.low.inv.smul (k.fee.low.inv.neg.smul (k.reverse up))
  · intro a p hp
    have g' := h.symm a p hp
    have up : (EE.raise (g a p) (f a p)).IsSymm := by
      simp only [Matrix.IsSymm,EE.raise,Matrix.transpose_mul,g'.eq,(b.symm a p hp).eq,mul_assoc]
    exact ((up.sub (g'.smul _)).smul _).smul _

end Legal

def d (g : Tensor) (i : I) : Tensor := fun a p => dm (g a) p i

def conn (g : Tensor) : Sky → Pt → I → I → I → K := fun a => christ (g a)

variable [ArcTheory]

theorem Reg.d [TransferTheory] [FilterTheory] (h : w.Reg g) (i) :
    w.Reg (Window.d g i) :=
  .matrix fun _ _ => (h.entry ..).diff _

theorem Legal.conn [TransferTheory] [FilterTheory] (h : w.Legal g) :
    w.Reg (Window.conn g) :=
  .pi fun _ => .pi fun _ => .pi fun _ =>
    .mul (.const _) (.sum fun _ => (h.invM.entry ..).mul
      ((((h.reg.d _).entry ..).add ((h.reg.d _).entry ..)).sub ((h.reg.d _).entry ..)))

theorem Reg.pay_d {r} (h : w.Reg g) (b : w.Pays r g) (i) :
    w.Pays (r-w.width) (Window.d g i) :=
  fun _ _ hp => price_matrix_iff.mpr fun _ _ =>
    (h.entry ..).pay_D (fun _ _ hq => price_matrix_iff.mp (b _ _ hq) ..) i _ _ hp

theorem Legal.pay_d (h : w.Legal g) (i) : w.Pays (-w.width) (d g i) := by
  rw [← zero_sub]
  exact h.reg.pay_d (fun _ _ hp => (h.ok _ _ hp).pay) i

theorem Reg.near_d [ZoomTheory] {r} (h : w.Reg f) (k : w.Reg g) (near : w.Pays r (f-g)) (i) :
    w.Pays (r-w.width) (Window.d f i - Window.d g i) := by
  intro a p hp
  have v := (h.sub k).pay_d near i a p hp
  refine price_matrix_iff.mpr fun j l => ?_
  simp only [Window.d,dm,Pi.sub_apply,Matrix.sub_apply,Matrix.of_apply]
  rw [← D_sub (h.niceM a hp j l) (k.niceM a hp j l)]
  exact price_matrix_iff.mp v j l

omit [ArcTheory] in
theorem christPay {u : M} {dg : I → M} {r s : ℝ} (hu : Price r u)
    (hd : ∀ i, Price s (dg i)) : Price (r+s) (EE.christ u dg) := by
  have d i j k := price_matrix_iff.mp (hd i) j k
  rw [← zero_add (r+s)]
  exact price_pi_iff.mpr fun _ => price_pi_iff.mpr fun _ => price_pi_iff.mpr fun _ =>
    Mink.half.mul (Price.sum fun _ _ => (price_matrix_iff.mp hu ..).mul
      (((d ..).add (d ..)).sub (d ..)))

theorem Legal.pay_conn (h : w.Legal g) : w.Pays (-w.width) (Window.conn g) := by
  rw [← zero_add (-w.width)]
  exact fun _ _ hp => christPay (h.ok _ _ hp).inv fun i => h.pay_d i _ _ hp

omit [ArcTheory] in
theorem Mink.unit {A} (h : Mink A) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr (.mk0 _ h.det.ne_zero)

theorem Legal.near_conn [ZoomTheory] {r} (h : w.Legal f) (k : w.Legal g) (near : w.Pays r (f-g)) :
    w.Pays (r-w.width) (fun a p => Window.conn f a p - Window.conn g a p) := by
  intro a p hp
  have n : Price r ((f a p)⁻¹ - (g a p)⁻¹) := by
    have x := h.ok a p hp
    have y := k.ok a p hp
    rw [Matrix.inv_sub_inv (iff_of_true x.unit y.unit), ← neg_sub]
    exact ((x.inv.mul (near _ _ hp).neg).mul y.inv).mono (by simp)
  have e (u v : M) (m l) :
      EE.christ u m - EE.christ v l = EE.christ (u-v) m + EE.christ v (m-l) := by
    funext i j t
    simp only [EE.christ,Pi.add_apply, Pi.sub_apply,Matrix.sub_apply]
    rw [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
  simp only [Window.conn,christ]
  rw [e]
  exact (christPay n (fun i => h.pay_d i _ _ hp)).add
    ((christPay (k.ok _ _ hp).inv fun i => h.reg.near_d k.reg near i _ _ hp).mono (by simp))

theorem Legal.near_div [ZoomTheory] {r q} (h : w.Legal f) (k : w.Legal g)
    (near : w.Pays r (f-g)) (a) (hp : p ∈ w.zone) {F : MF} (b : Price q (F p)) :
    Price (r-w.width+q) (divDen (f a) F p - divDen (g a) F p) := by
  refine price_pi_iff.mpr fun i => ?_
  simp only [Pi.sub_apply,divDen,EE.divDen,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,← sub_mul]
  have v := price_pi_iff.mp (h.near_conn k near a p hp) i
  exact Price.sum fun j _ => Price.sum fun l _ =>
    (price_pi_iff.mp (price_pi_iff.mp v j) l).mul (price_matrix_iff.mp b ..)

/-! ## A window at a single point -/

def cell (r : ℝ) (p : Pt) : Window where
  zone := disc r p
  width := r
  deck _ _ _ := False
  tests := {univ ×ˢ disc r p}
  interior := by rintro _ rfl; exact Subset.rfl
  cover := fun _ _ hp => ⟨_,rfl,trivial,hp⟩
  wide := by rintro _ rfl ⟨_,q⟩ m; rw [disc_prod, disc_eq m.2]; exact prod_mono (subset_univ _) Subset.rfl
  move := by rintro _ _ _ (_|_)

variable [TransferTheory] [FilterTheory]

theorem Legal.dd (h : w.Legal g) (a) (hp : p ∈ w.zone) :
    Price (-(2*w.width)) (ddm (g a) p) :=
  price_pi_iff.mpr fun i => price_pi_iff.mpr fun j =>
    ((h.reg.d j).pay_d (h.pay_d j) i a p hp).mono (by linarith)

theorem Legal.near_dd [ZoomTheory] {r} (h : w.Legal f) (k : w.Legal g)
    (near : w.Pays r (f-g)) (a) (hp : p ∈ w.zone) :
    Price (r-w.width-w.width) (ddm (f a) p - ddm (g a) p) :=
  price_pi_iff.mpr fun i => price_pi_iff.mpr fun j =>
    ((h.reg.d j).near_d (k.reg.d j) (h.reg.near_d k.reg near j) i a p hp)

theorem Legal.slope (h : w.Legal g) (i j k l) :
    w.Pays (-w.width-w.width) (fun a => D i (fun p => christ (g a) p j k l)) :=
  (((h.conn.apply j).apply k).apply l).pay_D (fun _ _ hp =>
    price_pi_iff.mp (price_pi_iff.mp (price_pi_iff.mp (h.pay_conn _ _ hp) j) k) l) i

end Window

namespace Studio

open Window T.Glide

variable [Request] [Design] [Forecast] {y : Slip}

def nominal (s : Studio y) : Tensor := fun _ => s.b.gPocket

/-- Properties of the annulus setup. The pocket metric has very good
width r, also tiny compared with weather widths. -/
structure Prep (s : Studio y) (r : ℝ) : Prop where
  geometry : s.b.Regular r
  ball : ∀ p ∈ s.zone, disc r p ⊆ s.b.pocketBand
  small : 4*r ≤ y.nextDialPrices.W
  cost : r ≤ fee y
  per {a b v} : s.deck a b v → ∀ p ∈ s.zone, s.b.gPocket (p+v) = s.b.gPocket p
  close {p} (hp : p ∈ s.b.pocketBand) {A : Window.M} : High 0 (A - s.b.gPocket p) → Mink A

namespace Prep

variable {s : Studio y} {r : ℝ} (g : Prep s r)
include g

theorem band {p} (hp : p ∈ s.zone) : p ∈ s.b.pocketBand :=
  g.ball _ hp mem_disc_self

theorem ok {p} (hp : p ∈ s.b.pocketBand) : Mink (s.b.gPocket p) :=
  g.close hp (by rw [sub_self]; exact .zero)

theorem tiny (h : s.Good) : 1e3*r ≤ Wx.activeTime y := by
  have b := g.cost
  unfold fee ink' at b
  unfold Wx.activeTime
  rw [← Band.scope_zero,mul_add,← mul_div_assoc]
  linarith only [b,h.slack,h.ink'_pos]

theorem patch (h : s.Good) {p} (hp : p ∈ s.zone) (i) :
    Studio.patch y i p ⊆ disc (1e3*r) p := by
  have d : 0 ≤ depth y p := by
    linarith only [(h.ray hp).cmp h.tallSize hp.1.2,h.ink0,h.ink_pos 0]
  have va := (g.tiny h).trans (h.fogT i)
  intro q hq
  exact mem_disc.mpr (high_pi_iff.mpr fun j => (mem_box.mp hq j).mono (by
    fin_cases j
    · exact g.tiny h
    · exact g.tiny h
    · exact va.trans (le_add_of_nonneg_right (by positivity))
    · exact va))

theorem legal (h : s.Good) (u) : (h.window u).Legal s.nominal where
  reg := {
    lifts := g.geometry.pocket_reg.lifts.comp (.snd .id) fun _ hp => g.band hp.2
    hol := by
      rintro _ ⟨p,hp,a,i,_,rfl⟩
      exact (g.geometry.pocket_reg.hol p (g.band hp)).comp (.snd .id)
        fun _ hz => (mem_disc.mp (g.patch h hp i hz.2)).mono
          (by linarith only [g.geometry.width])
    per := fun _ _ _ d _ hp => g.per d _ hp }
  ok := fun _ _ hp => g.ok (g.band hp)
  symm := fun _ _ hp => g.geometry.pocket_symm (g.band hp)

theorem cheap {p} (hp : p ∈ s.zone) : (cell r p).Legal s.nominal where
  reg := {
    lifts := g.geometry.pocket_reg.lifts.comp (.snd .id) fun _ hz => g.ball _ hp hz.2
    hol := by
      rintro _ rfl
      exact (g.geometry.pocket_reg.hol p (g.band hp)).comp (.snd .id) fun _ hz => hz.2
    per := fun _ _ _ d => d.elim }
  ok := fun _ _ k => g.ok (g.ball _ hp k)
  symm := fun _ _ k => g.geometry.pocket_symm (g.ball _ hp k)

/-- Any sufficiently small window-regular perturbation is legal,
if symmetric. -/
theorem vary (h : s.Good) {u} {A : Tensor} {l : ℝ} (pos : 0 < l)
    (ha : (h.window u).Reg A) (near : (h.window u).Pays l (A - s.nominal))
    (symm : ∀ a p, p ∈ s.zone → (A a p).IsSymm) :
    (h.window u).Legal A :=
  ⟨ha,fun _ _ hp => g.close (g.band hp) ⟨_,pos,near _ _ hp⟩,symm⟩

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem easy (h : s.Good) (u) :
    Partition.Easy (h.window u) (top y) y.nextDialPrices.W s.nominal where
  slides := h.slides u
  size p hp := ((hp.1.2.price (h.ray hp).pos.le h.tall.price).sub h.tall.price)
  length_pos := by linarith only [h.ink0,h.ink_pos 0]
  width := by
    change 0 ≤ broad y
    exact mul_nonneg (by norm_num) (h.ink'_pos.le.trans (h.ink_max 0))
  gamma := (g.legal h u).conn
  pay a p hp :=
    ((g.cheap hp).pay_conn a p mem_disc_self).mono (by
      change _ ≤ -r
      linarith only [g.small,h.ink0,h.ink_pos 0])
  slope i j k l a p hp :=
    ((g.cheap hp).slope i j k l a p mem_disc_self).mono (by
      change _ ≤ -r-r
      linarith only [g.small])

theorem sound [ZoomTheory] {h : s.Good} {u l t} {A : Tensor} {v : ℝ}
    (ha : (h.window u).Legal A)
    (near : (h.window u).Pays v (A - s.nominal)) (high : 2*broad y ≤ v) (a) :
    (s.strip u l t).Sound (A a) where
  nice := fun _ hp => ha.reg.niceM a hp.1
  symm := fun _ hp => ha.symm a _ hp.1
  det := fun _ hp => (ha.ok a _ hp.1).det.low.mono h.fee_pos.le
  normal := fun _ hp => by
    simp only [strip, Window.sq]
    exact (ha.ok a _ hp.1).sq.low.mono h.fee_pos.le
  pay := fun _ hp => (ha.ok a _ hp.1).pay.mono (neg_nonpos.mpr h.fee_pos.le)
  pay_d p hp := price_pi_iff.mpr fun i => by
    have n : Price (v-broad y) (Window.d A i a p - Window.d s.nominal i a p) :=
      ha.reg.near_d (g.legal h u).reg near i a p hp.1
    have k : Price (-r) (Window.d s.nominal i a p) := (g.cheap hp.1).pay_d i a p mem_disc_self
    change Price (-fee y) (Window.d A i a p)
    rw [← sub_add_cancel (Window.d A i a p) (Window.d s.nominal i a p)]
    exact (n.mono (by
      have bp : 0 ≤ broad y := (g.easy h u).width
      linarith only [bp,h.fee_pos,high])).add (k.mono (neg_le_neg g.cost))
  pay_dd p hp := by
    have n := ha.near_dd (g.legal h u) near a hp.1
    have k := (g.cheap hp.1).dd a (p := p) mem_disc_self
    change Price (-(2*fee y)) _
    rw [← sub_add_cancel (ddm (A a) p) (ddm (s.nominal a) p)]
    exact (n.mono (by change _ ≤ v-broad y-broad y; linarith only [high,h.fee_pos])).add
      (k.mono (by change _ ≤ -(2*r); linarith only [g.cost]))

end Prep
end Studio
end

namespace Window

open Cal EE.Spot ZoomCalc

variable [Zoom]

/-! ### A sufficient pocket criterion -/

private def Close (A : M) := ∀ i j, |A i j - keta 4 i j| ≤ 1/5000

variable {A : M}

private theorem base (i j) : |keta 4 i j| ≤ (1:K) := by
  simp only [keta,Matrix.diagonal_apply]
  split_ifs <;> simp

private theorem Close.small (h : Close A) (i j) : |A i j| ≤ 2 := by
  calc
    _ ≤ |A i j - keta 4 i j| + |keta 4 i j| := by
      simpa using abs_add_le (A i j - keta 4 i j) (keta 4 i j)
    _ ≤ _ := by linarith only [base i j, h i j]

private theorem Close.price (h : Close A) : Price 0 A := by
  refine price_matrix_iff.mpr fun i j => (Price.real 2).of_abs_le ?_
  rw [map_ofNat, abs_of_pos (by norm_num : (0:K)<2)]
  exact h.small i j

open Finset

private theorem Close.gap (h : Close A) (s : Finset I) (f : I → I) :
    |∏ i ∈ s, A (f i) i - ∏ i ∈ s, keta 4 (f i) i| ≤ 3^s.card/5000 := by
  induction s using Finset.induction_on with
  | empty => norm_num
  | @insert i s hs ih =>
    rw [prod_insert hs,prod_insert hs,card_insert_of_notMem hs,pow_succ,
      ← sub_add_sub_cancel (A (f i) i * _) (A (f i) i * ∏ j ∈ s, keta 4 (f j) j),
      ←mul_sub, ←sub_mul]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul (h.small ..) ih (abs_nonneg _) (by norm_num))
      (mul_le_mul (h ..) (show _ ≤ 3^s.card from ?_) (abs_nonneg _) (by norm_num))).trans ?_
    · rw [Finset.abs_prod, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => (base ..).trans (by norm_num))
    · apply le_of_eq; ring

private theorem Close.upper (h : Close A) : A.det ≤ -(1/2) := by
  have e : (keta 4).det = -1 := by
    rw [keta, Matrix.det_diagonal,Fin.prod_univ_succ]
    simp
  have g : |A.det - (keta 4).det| ≤ ∑ _ : Equiv.Perm I, (3^4/5000 : K) := by
    rw [Matrix.det_apply',Matrix.det_apply',← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    refine sum_le_sum fun σ _ => ?_
    rw [← mul_sub, abs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with s|s <;>
      rw [s] <;> simpa [I] using h.gap univ σ
  rw [e,sum_const,card_univ,Fintype.card_perm, nsmul_eq_mul,
      show (Fintype.card I).factorial = 24 from rfl] at g
  linarith only [(abs_le.mp g).2]

private theorem Close.exactD (h : Close A) : ExactPrice 0 A.det := by
  have n := (ExactPrice.real (by norm_num : (1:ℝ)/2 ≠ 0)).low
  refine ⟨by simpa using h.price.detZ, n.of_abs_le ?_⟩
  rw [map_div₀,map_one,map_ofNat,abs_of_pos (by norm_num)]
  exact le_trans (le_neg.mpr h.upper) (neg_le_abs _)

private theorem Close.adj (h : Close A) : Close (A.updateRow 2 (Pi.single 2 1)) := by
  intro i j
  rw [Matrix.updateRow_apply]
  split
  · subst i
    simp only [Pi.single_apply,keta,Matrix.diagonal_apply,
      ite_eq_right (by decide : ((2:I) : ℕ) ≠ 0)]
    simp only [eq_comm, sub_self,abs_zero]
    norm_num
  · exact h i j

theorem mink_of_high {b : T.Glide.Ann K} {w} (h : b.Regular w) {p} (hp : p ∈ b.pocketBand)
    (ha : High 0 (A - b.gPocket p)) : Mink A := by
  have c : Close A := by
    intro i j
    have z := (high_matrix_iff.mp ha i j).abs_lt
      (ExactPrice.real (by norm_num : (1:ℝ)/10000 ≠ 0)).low
    rw [Matrix.sub_apply,map_div₀,map_one,map_ofNat,abs_of_pos (by norm_num : 0<(1:K)/10000)] at z
    exact (abs_sub_le _ (b.gPocket p i j) _).trans (by linarith only [z,h.close hp i j])
  refine ⟨c.price,by simpa using c.price.matrix_invZ c.exactD.low, c.exactD,c.upper.trans_lt (by norm_num),?_⟩
  rw [normal,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]
  simpa using c.exactD.inv.mul c.adj.exactD

end Window

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Grade
