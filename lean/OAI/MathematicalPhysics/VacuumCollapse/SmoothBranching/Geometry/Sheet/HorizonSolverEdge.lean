module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.Framing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonCrossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonShift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Wedges and persistence

Attraction and uniqueness. Applies directly to any existing sheet in a family
with comparison at all centers; also used a posteriori in persistence.
In the pin case, attraction is asserted from a wedge touching down to zero width
at the pin. Our trick is to use exactly the same vertical MVT as among nearby graphs.

Also completes the strict/pin persistence theorem: graph transform in corrected
coordinates, undo, enforce conormality using decay in contact transport, transfer
rates. In pin persistence we first modify the locator to go exactly through the
(corrected) marked ray on every slice, so one can use a cone down to zero height.

Provides `WedgeAPI`, `TransferAPI`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet

set_option autoImplicit false
noncomputable section

section
open SmoothBranching.Extensions Ultra.Extensions
open scoped RealArith

open Bichar Ultra _root_.Filter _root_.Set Framing
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Normed

attribute [local instance] makeRay

/-! ## Static comparison -/

variable {σ : ℝ} {g : Hy Met} {h : Hy Sheet} {c : Hy Corr} {τ : Hy ℝ}
  {g₀ : Met} {h₀ : Sheet} {U : Set (V 4)}
  {s t : Hy ℝ} {s₀ t₀ : ℝ} {e : Hy Phase}

lemma near_tx {x₀ : V 3} {x : Hy (V 3)} (ns : Near (𝓝 s₀) s) (nx : Near (𝓝 x₀) x) :
    Near (𝓝 (tx s₀ x₀)) (tx s x) :=
  (txCLE 3).continuous.continuousAt.tendsto.comp (ns.tendsto.prodMk_nhds nx.tendsto)

lemma near_normed {e₀ : Phase} (hu : rad e₀.2 = 1) (ne : Near (𝓝 e₀) e) :
    Near (𝓝 e₀) (normed e) := by
  rw [← normed_eq hu]
  exact (cd_normed (n := 1) (nz hu)).continuousAt.tendsto.comp ne.tendsto

namespace Window
variable (hw : Window g c τ g₀ h₀ U)
include hw

lemma fiber {x₀ : V 3} {x : Hy (V 3)} (hx : tx s₀ x₀ ∈ U)
    (ns : Near (𝓝 s₀) s) (nx : Near (𝓝 x₀) x) : Ev (c.Fiber (tx (s+τ) x)) := by
  have hr := ev_prod_iff.mp (hw.weak.corr.eventually_regular _ hx) _ (near_tx ns nx)
  filter_upwards [hr] with i hr
  have hf := hr.self_of_nhds.1
  rwa [Corr.fiber_shift, tx_shift] at hf

lemma pack_iff {e₀ : Phase} (hx : tx s₀ e₀.1 ∈ U) (ns : Near (𝓝 s₀) s)
    (nx : Near (𝓝 e₀.1) e.1) :
    Near (𝓝 e₀) (Framing.pack c (s+τ) e) ↔ Near (𝓝 e₀) (normed e) := by
  obtain ⟨p,nv,nw⟩ := momentum_common hw.weak.corr hx (near_tx ns nx) e.2
  have hz : Near (𝓝 (e₀.1,p)) (Framing.pack c (s+τ) e) := by
    simp only [Framing.pack, ← Corr.shift_dress]
    exact nx.tendsto.prodMk_nhds nw.tendsto
  exact common_limit_iff hz (nx.tendsto.prodMk_nhds nv.tendsto)

lemma near_pack {x₀ : V 3} (ns : Near (𝓝 s₀) s) (ne : Near (𝓝 (h₀.phase s₀ x₀)) e) :
    Near (𝓝 (h₀.phase s₀ x₀)) (Framing.pack c (s+τ) e) :=
  (hw.pack_iff (hw.through _ _ s₀).start ns ne.fst).mpr (near_normed (hw.valid.unit ..) ne)

lemma near_peel {x₀ : V 3} (ns : Near (𝓝 s₀) s) (ne : Near (𝓝 (h₀.phase s₀ x₀)) e) :
    Near (𝓝 (h₀.phase s₀ x₀)) (peel c (s+τ) e) := by
  have hx := (hw.through s₀ x₀ s₀).start
  change Near _ (normed (c.undress (s+τ) e))
  apply (hw.pack_iff (e := c.undress (s+τ) e) hx ns ne.fst).mp
  refine near_change (near_normed (hw.valid.unit ..) ne) ?_
  filter_upwards [hw.fiber hx ns ne.fst] with i hf
  exact congrArg normed (Prod.ext rfl (hf.right _).symm)

lemma near_ray {x₀ : V 3} (ns : Near (𝓝 s₀) s) (nt : Near (𝓝 t₀) t)
    (ne : Near (𝓝 (h₀.phase s₀ x₀)) e) :
    Ev (Lives g (s+τ) (peel c (s+τ) e) (t+τ)) ∧
      Near (𝓝 (ray g₀ s₀ (h₀.phase s₀ x₀) t₀)) (ray g (s+τ) (peel c (s+τ) e) (t+τ)) := by
  have na : Near (𝓝 (s₀,h₀.phase s₀ x₀,t₀)) (s,peel c (s+τ) e,t) :=
    ns.tendsto.prodMk_nhds ((hw.near_peel ns ne).tendsto.prodMk_nhds nt.tendsto)
  have hr := hw.through s₀ x₀ t₀
  have hl := ev_prod_iff.mp (hw.weak.lives _ hr) _ na
  refine ⟨hl.mono (fun h => (lives_shift _).mp h), ?_⟩
  simpa only [inputs, ray_shift] using (hw.weak.flow _ hr).uf_near na

lemma trip {x₀ : V 3} (ns : Near (𝓝 s₀) s) (nt : Near (𝓝 t₀) t)
    (ne : Near (𝓝 (h₀.phase s₀ x₀)) e) :
    Ev (Trip g c (s+τ) (t+τ) e) := by
  obtain ⟨hl, nr⟩ := hw.near_ray ns nt ne
  have hr := hw.through s₀ x₀ t₀
  filter_upwards [hl, hw.fiber hr.start ns ne.fst, hw.fiber hr.finish nt nr.fst]
    with i hl hs ht using ⟨hl,hs,ht⟩

end Window

namespace Framing

abbrev still := constant Unit

lemma still_tends {m : ℕ∞ω}
    (ht : ∀ s x t, TendsCAt m uf (fun _ => inputs (pcRay (Bichar.shift τ g) (c.shift τ)))
      (inputs (pRay g₀)) (s, h₀.phase s x, t)) (k : Hy Sheet) (w : Hy Weight) :
    Frame.Tends point m (still g c k w) τ g₀ h₀ := by
  intro s x _ t d _
  unfold Frame.centered
  simp only [Frame.pc, still, constant, ← pcRay_shift]
  exact (tendsCAt_id (x := (d,s,h₀.phase s x,t))).snd.andThen (ht s x t)

lemma still_match {n : ℕ} (hw : Window g c τ g₀ h₀ U)
    {k : Hy Sheet} {w : Hy Weight} {w₀ : Weight}
    (hσ : |σ| = 1) (hc : Ev k.Canonical) (hl : Locates k τ h₀)
    (hr : Rate point n σ g₀ h₀ w₀)
    (hk : Frame.Cases n (still g c k w) τ g₀ h₀ w₀) :
    Match point n σ (still g c k w) τ g₀ h₀ w₀ where
  sign := hσ
  valid := hw.valid
  can := hc
  loc := hl
  cases := hk
  rate := hr
  tends := still_tends (fun s x t => hw.weak.proj _ (hw.through s x t)) k w
  trip ns nt _ ne _ _ := hw.trip ns nt ne

/-! ## Wedge on an existing sheet -/

def here (G : Met) (C : Corr) (H : Sheet) (w : Weight) :=
  still G C (H.corrected C) w

def now (G : Met) (C : Corr) (H : Sheet) (w : Weight) :=
  (here G C H w).sys point

def polar (C : Corr) (s : ℝ) (y : Phase) : X Unit × Y :=
  ((angle y.1,()), toState (pack C s y))

section
variable {G : Met} {C : Corr} {H : Sheet} {w : Weight} {a b : ℝ}

local notation "Hc" => (now G C H w)
local notation "R" => (lift point)

lemma in_polar (d : ℝ) (y : Phase) :
    H.InWedge C w a y d ↔
      ((Hc).G a).tube d (polar C a y).1 (polar C a y).2 := by
  rw [GGT.Gauge.tube, dist_eq_norm]
  rfl

lemma polar_mem (y : Phase) : (polar C a y).1 ∈ (R).K :=
  ⟨rad_angle _,mem_univ _⟩

lemma polar_phase (hv : H.Valid G) (x : V 3) (hx : rad x = 1) :
    polar C a (H.phase a x) = ((x,()), ((Hc).G a).f (x,())) := by
  rw [polar, hv.angle_phase, angle_eq hx]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  have he := congrArg Prod.fst (hv.state_phase a x)
  exact he

def Trail (G : Met) (C : Corr) (H : Sheet) (w : Weight) (r a b : ℝ) : Prop :=
  ∀ x ∈ (R).K, ∀ z, ((now G C H w).G a).tube r x z → Trip G C a b (toPhase x.1 z)

variable {r : ℝ}

lemma Trail.polar_send (ht : Trail G C H w r a b) {y}
    (hy : ((Hc).G a).tube r (polar C a y).1 (polar C a y).2) :
    Lives G a y b ∧
      (((Hc).A a b).total (polar C a y)) = polar C b (pRay G a y b) := by
  have hp : toPhase (polar C a y).1.1 (polar C a y).2 = pack C a y :=
    phase_back (pack C a y)
  have he := ht _ (polar_mem y) _ hy
  rw [hp] at he
  refine ⟨he.unpack.1,?_⟩
  have ho := (here G C H w).send_eq point a b (polar_mem (C := C) (a := a) y) (polar C a y).2
  dsimp only [here, still, constant] at ho
  rw [hp, he.unpack.2] at ho
  exact ho

lemma Trail.lives (ht : Trail G C H w r a b) {y} (hy : H.InWedge C w a y r) :
    Lives G a y b :=
  (ht.polar_send ((in_polar r y).mp hy)).1

lemma Trail.zero (ht : Trail G C H w r a b) (hv : H.Valid G) {x} (hx : x ∈ (R).K)
    (hx' : ((Hc).G a).tube r x (((Hc).G a).f x)) :
    ((Hc).A a b).dev ((Hc).G b).f x (((Hc).G a).f x) = 0 := by
  have he : polar C a (H.phase a x.1) = (x, ((Hc).G a).f x) :=
    polar_phase (w := w) hv x.1 hx.1
  have hf := (ht.polar_send (y := H.phase a x.1) (by rw [he]; exact hx')).2
  rw [he,hv.invariant,polar_phase (w := w) hv _ (H.rad_step ..)] at hf
  unfold GGT.Arrow.total at hf
  rw [Prod.mk.injEq] at hf
  rw [GGT.Arrow.dev, hf.1, hf.2, sub_self]

lemma Trail.bound (ht : Trail G C H w r a b) (hv : H.Valid G)
    (hc : GGT.Contract R ((Hc).G a) ((Hc).G b) r 0 ((Hc).A a b))
    (hr : GGT.Reg R 1 ((Hc).G b).f)
    {d y} (hd : d ∈ Icc 0 r) (hy : H.InWedge C w a y d) :
    H.InWedge C w b (pRay G a y b) (d/2) := by
  rw [in_polar (G := G)] at hy ⊢
  have hm := polar_mem (C := C) (a := a) y
  have hy' : ((Hc).G a).tube r _ _ :=
    le_trans hy (mul_le_mul_of_nonneg_right hd.2 (hc.w hm))
  let x := (polar C a y).1
  have hx : ((Hc).G a).tube r x (((Hc).G a).f x) := by
    rw [GGT.Gauge.tube, dist_self]
    exact mul_nonneg (hd.1.trans hd.2) (hc.w hm)
  have hb := hc.bound hr (fun _ _ => (dist_self _).le) hm hy' hx hd.1 hy
  rw [ht.zero hv hm hx, dist_zero_right] at hb
  rw [← (ht.polar_send hy').2, GGT.Gauge.tube, dist_eq_norm]
  exact hb

structure Safe (w : Weight) : Prop where
  bound : WeightBound w
  nonneg (a x) : 0 ≤ w a x

lemma widen (hs : Safe w) {y d d'} (hy : H.InWedge C w a y d) (hd : d ≤ d') :
    H.InWedge C w a y d' :=
  le_trans hy (mul_le_mul_of_nonneg_right hd (hs.nonneg ..))

lemma cone {T : ℝ} (hs : Safe w) (hv : H.Valid G) (hσ : |σ| = 1) (ht : 0 < T) (hr : 0 < r)
    (htr : ∀ a b, b-a ∈ GGT.laps σ T → Trail G C H w r a b)
    (hc : ∀ a b, b-a ∈ GGT.laps σ T →
      GGT.Contract R ((Hc).G a) ((Hc).G b) r 0 ((Hc).A a b))
    (hd : ∀ b, GGT.Reg R 1 ((Hc).G b).f) : ConeEstimate G C H σ w T r := by
  let p (a b) := ∀ d ∈ Icc 0 r, ∀ y, H.InWedge C w a y d →
    Lives G a y b ∧ H.InWedge C w b (pRay G a y b) (d/2)
  have hall (a b) : T ≤ σ*(b-a) → p a b := by
    refine span_long hσ ht ?_ ?_ a b
    · intro a b h d hden y hy
      have h₁ := (GGT.mem_laps hσ _).mpr h
      exact ⟨(htr a b h₁).lives (widen hs hy hden.2),
        (htr a b h₁).bound hv (hc a b h₁) (hd b) hden hy⟩
    · intro a u b h₁ h₂ d hed y hy
      obtain ⟨hu,hwu⟩ := h₁ _ hed _ hy
      obtain ⟨hl,hw⟩ := h₂ _ hed _ (widen hs hwu (half_le_self hed.1))
      have hb := hu.p_iff.mp hl
      rw [hu.p_comp hb] at hw
      exact ⟨hb,hw⟩
  refine ⟨?_,fun he hy _ h => (hall _ _ h _ he _ hy).2⟩
  intro a y hy b hb
  have hl := hall a (b+σ*T) (by rarith [span_mv hσ b T, hb])
  refine (hl r ⟨hr.le,le_rfl⟩ y hy).1.sub ?_
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with rfl|rfl
  · exact mem_uIcc_of_le (by rarith [hb]) (by rarith [ht])
  · rw [uIcc_comm]
    exact mem_uIcc_of_le (by rarith [ht]) (by rarith [hb])

lemma gap_le (H : Sheet) (C : Corr) (a : ℝ) (y : Phase) :
    |H.gap (tx a y.1)| ≤ H.drift C a y := by
  let z := pack C a y
  change |(H.corrected C).gap (tx a z.1)| ≤ ‖(H.corrected C).defect a z‖
  rw [← defect_fst]
  exact le_max_left ..

lemma wedge {T P} (hs : Safe w) (hv : H.Valid G) (hp : H.Periodic G P)
    (hσ : |σ| = 1) (ht : 0 < T) (hr : 0 < r)
    (hc : ConeEstimate G C H σ w T r) :
    Wedge G C H σ w T r := by
  have ha (δ : ℝ) (hδ : 0 < δ) : ∃ L, 0 ≤ L ∧ ∀ a y, H.InWedge C w a y r →
      ∀ b, L ≤ σ*(b-a) → ‖H.defect b (pRay G a y b)‖ < δ := by
    obtain ⟨ε,hε,ho⟩ := hv.observe hp zero_lt_one hδ
    obtain ⟨L,hL⟩ := uniform_drift hσ ht hr.le hε
    have hd := hL hc hs.bound
    refine ⟨max L 0 + 1, by positivity, fun a y hy b hb => ?_⟩
    have hlo := le_max_right L 0
    have hl := hc.lives hy b (by rarith [hlo, hb])
    refine ho b _ hl.rad_pRay ?_
    intro u hu
    have hdiff : |σ*(u-b)| < 1 := by rwa [abs_mul,hσ,one_mul]
    have hu' : max L 0 ≤ σ*(u-a) := by rarith [hb,(abs_lt.mp hdiff).1]
    change |H.gap (tx u (pRay G b (pRay G a y b) u).1)| ≤ _
    rw [hl.p_comp (hc.lives hy u (hlo.trans hu'))]
    exact (gap_le _ C _ _).trans (hd a y hy u ((le_max_left ..).trans hu')).le
  refine ⟨hc.contracts,hc.lives,?_,?_⟩
  · intro a y hy δ hδ
    obtain ⟨L,-,hb⟩ := ha δ hδ
    exact ⟨L,fun b h => (hb a y hy b h).le⟩
  intro b y hb
  have hz : H.defect b (normed y) = 0 := by
    by_contra h
    obtain ⟨L,hL,hg⟩ := ha _ (norm_pos_iff.mpr h)
    let a := b + σ*(-L)
    have he : σ*(b-a) = L := by unfold a; rarith [span_mv hσ b (-L)]
    obtain ⟨hl,hd⟩ := hb a (hL.trans he.ge)
    have hh := hg a _ hd b he.ge
    rw [hl.p_back] at hh
    exact (lt_irrefl _ hh)
  have he := sub_eq_zero.mp hz
  change _ = H.state (b,angle y.1) at he
  rw [Sheet.phase, ← he]
  exact (phase_back _).symm

end

variable {n : ℕ} {w : Hy Weight}

lemma edge (hσ : |σ| = 1) (hv : Ev (h.Valid g)) (hp : Ev (∃ P, h.Periodic g P))
    (hs : Ev (Safe w))
    (hall : ∀ τ : Hy ℝ, ∃ g₀ h₀ w₀, Match point n σ (here g c h w) τ g₀ h₀ w₀) :
    ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ Ev (Wedge g c h σ w T ε) := by
  have hf : GGT.Fleet (lift point) n σ (now g c h w) := ⟨hσ, fun τ => by
    obtain ⟨_,_,_,hm⟩ := hall τ
    exact ⟨_,hm.scene⟩⟩
  have hd : Ev (∀ a, GGT.Reg (lift point) 1 ((now g c h w).G a).f) :=
    ev_forall.mpr fun a => by
      obtain ⟨_,hs⟩ := hf.all a
      exact hs.self.start.reg
  obtain ⟨T,ht,hth⟩ := hf.threshold
  obtain ⟨e,he,hc⟩ := hf.shallow hth
  have htr : ∃ r ∈ Ioc 0 e, Ev (∀ a b, b-a ∈ GGT.laps σ T → Trail g c h w r a b) := by
    apply GGT.small he
    intro r hr
    refine ev_forall.mpr fun a => ev_forall.mpr fun b => ev_imp.mpr fun hab =>
      ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    obtain ⟨_,_,_,hm⟩ := hall a
    obtain ⟨d,-,nd⟩ := GGT.laps_compact.exists_near hab
    obtain ⟨x₀,hx₀,nx⟩ := (lift point).compact.exists_near hx
    have hl := hm.scene.self
    have nz := hl.start.tube hl.w (hr.tendsto.mono_right nhdsWithin_le_nhds) hx₀ nx hz
    simpa only [zero_add,sub_add_cancel] using!
      hm.voyage (s := 0) tendsto_const_nhds nd hx₀
        (nx.tendsto.prodMk_nhds nz.tendsto) hx
  obtain ⟨r,⟨hr,hre⟩,htr⟩ := htr
  refine ⟨T,r,ht,hr,?_⟩
  filter_upwards [hs,hv,hp,htr,hc,hd] with i hs hv hp htr hc hd
  obtain ⟨_,hp⟩ := hp
  exact wedge hs hv hp hσ ht hr (cone hs hv hσ ht hr htr
    (fun a b h => (hc r ⟨hr.le,hre⟩ 0 ⟨le_rfl,he.le⟩ a b h).contract) hd)

variable [QuotientAPI]

lemma edge_strict (hσ : |σ| = 1) (hv : Ev (h.Valid g)) (hp : Ev (∃ P, h.Periodic g P))
    (hall : ∀ τ : Hy ℝ, ∃ g₀ h₀ U P₀, TracksWindow g c h τ g₀ h₀ U ∧
      h₀.Periodic g₀ P₀ ∧ h₀.Strict g₀ σ 1) :
    ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ Ev (Wedge g c h σ 1 T ε) := by
  refine edge (n := 0) hσ hv hp
    (Ev.of_forall fun {_} => ⟨weightBound_one,fun _ _ => zero_le_one⟩) fun τ => ?_
  obtain ⟨_,_,_,_,hw,hp₀,hs⟩ := hall τ
  exact ⟨_,_,1,still_match hw.toWindow hσ
    (hv.mono fun hv => hv.canonical.corrected c)
    hw.tracks.locates (strict hσ hw.valid hp₀ point hs) (.inl ⟨Ev.of_forall fun {_} => rfl, rfl⟩)⟩

omit [QuotientAPI] in
lemma here_pin {G : Met} {H : Sheet} {q : ℝ → V 3}
    (hv : H.Valid G) (hq : H.Orbit G q) (C : Corr) :
    let f := fun a => H.phase a (q a)
    markDir f = q ∧ (here G C H (pinWeight q)).Pin f := by
  intro f
  have he : markDir f = q := by
    funext a
    exact (hv.angle_phase ..).trans (angle_eq (hq.rad a))
  refine ⟨he,by rw [he]; rfl,?_,?_⟩
  · intro a b
    exact ⟨hv.lives ..,(hv.invariant ..).trans (congrArg (H.phase b) (hq.step a b))⟩
  · intro a
    rw [he]
    have ht := congrArg Prod.fst (hv.state_phase a (q a))
    exact Prod.ext ht.symm rfl

lemma edge_pin {q : Hy (ℝ → V 3)}
    (hσ : |σ| = 1) (hv : Ev (h.Valid g)) (hp : Ev (∃ P, h.Periodic g P))
    (hq : Ev (h.Orbit g q))
    (hall : ∀ τ : Hy ℝ, ∃ g₀ h₀ U P₀ q₀, TracksWindow g c h τ g₀ h₀ U ∧
      h₀.Periodic g₀ P₀ ∧ h₀.PinRates g₀ σ 2 q₀ ∧ Follows q τ q₀) :
    ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ Ev (Wedge g c h σ (pinWeight q) T ε) := by
  refine edge (n := 1) hσ hv hp
    (hq.mono fun hr => ⟨weightBound_pin hr.rad,fun _ _ => dist_nonneg⟩) fun τ => ?_
  obtain ⟨_,_,_,_,q₀,hw,hp₀,hs,hf⟩ := hall τ
  refine ⟨_,_,_,still_match hw.toWindow hσ
    (hv.mono fun hv => hv.canonical.corrected c)
    hw.tracks.locates (pin hσ hw.valid hp₀ hs (by decide))
    (.inr ⟨inferInstance,by decide,fun a => h.phase a (q a),q₀,?_,rfl,hs.orbit,?_⟩)⟩
  · filter_upwards [hv,hq] with i hv hq using (here_pin hv hq c).2
  · intro a₀ a na
    refine near_change (hf a₀ a na) ?_
    filter_upwards [hv,hq] with i hv hq using congrFun (here_pin hv hq c).1.symm _

end Framing

lemma Valid.self (hv : h₀.Valid g₀) :
    TracksWindow g₀ Corr.unit h₀ 0 g₀ h₀ {z | Regular g₀ z} where
  valid := hv
  inside s x _ := (hv.lives s x s).start.1
  weak := by
    simp only [Bichar.shift_zero]
    have ho : IsOpen {z | Regular g₀ z} :=
      isOpen_iff_mem_nhds.mpr fun _ hz => Regular.eventually hz
    exact weak_self ho fun _ hz => hz
  raw := ev_const.mpr hv.raw
  tracks := by
    simp only [hv.raw.corrected_unit]
    exact (hv.reg.of_le (by decide)).tracks

theorem makeWedge [QuotientAPI] : WedgeAPI where
  strict := edge_strict
  pin := edge_pin
  fixed {G H P σ} hv hp hσ hs := by
    obtain ⟨T,ε,ht,he,hw⟩ := edge_strict (c := Corr.unit) hσ (ev_const.mpr hv)
      (ev_const.mpr ⟨_,hp⟩) fun τ => by
        obtain ⟨a,-,ha⟩ := exists_move_fixed hp.pos 0 τ
        exact ⟨_,_,_,_,hv.self.move ha (ev_const.mpr ⟨hp,rfl⟩),hp.shift a,hs.shift hv.raw a⟩
    exact ⟨_,_,ht,he,ev_const.mp hw⟩

/-! ## Detecting conormality by decay -/

namespace Framing

def pulled (H : Sheet) (s : ℝ) (x : V 3) : V 3 →L[ℝ] ℝ :=
  (tautB (H.phase s x)).comp (fderiv ℝ (H.phase s) x)

variable {H : Sheet} {G : Met} {P : ℝ} (hv : H.Raw G)
include hv

lemma phase_cd (s : ℝ) {x} (hx : rad x = 1) : ContDiffAt ℝ 2 (H.phase s) x :=
  (hv.reg.phase s hx).comp x (contDiffAt_const.prodMk contDiffAt_id)

lemma arrive (s t : ℝ) (y : V 3) :
    pRay G s (H.phase s (H.step G t y s)) t = H.phase t y := by
  rw [hv.invariant, hv.step_comp, hv.step_self, hv.canonical.phase]

lemma pulled_transport (s t : ℝ) {y} (hy : rad y = 1) :
    let x := H.step G t y s
    pulled H t y = H.m G s x t • ((pulled H s x).comp (H.jac G t y s)) := by
  intro x
  have hx : rad x = 1 := H.rad_step ..
  have hl := hv.lives s x t
  have hd := (phaseD_deriv hl.p_cd1).comp y
    (((phase_cd hv s hx).differentiableAt (by decide)).hasFDerivAt.comp y
      (hv.diff_step t hy s).hasFDerivAt)
  rw [Function.comp_def, Function.comp_def] at hd
  simp only [arrive hv] at hd
  rw [pulled, hd.fderiv, ← arrive hv s t y]
  apply ContinuousLinearMap.ext
  intro v
  exact hl.taut_pRay_unit (hv.unit ..) _

def Recurs (H : Sheet) (σ : ℝ) : Prop :=
  ∀ t, ∃ C, 0 < C ∧ ∀ T : ℝ, ∃ s, T ≤ σ*(t-s) ∧ ∀ x, rad x = 1 → ‖pulled H s x‖ ≤ C

lemma recurs_periodic (hp : H.Periodic G P) (hσ : |σ| = 1) : Recurs H σ := by
  intro t
  have hc : ContinuousOn (fun y => ‖pulled H t y‖) {y | rad y = 1} := by
    intro y hy
    have he := phase_cd hv t hy
    exact ((tautB.continuous.continuousAt.comp he.continuousAt).clm_comp
      (he.continuousAt_fderiv (by decide))).norm.continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_rad_eq 1).bddAbove_image hc
  refine ⟨max B 1, zero_lt_one.trans_le (le_max_right ..), fun T => ?_⟩
  obtain ⟨n,hs⟩ := (existsUnique_add_zsmul_mem_Ico hp.pos t (t-σ*(T+P))).exists
  let s := t + n • P
  have hst : T ≤ σ*(t-s) := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with rfl|rfl
    · unfold s; rarith [hs.2]
    · unfold s; rarith [hs.1,hp.pos]
  refine ⟨s,hst,fun x hx => ?_⟩
  have hp' : Function.Periodic H.phase P := fun u => funext (hp.phase_period u)
  have eq : H.phase s = H.phase t := hp'.zsmul n t
  rw [pulled, eq, ← pulled]
  exact (hB (mem_image_of_mem _ hx)).trans (le_max_left ..)

lemma pulled_zero (hp : Recurs H σ)
    (hd : Decay σ (H.m G * H.a G)) (t : ℝ) {y} (hy : rad y = 1) :
    pulled H t y = 0 := by
  apply norm_le_zero_iff.mp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨C,hC,hf⟩ := hp t
  obtain ⟨T,hT⟩ := hd _ (div_pos hε hC)
  obtain ⟨s,hst,hb⟩ := hf T
  let x := H.step G t y s
  have hx : rad x = 1 := H.rad_step ..
  calc
    _ = H.m G s x t * ‖(pulled H s x).comp (H.jac G t y s)‖ := by
      rw [pulled_transport hv s t hy, norm_smul, Real.norm_eq_abs, abs_of_pos (hv.m_pos ..)]
    _ ≤ H.m G s x t * (‖pulled H s x‖ * ‖H.jac G t y s‖) := by
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ..) (hv.m_pos ..).le
    _ = (H.m G s x t * H.a G s x t) * ‖pulled H s x‖ := by
      rw [mul_comm ‖_‖, ← mul_assoc, Sheet.a,
        show H.step G s x t = y from hv.step_inv t hy s]
      rfl
    _ ≤ ε/C*C := mul_le_mul (hT s x t hx hst) (hb x hx) (norm_nonneg _) (div_pos hε hC).le
    _ = _ := div_mul_cancel₀ ε hC.ne'

lemma valid (hp : Recurs H σ)
    (hd : Decay σ (H.m G * H.a G)) : H.Valid G := by
  refine hv.valid fun s x v => ?_
  obtain ⟨q,hq,hv'⟩ := exists_curve (H.pt s x) v
  let u := fun i => q i 0
  let y := fun i => angle (sp (q i))
  have hu : u 0 = s := congrArg (· 0) hq.symm
  have hy : y 0 = angle x := by unfold y; rw [← hq, pt, sp_tx, hv.angle_phase]
  have hn : sp (q 0) ≠ 0 := by rw [← hq, pt, sp_tx]; exact hv.phase_ne s x
  have hz : H.gap (q 0) = 0 := by rw [← hq, pt, ← defect_fst, hv.defect_phase]; rfl
  have du : HasDerivAt u (v 0) 0 := hasDerivAt_pi.mp hv' 0
  obtain ⟨dy',dy⟩ : ∃ a, HasDerivAt y a 0 :=
    ⟨_,(((contDiffAt_angle (k := 1) hn).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
      0 hv'.sp:)⟩
  let z i := H.step G (u i) (y i) s
  obtain ⟨dz',dz⟩ : ∃ a, HasDerivAt z a 0 := by
    have he : rad (y 0) = 1 := rad_angle _
    exact ⟨_,(((hv.cd_step (u 0) he s).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
      0 (du.prodMk (dy.prodMk (hasDerivAt_const 0 s))):)⟩
  have hr : rad (z 0) = 1 := H.rad_step ..
  have de := ((phase_cd hv s hr).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 dz
  have hw : HasDerivAt (fun i => event G s (H.phase s (z i)) (u i))
      (v - fderiv ℝ H.gap (q 0) v • tx 0 (angle x)) 0 := by
    have rg : H.radGraph.Reg 2 univ :=
      ⟨fun _ _ => hv.pos ..,fun _ hx => (hv.reg _ hx).fst⟩
    have dg : DifferentiableAt ℝ H.gap (q 0) := (rg.cd_gap (mem_univ _) hn).differentiableAt (by decide)
    have dd := hv'.sub ((dg.hasFDerivAt.comp_hasDerivAt 0 hv').smul ((hasDerivAt_const _ (0:ℝ)).tx dy))
    simp only [Function.comp_apply, hz, zero_smul, zero_add, hy] at dd
    refine dd.congr_of_eventuallyEq (Eventually.of_forall fun i => ?_)
    change tx (u i) (pRay G s (H.phase s (H.step G _ _ s)) (u i)).1 =
      q i - H.gap (q i) • tx 0 (y i)
    rw [arrive hv]
    change H.pt (u i) (y i) = _
    rw [pt_eq _ _ (show rad (y i) = 1 from rad_angle _)]
    change H.radGraph.proj (q i) = q i - H.radGraph.gap (q i) • tx 0 (angle (sp (q i)))
    rw [← RadGraph.sub_proj, sub_sub_cancel]
  have hc := Lives.contact_curve (hv.lives ..) (hasDerivAt_const 0 s) de du hw
  rw [Function.comp_apply, hu, ray_self, dot_tx_zero, Bichar.cov, sp_wav] at hc
  change H.cov G s (z 0) ⬝ᵥ _ = pulled H s (z 0) dz' at hc
  have he : H.cov G s (z 0) = H.cov G s x := by
    unfold z cov
    rw [hu, hv.step_self, hv.canonical.phase, hy, hv.canonical.phase]
  rw [pulled_zero hv hp hd _ hr, zero_apply, he, dotProduct_sub,
      sub_eq_zero, dotProduct_smul, dot_tx_zero, cov, Bichar.cov, sp_wav, smul_eq_mul] at hc
  rw [hq, mul_comm]
  exact hc

end Framing

/-! ## Static higher comparison -/

namespace Framing

variable {k : ℕ} {high : Prop} {guide : Hy Sheet}

def nice (k : ℕ) (G : Met) (C : Corr) :=
  {z | ContDiffAt ℝ (k+3 : ℕ) G z ∧ C.Regular (k+2 : ℕ) z}

lemma cd_pc {G : Met} {C : Corr} {e : Phase}
    (hr : Through G (nice k G C) s₀ (C.undress s₀ e) t₀)
    (he : e.2 ≠ 0) :
    ContDiffAt ℝ (k+2 : ℕ) (inputs (pcRay G C)) (s₀,e,t₀) := by
  have hi : C.Regular (k+2 : ℕ) (tx s₀ e.1) := hr.start.2
  have hin := (hi.cd_undress he).comp (s₀,e,t₀) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  have hray := (hr.lives.cd (k := (k+2 : ℕ)) (by exact_mod_cast (show 1 ≤ k+2 by omega))
    (by simp) (fun u hu => by rw [← Nat.cast_succ]; exact (hr.mem u hu).1))
    |>.comp (s₀,e,t₀) (contDiffAt_fst.prodMk (hin.prodMk contDiffAt_snd.snd))
  have hd := hr.lives.finish.2
  have ho := hr.finish.2
  exact (((cd_normed (ho.fiber.dress_ne hd)).comp (t₀,_) (ho.cd_dress hd)).comp (s₀,e,t₀)
    (contDiffAt_snd.snd.prodMk hray) :)

variable {loc : Hy Sheet} {w : Hy Weight} {w₀ : Weight}

lemma still_film (hm : Model k high g c guide τ g₀ h₀ U)
    (hmt : Match point (k+2) σ (still g c loc w) τ g₀ h₀ w₀) :
    Film point (k+2) σ high (still g c loc w) τ g₀ h₀ w₀ where
  toMatch := hmt
  higher hh := by
    refine still_tends (fun s x t => ?_) _ _
    have ht := hm.through s x t
    obtain ⟨htd,hu⟩ := hm.higher hh
    have hr := (ht.lives.tends (gi := fun _ => Bichar.shift τ g) (l := uf) (k := (k+2 : ℕ))
      (by exact_mod_cast (show 1 ≤ k+2 by omega)) (by simp)
      (fun u hv => by rw [← Nat.cast_succ]; exact htd _ (ht.mem u hv))
      (fun u hv => hm.weak.eventually_regular _ (ht.mem u hv))).1
    refine (hr.andThen (cd_normed ht.lives.finish.2).tendsCAt).congr
      (tendsto_fst.eventually hu |>.mono ?_) (Eventually.of_forall fun _ => rfl)
    rintro ⟨i,v⟩ hi
    change _ = inputs (pcRay (Bichar.shift (@τ i) (@g i)) ((@c i).shift (@τ i))) v
    rw [show @c i = Corr.unit from hi]
    rfl
  evCd s x _ t d _ v nv := by
    have ht := hm.through s x t
    have ne := nv.snd.snd.fst
    have nz := ht.lives.start.2
    have nu := hm.weak.corr.tendsto_undress ht.start nz nv.snd.fst.tendsto ne.tendsto
    have he := ev_prod_iff.mp (hm.weak.eventually_through_sets ht
      (W := fun _ => nice k (Bichar.shift τ g) (c.shift τ))
      (fun u hv => hm.regular _ (ht.mem u hv))) _
      (nv.snd.fst.tendsto.prodMk_nhds (nu.prodMk_nhds nv.snd.snd.snd.tendsto))
    filter_upwards [he, ne.snd.tendsto.eventually (eventually_ne_nhds nz)] with i hr hn
    unfold Frame.centered
    simp only [Frame.pc, still, constant, ← pcRay_shift]
    exact (cd_pc hr hn).comp (f := Prod.snd) v contDiffAt_snd

variable {H : Hy Sheet}

/-- Return from corrected variables to ordinary phase. -/
lemma raw_mid (hk : 2 ≤ k) (hr : Ev (H.Reg k))
    (hv : Ev (Voyage g (H.corrected c.symm)))
    (hall : ∀ τ : Hy ℝ, ∃ g₀ h₀ U, Model k high g c guide τ g₀ h₀ U ∧ Tracks 1 H τ h₀) :
    Ev ((H.corrected c.symm).Raw g ∧ (H.corrected c.symm).Reg k) := by
  let h : Hy Sheet := H.corrected c.symm
  have he : Ev (∀ τ x, rad x = 1 → h.facing τ x ≠ 0 ∧ ContDiffAt ℝ k h.state (τ,x)) := by
    refine ev_forall.mpr fun τ => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨x₀,hx₀,nx⟩ := (isCompact_rad_eq 1).exists_near hx
    obtain ⟨_,h₀,_,hm,ht⟩ := hall τ
    have no : Near (𝓝 (0:ℝ)) 0 := tendsto_const_nhds
    have ne := (ht.phase 0 hx₀).uf_near (no.tendsto.prodMk_nhds nx.tendsto)
    simp only [zero_add] at ne
    have np := hm.near_peel no ne
    simp only [zero_add] at np
    have na := ((contDiffAt_angle (k := 1) (nz hx₀)).continuousAt.tendsto.comp nx.tendsto)
    have nf : Near (𝓝 (h₀.facing 0 x₀)) (h.facing τ x) := np.snd.tendsto.dotProduct na
    have hc := ev_prod_iff.mp (hm.regular _ (hm.inside 0 _ hx₀)) _ (near_tx no ne.fst)
    filter_upwards [nf.tendsto.eventually (eventually_ne_nhds (hm.valid.facing_ne _ _)), hr, hx, hc,
      ne.snd.tendsto.eventually (eventually_ne_nhds (nz (hm.valid.unit ..)))] with i hf hr hx hc hn
    have hc := hc.2.of_le (show (k:ℕ∞ω) ≤ ((k+2:ℕ):ℕ∞ω) by exact_mod_cast Nat.le_add_right k 2)
    rw [Corr.regular_shift, tx_shift, zero_add] at hc
    have hd := (hc.cd_undress hn).comp (τ,x) (contDiffAt_fst.prodMk (hr.phase τ hx))
    exact ⟨hf, (hr τ hx).fst.prodMk
      (((cd_normed (hc.fiber.undress_ne hn)).comp (g := normed) (τ,x) hd).snd)⟩
  filter_upwards [he,hv] with i he hv
  have hr : h.Reg k := fun τ _ hx => (he τ _ hx).2
  refine ⟨⟨hv.can,hv.pos,hv.unit,fun τ x => ?_,hr.of_le (by exact_mod_cast hk),hv.lives,hv.invariant⟩,hr⟩
  have hf := (he τ _ (rad_angle x)).1
  rwa [facing,p,hv.can,angle_angle] at hf

variable {P : Hy ℝ}

lemma track_congr {m : ℕ∞ω} (ht : Tracks m h τ h₀) (he : Ev (h = H)) : Tracks m H τ h₀ :=
  fun x hx => (ht x hx).congr ((tendsto_fst.eventually he).mono fun _ h =>
    congrArg (fun K : Sheet => (K.shift _).state _) h) (Eventually.of_forall fun _ => rfl)

structure Mid (k : ℕ) (high : Prop) (g : Hy Met) (c : Hy Corr) (guide : Hy Sheet)
    (P : Hy ℝ) (h : Hy Sheet) : Prop where
  raw : Ev (h.Raw g)
  reg : Ev (h.Reg k)
  periodic : Ev (0 < P → h.Periodic g P)
  tracks {τ : Hy ℝ} {h₀ : Sheet} : h₀.Canonical → Locates guide τ h₀ →
    Tracks 1 (h.corrected c) τ h₀
  higher : high → ∀ {τ : Hy ℝ} {h₀ : Sheet},
    h₀.Canonical → Locates guide τ h₀ → Tracks k h τ h₀
  all (τ : Hy ℝ) : ∃ g₀ h₀ U, Model k high g c guide τ g₀ h₀ U

lemma Mid.window (hs : Mid k high g c guide P h) (hm : Model k high g c guide τ g₀ h₀ U) :
    TracksWindow g c h τ g₀ h₀ U :=
  ⟨hm.toWindow,hs.raw,hs.tracks hm.valid.canonical hm.locates⟩

lemma Mid.recurs_high (hs : Mid k True g c guide P h)
    (hk : 2 ≤ k) (hσ : |σ| = 1) : Ev (Recurs h σ) := by
  obtain ⟨C,hC,hb⟩ : ∃ C : ℝ, 0 < C ∧ Ev (∀ s x, rad x = 1 → ‖pulled h s x‖ ≤ C) := by
    refine underspill (eventually_gt_atTop 0) fun B nb =>
      ev_forall.mpr fun s => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨x₀,h₀x,nx⟩ := (isCompact_rad_eq 1).exists_near hx
    obtain ⟨_,K,_,hm⟩ := hs.all s
    have ht := hs.higher trivial hm.valid.canonical hm.locates
    have ht := ht.of_le (show 1 ≤ (k:ℕ∞ω) by exact_mod_cast (show 1 ≤ k by omega))
    have hp : TendsCAt 1 uf (fun _ => h.phase s) (K.phase 0) x₀ := by
      simpa only [zero_add] using (tendsCAt_fixed.prodMk tendsCAt_id).andThen (ht.phase 0 h₀x)
    have np : Near (𝓝 (pulled K 0 x₀)) (pulled h s x) :=
      Near.clmComp (tautB.continuous.continuousAt.tendsto.comp (hp.uf_near nx)) (hp.dnear nx)
    exact GGT.near_limited np.tendsto.norm nb
  refine hb.mono fun hb t => ⟨C,hC,fun T => ⟨t-σ*T,?_,hb _⟩⟩
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with rfl|rfl <;> rarith

lemma Mid.continued (hs : Mid k high g c guide P h) (hσ : |σ| = 1)
    (pos : Ev (0 < P))
    (hd : Ev (Decay σ (h.m g * h.a g))) : Continued k high g c guide P h where
  valid := by
    filter_upwards [hs.raw,hs.periodic,pos,hd] with i hr hp pos' hd
    exact valid hr (recurs_periodic hr (hp pos') hσ) hd
  periodic := by
    filter_upwards [hs.periodic,pos] with i hp pos' using hp pos'
  reg := hs.reg
  tracks := hs.tracks
  higher := hs.higher
  ordinary {τ _} hc hl := by
    obtain ⟨_,_,_,hm⟩ := hs.all τ
    rw [hl.unique hm.locates hc hm.valid.canonical]
    exact (hs.window hm).ordinary

def Touch (C : Corr) (L : Sheet) (w : Weight) (K : Sheet) : Prop :=
  ∀ s x, rad x = 1 → w s x = 0 →
    (K.corrected C).state (s,x) = L.state (s,x) ∧ C.Fiber (K.pt s x)

lemma mid (hk : 2 ≤ k) (hσ : |σ| = 1)
    (hp : Ev ((Repeat g c loc P ∧ Function.Periodic w P) ∨ (high ∧ P = 0)))
    (hall : ∀ τ : Hy ℝ, ∃ g₀ h₀ U w₀, Model k high g c guide τ g₀ h₀ U ∧
      Match point (k+2) σ (still g c loc w) τ g₀ h₀ w₀) :
    ∃ h : Hy Sheet, Mid k high g c guide P h ∧ Ev (Touch c loc w h) := by
  have hc : Projection point (k+2) σ high (still g c loc w) P := {
    sign := hσ
    cycle := hp.mono fun h => by
      rcases h with h | ⟨-,hz⟩
      · exact ⟨fun _ _ => h.1.1.metric,h.1.2,h.1.1.sheet,h.2⟩
      · rw [hz]
        exact ⟨fun _ _ => Bichar.shift_zero _, Corr.shift_zero _, shift_zero _,
          fun s => by rw [add_zero]⟩
    steady := hp.mono fun h => h.imp (fun h => h.1.1.pos) And.left
    all τ := by
      obtain ⟨_,_,_,_,hm,hmt⟩ := hall τ
      exact ⟨_,_,_,still_film hm hmt⟩
  }
  obtain ⟨V,hV⟩ := hc.solve (by omega)
  let K : Hy Sheet := sheet V ()
  let h : Hy Sheet := K.corrected c.symm
  have hm : () ∈ point.K := mem_univ _
  have he : Ev (K = h.corrected c) := hV.realized.mono fun h => (h.redo hm).symm
  let f : ℝ × SmoothBranching.V 3 → ℝ × X Unit := fun x => (x.1,x.2,())
  have cd (m : ℕ∞ω) (x) : ContDiffAt ℝ m f x :=
    contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)
  have ht {τ : Hy ℝ} {h₀ : Sheet} {m} (hc : h₀.Canonical) (hl : Locates guide τ h₀)
      (ho : GGT.Order high (k+1) m) : Tracks m K τ h₀ := by
    obtain ⟨_,_,_,_,hh,hmt⟩ := hall τ
    rw [hl.unique hh.locates hc hh.valid.canonical]
    intro x hx
    exact (cd m x).tendsCAt.andThen (hV.tends (still_film hh hmt) ho _ _ ⟨hx,hm⟩)
  have ht₁ {τ : Hy ℝ} {h₀ : Sheet} (hc : h₀.Canonical) (hl : Locates guide τ h₀) :
      Tracks 1 K τ h₀ := by simpa using ht hc hl (.inl rfl)
  have hmod (τ : Hy ℝ) : ∃ g₀ h₀ U, Model k high g c guide τ g₀ h₀ U := by
    obtain ⟨_,_,_,_,hh,-⟩ := hall τ
    exact ⟨_,_,_,hh⟩
  have hk' : (k:ℕ∞ω) ≤ ((k+1:ℕ):ℕ∞ω) := by exact_mod_cast Nat.le_succ k
  have hr : Ev (K.Reg k) := hV.cd.mono fun h s x hx =>
    ((h s (x,()) ⟨hx,hm⟩).of_le hk').comp (f := f) (s,x) (cd _ _)
  obtain ⟨hv,hreg⟩ := ev_and.mp (raw_mid hk hr (hV.realized.mono fun h => h.voyage hm) fun τ => by
    obtain ⟨_,_,_,hh⟩ := hmod τ
    exact ⟨_,_,_,hh,ht₁ hh.valid.canonical hh.locates⟩)
  refine ⟨h,⟨hv,hreg,?_,fun hc hl => track_congr (ht₁ hc hl) he,?_,hmod⟩,?_⟩
  · filter_upwards [hp,hV.periodic] with i hp' hv pos
    have hp := (hp'.resolve_right fun h => pos.ne' h.2).1
    refine ⟨hp.1.pos,hp.1.metric,?_⟩
    have hk : K.shift P = K := by
      apply Sheet.ext; funext ⟨s,x⟩
      exact congrFun (hv s) (x,())
    change (K.corrected c.symm).shift P = _
    rw [corrected_shift,hk,show c.symm.shift P = c.symm from congrArg Corr.symm hp.2]
  · intro hh τ _ hc hl
    obtain ⟨_,_,_,hm⟩ := hmod τ
    refine track_congr ((ht hc hl (.inr ⟨hh,rfl⟩)).of_le hk') ?_
    filter_upwards [he,hv,(hm.higher hh).2] with i he hv hc
    exact he.trans ((congrArg h.corrected hc).trans hv.corrected_unit)
  · filter_upwards [he,hV.realized,hV.pin] with i he hr hp
    intro s x hx hw
    rw [← he]
    exact ⟨hp s (x,()) ⟨hx,hm⟩ hw,hr.fiber hm s x⟩

/-! ## Choosing the locator, including exact pin data -/

def aim (L : Sheet) (v : ℝ → Y) : Sheet :=
  ⟨fun x => L.state (x.1,angle x.2) + v x.1⟩

lemma aim_can (L : Sheet) (v : ℝ → Y) : (aim L v).Canonical :=
  fun s x => by simp [aim]

lemma aim_loc (hm : Model k high g c guide τ g₀ h₀ U)
    {v : Hy (ℝ → Y)} (hv : Follows v τ 0) : Locates (aim guide v) τ h₀ := by
  intro s₀ s ns x hx
  have ha := (contDiffAt_angle (k := 1) (nz hx)).tendsCAt.andThen
    (hm.locates s₀ s ns (angle x) (rad_angle x))
  refine (ha.add (tendsCAt_const (hv s₀ s ns).tendsto)).congr
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun y => ?_)
  change h₀.state (s₀,angle y) + 0 = _
  rw [add_zero,hm.valid.canonical]

def offset (C : Corr) (L : Sheet) (b : ℝ → Phase) (s : ℝ) :=
  toState (pack C s (b s)) - L.state (s,markDir b s)

def sight (C : Corr) (L : Sheet) (b : ℝ → Phase) :=
  aim L (offset C L b)

lemma sight_pin (C : Corr) (L : Sheet) (b : ℝ → Phase) (s : ℝ) :
    (sight C L b).state (s,markDir b s) = toState (pack C s (b s)) := by
  simp [sight,aim,offset,markDir]

lemma sight_loc {b : Hy (ℝ → Phase)} {q : ℝ → V 3}
    (hm : Model k high g c guide τ g₀ h₀ U)
    (hq : h₀.Orbit g₀ q) (hf : Follows b τ (fun s => h₀.phase s (q s))) :
    Follows (markDir b) τ q ∧ Locates (sight c guide b) τ h₀ := by
  have hd : Follows (markDir b) τ q := by
    intro s₀ s ns
    have ha := (contDiffAt_angle (k := 1) (hm.valid.phase_ne s₀ (q s₀))).continuousAt.tendsto.comp
      (hf s₀ s ns).fst.tendsto
    rw [hm.valid.angle_phase, angle_eq (hq.rad _)] at ha
    exact ha
  refine ⟨hd,aim_loc hm (fun s₀ s ns => ?_)⟩
  have hl := (hm.locates s₀ s ns _ (hq.rad _)).uf_near (hd s₀ s ns)
  have ha := (cd_toState (k := 1) (hm.valid.phase_ne s₀ (q s₀))).continuousAt.tendsto.comp
    (hm.near_pack ns (hf s₀ s ns)).tendsto
  have hn := ha.sub hl.tendsto
  rw [hm.valid.state_phase, sub_self] at hn
  exact hn

section
variable {G : Met} {C : Corr} {L : Sheet} {p : ℝ} {b : ℝ → Phase}

lemma aim_period (hp : Repeat G C L p) {v : ℝ → Y} (hv : Function.Periodic v p) :
    Repeat G C (aim L v) p := by
  refine ⟨⟨hp.1.pos,hp.1.metric,?_⟩,hp.2⟩
  apply Sheet.ext; funext ⟨s,x⟩
  change (L.shift p).state (s,angle x) + v (s+p) = _
  rw [hp.1.sheet,hv]
  rfl

lemma sight_period (hp : Repeat G C L p) (hb : Function.Periodic b p) :
    Repeat G C (sight C L b) p ∧ Function.Periodic (pinWeight (markDir b)) p := by
  refine ⟨aim_period hp (fun s => ?_),fun s => ?_⟩
  · change toState (pack C (s+p) (b (s+p))) - (L.shift p).state (s,markDir b (s+p)) = _
    rw [markDir, pack, ← Corr.shift_dress, hp.1.sheet, hp.2, hb]
    rfl
  · funext x; simp only [pinWeight, markDir, hb _]

lemma touch_mark {K : Sheet} (hv : K.Raw G) (hb : Marked G b)
    (ht : Touch C (sight C L b) (pinWeight (markDir b)) K) :
    K.Orbit G (markDir b) ∧ ∀ s, K.phase s (markDir b s) = b s := by
  have he (s) : K.phase s (markDir b s) = b s := by
    let y := K.phase s (markDir b s)
    obtain ⟨h,hf⟩ := ht s (markDir b s) (rad_angle _) (dist_self _)
    have he : pack C s y = pack C s (b s) := by
      change (K.corrected C).phase s (markDir b s) = _
      rw [phase,h,sight_pin]
      exact phase_back _
    have hb' := (hb s s).1.rad_pRay
    rw [(hb s s).2] at hb'
    change C.Fiber (tx s y.1) at hf
    have hf' : C.Fiber (tx s (b s).1) := (show y.1 = (b s).1 from (congrArg Prod.fst he :)) ▸ hf
    change y = _
    calc
      _ = normed y := (normed_eq (hv.unit ..)).symm
      _ = _ := by rw [← peel_pack hf, he, peel_pack hf', normed_eq hb']
  refine ⟨⟨fun _ => rad_angle _,?_⟩,he⟩
  intro s t
  rw [Sheet.step,he,(hb s t).2]
  rfl

end

variable [QuotientAPI]

lemma mid_strict (hk : 2 ≤ k) (hσ : |σ| = 1)
    (hp : Ev (Repeat g c guide P ∨ (high ∧ P = 0)))
    (hall : ∀ τ : Hy ℝ, ∃ g₀ h₀ U, Model k high g c guide τ g₀ h₀ U ∧ h₀.Strict g₀ σ (k+3)) :
    ∃ h : Hy Sheet, Mid k high g c guide P h ∧ Ev (h.Strict g σ (k+3)) := by
  obtain ⟨h,hmid,-⟩ := mid (high := high) (guide := guide) (loc := aim guide 0) (w := 1) hk hσ
    (hp.mono fun h => h.imp_left fun hp => ⟨aim_period hp (fun _ => rfl),fun _ => rfl⟩) fun τ => by
      obtain ⟨_,_,_,hm,hs⟩ := hall τ
      obtain ⟨_,hp⟩ := hm.periodic
      exact ⟨_,_,_,1,hm, still_match hm.toWindow hσ (Ev.of_forall fun {_} => aim_can _ _)
        (aim_loc hm (fun _ _ _ => tendsto_const_nhds))
        (strict hσ hm.valid hp point hs)
        (.inl ⟨Ev.of_forall fun {_} => rfl,rfl⟩)⟩
  have hs : Ev (h.Strict g σ (k+3)) := ev_strict (c := c) hσ fun τ => by
    obtain ⟨_,_,_,hm,hs⟩ := hall τ
    exact ⟨_,_,_,hmid.window hm,hs⟩
  exact ⟨_,hmid,hs⟩

/-- High strict persistence without requiring periodicity of the input family. -/
lemma strict_high (hk : 2 ≤ k) (hσ : |σ| = 1)
    (hall : ∀ τ : Hy ℝ, ∃ g₀ h₀ U, Model k True g c guide τ g₀ h₀ U ∧ h₀.Strict g₀ σ (k+3)) :
    ∃ h : Hy Sheet, Ev (h.Valid g) ∧ Ev (h.Reg k) ∧ Ev (h.Strict g σ (k+3)) ∧
      ∀ {τ : Hy ℝ} {h₀ : Sheet}, h₀.Canonical → Locates guide τ h₀ → Tracks k h τ h₀ := by
  obtain ⟨h,hm,hs⟩ := mid_strict (P := 0) hk hσ (Ev.of_forall fun {_} => .inr ⟨trivial,rfl⟩) hall
  refine ⟨_,?_,hm.reg,hs,hm.higher trivial⟩
  filter_upwards [hm.raw,hm.recurs_high hk hσ,hs] with i hr hp hs
  exact valid hr hp (by simpa using hs 1 (by omega))

end Framing

/-! ## Transfer -/

theorem makeTransfer [QuotientAPI] : TransferAPI where
  strict {k σ} high {g c guide P} hk hσ hp hall := by
    obtain ⟨h,hmid,hs⟩ := mid_strict hk hσ (hp.mono fun hp => Or.inl hp) hall
    have hc := hmid.continued hσ (hp.mono fun hp => hp.1.pos)
      (hs.mono fun hs => by simpa using hs 1 (by omega))
    refine ⟨h,hc,hs,edge_strict hσ hc.valid (hc.periodic.mono fun hp => ⟨_,hp⟩) (fun τ => ?_)⟩
    obtain ⟨_,_,_,hm,hs⟩ := hall τ
    obtain ⟨_,hp⟩ := hm.periodic
    exact ⟨_,_,_,_,hmid.window hm,hp,hs.of_le (by omega)⟩
  pin {k σ} high {g c guide P b} hk hσ hp hb hall := by
    obtain ⟨h,hmid,ht⟩ := mid (high := high) (guide := guide) (loc := sight c guide b)
      (g := g) (c := c) (P := P) (w := pinWeight (markDir b)) hk hσ
      (by filter_upwards [hp,hb] with i hp hb using .inl (sight_period hp hb.2)) fun τ => by
        obtain ⟨_,_,_,q,hm,hs,hf⟩ := hall τ
        obtain ⟨_,hp⟩ := hm.periodic
        obtain ⟨hd,hl⟩ := sight_loc hm hs.orbit hf
        exact ⟨_,_,_,_,hm, still_match hm.toWindow hσ (Ev.of_forall fun {_} => aim_can _ _)
          hl (pin hσ hm.valid hp hs (by omega))
          (.inr ⟨inferInstance,by omega,b,q,
            hb.mono (fun hb => ⟨rfl,hb.1,sight_pin _ _ _⟩),rfl,hs.orbit,hd⟩)⟩
    have hmark : Ev (h.Orbit g (markDir b) ∧ ∀ s, h.phase s (markDir b s) = b s) := by
      filter_upwards [hmid.raw,hb,ht] with i hv hb ht using touch_mark hv hb.1 ht
    obtain ⟨hq,he⟩ := ev_and.mp hmark
    have hs : Ev (h.PinRates g σ (k+3) (markDir b)) :=
      ev_pinRates (c := c) hσ (by omega) hq fun τ => by
        obtain ⟨_,_,_,_,hm,hs,hf⟩ := hall τ
        exact ⟨_,_,_,_,hmid.window hm,hs,(sight_loc hm hs.orbit hf).1⟩
    have hc := hmid.continued hσ (hp.mono fun hp => hp.1.pos)
      (hs.mono fun hs => by simpa using hs.positive 1 (by omega) (by omega))
    refine ⟨h,hc,hs,he,edge_pin hσ hc.valid (hc.periodic.mono fun hp => ⟨_,hp⟩) hq (fun τ => ?_)⟩
    obtain ⟨_,_,_,_,hm,hs,hf⟩ := hall τ
    obtain ⟨_,hp⟩ := hm.periodic
    exact ⟨_,_,_,_,_,hmid.window hm,hp,hs.of_le (by omega),(sight_loc hm hs.orbit hf).1⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Sheet.makeWedge SmoothBranching.Geometry.Sheet.makeTransfer

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet
