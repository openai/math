module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.MetreTaylor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Letter.MetreDivLine

/-!
# Spatial estimates through Bianchi feedback

Here we prepare one key step in monitoring the compiler:
control of a divergence tested on second variations of
the residual itself. Everything is still at the current
stage, in profile space.

Use one dictionary. We choose a command W satisfying the
order bound. By exact Bianchi, across the ball of commands,
`desk` (the coefficients of the divergence bundle map for the
output metric) applied to the Einstein-error jet gives zero.

* Observe these spatial jets in the variation calculus by
  `mic_E`, `mic_g`. Also provided: `mic_y`, `mic_opt`.
  This permits commuting variations with the spatial derivatives.
* `Studio.desk_canvas`: the desk as function of command at
  fixed angle, spatial point, through its dependence on metric jets.
* `Studio.feedback`: differentiate Bianchi up to order two.
  In particular, given an estimate on the undifferentiated
  residual at W, we bound the divergence on a first variation
  (operator frozen at W). Then given also a bound on
  the first variation itself, we bound the divergence on a
  second variation. See `echo_d1`, `echo_d2`.
* `Studio.rescue`: in turn, when the mean and slice are controlled,
  a bound for the divergence yields one for the full error field.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section
open scoped RealArith

open ZoomCalc Profile Bell Respond Letter
open scoped FastAdd Quick

variable [Zoom]
variable {d : Day} {c : Concert} {l : Label K}
variable {θ : Ang} {x : KV 4}

section
variable [ArcTheory]

theorem mic_bundle {B C : Type} [AddCommGroup B] [Module K B] [Prices B]
    [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    {V : Submodule K B} {L : B → KV 4 → C} {r : ℝ}
    (hr : 0 ≤ r)
    (hL : IsLinearMap K L) (hp : ∀ {p b}, Price p b → Price p (L b))
    (h : ∀ b ∈ V, Hol (L b) (disc r x)) :
    Mic V (2*r) (fun b => bundle x (L b)) where
  add hv hw := by
    rw [hL.map_add]
    exact bundle_add ⟨_,h _ hv⟩ ⟨_,h _ hw⟩
  smul s hv := by
    rw [hL.map_smul]
    exact bundle_smul ⟨_,h _ hv⟩ s
  listens hv pv := bundle_price hr (h _ hv) fun _ _ => hp pv _

variable [Profile.Theory]

theorem mic_g (u : (d.stagePrism c l).Good (iceM d c))
    (θ) (hx : x ∈ d.booth.Ice d.ret) :
    Mic (d.roll c l) (2*ΛG) (fun R => bundle x (R.g θ)) :=
  mic_bundle (by rarith)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    (fun p y => (p.2.1 θ y).1) fun _ k => by
      obtain ⟨_,h⟩ := Skein.of_roll k
      exact (h.ice.hol u (Set.mem_univ 0) θ hx).fst

theorem mic_E (u : (d.stagePrism c l).Good (iceM d c))
    (θ) (hx : x ∈ d.booth.Ice d.ret) :
    Mic (d.roll c l) (2*ΛG) (fun R => bundle x (R.E θ)) :=
  mic_bundle (by rarith)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    (fun p y => (p.2.1 θ y).2.1) fun _ k => by
      obtain ⟨_,h⟩ := Skein.of_roll k
      exact (h.ice.hol u (Set.mem_univ 0) θ hx).snd.fst

theorem mic_y (u : (d.stagePrism c l).Good (yardM c))
    (θ) (hx : x ∈ Yard) :
    Mic (d.roll c l) (2*ΛG) (fun R => bundle x (R.y θ)) :=
  mic_bundle (by rarith)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    (fun p y => (p.1 θ y).1) fun _ k => by
      obtain ⟨_,h⟩ := Skein.of_roll k
      exact (h.yard.hol u (Set.mem_univ 0) θ hx).fst

theorem mic_m (u : (d.stagePrism c l).Good (yardM c))
    (θ) (hx : x ∈ Yard) (n : ℕ) (v : Fin n → KV 4)
    {q} (hv : ∀ i, Price q (v i)) :
    Mic (d.roll c l) (-(n*(q-ΛG))) (fun R => iterZ n (R.m θ) x v) := by
  have h {R} (k : R ∈ d.roll c l) : Hol (R.m θ) (disc ΛG x) := by
    obtain ⟨_,h⟩ := Skein.of_roll k
    exact (h.yard.hol u (Set.mem_univ 0) θ hx).snd
  have a {R} (k : R ∈ d.roll c l) : HolAt (R.m θ) x := ⟨_,h k⟩
  exact {
    add := fun hr hs => ((a hr).iterZ_add (a hs) n v : _)
    smul := fun t hr => ((a hr).iterZ_const_smul t n v : _)
    listens := fun hr pr => by
      rw [sub_neg_eq_add]
      exact (h hr).price_iterZ_disc' (fun y _ => (pr.1 θ y).2) (by simp) n hv }

theorem mic_opt (u : (d.optPrism c l).Good (reelM d c))
    (θ) {z} (hz : z ∈ d.booth.Reel d.ret) :
    Mic (d.roll c l) ΛG (fun R => bundleOpt d.toStage z (R.g θ, R.a θ)) := by
  let L (R : Report K) := (R.g θ, R.a θ)
  have h {R} (k : R ∈ d.roll c l) : Hol (L R).2 (disc ΛG z) := by
    obtain ⟨_,h⟩ := Skein.of_roll k
    exact (h.reel.hol u (Set.mem_univ 0) θ hz).fst
  have a {R} (k : R ∈ d.roll c l) : HolAt (L R).2 z := ⟨_,h k⟩
  exact {
    add := fun hv hw => (bundleOpt_add d.toStage (a hv) (a hw) : _)
    smul := fun t hv => (bundleOpt_smul d.toStage (a hv) t : _)
    listens := fun hv pv => bundleOpt_price _
      ((pv.2.1 θ _).1.mono (by rarith)) (h hv) fun y _ => (pv.2.2 θ y).1 }

end

/-! ## Packaging the setup -/

variable {p q r : ℝ}
variable {R S : Report K}

section

variable {I I₀ : Type} [Reps I I₀] {P : Pad I} {L : I → Label K}

/-- Readiness to use spatial profile calculus on a family of
dictionaries. -/
structure Rig (d : Day) (c : Concert) (P : Pad I) (L : I → Label K) : Prop where
  yard : Sound P (yardM c) (fun i => d.stagePrism c (L i))
  ice : Sound P (iceM d c) (fun i => d.stagePrism c (L i))
  reel : Sound P (reelM d c) (fun i => d.optPrism c (L i))

abbrev Rigged (d : Day) (c : Concert) (l : Label K) :=
  Rig d c soloPad (fun _ => l)

theorem Rig.at_param (h : Rig d c P L) {i} (hi : i ∈ P.s) : Rigged d c (L i) :=
  ⟨h.yard.at_param hi, h.ice.at_param hi, h.reel.at_param hi⟩

theorem Rig.reindex {J J₀ : Type} [Reps J J₀] {Q : Pad J} {j}
    (h : Rig d c P L) (e : Q.Map P j) : Rig d c Q (fun i => L (j i)) :=
  ⟨h.yard.reindex e, h.ice.reindex e, h.reel.reindex e⟩

theorem Rig.family (h : Rigged d c l) : Rig d c P (fun _ => l) :=
  h.reindex (.const (Set.mem_univ 0))

theorem disc_inside {M : Mesh (KV 4)} {a : I → Profile.Prism (KV 4)}
    (h : Sound P M a) (hx : x ∈ M.s) : disc ΛG x ⊆ M.s :=
  fun _ hx' => h.cozy.sub hx (h.cozy.disc hx ((mem_disc.mp hx').mono (by rarith [h.cost])))

end

abbrev Aperture (d : Day) (e : K) : Prop := e ∈ Set.Icc d.ret 1

abbrev seaM (d : Day) (c : Concert) (e : K) := Mesh.wall c.rate (d.booth.Sea e)

/-- Setup for single-dictionary arguments. -/
structure Studio (d : Day) (c : Concert) (l : Label K) : Prop where
  day : d.Sound
  hk : 10^200 ≤ d.k
  valid : d.Valid c l
  rig : Rigged d c l
  sea {e} : Aperture d e → (d.stagePrism c l).Good (seaM d c e)
  wall : (d.wallPrism c l).Good (yardM c)

variable {e : K} {W v : Cmd K}

namespace Studio
variable (s : Studio d c l)
include s

theorem narrower (he : Aperture d e) : d.booth.Ice e ⊆ d.booth.Ice d.ret :=
  ice_mono s.day.ground.ticks he.1

theorem melt (he : Aperture d e) : d.booth.Sea e ⊆ d.booth.Sea d.ret :=
  sea_mono s.day.ground.ticks he.1

theorem inside (he : Aperture d e) : d.booth.Sea e ⊆ d.booth.Ice d.ret :=
  fun _ h => sea_subset_ice (s.melt he h)

theorem slack : 10*ΛG + 100000 < d.tickCost := by
  have : (10:ℝ)^200 ≤ d.k := by exact_mod_cast s.hk
  norm_num only at this
  unfold Day.tickCost
  rarith [this]

variable [Respond.Theory]

theorem works : Works d c l :=
  Respond.Theory.works s.day s.hk s.valid

theorem act (h : Ordered d c l W) : Spun d c l 0 (d.act c l W) :=
  s.day.spun s.hk s.valid h

theorem scroll [Profile.Theory] :
    Scroll (d.scale c l) d.tickCost 0 (d.act c l) (d.roll c l) :=
  s.day.act_scroll s.hk s.valid

end Studio

/-! ## Playback -/

abbrev Console := Ang → KV 4 → DivTable K

def desk (R : Report K) : Console :=
  fun θ x => drope x (bundle x (R.g θ))

def nominal (d : Day) : Console :=
  fun _ x => drope x (gJet d x)

/-- Divergence test with frozen coefficients. -/
def replay (t : Console) (R : Report K) (θ : Ang) (x : KV 4) : Col 4 K :=
  applyDiv (t θ x) (bundle x (R.E θ))

def Echo (d : Day) (e : K) (t : Console) (p : ℝ) (R : Report K) : Prop :=
  ∀ θ, ∀ x ∈ d.booth.Sea e, Price p (replay t R θ x)

def Quiet (d : Day) (e : K) (p : ℝ) (R : Report K) : Prop :=
  ∀ θ, ∀ x ∈ d.booth.Sea e, Price p (R.E θ x)

variable {t : Console}

theorem Echo.mono (h : Echo d e t p R) (a : q ≤ p) : Echo d e t q R :=
  fun θ x hx => (h θ x hx).mono a

theorem Quiet.mono (h : Quiet d e p R) (a : q ≤ p) : Quiet d e q R :=
  fun θ x hx => (h θ x hx).mono a

variable [Profile.Theory]

theorem Skein.g_hol (h : Spun d c l p R) (u : Rigged d c l)
    (θ) (hx : x ∈ d.booth.Ice d.ret) : Hol (R.g θ) (disc ΛG x) :=
  (h.ice.hol u.ice (Set.mem_univ 0) θ hx).fst

theorem Skein.E_hol (h : Spun d c l p R) (u : Rigged d c l)
    (θ) (hx : x ∈ d.booth.Ice d.ret) : Hol (R.E θ) (disc ΛG x) :=
  (h.ice.hol u.ice (Set.mem_univ 0) θ hx).snd.fst

variable [ArcTheory]

omit [Profile.Theory] in
theorem Echo.zero : Echo d e t p 0 := by
  intro θ x _
  change Price _ (applyDiv _ (bundle x 0))
  rw [bundle_zero, map_zero]
  exact .zero

theorem Echo.add (h : Echo d e t p R) (k : Echo d e t p S)
    (s : Studio d c l) (he : Aperture d e)
    (hr : Spun d c l q R) (hs : Spun d c l r S) :
    Echo d e t p (R + S) := by
  intro θ x hx
  have m := mic_E s.rig.ice θ (s.inside he hx)
  unfold replay
  rw [m.add hr.roll hs.roll, map_add]
  exact (h θ x hx).add (k θ x hx)

theorem Quiet.bundle_price (h : Quiet d e p R)
    (s : Studio d c l) (he : Aperture d e) (hr : Spun d c l q R)
    (θ) (hx : x ∈ d.booth.Sea e) :
    Price (p - 2*ΛG) (bundle x (R.E θ)) :=
  Letter.bundle_price (by rarith) (hr.E_hol s.rig θ (s.inside he hx))
    fun _ hy => h _ _ (disc_inside (s.sea he) hx hy)

/-- Here we replace a frozen operator using a
price on the residual itself. It matters that this estimate will be
applied to the *combined* residual, not to each contribution! -/
theorem Echo.adjust (h : Echo d e t p R) (g : Quiet d e q R)
    (s : Studio d c l) (he : Aperture d e) (hr : Spun d c l r R)
    {b} {t' : Console} (e' : ∀ θ, ∀ x ∈ d.booth.Sea e, Price b (t θ x - t' θ x))
    (a : p ≤ b + (q - 2*ΛG)) :
    Echo d e t' p R := by
  intro θ x hx
  have k := (price_applyDiv (e' θ x hx) (g.bundle_price s he hr θ hx)).mono a
  rw [map_sub, LinearMap.sub_apply] at k
  rw [← sub_sub_cancel (replay t R θ x) (replay t' R θ x)]
  exact (h θ x hx).sub k

theorem replay_desk (u : Rigged d c l)
    (h : Spun d c l p R) (k : Spun d c l q S)
    (θ) (hx : x ∈ d.booth.Ice d.ret) :
    replay (desk R) S θ x = resDiv omega (R.g θ) (S.E θ) x :=
  (resDiv_eq ⟨_,h.g_hol u θ hx⟩ ⟨_,k.E_hol u θ hx⟩).symm

/-! ## Exact identities at an operating point -/

variable [Respond.Theory]

namespace Studio
variable (s : Studio d c l)
include s

theorem bianchi (h : Ordered d c l W) (θ) (hx : x ∈ d.booth.Sea d.ret) :
    replay (desk (d.act c l W)) (d.act c l W) θ x = 0 := by
  rw [replay_desk s.rig (s.act h) (s.act h) θ (sea_subset_ice hx)]
  exact (s.works.reply h).bianchi θ x hx

theorem echo (he : Aperture d e) (h : Ordered d c l W) :
    Echo d e (desk (d.act c l W)) p (d.act c l W) := by
  intro θ x hx; rw [s.bianchi h θ (s.melt he hx)]
  exact .zero

omit [ArcTheory] in
theorem ground_hol (hx : x ∈ d.booth.Ice d.ret) : Hol d.g (disc ΛG x) :=
  ((s.act .zero).g_hol s.rig 0 hx).congr fun _ hy =>
    s.works.zero.g _ _ (disc_inside s.rig.ice hx hy)

theorem proximity (h : Ordered d c l W)
    (j : ∀ θ, ∀ x ∈ d.booth.Ice d.ret, Price p ((d.act c l W).g θ x - d.g x))
    (θ) (hx : x ∈ d.booth.Ice d.ret) :
    Price (p - 2*ΛG) (bundle x ((d.act c l W).g θ) - gJet d x) := by
  have a := (s.act h).g_hol s.rig θ hx
  have b := s.ground_hol hx
  unfold gJet
  rw [← bundle_sub ⟨_,a⟩ ⟨_,b⟩]
  exact bundle_price (by rarith) (a.sub b) fun _ hy => j θ _ (disc_inside s.rig.ice hx hy)

theorem on_sleeve (h : Ordered d c l W)
    (θ) (hx : x ∈ d.booth.Ice d.ret) :
    bundle x ((d.act c l W).g θ) ∈ disc 1000 (gJet d x) :=
  (s.proximity h (s.works.reply h).small.g θ hx).high (by rarith [s.slack])

variable [SpoolTheory] [ElemTheory] [PorchTheory]

theorem desk_sub (h : Ordered d c l W)
    (j : Price p (d.act c l W - d.act c l 0))
    (θ) (hx : x ∈ d.booth.Ice d.ret) :
    Price (p - 2*ΛG - 2000) (desk (d.act c l W) θ x - nominal d θ x) :=
  ((drope_tube s.day).sleeve hx).price_sub (s.on_sleeve h θ hx)
    (s.proximity h (fun θ y hy => by
      rw [← s.works.zero.g θ y hy]
      exact (j.2.1 θ y).1) θ hx)

theorem desk_canvas (θ) (hx : x ∈ d.booth.Ice d.ret) :
    Canvas (d.scale c l) d.tickCost (-1000) (fun W => desk (d.act c l W) θ x) where
  price h := ((drope_tube s.day).sleeve hx).price _ (s.on_sleeve h θ hx)
  arc h hv := ((drope_tube s.day).sleeve hx).hol
    ((s.scroll.listen (mic_g s.rig.ice θ hx)).arc h hv)
    fun _ ht => s.on_sleeve ((d.scale c l).add h ((d.scale c l).smul_zero (High.price ht) hv)) θ hx

/-- Differentiated Bianchi estimates for a wave direction, in a
form displaying the dependence on lower order residual jets.
The desk itself is *frozen* in these tests. -/
theorem feedback (h : Ordered d c l W) (hv : Allowed d c l q v)
    (θ) (hx : x ∈ d.booth.Sea d.ret) :
    let A := d.act c l
    Feedback (-1000) (q - d.tickCost)
      (bundle x ((A W).E θ)) (bundle x ((difZ A W v).E θ))
      (replay (desk (A W)) (difZ A W v) θ x)
      (replay (desk (A W)) (difZ2 A W v v) θ x) :=
  (s.scroll.feedback (applyDiv (E := K)) price_applyDiv
    (s.desk_canvas θ (sea_subset_ice hx)) (mic_E s.rig.ice θ (sea_subset_ice hx))
    (fun _ hy => s.bianchi hy θ hx) h hv : _)

theorem echo_d1 (he : Aperture d e)
    (h : Ordered d c l W) (hv : Allowed d c l q v)
    (small : Quiet d e p (d.act c l W))
    (b : r ≤ p + q - 2*d.tickCost) :
    Echo d e (desk (d.act c l W)) r (difZ (d.act c l) W v) :=
  fun θ _ hx =>
    ((s.feedback h hv θ (s.melt he hx)).first
      (small.bundle_price s he (s.act h) θ hx)).mono (by rarith [s.slack,b])

theorem echo_d2 (he : Aperture d e)
    (h : Ordered d c l W) (hv : Allowed d c l q v)
    (small : Quiet d e p (d.act c l W))
    (small' : Quiet d e (p + q - 3*d.tickCost) (difZ (d.act c l) W v))
    (b : r ≤ p + q + q - 5*d.tickCost) :
    Echo d e (desk (d.act c l W)) r (difZ2 (d.act c l) W v v) :=
  fun θ _ hx =>
    (s.feedback h hv θ (s.melt he hx)).again
      (small.bundle_price s he (s.act h) θ hx)
      (small'.bundle_price s he (s.day.skein_d1 s.hk s.valid.visible h hv) θ hx)
      (by rarith [s.slack,b]) (by rarith [s.slack,b])

end Studio

/-! ## Rescue via the slice estimate -/

theorem Studio.rescue (s : Studio d c l) (he : Aperture d e)
    (h : Ordered d c l W) (k : Spun d c l q R)
    (symm : ∀ θ, ∀ x ∈ d.booth.Ice d.ret, (R.E θ x).IsSymm)
    (slice : Respond.Sliced d (d.booth.Ice d.ret) R.E R.ξ)
    (mean : ∀ x ∈ d.booth.Sea e, Price p (average R.E x))
    (echo : Echo d e (desk (d.act c l W)) p R) :
    Quiet d e (p - d.tickCost) R := by
  have sub : seaM d c e ≤ iceM d c := ⟨s.inside he, fun _ _ => Set.Subset.rfl⟩
  have data : SliceData d c l (d.booth.Sea e) (d.act c l W).g R.E R.ξ p q := {
    base := {
      pat := (s.act h).ice.fst.restrict sub
      symm := fun θ _ hx => (s.works.reply h).symm θ _ (s.inside he hx)
      near := fun θ _ hx => (s.works.reply h).small.g θ _ (s.inside he hx) }
    pat_E := k.ice.snd.fst.restrict sub
    pat_ξ := k.ice.snd.snd.restrict sub
    symm := fun θ _ hx => symm θ _ (s.inside he hx)
    sliced := ⟨fun _ hx => slice.zero _ (s.inside he hx),
      fun i hi θ _ hx => slice.jump i hi θ _ (s.inside he hx)⟩
    mean := mean
    drain := fun θ _ hx => by
      rw [← replay_desk s.rig (s.act h) k θ (s.inside he hx)]
      exact echo θ _ hx }
  exact fun θ x hx => (s.works.slice he data θ x hx).1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Metre
