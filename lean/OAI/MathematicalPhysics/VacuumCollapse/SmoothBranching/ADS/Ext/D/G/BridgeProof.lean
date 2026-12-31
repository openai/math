module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Bank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.QuayBill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.QuayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.TensorTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Pier
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# The annular bridge

Proof of `Bridge` (see `D/G/Bank`).
After the activation and tensor arguments. Cf. ADS `dann` on
transition packets in annular constructions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open Ultra ZoomCalc Geo

open DSL Head Lyre Octave
open scoped Matrix

namespace Wharf

variable [Request] [Design] [Forecast] [Zoom] [E.Size]

namespace Shuttle

/-! ### The wharf clock shuttle

On a single clock block, the sheet algebra of the tensor argument
repackages as an algebra on reels. The change is reindexing; in
particular the focus operation needs no dependence on base clock. -/

variable {m : Menu}

abbrev Pod (m : Menu) := Sheet Unit (Keys m) (Fin 3)

abbrev Address (m : Menu) := KV 3 × Tone m × K4

abbrev Node (m : Menu) := Site (Keys m) (Fin 3)

def valve (z : Node m) : Address m := (z.2.1, z.1 0, z.2.2)

def pack (a : Address m) : Node m := ((fun _ => a.2.1), a.1, a.2.2)

def read (y : Pod m) : Reel m := fun a => y () (pack a)

theorem read_load (f : Reel m) : read (load f) = f := rfl

theorem load_read (y : Pod m) : load (read y) = y := by
  funext b z
  have hv : pack (valve z) = z :=
    Prod.ext (funext fun j => by rw [Subsingleton.elim j 0]; rfl) rfl
  exact congrArg (y b) hv

theorem focus (f : Reel m) (b θ) :
    (stop m).focus (load f) b θ = faceUp f := by
  funext z
  change f (_, (stop m).dialAt _, _) = _
  rw [Stop.dialAt_set]
  rfl

theorem valve_lifts : Lifts (valve (m := m)) :=
  LiftsOn.id.snd.fst.pair ((LiftsOn.id.fst.apply 0).pair LiftsOn.id.snd.snd)

theorem pack_lifts : Lifts (pack (m := m)) :=
  (LiftsOn.pi fun _ => LiftsOn.id.snd.fst).pair (LiftsOn.id.fst.pair LiftsOn.id.snd.snd)

theorem valve_hol {s : Set (Node m)} : Hol valve s :=
  Hol.id.snd.fst.pair ((Hol.id.fst.apply 0).pair Hol.id.snd.snd)

theorem pack_hol {s : Set (Address m)} : Hol pack s :=
  (hol_pi_iff.mpr fun _ => Hol.id.snd.fst).pair (Hol.id.fst.pair Hol.id.snd.snd)

theorem load_good (f : Reel m) : Hull.Good (load f) ↔ Lifts f :=
  ⟨fun h => pack_lifts.post (h ()), fun h _ => valve_lifts.post h⟩

theorem valve_disc {p : ℝ} {z : Node m} :
    Set.MapsTo valve (disc p z) (disc p (valve z)) := by
  intro w hw
  obtain ⟨h, v⟩ := high_prod_iff.mp hw
  obtain ⟨a, b⟩ := high_prod_iff.mp v
  exact high_prod_iff.mpr ⟨a, high_prod_iff.mpr ⟨high_pi_iff.mp h 0, b⟩⟩

theorem pack_disc {p : ℝ} {a : Address m} :
    Set.MapsTo pack (disc p a) (disc p (pack a)) := by
  intro w hw
  obtain ⟨h, v⟩ := high_prod_iff.mp hw
  obtain ⟨a, b⟩ := high_prod_iff.mp v
  exact high_prod_iff.mpr ⟨high_pi_iff.mpr (fun _ => a), high_prod_iff.mpr ⟨h, b⟩⟩

theorem load_uniform (f : Reel m) (p : ℝ) (b) : UniformZ p (load f b) ↔ UniformZ p f :=
  ⟨fun h => ⟨pack_lifts.post h.lifts, fun _ => (h.hol _).comp pack_hol pack_disc⟩,
   fun h => ⟨valve_lifts.post h.lifts, fun _ => (h.hol _).comp valve_hol valve_disc⟩⟩

theorem line (f : Reel m) (b z) :
    (stop m).line (load f) b z = fun θ => faceUp f (θ, z.2) := by
  rw [← focus f b z.1]
  rfl

theorem loop (f : Reel m) :
    (stop m).Loop (load f) ↔ Clock.Periodic (faceUp f) := by
  simp only [Stop.Loop, line]
  exact ⟨fun h x => h () (0, x), fun h _ z => h z.2⟩

theorem coeff (f : Reel m) (k b z) :
    (stop m).coeff (load f) k b z = Clock.mode (faceUp f) k z.2 := by
  rw [Stop.coeff, line]; rfl

theorem stable [HullTheory] {V : Space m} (h : Hull.Stable V) :
    Hull.Stable (fun f : Unit → Reel m => V (load (f ()))) := by
  have norm : Hull.IsNormal (fun f : Unit → Reel m => load (f ())) :=
    Hull.normal_pull (fun _ => ()) (fun _ => valve_lifts)
  refine (Hull.stable_good.comap h norm).congr fun f =>
    and_iff_right_of_imp (fun hf b => ?_)
  exact (load_good _).mp (h.good hf)

theorem mild [Flute] {i : Issue} (g : Wharf i) (f : Reel i.menu) :
    g.console.Mild g.sleeve (load f) ↔ g.Dry f ∧ g.yard.Grows (faceUp f) := by
  constructor
  · intro h
    have hy := h.breeze.grows () 0
    rw [focus] at hy
    exact ⟨⟨(load_uniform ..).mp (h.uniform ()), hy.periodic⟩, hy⟩
  · rintro ⟨hd, hy⟩
    have hu b := (load_uniform _ _ b).mpr hd.uniform
    exact ⟨⟨fun b => (hu b).lifts, fun _ _ => by rw [focus]; exact hy⟩,
      fun b z _ => (hu b).hol z, hu⟩

theorem rest_wave (η : K) (θ : Tone m) :
    waveZ (Console.rest m η) θ = KC.wave (η * whistle θ) := by
  simp [waveZ, Console.rest, pairZ_pi, pairZ_k, Pi.single_apply]
  rfl

/-- The extra-clock wave at an affordable frequency. -/
theorem wave [ElemTheory] {p : ℝ} {η : K} (h : Price (-p) η) :
    UniformZ p (fun a : Address m => waveZ (Console.rest m η) a.2.1) := by
  let j := Console.whistleKey m
  simp_rw [rest_wave]
  refine ⟨((LiftsOn.const η).mul (LiftsOn.id.snd.fst.apply j)).wave, fun a => ?_⟩
  refine (hol_wave (η * a.2.1 j)).comp ((Hol.const η).mul (Hol.id.snd.fst.apply j)) ?_
  intro b hb
  have v : High p (b.2.1 j - a.2.1 j) :=
    high_pi_iff.mp (high_prod_iff.mp (high_prod_iff.mp hb).2).1 j
  change High 0 _
  rw [← mul_sub, ← neg_add_cancel p]
  exact h.mul_high v

theorem coeff_bit (f : Reel m) (k) :
    (stop m).coeff (load f) k =
      Ground.inert (fun _ => Clock.mode (faceUp f) k) :=
  funext fun b => funext fun z => coeff f k b z

theorem coeff_nonzero (f : Reel m) (k) :
    (stop m).coeff (load f) k ≠ 0 ↔ Clock.mode (faceUp f) k ≠ 0 := by
  rw [coeff_bit]
  refine not_congr ⟨fun h => funext fun a => ?_, fun h => ?_⟩
  · exact congrFun (congrFun h ()) (0, a)
  · rw [h]
    rfl

abbrev mapClub (V : Space m) : Reel.Club m := fun f => V (load f)

abbrev fixDesk (p : Reel.Backdrop) : Desk := fun _ => p

theorem block_lift {y z : Reel m} {p k} {a : KC}
    (h : Reel.mode y k = a • (p * Reel.mode z k)) :
    (stop m).coeff (load y) k =
      a • (stop m).coeff ((fixDesk p).inert * load z) k := by
  rw [Console.coeff_mul, coeff_bit, coeff_bit, show Clock.mode _ _ = _ from h]
  rfl

/-- The block criterion is correctly transported from tensor partial
multiplication: absorb the cold multiplier _before_ trying to invert
any mask frequency. -/
theorem works [Flute] [Tensor] [FourierTheory] [IntegrationTheory] [HullTheory]
    [ChirpPair.CloudTheory] {i : Issue} {g : Wharf i} {V : Space i.menu} {η}
    (fr : g.console.Framed)
    (pale : g.console.Pale (stop _) η V)
    (hd : ∀ f, mapClub V f → g.Dry f) :
    g.Works (mapClub V) where
  stable := stable pale.crew.toStable
  dry := hd _
  dx hf j := pale.crew.dx hf j
  cold {p _} hp hf := pale.crew.mul (c := fixDesk p) hp hf
  blocks {f} hl hp ok := by
    apply ((Tensor.ready _ fr).pale pale).multiply pale
      ((load_good _).mpr hl) ((loop _).mpr hp)
    intro k hk hn
    obtain ⟨z, hz, p, hc, h⟩ := ok k hk ((coeff_nonzero _ _).mp hn)
    refine ⟨_, pale.crew.mul (c := fixDesk p) hc hz, ?_⟩
    rcases h with ⟨a, e⟩ | ⟨a, h, n, e⟩
    · exact .inl ⟨a, fun r hr H => block_lift (e r hr H)⟩
    · exact .inr ⟨a, h, n, fun r hr H => block_lift (e r hr H)⟩

def loadM (y : Reel.Frame m) : MFields Unit (Keys m) (Fin 3) :=
  fun _ z => y (valve z)

theorem viewM (y : Reel.Frame m) (b θ a) :
    (stop m).view (loadM y) b θ a = (fun z => y (a, z)) := by
  funext z
  change y (_, (stop m).dialAt _, _) = _
  rw [Stop.dialAt_set]

theorem playM (t) (y : Reel.Frame m) :
    loadM (Reel.play t y) = (stop m).play t (loadM y) := by
  funext b ⟨θ, a, x⟩
  have h := (stop m).view_play t (loadM y) b θ a
  rw [viewM] at h
  have e := congrFun h ((stop m).dialAt θ, x)
  simp only [Stop.view, Stop.set_dialAt] at e
  exact e.symm

theorem play_closure {c : Console m Unit (Fin 3)} {V : Space m} {t}
    (h : ∀ {z}, c.Part (stop m) V z → c.Part (stop m) V ((stop m).play t z)) {y}
    (hy : Reel.Admit (mapClub (c.On (stop m) V)) y) :
    Reel.Admit (mapClub (c.On (stop m) V)) (Reel.play t y) := by
  change c.Part _ _ (loadM _)
  rw [playM]
  exact h hy

/-! ### Twisting -/

def dye (t : Twist) : Dye Unit (Fin 3) where
  phase := fixDesk t.z
  zone := {z | z.2.2 ∈ t.lit}

abbrev dyed (t : Twist) (V : Space m) : Space m := (dye t).twist (stop m) t.η V

def Lit (t : Twist) (f : Reel m) : Prop := ∀ z, f z ≠ 0 → z.2.2 ∈ t.lit

theorem color (t : Twist) :
    (dye t).color (stop m) t.η = load t.paint := by
  funext b z
  rw [Dye.color, rest_wave]
  rfl

theorem admitted_iff (t : Twist) (f : Reel m) :
    (dye t).Admitted (load f) ↔ Lit t f :=
  ⟨fun h z => h () (pack z), fun h _ z => h (valve z)⟩

theorem dyed_iff (t : Twist) (V : Space m) (y : Reel m) :
    mapClub (dyed t V) y ↔ ∃ f, mapClub V f ∧ Lit t f ∧ y = t.paint * f := by
  constructor
  · rintro ⟨z, hz, ha, e⟩
    rw [color] at e
    refine ⟨read z, ?_, (admitted_iff ..).mp ?_, congrArg read e⟩
    · rwa [mapClub, load_read]
    · rwa [load_read]
  · rintro ⟨f, hz, ha, rfl⟩
    refine ⟨load f, hz, (admitted_iff ..).mpr ha, ?_⟩
    rw [color]
    rfl

theorem active_iff {c : Console m Unit (Fin 3)} {y : Reel m} {η}
    (coat : c.Coat (stop _) η (load y)) :
    c.Active (stop _) (load y) ↔ Reel.Loud y := by
  constructor
  · intro h k hk hn hz
    have hl : c.skin.Legal k := (h _ hk ((coeff_nonzero ..).mpr hn)).2
    have := hl.play
    rw [hz, Head.Score.play_zero] at this
    contradiction
  · intro h k hk hn
    refine (coat.modes _ hk hn).2.resolve_left ?_
    intro e
    apply h _ hk ((coeff_nonzero ..).mp hn)
    rw [e, Console.score_rest]

variable [Flute] {i : Issue} {g : Wharf i} {t : Twist}

theorem area : g.console.area ⊆ g.skin.site := by
  rintro x ⟨k, hk, hx⟩
  exact (show g.skin.Legal k from hk.2).site hx

theorem can_dye (r : g.Ready t) : g.console.CanDye t.η (dye t) where
  int := r.int
  band := r.band
  zero h := by simp [dye, (r.trivial h).1, (r.trivial h).2]; rfl
  lifts _ := r.uniform.lifts
  hol _ z := ⟨_, r.uniform.hol z⟩
  unit _ _ := r.unit _ _
  apron _ _ _ hn hx hl := r.apron hn ⟨hl, area hx⟩
  off _ _ _ := r.off
  width _ v x _ := (r.uniform.hol (v, x)).comp ((Hol.const v).pair Hol.id)
    fun _ hy => high_prod_iff.mpr ⟨mem_disc_self, hy⟩
  dx j := by
    obtain ⟨p, hp, d⟩ := r.dx j
    exact ⟨fixDesk p, hp, fun _ _ => d _ _⟩

theorem mate {e} (h : g.Mate e) : g.console.Mate e := by
  have hb := h.band
  rw [Wx.extra, div_eq_mul_inv] at hb
  refine ⟨h.quality, h.installed, hb, hb, Portrait.mono h.portrait
    (fun _ => id) ?_ (fun _ hx => (area hx).1.1) (fun _ _ _ _ => Set.Subset.rfl) le_rfl⟩
  change i.priceTag ≤ g.toll
  ezprice [i.y.pos]

theorem wired [Shell] [Camera] (hg : g.Valid) : g.console.Wired := by
  have h := hg.credible.suite.piece _ hg.usage
  exact ⟨h.nylonC, h.nylonT, h.nylonBuzz⟩

theorem paint_uniform [ElemTheory] (r : g.Ready t) {f}
    (hf : g.Dry f) : UniformZ g.w (t.paint * f) := by
  have wt : g.toll ≤ g.w := by ezprice [i.y.pos]
  have u := r.uniform
  have z : UniformZ g.w (Reel.still (m := i.menu) t.z) := by
    refine ⟨(LiftsOn.id.fst.pair LiftsOn.id.snd.snd).post u.lifts, fun a => ?_⟩
    refine (u.hol (a.1, a.2.2)).comp (Hol.id.fst.pair Hol.id.snd.snd) ?_
    intro b hb
    obtain ⟨hx, hy⟩ := high_prod_iff.mp hb
    exact disc_anti wt (high_prod_iff.mpr ⟨hx, (high_prod_iff.mp hy).2⟩)
  have p : Price (-g.w) t.η := r.band.1.mono (by
    change _ ≤ -(i.y.f * (db i.menu * 1e-2))
    ezprice [i.y.pos])
  have w := wave (m := i.menu) p
  simp_rw [rest_wave] at w
  exact ⟨(w.lifts.mul z.lifts).mul hf.uniform.lifts,
    fun a => ((w.hol a).mul (z.hol a)).mul (hf.uniform.hol a)⟩

theorem blank_ready [Camera] (hg : g.Valid) (fr : g.console.Framed) :
    g.Ready blank where
  int := by simp [blank]
  band := ⟨by simp [blank], fun h => (h rfl).elim⟩
  uniform := ⟨LiftsOn.const _, fun _ => Hol.const _⟩
  trivial _ := ⟨rfl, rfl⟩
  unit _ _ _ := by simp [blank]
  off h := (h trivial).elim
  apron h := (h rfl).elim
  ratio _ := by
    refine ⟨1, fun x _ => ?_⟩
    change star (g.e.xi 0 x) * 1 = 1
    simp [hg.usage.2.2.2]
  dx _ := ⟨0, fr.basis.zero, by simp [blank]⟩

/-! ### Breadth at an active twisted wave

Compare the transition width tolls of ADS dann. We use the raw
(untwisted) yard growth _again_ here: it yields the stronger stripped
width with both tones. This is compatible with the twist, because the
extra spatial carrier cancels up to a phase constant across its site.
-/

section
omit [Flute]

theorem lit_coeff {f : Reel m} (hl : Lit t f) {a x k}
    (hn : Reel.mode f k (a, x) ≠ 0) : x ∈ t.lit := by
  by_contra h
  have hz : (fun θ => f (a, θ, x)) = fun _ => 0 :=
    funext fun θ => Classical.byContradiction fun ne => h (hl _ ne)
  apply hn
  change fourierCoeffZ (fun θ => f (a, θ, x)) k = 0
  rw [hz, fourierCoeffZ_zero]

theorem shift (f : Reel m) (k a x) :
    Reel.mode (t.paint * f) k (a, x) =
      t.z (a, x) * Reel.mode f (k - Console.rest m t.η) (a, x) := by
  let u := fun θ => t.z (a, x) • f (a, θ, x)
  have e : (fun θ => faceUp (t.paint * f) (θ, a, x)) =
      fun θ => waveZ (Console.rest m t.η) θ • u θ := by
    funext θ; rw [rest_wave]
    exact mul_assoc ..
  rw [Reel.mode, Clock.mode, e, fourierCoeffZ_modulate]
  exact fourierCoeffZ_smul _ _ _

theorem score_shift (k : Tone m) (η : K) :
    score (k - Console.rest m η) = score k := by
  change score k - score (Console.rest m η) = _
  rw [Console.score_rest, sub_zero]

theorem cart_rest {η} (h : IntK η) : CartInt (Console.rest m η) := by
  refine cartInt_pi.mpr fun _ => cartInt_k.mpr ?_
  rw [Console.rest, Pi.single_apply]
  split
  · exact h
  · simp

end

theorem width_le (k : Tone i.menu) :
    g.yard.route ≤ g.skin.width (score k) (whistle k) := by
  change i.y.f * (db _ * 2.1) ≤
    if _ then i.y.f * (db i.menu * 2.15) else i.y.f * (db i.menu * 10 ^ 6)
  split <;> ezprice [i.y.pos]

theorem breadth (law : g.yard.Law) (r : g.Ready t)
    {f} (hf : g.yard.Grows (faceUp f))
    (coat : g.console.Coat (stop _) 0 (load f)) (hl : Lit t f)
    (a k) (hk : g.console.Has k) :
    g.skin.breadth (score k) (whistle k)
      (fun x => Reel.mode (t.paint * f) k (a, x)) := by
  let j := k - Console.rest _ t.η
  have ci : CartInt j := hk.1.sub (cart_rest r.int)
  have ne : j ≠ 0 := sub_ne_zero.mpr (hk.ne_rest _)
  have sc : score j = score k := score_shift ..
  have eq x : Reel.mode (t.paint * f) k (a, x) = t.z (a, x) * Reel.mode f j (a, x) :=
    shift ..
  by_cases hz : Reel.mode f j = 0
  · simp_rw [eq, hz, Pi.zero_apply, mul_zero]
    exact Skin.breadth_zero
  obtain ⟨wj, rest | has⟩ := coat.modes _ ci ((coeff_nonzero ..).mpr hz)
  · rw [Console.rest_zero] at rest; contradiction
  have wk : whistle k = t.η := by
    change whistle k - whistle (Console.rest _ t.η) = _ at wj
    rwa [Console.whistle_rest, sub_eq_zero] at wj
  have site x (nx : Reel.mode f j (a, x) ≠ 0) : x ∈ g.skin.site := by
    apply (show g.skin.Legal j from has.2).site
    exact coat.face j has () (0, a, x) (by rw [coeff]; exact nx)
  let song x := g.skin.b.tone (score j) true x * g.skin.b.tone (score j) false x
  obtain ⟨c, ratio⟩ := r.ratio a
  have strip : g.skin.strip (score k) (whistle k)
      (fun x => Reel.mode (t.paint * f) k (a, x)) =
      fun x => c * (star (song x) * Reel.mode f j (a, x)) := by
    funext x
    rw [Skin.strip, ← sc, wk, eq]
    by_cases h : Reel.mode f j (a, x) = 0
    · rw [h]; simp
    rw [← ratio x ⟨lit_coeff hl h, site x h⟩, star_mul]
    change _ * star (song x) * _ = _
    ring
  intro x hx
  have m : x ∈ g.skin.face (score j) (whistle j) := by
    rw [sc, wj]
    exact ⟨hx.1, fun n => (n rfl).elim, hx.2.2⟩
  rw [strip]
  exact (Hol.const c).mul ((law.width_song hf j has a x m).mono
    (disc_anti (width_le k)))

theorem fine (iss : g.skin.Issued)
    {η} {y} (coat : g.console.Coat (stop _) η (load y))
    (ha : g.console.Active (stop _) (load y))
    (hd : g.Dry y) (a)
    (hb : ∀ k, g.console.Has k →
      g.skin.breadth (score k) (whistle k) (fun x => Reel.mode y k (a, x))) :
    g.skin.plan.Fine (fun z => y (a, z)) := by
  refine iss.fine (w := g.w) ?_ (fun x => hd.periodic (a, x)) ?_ hb
  · exact ⟨((LiftsOn.const a).pair LiftsOn.id).post hd.uniform.lifts,
      fun z => (hd.uniform.hol (a, z)).comp ((Hol.const a).pair Hol.id)
        fun _ h => high_prod_iff.mpr ⟨mem_disc_self, h⟩⟩
  · intro k hk x n
    have e : (stop _).coeff (load y) k () (0, a, x) ≠ 0 := by rw [coeff]; exact n
    have has := ha k hk (fun h => e (by rw [h]; rfl))
    exact ⟨has, coat.face k has _ _ e⟩

/-! ### Putting it together -/

variable [Camera] [Bank] {V : Wharf i → Space i.menu}
  [Quay] [Lawn] [Shell] [Tensor] [FourierTheory] [IntegrationTheory]
  [HullTheory] [ChirpPair.CloudTheory] [ArcTheory] [ElemTheory]

theorem twist (hg : g.Valid) (p : g.Paid V) (e : g.Good = mapClub (V g))
    (r : g.Ready t) : g.PaidTwist t := by
  let D := dyed t (V g)
  have a := Tensor.ready (stop _) p.framed
  have b : g.console.Blue (stop _) t.η D := a.dye_blue (can_dye r) p.blue
  have d := a.pale b.toPale
  have wi := wired hg
  have full := a.full wi b
  have pa : g.Paints t = mapClub D := by
    funext y
    rw [Paints, e]
    exact propext (dyed_iff ..).symm
  have pl : g.Plays t = mapClub (g.console.On (stop _) D) := by
    funext y
    rw [Plays, pa]
    exact propext ⟨fun h => ⟨h.1, (active_iff (b.coat h.1)).mpr h.2⟩,
      fun h => ⟨h.1, (active_iff (b.coat h.1)).mp h.2⟩⟩
  have dry (y) (hy : mapClub D y) : g.Dry y := by
    refine ⟨?_, (loop _).mp (b.coat hy).loop⟩
    obtain ⟨_, hf, _, rfl⟩ := (dyed_iff ..).mp hy
    exact paint_uniform r ((mild ..).mp (p.mild hf)).1
  constructor
  · rw [pa]; exact works p.framed b.toPale dry
  · rw [pl]; exact works p.framed b.toPale.on (fun _ h => dry _ h.1)
  · rw [pl]
    intro y hy v
    refine fine p.framed.issued (b.coat hy.1) hy.2 (dry _ hy.1) v ?_
    obtain ⟨_, hf, hl, rfl⟩ := (dyed_iff ..).mp hy.1
    exact breadth hg.scene.proper.law r ((mild ..).mp (p.mild hf)).2 (p.blue.coat hf) hl v
  · rw [pl]
    intro y e r hy he hr
    exact d.pulse (mate he) (op := e.apply r) (y := load y) ⟨r, hr, rfl⟩ hy
  · rw [pl]
    intro y e r hy he hr lo
    exact congrArg read (d.pulse_long (mate he) (y := load y) hr lo hy)
  · rw [pl]; exact fun h => play_closure (d.buzz wi) h
  · rw [pl]; exact fun h => play_closure full.C h
  · rw [pl]; exact fun h => play_closure full.T h

theorem certified (hg : g.Valid) (p : g.Paid V)
    (e : ∀ h : Wharf i, h.Good = mapClub (V h)) :
    g.Certified where
  toWorks := by
    rw [e]
    exact works p.framed p.blue.toPale (fun _ h => ((mild ..).mp (p.mild h)).1)
  grows := by rw [e]; exact fun h => ((mild ..).mp (p.mild h)).2
  raw := by rw [e]; exact fun s _ d gr => p.raw s ((mild ..).mpr ⟨d, gr⟩)
  one := by rw [e]; exact p.coeffs.one
  mul := by rw [e]; exact fun h k => p.coeffs.mul h k
  still := by rw [e]; exact fun {q} => p.inert (fixDesk q)
  mean := by
    rw [e]
    intro f h
    apply (p.inert (fixDesk _)).mp
    have m := p.mean (f := load f) h
    rw [Stop.mean, coeff_bit] at m
    exact m
  mono hv ht ht' inc := by rw [e, e]; exact fun h => p.mono hv ht ht' inc h
  blank := blank_ready hg p.framed
  twist := twist hg p (e _)
  marker s _ _ hs := by
    rw [e]
    exact ⟨fun j k => (p.marker s hs j k).1, fun j k => (p.marker s hs k j).2⟩

end Shuttle
end Wharf

variable [Request] [Design] [Forecast] [E.Size] [Flute] [Camera] [Bill]

@[instance_reducible, expose] public def makeBank : Bank where
  good {_inst} {i} g f := (Bill.spaces i).choose g (Wharf.load f)

public theorem makeBridge [Quay] [Lawn] [Shell] [Tensor] [FourierTheory] [IntegrationTheory]
    [HullTheory] [ChirpPair.CloudTheory] [ArcTheory] [ElemTheory] :
    @Bridge _ _ _ _ _ _ makeBank := by
  let := makeBank
  constructor
  intro inst i g hg
  exact Wharf.Shuttle.certified hg ((Bill.spaces i).choose_spec g hg) (fun _ => rfl)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.makeBank SmoothBranching.ADS.Ext.D.G.makeBridge

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
