module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ.Stage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BYearPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.Calculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Equivariance

/-!
# Sharp captures, motions and assembly

Here we give the GigTheory provider.

The fields we read off after hard and mask sit in the thermal grammar:
the layer of tile harmonics over tone. For optics we use the tint
of that grammar (with membership only required on the zone). Thus,
besides ordinary widths, we can transfer the pose arc test and the
charge law.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
namespace Gig

open ZoomCalc DSL Lucid Set

variable [Zoom]

/-! ## A two-point transfer rule for the tint -/

section
variable {α : Type} [Finite α] {ι : α → Type} [∀ i, Finite (ι i)]
  {β ρ : Type} [Finite ρ] {A : Ether β ρ} {P : Sheet β ι ρ → Prop}
  {b : Panel β ρ} {θ η : Clocks ι} {z : K4 × K4} [HullTheory]
open Hull

-- Same two-point strategy as in Credit.Rates.

private theorem weave_pair {H} (h : weave A P H) (k : KC)
    (hp : ∀ Y, P Y → Y.slice b (θ, z.1) = k * Y.slice b (η, z.1)) :
    H.slice b (θ,z) = k * H.slice b (η,z) := by
  let site (c) (H : Vista β ι ρ) : Unit → K → KC := fun _ _ => H.slice b (c,z)
  have n (c) : IsNormal (site c) :=
    normal_pull (fun _ => b.1) (fun _ => LiftsOn.const (c,b.2,z))
  have g : Good (fun _ : Unit => fun _ : K => k) := fun _ => .const _
  refine congrFun (congrFun (Hull.elim h
    (stable_good.comap_eq (n θ) ((n η).then (normal_mul g)))
    (fun _ ha hg => ⟨hg,funext fun _ => funext fun _ => ?_⟩)).2 ()) 0
  obtain ⟨c,Y,-,hY,rfl⟩ := ha
  change c.slice b z * Y.slice b (θ,z.1) = _
  rw [hp Y hY, mul_left_comm]; rfl

theorem tint_pair {Ω F} (h : tint A P Ω F) (hz : z ∈ Ω b) (k : KC)
    (hp : ∀ Y, P Y → Y.slice b (θ, z.1) = k * Y.slice b (η, z.1)) :
    F b (θ,z) = k * F b (η,z) := by
  obtain ⟨q,hq⟩ := exists_price k
  apply eq_of_price
  intro p
  obtain ⟨H,hH,hf⟩ := h.approx (max p (p-q))
  have a := hf b (θ,z) hz
  have c := (hf b (η,z) hz).mono (le_max_right ..)
  rw [Pi.sub_apply, weave_pair hH k hp] at a
  apply (a.mono (le_max_left ..)).sub_trans
  rw [← mul_sub, ← neg_sub]
  simpa only [add_sub_cancel] using! hq.mul c.neg

end

open Pen Credit Crown

variable [Request] [Design] [Forecast]

variable {e : Venue} (g : Gig e)

/-! ## Charges of the degrees -/

theorem charge_d (neg) : e.charge (g.d neg) = g.charge neg := by
  rw [d, Parcel.degree, charge, ← Addr.batchRate]
  rcases g.a.batch with ⟨_|_,b⟩
  · rw [billHead, txnHead, Parcel.charge_add, Parcel.charge_basis]
    rw [show e.charge (∑ i, MI.basis (.now g.cell (.wave b i neg))) = 0 from ?_,
      zero_add]
    · rfl
    · exact Finset.sum_induction _ (fun n => e.charge n = 0)
         (fun _ _ hx hy => by rw [Parcel.charge_add, hx, hy, zero_add])
        (Parcel.charge_zero _) (fun _ _ => by rw [Parcel.charge_basis]; rfl)
  · rw [billHead, soloHead, Parcel.charge_add, Parcel.charge_add]
    simp only [Parcel.charge_basis]
    change (0 : Rate e.y) + 0 + _ = _
    rw [zero_add, zero_add]
    rfl

theorem charge_twin : e.charge g.twin = 0 := by
  rw [twin, Parcel.charge_add, charge_d, charge_d]
  unfold charge Addr.rate
  split
  · rw [← Tuning.mark_add, show Credit.sign false + Credit.sign true = 0 from rfl, Tuning.mark_zero]
  · exact zero_add _

theorem charge_hot (h : g.hot) (neg) :
    e.charge (g.d neg) = Tuning.mark g.slot (Tone.polarity neg) := by
  rw [charge_d, charge, Addr.rate, ite_eq_left h]
  cases neg <;> rfl

/-! ## Reporting at the tone and tile shifts -/

abbrev collect {X Y : Type} (F : Parcel.Case → Clocks g.tune.key × X → Y) :
    Report (X → Y) :=
  fun v θ t x => F (Parcel.point v) (g.atClocks θ t,x)

section
variable {k : ℝ}

theorem at_other (θ : Dials) (t : Clock Tone.Tick) {i}
    (a : i ≠ g.tile) (b : i ≠ g.tone) : g.atClocks θ t i = 0 := by
  unfold atClocks
  erw [Function.update_of_ne a, Function.update_of_ne b]
  rfl

theorem at_high {θ θ' : Dials} {t t' : Clock Tone.Tick}
    (h : High k (θ-θ')) (u : High k (t-t')) :
    High k (g.atClocks θ t - g.atClocks θ' t') := by
  refine high_pi_iff.mpr fun i => ?_
  rw [Pi.sub_apply]
  by_cases a : i = g.tile
  · subst i; erw [at_tile, at_tile]; exact u
  by_cases b : i = g.tone
  · subst i; erw [at_tone, at_tone]; exact h
  rw [at_other _ _ _ a b, at_other _ _ _ a b, sub_self]
  exact .zero

theorem at_uniform {X R : Type} [Arcs X] [Reps X R] [Sub X] [Prices X]
    {θ : X → Dials} {t : X → Clock Tone.Tick}
    (h : UniformZ k θ) (u : UniformZ k t) :
    UniformZ k (fun x => g.atClocks (θ x) (t x)) := by
  refine UniformZ.pi fun i => ?_
  by_cases a : i = g.tile
  · subst i; simpa only [at_tile] using! u
  by_cases b : i = g.tone
  · subst i; erw [funext fun x => g.at_tone (θ x) (t x)]; exact h
  erw [funext fun x => g.at_other (θ x) (t x) a b]
  exact .const _

variable {X R : Type} [Arcs X] [Reps X R] [Sub X] [Prices X]

def wire : K × Dials × Clock Tone.Tick × X → Clocks g.tune.key × (Unit → K) × X :=
  fun (v,θ,t,x) => (g.atClocks θ t, fun _ => v, x)

theorem wire_uniform : UniformZ k (g.wire (X := X)) :=
  (g.at_uniform (.fst (.snd .id)) (.fst (.snd (.snd .id)))).pair
    ((UniformZ.pi fun _ => UniformZ.id.fst).pair (.snd (.snd (.snd .id))))

omit [Reps X R] [Arcs X] in
theorem wire_high {z z' : K × Dials × Clock Tone.Tick × X}
    (h : High k (z-z')) : High k (g.wire z - g.wire z') :=
  (g.at_high h.snd.fst h.snd.snd.fst).pair
    (High.pair (high_pi_iff.mpr fun _ => h.fst) h.snd.snd.snd)

end

variable {g} {l : Lease} {w : ℝ} {f : Item e.y}

abbrev film (g : Gig e) (l : Lease) := e.film g.board l

abbrev tuned (e : Venue) (v : K) (x : K4) (X : Dials) :=
  X - (e.tone v).shift x

theorem total (g : Gig e) (l v x X t) :
    (g.film l).total (g.atClocks (tuned e v x X) t,fun _ => v,x) = X := by
  unfold Tuning.Film.total
  dsimp only
  erw [g.at_tone]
  exact sub_add_cancel ..

/-! ## Probe in pose coordinates

Extend outside delta using the hit and dial expressions.
-/

theorem Probe.test {v X t x} (h : g.Probe l v X t x) (hl : l.Good e.y e.j)
    (Y : DSL.Site g.tune.key Unit → KC)
    (hy : ∀ {i γ z a}, (g.film l).Pose g.leaf.seat (g.board.family g.leaf) i
        (l.width e.y) (l.higher e.y) (4 * e.toll.charge) γ z a → Arc (Y ∘ γ)) :
    Arc (fun s => Y (g.wire (v s, tuned e (v s) (x s) (X s), t s, x s))) := by
  obtain ⟨i,z,a,hz,ha,ez,ea,hw⟩ := h.pose
  let wing s := (e.stave g.cell (v s)).wing i
  let x' s := (wing s).hit (z s) (a s)
  let t' s : Clock Tone.Tick :=
    fun _ => Wing.sign i * (z s - (wing s).theta (a s).1)
  let γ s := g.wire (v s, tuned e (v s) (x' s) (X s), t' s, x' s)
  have ex : EqOn x x' delta := fun s hd => (hw s hd).2.1
  have et : EqOn t t' delta := fun s hd => funext fun j => by
    rw [show j = 0 from Subsingleton.elim ..]
    exact (hw s hd).2.2
  have total : (g.film l).total ∘ γ = X := funext fun _ => g.total ..
  refine (hy (γ := γ) (i := i) (z := z) (a := a) ?_).congr ?_
  · exact {
      pos := Arc.pair (fun _ => h.v_arc) (h.x_arc.congr ex)
      fee := by
        have le : l.width e.y ≤ l.S + tip e.y := by
          unfold Lease.width tip Credit.tiny; yearprice []
        intro s hd
        have hx : x' s ∈ disc (l.S + tip e.y) (x' 0) := by
          rw [← ex hd, ← ex zero_mem_delta]
          exact h.x_small hd
        exact disc_anti le (High.pair (high_pi_iff.mpr fun _ => h.v_small hd) hx)
      tone := total.symm ▸ h.X_arc
      tone_fee := by
        change ∀ s ∈ delta, ((g.film l).total ∘ γ) s ∈ disc _ (((g.film l).total ∘ γ) 0)
        rw [total]; exact fun _ hd => h.X_small hd
      pose := ha
      offset := hz
      pose_fee _ hd := disc_anti (by
        change 4 * e.y.charge ≤ l.S / 2
        yearprice [hl.S_lo]) (ea hd)
      offset_fee _ hd := disc_anti (by unfold Lease.higher tip; yearprice []) (ez hd)
      bright s hd := (hw s hd).1
      hit _ := rfl
      tile _ := g.at_tile ..
    }
  · intro s hd; dsimp only; rw [ex hd, et hd]; rfl

theorem entry_pos (e : Venue) : 0 < e.angularEntry := e.y.width_pos ..

theorem entry_width (e : Venue) : e.angularEntry ≤ width e.y := by
  unfold Venue.angularEntry width; yearprice []

variable [Press] [Chief]

namespace Stage
variable (s : g.Stage l w f)

/-! ## Sheet transfer at the mask cut -/

def heated (n : e.Index) (Y : Sheet ℕ g.tune.key Unit) : Prop :=
  s.G₀ n Y ∧ ∀ b, Clocks.Free g.cut (Y b)

/-- Sheet class at the later tone cut. -/
abbrev mood := (g.agent l).board.read s.t.pre

abbrev plan := (g.agent l).setup s.u.book g.leaf
abbrev scene := (rig g l).scene s.plan
abbrev heat (n) := (rig g l).width s.plan (g.agent l).board n

namespace Live
variable {s} (h : s.Live)
include h

theorem bonus :
    (rig g l).Bonus s.plan (g.agent l).board (s.G ∅) s.t.pre := by
  rw [← Troupe.pre_eq h.permit.built.toInstalled, ← e.trial_last g.cell]
  exact h.toReady.bonus

theorem thermal {n} (hn : n ∈ s.D) {Y} (hy : s.heated n Y) :
    s.scene.thermal g.leaf.seat (s.heat n) (s.mood n) Y :=
  (h.bonus.thermal hn).mpr ⟨hy.1, g.tile_third.symm ▸ hy.2⟩

theorem frame {n} (hn : n ∈ s.D) :
    s.scene.Frame g.leaf.seat (g.key.w 0) (s.heat n) (s.mood n) :=
  h.bonus.frame hn

theorem warm : g.board.Warm e l g.leaf s.G₀ := by
  have a := h.permit.warm g.leaf (e.trial_last g.cell)
  rw [pre g] at a
  exact a

theorem sheet_song {n} (hn : n ∈ s.D) {Y} (hy : s.heated n Y) (v t x) :
    sings e l (e.charge n) v x (fun X => g.collect Y.slice v (tuned e v x X) t x) :=
  h.warm.song hn hy.1 (g.tile_third.symm ▸ hy.2) 0 (fun _ => v,x)
    (fun X => g.atClocks (tuned e v x X) t)
    (fun _ _ => (g.at_tile ..).trans (g.at_tile ..).symm)
    (fun _ => g.total ..)

theorem sheet_arc {n} (hn : n ∈ s.D) {Y} (hy : s.heated n Y)
    {v X t x} (hp : g.Probe l v X t x) :
    Arc (fun r => g.collect Y.slice (v r) (tuned e (v r) (x r) (X r)) (t r) (x r)) :=
  hp.test h.lease (Y 0) (fun ha => h.warm.pose hn hy.1 (g.tile_third.symm ▸ hy.2) ha 0)

theorem sheet_tile {n} (hn : n ∈ s.D) {Y} (hy : s.heated n Y) (v θ x) :
    PeriodicZ fun t => g.collect Y.slice v θ t x :=
  ((h.frame hn).wrap (h.thermal hn hy)).cyclic 0
    (Function.update (0 : Clocks g.tune.key) g.tone θ,fun _ => v,x)

theorem sheet_skip {n} (hn : n ∈ s.D) {Y} (hy : s.heated n Y)
    (ht : g.gear.tiled = false) (v θ t x) :
    g.collect Y.slice v θ t x = g.collect Y.slice v θ 0 x :=
  let a := ((h.frame hn).wrap (h.thermal hn hy)).skip ht 0
  (a (Function.update 0 g.tone θ) t (fun _ => v,x)).trans (a _ 0 _).symm

theorem sheet_tone [HullTheory] {n} (hn : n ∈ s.D) {Y} (hy : s.heated n Y) (v t x) :
    PeriodicZ fun θ => g.collect Y.slice v θ t x := by
  intro θ r hr
  let z : (Unit → K) × K4 := (fun _ => v,x)
  refine (Tuning.Film.thermal_pair (h.thermal hn hy) 0 z 1
    ((g.at_tile (θ+r) t).trans (g.at_tile θ t).symm) (fun C hC => ?_)).trans (one_mul _)
  have m : (g.film l).Mood n _ C := hC
  rw [one_mul, m.pair, m.pair]
  erw [g.at_tone, g.at_tone]
  rw [add_right_comm]
  exact (m.play 0 z).per _ r hr

theorem uniform {n} (hn : n ∈ s.D) {Y} (hy : s.G₀ n Y) (b) :
    UniformZ (width e.y) (Y b) :=
  wider (h.base.vigil.uniform hn hy b) (by
    change e.y.x * c 154 ≤ e.y.x * c 155.5; yearprice [])

theorem sheet_uniform {n} (hn : n ∈ s.D) {Y} (hy : s.G₀ n Y) :
    UniformZ (width e.y) (g.collect Y.slice).joint :=
  (h.uniform hn hy 0).comp g.wire_uniform (fun _ _ he => g.wire_high he)

end Live

namespace Live
variable {s} (h : s.Live)
include h

theorem cloth [HullTheory] {n} (hn : n ∈ s.D) {F : Parcel.Case → GM g.tune.key}
    {p} (hf : Logic.OK s.G₀.sliced n F)
    (hc : ∀ b, Clocks.Free g.cut (F b))
    (hp : ∀ b z, Price p (F b z)) :
    g.Cloth l (e.charge n) p (g.collect F) := by
  have y (i j) : s.heated n (Sheet.gather fun b z => F b z i j) :=
    ⟨hf i j, fun b a ha θ t z =>
      congrArg (fun m => m i j) (hc (b,z.1) a ha θ t z.2)⟩
  exact {
    uniform := UniformZ.matrix fun i j => h.sheet_uniform hn (y i j).1
    pay := fun _ _ _ _ => hp _ _
    tone := by
      intro v t θ r hr
      funext x; ext i j : 1
      exact h.sheet_tone hn (y i j) v t x θ r hr
    tile := by
      intro v θ t r hr
      funext x; ext i j : 1
      exact h.sheet_tile hn (y i j) v θ x t r hr
    untiled := by
      intro ht v θ t
      funext x; ext i j : 1
      exact h.sheet_skip hn (y i j) ht v θ t x
    song := fun v t x i j => h.sheet_song hn (y i j) v t x
    arc := fun hq i j => h.sheet_arc hn (y i j) hq
  }

theorem vac [Score.Theory] [Score.PriceTheory] [RawTheory] [HullTheory] (neg) :
    g.Cloth l (g.charge neg) (g.value w - fee e.y) (g.Vac f neg) := by
  have e : g.Vac f neg = g.collect (s.react g.cut (g.d neg)) :=
    funext fun v => funext fun _ => funext fun _ => (h.toStarring.shows v).vac ..
  rw [e, ← g.charge_d]
  have r := h.single_rating neg
  exact h.cloth r.mem (h.react_OK (isLowerSet_Iic _) r.mem r.nonzero)
    (fun b => (h.runs b).reaction_free r.mem r.nonzero _)
    (fun b => (r.cost b).reaction (isLowerSet_Iic _))

end Live

/-! ## Optical transfer -/

abbrev dyed (P) := tint (ι := g.tune.key) s.hall.H.ether P s.hall.H.Ω

namespace Live
variable {s} (h : s.Live)
include h

/-- Transfer an arc (possibly modulated) on the zone.
The clock shifts themselves need not form an arc. -/
theorem path [ScopeTheory] {P F} (hf : s.dyed P F) (j : ℕ)
    {B : K → Screen Unit} (θ : K → Clocks g.tune.key) (m : K → KC)
    {b z} (hz : z ∈ zone)
    (hB : Arc B)
    (hm : MapsTo B delta (disc e.angularEntry (b,z)))
    (hp : ∀ Y, P Y → Arc (fun t => m t * Y j (θ t,(B t).1,(B t).2.1))) :
    Arc (fun t => m t * F (j,(B t).1) (θ t,(B t).2)) :=
  tint.arc_mul (u := fun t => (θ t,B t)) (m := m) (b := j) hf
    (fun _ hd => wide_zone (entry_pos e).le _ hz (High.snd (hm hd)))
    (fun c hc => h.permit.built.licensed.aperture.bandwidth.broad c hc (j,b) _ hz hB hm) hp

theorem arc [ScopeTheory] {P F} (hf : s.dyed P F) (j : ℕ)
    {B : K → Screen Unit} (θ : K → Clocks g.tune.key)
    {b z} (hz : z ∈ zone) (hB : Arc B)
    (hm : MapsTo B delta (disc e.angularEntry (b,z)))
    (hp : ∀ Y, P Y → Arc (fun t => Y j (θ t,(B t).1,(B t).2.1))) :
    Arc (fun t => F (j,(B t).1) (θ t,(B t).2)) := by
  simpa only [one_mul] using h.path hf j θ (fun _ => 1) hz hB hm
    (fun Y hY => by simpa only [one_mul] using hp Y hY)

variable [LucidTheory]

theorem well [ScopeTheory] {n F} (hn : n ∈ s.D) (hf : s.optics.G n F) :
    Avg.Well (width e.y) (univ ×ˢ univ ×ˢ univ ×ˢ zone) (g.collect F).joint := by
  change Avg.Well _ _ ((Vista.gather F 0) ∘ g.wire)
  refine ⟨(tint.lifts hf 0).comp ((g.wire_uniform (k := width e.y)).lifts.mono
    (subset_univ _)) (fun _ hz => hz.2.2.2), ?_⟩
  intro z hz γ ha hm
  have hu := (g.wire_uniform.hol z) ha hm
  refine h.arc hf 0 (fun t => (g.wire (γ t)).1)
    (B := fun t => (g.wire (γ t)).2) (b := (g.wire z).2.1) hz.2.2.2 hu.snd
    (fun _ hd => disc_anti (entry_width e) (g.wire_high (hm hd)).snd) ?_
  intro Y hY
  exact ((h.uniform hn hY 0).hol ((g.wire z).1,(g.wire z).2.1,(g.wire z).2.2.1))
    (hu.fst.pair (hu.snd.fst.pair hu.snd.snd.fst))
    (fun _ hd => let a := g.wire_high (hm hd); a.fst.pair (a.snd.fst.pair a.snd.snd.fst))

theorem dyed_cut [Score.Theory] {n F} (hn : n ∈ s.D) (hf : s.optics.G n F)
    (hc : ∀ b, Clocks.Free g.cut (F b)) :
    s.dyed (s.heated n) F := by
  rw [← funext fun b => (hc b).before_eq]
  exact Lucid.before hf fun _ hy =>
    ⟨h.sheet_before (isLowerSet_Iic _) hn hy, fun _ => Clocks.free_before _ _⟩

variable [ScopeTheory] [HullTheory] [Score.Theory]

theorem silk {n p F} (hf : s.Satin n p F)
    (hc : ∀ b, Clocks.Free g.cut (F b)) :
    g.Silk l (e.charge n) p (g.collect F) := by
  have dy := h.dyed_cut hf.mem hf.tint hc
  refine {
    well := h.well hf.mem hf.tint
    pay := fun _ _ _ _ hz => hf.paid _ _ hz
    tone := fun v t z hz θ r hr =>
      tint.eqAt dy hz hz (fun _ _ => rfl) fun _ hy => h.sheet_tone hf.mem hy v t z.1 θ r hr
    tile := fun v θ z hz t r hr =>
      tint.eqAt dy hz hz (fun _ _ => rfl) fun _ hy => h.sheet_tile hf.mem hy v θ z.1 t r hr
    untiled := fun ht v θ t z hz =>
      tint.eqAt dy hz hz (fun _ _ => rfl) fun _ hy => h.sheet_skip hf.mem hy ht v θ t z.1
    song := fun v t z hz => Tuning.Song.transfer h.ok.badge.good.disjoint fun _ _ k hk =>
      tint_pair dy hz k (fun _ hy => hk _ (h.sheet_song hf.mem hy v t z.1))
    arc := ?_
  }
  intro v X t x p hp ha hz hm
  let B : K → Screen Unit := fun r => (fun _ => v r,x r,p r)
  refine h.arc dy 0 (B := B) (fun r => g.atClocks (tuned e (v r) (x r) (X r)) (t r))
    (b := (B 0).1) (show (B 0).2 ∈ zone from hz)
    (Arc.pair (fun _ => hp.v_arc) (hp.x_arc.pair ha)) ?_
    (fun _ hy => h.sheet_arc hf.mem hy hp)
  have le : e.angularEntry ≤ l.S + tip e.y := by
    unfold Venue.angularEntry tip
    yearprice [h.lease.S_lo]
  exact fun _ hd => High.pair (high_pi_iff.mpr fun _ => disc_anti le (hp.v_small hd))
    (High.pair (disc_anti le (hp.x_small hd)) (hm hd))

end Live

namespace Live
variable {s} (h : s.Live)
include h

theorem trail_free {u} (hu : IsLowerSet u) (n b) : Clocks.Free u (s.trail u n b) := by
  let a := s.atCase b
  intro c hc θ t z
  let D := VM.dqLinear a.ink.lead z
  let G := a.score.ham a.ink u n
  let F := Clocks.before u (a.score.fabric a.ink n)
  change G (_,z) - D (F (_,z.1)) = G (_,z) - D (F (_,z.1))
  have g : Clocks.Free u G := (h.runs b).stable.ham_free _ hu n
  have f : Clocks.Free u F := Clocks.free_before _ _
  rw [g c hc, f c hc]

variable [RawTheory] [Score.Theory] [Score.PriceTheory]
  [LucidTheory] [HullTheory] [ScopeTheory]

theorem w_silk (neg) :
    g.Silk l (g.charge neg) (g.value w - fee e.y) (g.W f neg) := by
  have e : g.W f neg = g.collect (s.trail g.cut (g.d neg)) :=
    funext fun v => funext fun _ => funext fun _ => (h.toStarring.shows v).w ..
  rw [e, ← g.charge_d]
  exact h.silk (h.trail (isLowerSet_Iic _) (h.single_rating neg))
    (h.trail_free (isLowerSet_Iic _) _)

theorem z_silk (hot : g.hot) :
    g.Silk l 0 (2 * g.value w - fee e.y) (g.Z f) := by
  have e : g.Z f = g.collect (s.trail g.cut g.twin) :=
    funext fun v => funext fun _ => funext fun _ => (h.toStarring.shows v).z ..
  rw [e, ← g.charge_twin]
  exact h.silk (h.trail (isLowerSet_Iic _) (h.twin_rating hot))
    (h.trail_free (isLowerSet_Iic _) _)

theorem v_silk (neg) :
    g.Silk l (g.charge neg) (g.value w - fee e.y) (g.V f neg) := by
  have e : g.V f neg = g.collect (fun b => Clocks.before g.cut (s.gain g.hard (g.d neg) b)) := by
    funext v θ t
    rw [(h.toStarring.shows v).bright]
    unfold collect
    rw [← g.tile_third, ← g.starlet_bill v]
    rfl
  rw [e, ← g.charge_d]
  exact h.silk (h.before (isLowerSet_Iic _) (h.gain (h.single_rating neg) _))
    (fun _ => Clocks.free_before _ _)

theorem bare_silk (neg) :
    g.Silk l (g.charge neg) (g.value w - fee e.y) (g.Bare f neg) := by
  have e : g.Bare f neg = g.collect (fun b => Clocks.before g.cut (s.trail ∅ (g.d neg) b)) := by
    funext v θ t
    rw [(h.toStarring.shows v).bare]
    unfold collect
    rw [← g.tile_third, ← g.starlet_bill v]
    rfl
  rw [e, ← g.charge_d]
  exact h.silk (h.before (isLowerSet_Iic _) (h.trail₀ (h.single_rating neg)))
    (fun _ => Clocks.free_before _ _)

end Live

/-! ## Tremor regularity -/

open Tone (Tick)

abbrev asTile (F : Report OH) (v : K) :=
  fun z : Credit.Dials × Clock Tick × (K4 × K4) => F v z.1 z.2.1 z.2.2

abbrev asTone (F : Report OH) (v : K) :=
  fun z : Credit.Dials × (K4 × K4) => F v z.1 0 z.2

namespace Live
variable {s} (h : s.Live)
include h

theorem tileW (v neg) :
    (g.tremor f v).tileW neg = asTile (g.collect (s.ham g.cut (g.d neg))) v := by
  have a := h.toStarring.shows v
  funext z
  change _ = (s.session v).ham _ _ _
  rw [VM.Session.ham, a.score, a.ink]; rfl

theorem tileG (v neg) :
    (g.tremor f v).tileG neg = asTile (g.collect (s.gen g.tile 0 (g.d neg))) v := by
  have a := h.toStarring.shows v
  funext z
  change _ = (s.session v).gen _ _ _ _
  rw [VM.Session.gen, a.score, a.ink]; rfl

theorem toneG (v neg) :
    (g.tremor f v).toneG neg = asTone (g.collect (s.gen g.tone 0 (g.d neg))) v := by
  have a := h.toStarring.shows v
  funext z
  change _ = (s.session v).gen _ _ _ _
  rw [VM.Session.gen, a.score, a.ink]; rfl

variable [LucidTheory] [ScopeTheory]

theorem tile_budget {n p F} (hf : s.Satin n p F) (v) :
    Tone.Budget (width e.y) p (univ ×ˢ Avg.over zone) (asTile (g.collect F) v) where
  well := by
    have a := h.well hf.mem hf.tint
    change Avg.Well _ _ (fun z => (g.collect F).joint (v,z))
    exact ⟨a.lifts.comp (.pair (.const v) .id) (fun _ hz => ⟨trivial,trivial,trivial,hz.2⟩),
      fun z hz => (a.hol (v,z) ⟨trivial,trivial,trivial,hz.2⟩).comp (.pair (.const v) .id)
        (fun _ he => High.pair mem_disc_self he)⟩
  price _ hz := hf.paid _ _ hz.2

theorem tone_budget {n p F} (hf : s.Satin n p F) (v) :
    Tone.Budget (width e.y) p (Avg.over zone) (asTone (g.collect F) v) where
  well := by
    have a := (h.tile_budget hf v).well
    change Avg.Well _ _ (fun z : Credit.Dials × (K4 × K4) => asTile (g.collect F) v (z.1,0,z.2))
    exact ⟨a.lifts.comp (.pair (.fst .id) (.pair (.const 0) (.snd .id))) (fun _ hz => ⟨trivial,hz⟩),
      fun z hz => (a.hol (z.1,0,z.2) ⟨trivial,hz⟩).comp
        (.pair (.fst .id) (.pair (.const 0) (.snd .id)))
        (fun _ he => (High.fst he).pair (High.pair mem_disc_self (High.snd he)))⟩
  price _ hz := hf.paid _ _ hz

theorem regular [Score.Theory] [ArcTheory] [Avg.SolverTheory] [Score.PriceTheory]
    (hot : g.hot) (v) :
    (g.tremor f v).Regular (width e.y) (g.value w - fee e.y) zone where
  mean := (h.toStarring.shows v).mean hot
  tileW neg := by
    rw [h.tileW]; exact h.tile_budget (h.ham (isLowerSet_Iic _) (h.single_rating neg)) v
  tileG neg := by
    rw [h.tileG]; exact h.tile_budget (h.gen (h.single_rating neg) _ _) v
  toneG neg := by
    rw [h.toneG]; exact h.tone_budget (h.gen (h.single_rating neg) _ _) v

end Live

/-! ## The tone axis

The envelope at the tone generator automatically lies in the mood
for the relevant ticket, so unwinding applies. The active device
near the nominal cone gives the equation there.
-/

namespace Live

variable {s} (h : s.Live)
include h

theorem tone_cut (v θ) :
    ((s.session v).pilot g.tone θ).device.χ = (e.pilot v).device.χ := by
  change ((s.hall.L _).pilot (Parcel.point v) θ).device.χ = _
  rw [h.toReady.tone]

open Filter

omit [Press] [Chief] h in
theorem tone_room (e : Venue) : e.angularEntry ≤ Tone.room e.y e.j :=
  e.y.width_mono _ (by decide)

theorem solves [Tuning.Theory] [Score.Theory] [ArcTheory] [Avg.SolverTheory]
    (hot : g.hot) (v neg z) (hz : z ∈ zone) :
    Tone.Solves (Tone.nearCone (Tone.room e.y e.j) (Q e v) z) (Q e v)
      ((g.tremor f v).toneW neg) ((g.tremor f v).toneG neg) := by
  intro θ q hq
  have k : e.Glint v q := by
    refine ⟨wide_zone ((entry_pos e).le.trans (tone_room e)) _ hz hq.1, ?_⟩
    have a : (e.cone v q : KC) = 0 := hq.2
    rw [show e.cone v q = 0 by simpa using a]
    exact Price.zero
  filter_upwards [eventually_high_nhdsZ e.angularEntry] with r hr
  have gr : e.Glint v r := add_sub_cancel q r ▸ h.ok.glint_shift k hr
  have a : (e.pilot v).device.χ r = 1 := Tuning.Theory.active gr.1 gr.2
  rw [(h.toStarring.shows v).tone_eq hot _ _ _ gr.1, h.tone_cut, a, neg_one_mul]

variable [Score.PriceTheory]

theorem gen_mood {n} (hn : n ∈ s.D) :
    s.dyed (s.mood n) (s.gen g.tone 0 n) := by
  rw [Stage.mood, ← Troupe.pre_eq h.permit.built.toInstalled]
  exact h.toStarring.played.generator_ok (isLowerSet_Iio g.tone.packet)
    (fun _ he => Tune.Item.lt_of_packet he) hn 0

theorem tone_strip [Tuning.Theory] (hot : g.hot) (v neg z) (hz : z ∈ zone) :
    Tone.ToneStrip (Tone.room e.y e.j) (e.tone v) e.badge g.slot neg z
      ((g.tremor f v).toneG neg) := by
  rw [h.toneG]
  intro θ k hk
  have hn := (h.single_rating neg).mem
  have a : e.charge (g.d neg) g.slot = Tone.polarity neg := by
    rw [g.charge_hot hot, Tuning.mark_self]
  rw [← a]
  refine Tuning.Theory.unwind_tint (b := Parcel.point v) (θ := g.atClocks θ 0)
    (c := g.film l) (D := s.D) (n := g.d neg) (A := s.hall.H.ether) (Ω := s.hall.H.Ω) (z := z)
    (i := g.slot) (k := k) (f := s.gen g.tone 0 (g.d neg))
    h.toReady.toPlay.legal.film (h.gen_mood hn) (fun c hc b z hz =>
      (h.permit.built.licensed.aperture.bandwidth.covers c hc b z hz).mono
        (disc_anti (tone_room e))) hz
    (wide_zone ((entry_pos e).le.trans (tone_room e))) ?_ ?_
  · unfold Tuning.Film.total; dsimp only
    erw [g.at_tone]
    exact hk
  · intro Y hy
    have le : l.width e.y ≤ Tone.room e.y e.j :=
      h.lease.width_hi.trans (e.y.width_mono _ (by decide))
    exact (wider (h.permit.badge.fine.width_at hn hy _) le).hol _

end Live

/-! ## The tile axis

Apply thermal peeling on sheets. Even the mean part poses no
problem here since we're in a pen followed only by tone, so
we know that part has a sufficiently good uniform width.
-/

end Stage

variable (g)

abbrev room := g.gear.pitch / 1024
abbrev pulse (φ : K4 → K) : Tone.Pulse := ⟨g.gear.pitch, φ⟩

namespace Stage.Live
variable {g} {s : g.Stage l w f} (h : s.Live)
include h

theorem pitch : g.gear.pitch = g.key.w 20000 :=
  (h.permit.built.approved.prepared g.leaf 0).free.aligned.pitch

theorem entry_tile : g.key.w 0 ≤ g.room := by
  rw [room, h.pitch]
  change e.y.pen _ 0 ≤ e.y.pen _ 20000 / 1024
  yearprice []

theorem mean_tile : e.y.aim e.j 800000 ≤ g.room := by
  refine le_trans ?_ h.entry_tile
  change _ ≤ e.y.pen g.cell 0
  rw [← (Parcel.mem_active.mp h.active).2]
  exact (e.y.page_lt (Year.aim_lt_pen g.cell) _ _).le

theorem angle_tile : e.angularEntry ≤ g.room :=
  (e.y.width_mono _ (by decide : 130000 ≤ 800000)).trans h.mean_tile

theorem wide_tile : Avg.Wide g.room zone :=
  wide_zone ((entry_pos e).le.trans h.angle_tile)

variable [Tuning.Theory]

theorem sheet_peel {n} (hn : n ∈ s.D) {Y} (hy : s.heated n Y) (v θ t x)
    {φ} (hp : s.scene.Phase 0 (fun _ => v) x g.room φ) :
    Hol (fun y => g.collect Y.slice v θ ((g.pulse φ).back t y) y) (disc g.room x) := by
  let M := Tile.mean g.leaf.seat Y
  have hw : UniformZ g.room (M 0) :=
    wider (h.permit.badge.pre_width hn
      (((h.frame hn).decode _).mp (h.thermal hn hy)).2.2.1 _) h.mean_tile
  let c := Function.update (0 : Clocks g.tune.key) g.tone θ
  have m : Hol (fun y => M 0 (c,fun _ => v,y)) (disc g.room x) :=
    (hw.hol (c,fun _ => v,x)).comp (.pair (.const _) (.pair (.const _) .id))
      (fun _ he => High.pair mem_disc_self (High.pair mem_disc_self he))
  refine (((h.frame hn).peeltime (h.thermal hn hy) h.entry_tile hp c (t 0)).add m).congr ?_
  intro y _
  dsimp only
  have e : (fun _ => t 0 - φ y) = (g.pulse φ).back t y :=
    funext fun i => by rw [show i = 0 from Subsingleton.elim ..]; rfl
  erw [e]
  have sk : Clocks.Skip g.tile (M 0) := Clocks.skip_mean _ _
  erw [← sk c ((g.pulse φ).back t y)]
  exact sub_add_cancel ..

theorem peel [ScopeTheory] {n} (hn : n ∈ s.D) {F} (hf : s.dyed (s.heated n) F)
    (v θ t z) (hz : z ∈ zone) {φ}
    (hp : s.scene.Phase 0 (fun _ => v) z.1 g.room φ) :
    Hol (fun q => g.collect F v θ ((g.pulse φ).back t q.1) q) (disc g.room z) :=
  fun γ ha hm =>
    h.arc hf 0 (fun r => g.atClocks θ ((g.pulse φ).back t (γ r).1)) hz
      (Arc.pair (.const (fun _ => v)) ha)
      (fun _ hd => High.pair mem_disc_self (disc_anti h.angle_tile (hm hd)))
      (fun _ hy => h.sheet_peel hn hy v θ t z.1 hp ha.fst (fun _ hd => High.fst (hm hd)))

omit [Tuning.Theory] in

theorem tile_cut (v θ z) :
    ((s.session v).pilot g.tile θ).device.χ z = (e.glass g.cell v).χT z :=
  congrFun (h.toReady.tile.cut (Parcel.point v) θ) z

variable [Score.Theory] [Avg.SolverTheory]

omit [Tuning.Theory] in
theorem focused_mean (v neg θ z) (hz : z ∈ zone) :
    Clock.mean (freeze ((g.tremor f v).tileG neg) θ) z = 0 := by
  rw [(h.toStarring.shows v).tileG]
  have a := ((h.toStarring.shows v).plays.frame_session g.tile (g.atTone θ))
  exact (a.gen.admitG 0 _ ((h.toStarring.shows v).member neg)).hard.mean hz

open Filter

variable [ArcTheory] [LucidTheory] [ScopeTheory] [Score.PriceTheory]

theorem tile_solve (hot : g.hot) (v neg θ z) (φ : K4 → K) (hz : z ∈ zone)
    (hh : Hol φ (disc g.room z.1))
    (hp : ∀ x ∈ disc g.room z.1, ∀ u, difZ φ x u = (e.stave g.cell v).sail.freq x ⬝ᵥ u)
    (hc : ∀ q ∈ Tone.nearCone g.room (Q e v) z, NearZ q {r | (e.glass g.cell v).χT r = 1}) :
    Tone.TileSolves (g.pulse φ) (Q e v) z (freeze ((g.tremor f v).tileW neg) θ)
      (freeze ((g.tremor f v).tileG neg) θ) := by
  have hn := (h.single_rating neg).mem
  have dy := h.dyed_cut hn (h.gen_tint hn g.tile 0) (fun b => by
    rw [← g.tile_third]; exact (h.runs b).stable.generator_free _ _ _ _)
  refine ⟨?_, ?_, fun q hq => h.focused_mean v neg θ q (h.wide_tile _ hz hq), ?_⟩
  · intro t q hq
    filter_upwards [mem_nhdsZ.mpr (hc q hq), eventually_high_nhdsZ g.room] with r he hr
    change (e.glass g.cell v).χT r = 1 at he
    rw [(h.toStarring.shows v).tile_eq hot _ _ _ _ (h.wide_tile _ (h.wide_tile _ hz hq.1) hr),
      h.tile_cut, he, KC.ofK_one, neg_one_mul]
  · rw [h.tileG]
    intro q hq t r hr
    have hz' := h.wide_tile _ hz hq
    exact tint.eqAt dy hz' hz' (fun _ _ => rfl)
      (fun _ hy => h.sheet_tile hn hy v θ q.1 t r hr)
  · rw [h.tileG]
    exact fun t => h.peel hn dy v θ t z hz ⟨hh,hp⟩

end Stage.Live
end Gig
end

/-!
# Leading responses: motions and assembly

Provider of `GigTheory`.

Apply the era movement rules to the four-note show. A small point:
for the *subtracted* versions of the vacuum and optical responses we
need to use the rules on the excised metric as well. Then our V,
for example, dilates (so has an Euler law) and has both Reality
and Jump covariance in the Mirror case.
-/

section
namespace VM.Session

/-! ## Movements on two sessions, keeping clocks unchanged -/

open ZoomCalc Rotate Set

variable [Zoom] {t : Tune} {σ β ρ : Type} {φ : Map} {Y : Avg.Port} {c : K}

private theorem screen {F F' : GM t.key} (h : ProfileMatch φ univ Eq F F') (u) :
    ProfileMatch φ univ Eq (Clocks.before u F) (Clocks.before u F') := by
  rintro θ _ rfl x hx
  exact Clocks.before_map_congr φ.mat.toLinearMap (fun _ _ => h rfl hx)

private theorem layer {F F' : GO t.key} (h : WaveMatch φ Y c Eq 2 F F') (u) :
    WaveMatch φ Y c Eq 2 (Clocks.before u F) (Clocks.before u F') := by
  rintro θ _ rfl z hz
  exact Clocks.before_map_congr (c^2 • φ.scalar.toLinearMap) (fun _ _ => h rfl hz)

variable [Finite σ]

/-- Two sessions under a rotation, keeping clocks unchanged. -/
structure Turns (φ : Map) (Y : Avg.Port) (c : K) (π : Equiv.Perm σ) (S)
    (a a' : Session t σ β ρ) : Prop where
  coverage : Coverage π S a.D a'.D
  plays : a.Plays
  plays' : a'.Plays
  sync : ScoreSync φ univ Y c (fun _ => false) π S a.score a'.score a.ink a'.ink

variable {π : Equiv.Perm σ} {S} {a a' : Session t σ β ρ} {n : MI σ}

namespace Turns
variable (h : Turns φ Y c π S a a')
include h

theorem excised (n) : InSync π S (ProfileMatch φ univ Eq)
    (a.strip none n) (a'.strip none (perm π n)) := by
  intro m hm
  by_cases e : m = n
  · subst m; rw [strip_self, strip_self]; exact AdditiveMatch.zero
  · rw [strip_ne _ e, strip_ne _ (mt (perm_inj π).mp e)]
    rintro θ _ rfl
    exact h.sync.fabric hm (fun _ => rfl)

theorem ham {u} (hu : IsLowerSet u) :
    InSync π S (WaveMatch φ Y c Eq 2) (a.ham u) (a'.ham u) := by
  rintro _ hn θ _ rfl
  exact h.sync.ham hu hn (fun _ => rfl)

theorem gain (hn : n ∈ S) (j) :
    WaveMatch φ Y c Eq 2 (a.gain j n) (a'.gain j (perm π n)) := by
  rintro θ _ rfl
  change PhaseMatch φ Y c 2 (freeze (a.gain j n) θ) (freeze (a'.gain j (perm π n)) θ)
  rw [← frame_gain, ← frame_gain]
  exact (h.sync.axis j (θ := θ) (fun _ => rfl)).gain hn

end Turns

variable [Finite ρ] [RawTheory] [Score.Theory]

theorem Plays.regular (h : a.Plays) (hn : n ≠ 0) :
    Regular a.D (a.strip none n) where
  negative z := by rw [a.strip_head hn]; exact (h.bg _).negative
  hol hm θ y := ⟨_, ((h.strip_wide hn hm none).freeze θ).hol y⟩

namespace Turns
variable (h : Turns φ Y c π S a a') (hn : n ∈ S) (hn0 : n ≠ 0) [ArcTheory]
include h hn hn0

private theorem matched :
    ProfileMatch φ univ Eq
      (Logic.dens a.Λ (a.strip none n) n)
      (Logic.dens a'.Λ (a'.strip none (perm π n)) (perm π n)) ∧
    WaveMatch φ Y c Eq 2
      (a.blank n n) (a'.blank (perm π n) (perm π n)) := by
  have ne := mt (perm_eq_zero π).mp hn0
  have k := (h.excised n).transform h.coverage (fun _ _ => ⟨0,subset_univ _⟩)
    h.sync.lambda (h.plays.regular hn0) (h.plays'.regular ne)
  exact ⟨k.2 hn, k.1.principal (t := t) (mapsTo_univ ..) c hn⟩

theorem reaction (u) : ProfileMatch φ univ Eq
    (a.score.reaction a.ink u n)
    (a'.score.reaction a'.ink u (perm π n)) := by
  rw [h.plays.reaction (h.coverage.sub hn) hn0,
    h.plays'.reaction (h.coverage.mapsTo hn) (mt (perm_eq_zero π).mp hn0)]
  exact screen (h.matched hn hn0).1 u

theorem trail {u} (hu : IsLowerSet u) : WaveMatch φ Y c Eq 2
    (a.trail u n) (a'.trail u (perm π n)) := by
  rw [a.trail_formula, a'.trail_formula, h.plays.blank hn0,
    h.plays'.blank (mt (perm_eq_zero π).mp hn0)]
  exact AdditiveMatch.sub (h.ham hu hn) (layer (AdditiveMatch.sub
    (h.ham isLowerSet_empty hn) (h.matched hn hn0).2) u)

end Turns
end VM.Session
end

section
namespace Gig.Stage

open ZoomCalc Rotate Credit Pen Set

variable [Request] [Design] [Forecast] [Press] [Chief] [Zoom]

variable {e : Venue} {g : Gig e} {l : Lease} {w : ℝ} {f : Item e.y}
  {s : g.Stage l w f}

/-- Results of a movement. -/
structure Motion (g : Gig e) (f : Item e.y) (v v' : K) (φ : Map) (c : K)
    (neg neg' : Bool) (θ : Dials) (t : Clock Tone.Tick) : Prop where
  vac : FieldMatch φ univ (g.Vac f neg v θ t) (g.Vac f neg' v' θ t)
  W : PhaseMatch φ zone c 2 (g.W f neg v θ t) (g.W f neg' v' θ t)
  V : PhaseMatch φ zone c 2 (g.V f neg v θ t) (g.V f neg' v' θ t)
  bare : PhaseMatch φ zone c 2 (g.Bare f neg v θ t) (g.Bare f neg' v' θ t)
  Z : PhaseMatch φ zone c 2 (g.Z f v θ t) (g.Z f v' θ t)

namespace Live
variable [Score.Theory] [ArcTheory] [RawTheory]
variable (h : s.Live)
include h

theorem motion {φ c π v v'}
    (sync : ScoreSync φ univ zone c (fun _ => false) π s.D
      (g.score v) (g.score v') (g.request f v) (g.request f v'))
    {n n'} (hd : perm π (g.d n) = g.d n')
    (ht : perm π g.twin = g.twin) (θ t) :
    Motion g f v v' φ c n n' θ t := by
  have a := h.toStarring.shows v
  have b := h.toStarring.shows v'
  have turned : VM.Session.Turns φ zone c π s.D (s.session v) (s.session v') :=
    { coverage := ⟨a.plays.down, .rfl, fun m hm => by
        change (perm π m).size ≤ _
        rw [size_perm]; exact hm⟩
      plays := a.plays
      plays' := b.plays
      sync := by rw [a.score,b.score,a.ink,b.ink]; exact sync }
  have cut : IsLowerSet g.cut := isLowerSet_Iic _
  have hr := turned.reaction (a.member n) (g.d_ne n) g.cut
  have hw := turned.trail (a.member n) (g.d_ne n) cut
  have hz := turned.trail g.twin_small g.twin_ne cut
  have hb := VM.Session.layer (turned.trail (a.member n) (g.d_ne n) isLowerSet_empty) g.cut
  have hv := VM.Session.layer (turned.gain (a.member n) g.hard) g.cut
  rw [ht] at hz
  rw [hd] at hr hw hv hb
  simp only [VM.Session.trail, VM.Session.gain, a.score,b.score,a.ink,b.ink] at hv hb
  constructor
  · rw [a.vac,b.vac]; exact hr.freeze rfl
  · rw [a.w,b.w]; exact hw.freeze rfl
  · exact hv.freeze (θ := g.atClocks θ t) rfl
  · exact hb.freeze (θ := g.atClocks θ t) rfl
  · rw [a.z,b.z]; exact hz.freeze rfl

theorem motion_pair {v v' φ} (hs : g.cast.PairSync (g.sample f) φ v v') (n θ t) :
    Motion g f v v' φ 1 n (xor n φ.star) θ t := by
  refine h.motion (hs.short (by intro e; cases e)) (Parcel.twist_degree ..) ?_ θ t
  rw [twin, perm_add, d, Parcel.twist_degree, Parcel.twist_degree]
  cases φ.star
  · rfl
  · exact add_comm _ _

variable [Credit.Theory]

theorem motion_dilate (v) {c} (hc : 0 < c) (hp : ExactPrice 0 c) (n θ t) :
    Motion g f v v .ident c n n θ t :=
  h.motion (h.toPlay.legal.dilation h.toPlay.buys (e.trial_sun _) v c hc hp) rfl rfl θ t

end Live

namespace Reflected

open scoped Matrix ComplexConjugate
omit [Press] [Chief]

private theorem via_motion {F F' : Report OH}
    (hs : ∀ v θ t, PhaseMatch .real zone 1 2 (F v θ t) (F' v θ t))
    (hj : ∀ {v v' u n}, e.group.Jump v v' u n → ∀ θ t,
      PhaseMatch (jumpMap u n) zone 1 2 (F v θ t) (F v' θ t)) :
    Reflected e F F' where
  star v θ t z hz := by simpa using (hs v θ t hz).symm
  jump h θ t z hz := by
    have k := hj h θ t hz
    rw [Map.lift, one_smul, one_pow, one_smul, Map.scalar_apply] at k
    exact k

end Reflected

namespace Live
variable [Score.Theory] [ArcTheory] [RawTheory] [Credit.Theory]
variable (h : s.Live)
include h

theorem mirrors (hf : f.Mirror e.group) (neg) :
    Gig.Mirror g f neg ∧ Reflected e (g.Z f) (g.Z f) := by
  have spins := h.toPlay.legal.spins h.toPlay.buys (Venue.test_reflects _ _ hf)
  have hs (v θ t) : Motion g f v v .real 1 neg (!neg) θ t := by
    cases neg
    · exact h.motion_pair (spins.star v) false θ t
    · exact h.motion_pair (spins.star v) true θ t
  have hj {v v' u n} (k : e.group.Jump v v' u n) (θ t) :
      Motion g f v v' (jumpMap u n) 1 neg neg θ t := by
    cases neg
    · exact h.motion_pair (spins.jump k) false θ t
    · exact h.motion_pair (spins.jump k) true θ t
  constructor
  · exact {
      star := fun v θ t x i j => by
        simpa using congrArg (fun m => m i j) ((hs v θ t).vac (mem_univ x)).symm
      jump := fun {v v' u n} k θ t x => by
        have he := (hj k θ t).vac (mem_univ x)
        have hid (m : KM) : m.map (jumpMap u n).scalar = m :=
          Matrix.ext fun _ _ => Map.scalar_apply _ _
        rw [Map.mat_apply, hid] at he; exact he
      W := Reflected.via_motion (fun _ _ _ => (hs ..).W) (fun k _ _ => (hj k ..).W)
      V := Reflected.via_motion (fun _ _ _ => (hs ..).V) (fun k _ _ => (hj k ..).V)
      bare := Reflected.via_motion (fun _ _ _ => (hs ..).bare) (fun k _ _ => (hj k ..).bare) }
  · exact Reflected.via_motion (fun _ _ _ => (hs ..).Z) (fun k _ _ => (hj k ..).Z)

theorem euler (neg) {r p} (hv : g.Silk l r p (g.V f neg)) (v θ t z) (hz : z ∈ zone) :
    OpticK.EulerGerm 2 (g.V f neg v θ t) z := by
  have hg : HolAt (g.V f neg).joint (v,θ,t,z) :=
    ⟨_,hv.well.hol _ ⟨trivial,trivial,trivial,hz⟩⟩
  have hol : HolAt (g.V f neg v θ t) z := hg.comp (f := fun z => (_,_,_,z))
    ((HolAt.const _).pair ((HolAt.const _).pair ((HolAt.const _).pair HolAt.id)))
  rw [← show ((2 : ℤ) : K) = 2 by norm_num]
  apply OpticK.EulerGerm.of_scale hol
  refine ⟨0, fun y hy => ⟨0, fun c hc => ?_⟩⟩
  change High 0 (c - 1) at hc
  have pos := hc.abs_lt_mon
  rw [mon_zero, abs_lt] at pos
  have ep : ExactPrice 0 c := by simpa using ExactPrice.one.add hc
  simpa [OpticK.scale, Map.lift, zpow_ofNat] using
    (h.motion_dilate v (by linarith only [pos.1]) ep neg θ t).V (wide_zone le_rfl z hz hy)

end Live
end Gig.Stage
end

section
namespace Gig

open ZoomCalc Credit Pen Gig.Stage

/-! ## Assembly -/

variable [Request] [Design] [Forecast] [Press] [Chief]
  [Credit.Theory] [Equations] [Armor.Theory] [SpotTheory] [FocusTheory] [Stave.ShadeTheory]
  [Tuning.Theory] [Lucid.ScopeTheory] [Lucid.LucidTheory] [HullTheory] [Avg.SolverTheory]
  [Score.Theory] [Score.PriceTheory] [Logic.Theory] [RawTheory]
  [IntegrationTheory] [FourierTheory] [ArcTheory]

public theorem applause : GigTheory where
  success hp := by
    obtain ⟨s,hs⟩ := Stage.make hp
    have h := hs.live
    have showings := h.toStarring.shows
    exact {
      single := fun neg => {
        vac := h.vac neg
        W := h.w_silk neg
        V := h.v_silk neg
        bare := h.bare_silk neg
        coupon := fun v => h.present v neg
        covered := fun v => (showings v).covered neg
        euler := h.euler neg (h.v_silk neg)
        trace := fun v => (showings v).trace neg
        finalE := fun v => (showings v).finalE neg
        finalH := fun v => (showings v).finalH neg }
      mirror := fun hf neg => (h.mirrors hf neg).1
      heat := fun hot => {
        Z := h.z_silk hot
        mirror := fun hf => (h.mirrors hf false).2
        flux := fun v => (showings v).flux hot
        regular := h.regular hot
        solves := h.solves hot
        strip := h.tone_strip hot
        tile := h.tile_solve hot }
      boost := fun hot _ _ => h.toStarring.boost hot
      theater := ⟨_, hs.admitted⟩ }
  linear g neg _ _ _ _ _ _ hv := by
    refine g.shows_linear neg ?_
    intro i
    obtain ⟨_,_,hp⟩ := hv i
    obtain ⟨_,hs⟩ := Stage.make hp
    exact ⟨_, (hs.live.toStarring.shows _)⟩

end Gig
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.WZ.Gig.applause

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ
