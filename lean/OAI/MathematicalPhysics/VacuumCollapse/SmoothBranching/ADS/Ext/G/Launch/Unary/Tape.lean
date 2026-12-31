module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary.Tune
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule.CapsuleOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule.Pin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Ribbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Silk.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The response on a tape

The tape is located in the (common) wall coordinates, across a thin
but uniform rim. We can try for exact Cauchy identities here even
with two phases involved. Fields must still respect anisotropic
angular analyticity widths as well as regular parameter dependence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Wave Wave.Pr Screen Filter Garden AxK
open Catalyst (Recipe Boll)
open scoped Matrix
open scoped FastAdd

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

-- Internal development towards RibbonTheory: we use a common workspace
-- (including calculus theories) in a group of lemmas.

set_option linter.unusedSectionVars false

variable [StrandTheory] [ArcTheory]

variable [Spoke] [ElemTheory] [IntegrationTheory] [GenericTheory]
variable [Wire] [WireOK] [DressBasic] [Batten]
variable {σ k : Bool} {a : Bobbin} {x : X}

open Screen.Pulse
variable [Cal.ZoomTheory]
open Capsule
variable [Capsule] [Hertz] [OK] [Capsule.Theory] [Pin]

/-- Parameters in the capsule. -/
structure Peg where
  dial : Dial
  recp : Recipe

def Bobbin.peg (a : Bobbin) : Peg := ⟨a.dial,a.recp⟩

def Peg.atAngle (b : Peg) (θ : Phase) : Bobbin := ⟨b.dial,b.recp,θ⟩

def Peg.zero (b : Peg) := b.atAngle 0

variable {b : Peg} {p q : ℝ}
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Use the angular widths directly in capsule coordinates. -/
structure Panel (f : Plant Peg A) : Prop where
  lifts {ξ} (hξ : Vol ξ) (i) :
    LiftsOn (fun w : Recipe × X => Cart.coord (f ⟨ξ,w.1⟩ w.2) i) (Boll ×ˢ badge)
  wide {b : Peg} (hv : Vol b.dial) (hb : b.recp ∈ Boll)
    {p : ℝ} (hp : DialTier p b.dial) {x : X} (hx : x ∈ badge) : Hol (f b) (hoops p x)

  hol {ξ} (hξ : Vol ξ) {R} (hR : R ∈ Boll) {x : X} (hx : x ∈ badge) :
    Hol (fun S => f ⟨ξ,S⟩ x) (disc 0 R)
  line {ξ} (hξ : FullLine ξ) {R} (hR : R ∈ Boll) {x : X} (hx : x ∈ badge) :
    Arc (fun t => f ⟨ξ t,R⟩ x)
  twist {ξ ξ' φ} (hξ : Vol ξ) (hξ' : Vol ξ') (hφ : Twist φ ξ ξ') {R} (hR : R ∈ Boll)
    {x : X} (hx : x ∈ badge) : f ⟨ξ',R⟩ x = f ⟨ξ,R⟩ x

structure Spot (b : Peg) (x : X) : Prop where
  volume : Vol b.dial
  boll : b.recp ∈ Boll
  loc : x ∈ badge

theorem Spot.width (hx : Spot b x) {y} (hy : y ∈ disc (s 860) x) : Spot b y :=
  ⟨hx.volume, hx.boll, Theory.badge_wide hx.loc hy⟩

def Bound (p : ℝ) (f : Plant Peg A) : Prop :=
  ∀ {b x}, Spot b x → Price p (f b x)

theorem Bound.mono {f : Plant Peg A} (h : Bound p f) (le : q ≤ p) : Bound q f :=
  fun hx => (h hx).mono le

variable {f g : Plant Peg A}

theorem hoops_disc (hx : x ∈ badge) :
    disc (s 860) x ⊆ hoops (1 + a₁) x :=
  fun _ hy => ⟨Theory.badge_wide hx hy, (mem_disc.mp hy).mono (by zprice [])⟩

namespace Panel

theorem disc860 (h : Panel f) (hx : Spot b x) : Hol (f b) (disc (s 860) x) :=
  (h.wide hx.volume hx.boll (.top _) hx.loc).mono (hoops_disc hx.loc)

theorem const (c : A) : Panel (fun _ _ => c) where
  lifts _ _ := .const _
  wide _ _ _ _ _ _ := .const _
  hol _ _ _ _ _ := .const _
  line _ _ _ _ _ := .const _
  twist _ _ _ _ _ _ _ := rfl

theorem coord (h : Panel f) (i) : Panel (fun b x => Cart.coord (f b x) i) where
  lifts hv _ := h.lifts hv i
  wide hv hb _ hp _ hx _ hc d := Cart.arc_iff.mp ((h.wide hv hb hp hx).arc hc d) i
  hol hv _ hb _ hx _ hc d := Cart.arc_iff.mp ((h.hol hv hb hx).arc hc d) i
  line hl _ hb _ hx := Cart.arc_iff.mp (h.line hl hb hx) i
  twist hv hv' hφ _ hb _ hx := by rw [h.twist hv hv' hφ hb hx]

theorem of_coord (h : ∀ i, Panel (fun b x => Cart.coord (f b x) i)) : Panel f where
  lifts hv i := (h i).lifts hv ()
  wide hv hb _ hp _ hx _ hc d := Cart.arc_iff.mpr fun i => ((h i).wide hv hb hp hx).arc hc d
  hol hv _ hb _ hx _ hc d := Cart.arc_iff.mpr fun i => ((h i).hol hv hb hx).arc hc d
  line hl _ hb _ hx := Cart.arc_iff.mpr fun i => (h i).line hl hb hx
  twist hv hv' hφ _ hb _ hx :=
    Cart.coord.injective (funext fun i => (h i).twist hv hv' hφ hb hx)

variable {u v : Plant Peg K}

theorem add (h : Panel u) (k : Panel v) : Panel (fun b x => u b x + v b x) where
  lifts hv _ := (h.lifts hv ()).add (k.lifts hv ())
  wide hv hb _ hp _ hx := (h.wide hv hb hp hx).add (k.wide hv hb hp hx)
  hol hv _ hb _ hx := (h.hol hv hb hx).add (k.hol hv hb hx)
  line hl _ hb _ hx := (h.line hl hb hx).add (k.line hl hb hx)
  twist hv hv' hφ _ hb _ hx := by rw [h.twist hv hv' hφ hb hx, k.twist hv hv' hφ hb hx]

theorem sub (h : Panel u) (k : Panel v) : Panel (fun b x => u b x - v b x) where
  lifts hv _ := (h.lifts hv ()).sub (k.lifts hv ())
  wide hv hb _ hp _ hx := (h.wide hv hb hp hx).sub (k.wide hv hb hp hx)
  hol hv _ hb _ hx := (h.hol hv hb hx).sub (k.hol hv hb hx)
  line hl _ hb _ hx := (h.line hl hb hx).sub (k.line hl hb hx)
  twist hv hv' hφ _ hb _ hx := by rw [h.twist hv hv' hφ hb hx, k.twist hv hv' hφ hb hx]

theorem mul (h : Panel u) (k : Panel v) : Panel (fun b x => u b x * v b x) where
  lifts hv _ := (h.lifts hv ()).mul (k.lifts hv ())
  wide hv hb _ hp _ hx := (h.wide hv hb hp hx).mul (k.wide hv hb hp hx)
  hol hv _ hb _ hx := (h.hol hv hb hx).mul (k.hol hv hb hx)
  line hl _ hb _ hx := (h.line hl hb hx).mul (k.line hl hb hx)
  twist hv hv' hφ _ hb _ hx := by rw [h.twist hv hv' hφ hb hx, k.twist hv hv' hφ hb hx]

theorem limit (h : ∀ p, ∃ g, Panel g ∧ Bound p (g - f)) : Panel f where
  lifts hv i := .limit fun p =>
    let ⟨_,hg,e⟩ := h p
    ⟨_, hg.lifts hv i, fun w hw => by
      have hp := Cart.price_coord.mpr (e (b:=⟨_,w.1⟩) ⟨hv, hw.1, hw.2⟩)
      rw [Pi.sub_apply, Pi.sub_apply, map_sub] at hp
      exact hp i⟩
  wide hv hb _ hp _ hx := hol_limit fun p =>
    let ⟨_,hg,e⟩ := h p
    ⟨_, hg.wide hv hb hp hx, fun _ hy => .sub_symm (e ⟨hv,hb,hy.1⟩)⟩
  hol hv _ hb _ hx := hol_limit fun p =>
    let ⟨_,hg,e⟩ := h p
    ⟨_, hg.hol hv hb hx, fun _ hy => .sub_symm (e ⟨hv,Recipe.disc_subset hb hy,hx⟩)⟩
  line hl _ hb _ hx := arc_of_approx fun _ hr p =>
    let ⟨_,hg,e⟩ := h p
    ⟨_, hg.line hl hb hx, fun _ ht => .sub_symm (e ⟨hl.vol _ (ht.high hr),hb,hx⟩)⟩
  twist hv hv' hφ _ hb _ hx := by
    apply eq_of_price; intro p
    obtain ⟨g,hg,e⟩ := h p
    refine Price.sub_trans (.sub_symm (e ⟨hv',hb,hx⟩)) ?_
    rw [hg.twist hv hv' hφ hb hx]
    exact e ⟨hv,hb,hx⟩

theorem rebase (h : Panel f) {r : X → X}
    (hm : Set.MapsTo r badge badge) (hl : LiftsOn r badge)
    (hh : ∀ p, 1 + 3 * a₁ / 5 ≤ p → p ≤ 1 + a₁ → ∀ x ∈ badge,
      Hol r (hoops p x) ∧ Set.MapsTo r (hoops p x) (hoops p (r x))) :
    Panel (fun b x => f b (r x)) where
  lifts hv i := (h.lifts hv i).comp
    (.pair LiftsOn.id.fst (hl.comp LiftsOn.id.snd fun _ hx => hx.2))
    fun _ hx => ⟨hx.1,hm hx.2⟩
  wide hv hb _ hp _ hx :=
    let ⟨hr,hp'⟩ := hh _ hp.lo hp.hi _ hx
    (h.wide hv hb hp (hm hx)).comp hr hp'
  hol hv _ hb _ hx := h.hol hv hb (hm hx)
  line hl _ hb _ hx := h.line hl hb (hm hx)
  twist hv hv' hφ _ hb _ hx := h.twist hv hv' hφ hb (hm hx)

theorem shift (h : Panel f) {v : X} (hv : High (s 860) v) :
    Panel (fun b x => f b (x+v)) := by
  have hm : Set.MapsTo (· + v) badge badge := fun _ hx =>
    Theory.badge_wide hx (by rw [mem_disc, add_sub_cancel_left]; exact hv)
  refine h.rebase hm (.add .id (.const v))
    fun _ _ _ _ _ => ⟨.add .id (.const v), fun _ hy => ⟨hm hy.1, ?_⟩⟩
  simpa only [mem_disc, add_sub_add_right_eq_sub] using hy.2

end Panel

def tape : Garden Peg where
  patch := Spot
  rate := s 860
  width hx _ hy := hx.width hy
  Rich f := Panel f ∧ ∃ p, Bound p f
  hol h _ _ hx := h.1.disc860 hx
  rich_const a :=
    let ⟨_,hp⟩ := PriceFinite.exists_price a
    ⟨.const _, _, fun _ => hp⟩
  rich_congr h e :=
    let ⟨hp,q,hq⟩ := h
    ⟨.limit fun _ => ⟨_,hp,fun hx => by
        rw [Pi.sub_apply, Pi.sub_apply, e hx, sub_self]; exact .zero⟩,
      q, fun hx => e hx ▸ hq hx⟩
  rich_coord := by
    intro A _ _ _ _ _ f
    constructor
    · rintro ⟨h,p,hp⟩ i; exact ⟨h.coord i,p,fun hx => Cart.price_coord.mpr (hp hx) i⟩
    · intro h
      obtain ⟨p,hp⟩ := common_bound
        (T:=fun i p => Bound p (fun b x => Cart.coord (f b x) i)) Bound.mono fun i => (h i).2
      exact ⟨.of_coord fun i => (h i).1,p,fun hx => Cart.price_coord.mp fun i => hp i hx⟩
  rich_add h k :=
    let ⟨h,p,hp⟩ := h
    let ⟨k,q,hq⟩ := k
    ⟨h.add k, min p q, fun hx => .add ((hp hx).mono (min_le_left ..))
      ((hq hx).mono (min_le_right ..))⟩
  rich_mul h k :=
    let ⟨h,p,hp⟩ := h
    let ⟨k,q,hq⟩ := k
    ⟨h.mul k, p+q, fun hx => (hp hx).mul (hq hx)⟩
  rich_dif h v := by
    obtain ⟨h,p,hp⟩ := h
    obtain ⟨q,hq⟩ := PriceFinite.exists_price v
    refine ⟨.limit ?_, _, fun hx => (h.disc860 hx).price_difZ_disc
      (fun _ hy => hp (hx.width hy)) mem_disc_self hq⟩
    intro r
    obtain ⟨c,u,hu,e⟩ := stencil (A:=K) (s 860) p r v
    exact ⟨_, .mul (.const c) ((h.shift hu).sub h), fun hx =>
      e (h.disc860 hx) (fun _ hy => hp (hx.width hy))⟩

theorem tape_complete : tape.Complete := by
  intro _ _ _ _ _ _ f h
  constructor
  · exact .limit fun p =>
      let ⟨_,hg,e⟩ := h p
      ⟨_,hg.1,fun hx => .sub_symm (e hx)⟩
  · obtain ⟨g,⟨_,p,hp⟩,e⟩ := h 0
    refine ⟨min 0 p, fun hx => ?_⟩
    simpa only [sub_add_cancel] using ((e hx).mono (min_le_left 0 p)).add
      ((hp hx).mono (min_le_right 0 p))

theorem Panel.crop (h : Panel f) (hp : Bound p f) : tape.Crop p f :=
  ⟨⟨h,p,hp⟩, hp⟩

theorem Garden.Crop.panel (h : tape.Crop p f) : Panel f := h.rich.1

theorem Garden.patch.spot (hx : tape.patch b x) : Spot b x := hx

theorem tape_rate : tape.rate = (s 860 : ℝ) := rfl

theorem Garden.Crop.invert {u : Plant Peg K} (h : tape.Crop p u)
    (hp : ∀ {b x}, Spot b x → ExactPrice q (u b x)) :
    tape.Crop (-q) (fun b x => (u b x)⁻¹) :=
  Panel.crop {
    lifts hv _ := (h.panel.lifts hv ()).inv fun _ hw => (hp ⟨hv,hw.1,hw.2⟩).ne_zero
    wide hv hb _ hr _ hx := (h.panel.wide hv hb hr hx).inv fun _ hy => hp ⟨hv,hb,hy.1⟩
    hol hv _ hb _ hx := (h.panel.hol hv hb hx).inv fun _ hy =>
      hp ⟨hv,Recipe.disc_subset hb hy,hx⟩
    line hl _ hb _ hx := (h.panel.line hl hb hx).inv
      (fun _ ht => (hp ⟨hl.vol _ ht,hb,hx⟩).price)
      (hp ⟨hl.vol _ (by simp),hb,hx⟩).low
    twist hv hv' hφ _ hb _ hx := congrArg Inv.inv (h.panel.twist hv hv' hφ hb hx) }
    (fun hx => (hp hx).inv.price)

abbrev unpin (u : Plant Peg A) : Clip A := fun ξ R => u ⟨ξ,R⟩

variable {T : Type} [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]

theorem Garden.Crop.slow (h : tape.Crop p f) : Slow p (unpin f) where
  price hv _ hb _ hx := h.price ⟨hv,hb,hx⟩
  hol hv _ hb _ hx := (h.hol ⟨hv,hb,hx⟩).mono fun _ hy =>
    (mem_disc.mp hy).mono (by rw [tape_rate]; zprice [])
  lifts hv := LiftsOn.coord_iff.mpr (h.panel.lifts hv)

theorem satin {u : Dial → X → A} (h : Satin u) :
    tape.Crop 0 (fun b x => u b.dial x) :=
  Panel.crop {
    lifts hv := LiftsOn.coord_iff.mp ((h.lifts hv).comp LiftsOn.id.snd
      fun _ hx => Theory.badge_yard hx.2)
    wide hv _ _ hp _ hx := (h.hol hv hp (Theory.badge_yard hx)).mono fun _ hy =>
      ⟨Theory.badge_yard hy.1,hy.2⟩
    hol _ _ _ _ _ := by dsimp only; exact .const _
    line hl _ _ _ hx := h.arc hl (Theory.badge_yard hx)
    twist hv hv' hφ _ _ _ hx := h.twist hv hv' hφ (Theory.badge_yard hx) }
    (fun hx => h.price hx.volume (Theory.badge_yard hx.loc))

/-- Parameter-independent input. -/
theorem cloth {u : X → A}
    (hl : LiftsOn u badge)
    (hh : ∀ x ∈ badge, Hol u (hoops (1 + 3 * a₁ / 5) x))
    (hp : ∀ x ∈ badge, Price p (u x)) : tape.Crop p (fun _ x => u x) :=
  Panel.crop {
    lifts _ := LiftsOn.coord_iff.mp (hl.comp LiftsOn.id.snd fun _ hx => hx.2)
    wide _ _ _ hr _ hx := (hh _ hx).mono fun _ hy => ⟨hy.1,(mem_disc.mp hy.2).mono hr.lo⟩
    hol _ _ _ _ _ := .const _
    line _ _ _ _ _ := .const _
    twist _ _ _ _ _ _ _ := rfl }
    (fun hx => hp _ hx.loc)

namespace Spot
variable (hx : Spot b x)
include hx

theorem yard : x ∈ Capsule.yard := Theory.badge_yard hx.loc

theorem wallThin : High (s 860) (z x) := hx.loc.2

theorem offset : Price 0 (Capsule.offset x) := hx.loc.1

theorem match_disk (σ) : Match σ x := Theory.disk _ hx.yard

theorem angle (σ) : chi (disk σ x) - K.pi / 2 = -z x := by
  rw [(hx.match_disk σ).chi,z,neg_sub]

theorem slim (σ) : High (c 175) (chi (disk σ x) - K.pi / 2) := by
  rw [hx.angle]; exact hx.wallThin.neg.mono (by zprice [])

theorem atAngle (σ θ) : (leg σ).patch (b.atAngle θ) (disk σ x) :=
  ⟨hx.volume,hx.boll,(Theory.hits hx.volume σ θ hx.loc).1⟩

theorem leg (σ) : (leg σ).patch b.zero (disk σ x) := hx.atAngle σ 0

end Spot

def fasten (σ : Bool) (u : Plant Bobbin A) : Plant Peg A := fun b x => u b.zero (disk σ x)

theorem Garden.Rich.fastened {u : Plant Bobbin A} (h : (leg σ).Rich u)
    (hx : Spot b x) (θ) : u (b.atAngle θ) (disk σ x) = fasten σ u b x :=
  (Pin.neutral (Sew.strung h hx.boll) hx.volume (hx.leg σ).mem
    ((hx.slim σ).mono (by zprice [])) θ).2

theorem Garden.Crop.fasten {u : Plant Bobbin A} (h : (leg σ).Crop p u) :
    tape.Crop p (fasten σ u) :=
  Panel.crop {
    lifts hv i := (Sew.lifts h.rich hv i).comp
      (.pair LiftsOn.id.fst (.pair (.const 0) (((Theory.disk_satin σ).lifts hv).comp
        LiftsOn.id.snd fun _ hw => Theory.badge_yard hw.2)))
      (fun _ hw => ⟨hw.1,(Theory.hits hv σ 0 hw.2).1⟩)
    wide hv hb _ hp _ hx := Pin.hoops (Sew.strung h.rich hb) hv hp 0 hx
    hol hv _ hb _ hx := Sew.hol h.rich hv hb (Theory.hits hv σ 0 hx).1
    line hl _ hb _ hx := (Sew.strung h.rich hb).line hl (Theory.hits DressBasic.vol σ 0 hx).1
    twist hv hv' hφ _ hb _ hx :=
      ((Sew.strung h.rich hb).twist hv hv' hφ (Theory.hits hv' σ 0 hx).1).trans
        (h.rich.fastened (b:=⟨_,_⟩) ⟨hv,hb,hx⟩ _) }
    (fun hx => h.price (hx.leg σ))

theorem tape_recipe : tape.Crop 0 (fun b _ => b.recp) :=
  (recipe_crop (σ:=true)).fasten

theorem tape_b_inv : tape.Crop 0 (fun b _ => b.recp.b⁻¹) :=
  (recipe_inv (σ:=true)).fasten

end

/-!
# Carry an amplitude along true labels
-/

section

open ZoomCalc Wave Wave.Pr Screen Filter Garden AxK
open Catalyst (Recipe Boll)
open scoped Matrix
open scoped FastAdd

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

-- Internal development towards RibbonTheory: we use a common workspace
-- (including calculus theories) in a group of lemmas.

set_option linter.unusedSectionVars false

variable [StrandTheory] [ArcTheory]

variable [Spoke] [ElemTheory] [IntegrationTheory] [GenericTheory]
variable [Wire] [WireOK] [DressBasic] [Batten]
variable {σ k : Bool} {a : Bobbin} {x : X}

open Screen.Pulse
variable [Cal.ZoomTheory] [GlyphTheory]
open Capsule
variable [Capsule] [Hertz] [OK] [Capsule.Theory] [Pin]
variable {b : Peg} {p q : ℝ}

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def headMark (x : X) : X := mark (x 0) (rayUnit x)

def pointMark (σ : Bool) : Plant Bobbin X := fun a x => headMark (readout σ a x)

theorem Garden.patch.labelMark (hx : (tag σ).patch a x) : headMark x ∈ badge :=
  (Theory.mark hx.ticket _).badge

namespace Garden.patch

variable (hx : (leg σ).patch a x)
include hx

theorem points : Spot a.peg (pointMark σ a x) :=
  ⟨hx.volume,hx.boll,hx.spun.labelMark⟩

theorem point_offset : offset (pointMark σ a x) = nick σ a x :=
  (Theory.mark hx.spun.ticket _).offset

theorem point_wall : z (pointMark σ a x) = 0 :=
  (Theory.mark hx.spun.ticket _).wall

end Garden.patch

theorem Spot.disk_angle (hx : Spot b x) (hz : z x = 0) (σ) :
    chi (disk σ x) = wallAngle := sub_eq_zero.mp (by rw [wallAngle,hx.angle,hz,neg_zero])

theorem Spot.nick_wall (hx : Spot b x) (hz : z x = 0) (σ θ) :
    nick σ (b.atAngle θ) (disk σ x) = Capsule.offset x :=
  ((hx.atAngle σ θ).hit_label (hx.disk_angle hz σ)).1.trans
    (Theory.off_wall hx.volume σ θ hx.yard hz)

theorem Spot.point_self (hx : Spot b x) (hz : z x = 0) (σ θ) :
    pointMark σ (b.atAngle θ) (disk σ x) = x := by
  let h := hx.atAngle σ θ
  have he := (h.hit_label (hx.disk_angle hz σ)).2
  have ha : rayUnit (readout σ (b.atAngle θ) (disk σ x)) = aim x :=
    Subtype.ext (h.spun.ray_val.trans (he.trans (congrArg Subtype.val (hx.match_disk σ).aim)))
  change mark (nick σ _ _) _ = _
  rw [ha,hx.nick_wall hz,Theory.mark_eq hx.loc hz]

/-- Read the tape at the wall mark (in label coordinates). -/
def bookmark (f : Plant Peg A) : Plant Bobbin A := fun a x => f a.peg (headMark x)

def carry (σ : Bool) (f : Plant Peg A) : Plant Bobbin A :=
  fun a x => f a.peg (pointMark σ a x)

theorem fasten_carry (f : Plant Peg A) (hx : Spot b x) (hz : z x = 0) (σ) :
    fasten σ (carry σ f) b x = f b x :=
  congrArg (f b) (hx.point_self hz σ 0)

variable [Channel.Theory]
variable {T : Type} [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]

include T in
private theorem face_crop {f : Plant Peg A} (hf : tape.Crop p f)
    (hv : Vol b.dial) (hb : b.recp ∈ Boll) (hr : DialTier q b.dial) (σ) :
    Glyph (Shade.plan q) Lens.tri Beacon.pilot.width (way σ)
      (fun s _ _ n => f b (mark s n)) := by
  have hl : LiftsOn (fun w : K × KS2 => f b (mark w.1 w.2))
      ({s | Price 0 s} ×ˢ Set.univ) :=
    (hf.slow.lifts hv).comp (.pair (.const b.recp) Theory.mark_lifts)
      fun _ hw => ⟨hb, (Theory.mark hw.1 _).badge⟩
  have hh s (hs : Price 0 s) n : Hol (fun w => f b (mark w.1 w.2)) (kBall 0 s ×ˢ kBall q n) :=
    let ⟨hm,hd⟩ := Theory.mark_arc hr.lo hr.hi s hs n
    (hf.panel.wide hv hb hr (Theory.mark hs n).badge).comp hm hd
  refine Glyph.of_slice (fun s hs => Glyph.angular (glyphOK hv hr) ?_) ⟨p,?_⟩
    (hl.comp (.pair LiftsOn.id.fst LiftsOn.id.snd.snd.snd) (fun _ hx => ⟨hx.1,trivial⟩)) ?_
  · rw [(Spoke.tablet hv).tier hr]
    exact ⟨hl.comp (.pair (.const s) .id) (fun _ _ => ⟨hs,trivial⟩),
      fun n _ => (hh s hs n).comp (.pair (.const s) .id) fun _ hn => ⟨mem_kBall,hn⟩⟩
  · intro s hs _ _ _ n
    exact hf.price ⟨hv,hb,(Theory.mark hs n).badge⟩
  · intro s hs _ _ _ n
    exact (hh s hs n).comp (.pair .id (.const n)) fun _ ht => ⟨ht,mem_kBall⟩

include T in
private theorem bookmark_strung {f : Plant Peg A} (hf : tape.Crop p f)
    {R} (hb : R ∈ Boll) :
    Strung σ false (fun ξ => unwind (bookmark f) ξ R) := by
  have e ξ s θ χ (hχ : χ ∈ strip) n :
      stow σ false ξ (unwind (bookmark f) ξ R) s θ χ n = f ⟨ξ,R⟩ (mark s n) :=
    congrArg (f ⟨ξ,R⟩) (congrArg₂ mark
      (StrandTheory.off_pack σ false ξ s θ χ n hχ) (StrandTheory.rayUnit_pack _ _ _ _ _ _ _ hχ))
  constructor
  · exact ⟨p, fun ξ hv s hs θ χ hχ n => (e ξ s θ χ hχ n).symm ▸
      hf.price ⟨hv,hb,(Theory.mark hs n).badge⟩⟩
  · intro ξ hv _ hr
    exact (face_crop hf (b:=⟨ξ,R⟩) hv hb hr σ).congr (glyphOK hv hr)
      fun _ _ _ _ hχ _ => (e _ _ _ _ hχ _).symm
  · intro _ hl s hs _ _ hχ n
    simp only [e _ s _ _ hχ]
    exact hf.panel.line hl hb (Theory.mark hs n).badge
  · intro _ _ _ hv hv' hφ _ hs _ _ hχ n
    rw [e _ _ _ _ hχ,e _ _ _ _ hχ]
    exact hf.panel.twist hv hv' hφ hb (Theory.mark hs n).badge

include T in
theorem Garden.Crop.bookmark {f : Plant Peg A} (hf : tape.Crop p f) :
    (tag σ).Crop p (Unary.bookmark f) := by
  have hp {a x} (hx : (tag σ).patch a x) : Price p (Unary.bookmark f a x) :=
    hf.price ⟨hx.volume,hx.boll,hx.labelMark⟩
  refine ⟨⟨⟨p,fun ξ hv R hb θ _ hx => hp (a:=⟨ξ,R,θ⟩) ⟨hv,hb,hx⟩⟩,?_,?_,
    fun hb => bookmark_strung hf hb⟩,hp⟩
  · intro ξ hv i
    refine (hf.panel.lifts hv i).comp (.pair LiftsOn.id.fst (Theory.mark_lifts.comp
      (.pair (LiftsOn.id.snd.snd.apply 0) (lifts_dirAt.comp LiftsOn.id.snd.snd ?_))
      (fun _ hw => ⟨hw.2.2,trivial⟩))) fun _ hw =>
        ⟨hw.1, (Theory.mark hw.2.2 _).badge⟩
    intro w hw
    have hx : (tag σ).patch ⟨ξ,w.1,w.2.1⟩ w.2.2 := ⟨hv,hw⟩
    exact krad_pos_iff.mp (root_eq _ ▸ hx.pos)
  · intro ξ hv R hb θ x hx
    exact hf.panel.hol hv hb (Theory.mark hx.2 _).badge

include T in
theorem Garden.Crop.carry {f : Plant Peg A} (hf : tape.Crop p f) (σ) :
    (leg σ).Crop p (Unary.carry σ f) := hf.bookmark.pull true

theorem ray_rescale {y : X} (hx : 0 < srad x)
    {c : K} (hc : 0 < c) (he : ksp y = c • ksp x) :
    rayUnit y = rayUnit x := by
  have hr : krad (ksp y) = c * krad (ksp x) := by rw [he,krad_smul,abs_of_pos hc]
  have hp : 0 < krad (ksp y) := hr.symm ▸ mul_pos hc (root_eq _ ▸ hx)
  apply Subtype.ext
  change (KSph.toSph (ksp y)).1 = (KSph.toSph (ksp x)).1
  apply smul_right_injective _ hp.ne'
  dsimp only; rw [KSph.krad_smul_toSph,hr,mul_smul,KSph.krad_smul_toSph,he]

theorem roll_bookmark (f : Plant Peg A) (hx : (tag σ).patch a x) :
    difZ (bookmark f a) x (dialRad x) = 0 := by
  rw [← difZ_line]
  refine (difZ_congr ?_ 1).trans (difZ_const (bookmark f a x) _ _)
  refine mem_of_superset (disc_mem_nhdsZ 0) fun t ht => ?_
  have hu : |t| < 1 := by simpa using (mem_disc.mp ht).abs_lt ExactPrice.one.low
  have hc : 0 < 1+t := neg_lt_iff_pos_add'.mp (abs_lt.mp hu).1
  have hd := ray_rescale (y:=x+t • dialRad x) hx.pos hc (by
    rw [ksp_add,ksp_smul,rad_eq hx.pos.ne',ksp_ktx,add_smul,one_smul])
  change bookmark f a _ = _
  unfold bookmark headMark
  rw [hd,Pi.add_apply,Pi.smul_apply,rad_eq hx.pos.ne',ktx_zero,smul_zero,add_zero]

include T in
theorem roll_carry {f : Plant Peg A} (hf : tape.Crop p f) (hx : (leg σ).patch a x) :
    rollD σ (carry σ f) a x = 0 :=
  (rollD_read hf.bookmark.rich hx).trans (roll_bookmark f hx.spun)

end

/-!
# Tangential control in the capsule, and support
-/

section

open ZoomCalc Wave Wave.Pr Screen Filter Garden AxK
open Catalyst (Recipe Boll)
open scoped Matrix
open scoped FastAdd

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

-- Internal development towards RibbonTheory: we use a common workspace
-- (including calculus theories) in a group of lemmas.

set_option linter.unusedSectionVars false

variable [StrandTheory] [ArcTheory]

variable [Spoke] [ElemTheory] [IntegrationTheory] [GenericTheory]
variable [Wire] [WireOK] [DressBasic] [Batten]
variable {σ k : Bool} {a : Bobbin} {x : X}

open Screen.Pulse
variable [Cal.ZoomTheory] [GlyphTheory] [Channel.Theory]
open Capsule
variable [Capsule] [Hertz] [OK] [Capsule.Theory] [Pin]

open Drums (FrameTheory)
variable [FrameTheory]
variable {b : Peg} {p q : ℝ}

theorem badge_around : badge ⊆ Around := fun _ hx => hx.2.mono (by zprice [])

theorem Spot.around (hx : Spot b x) : x ∈ Around := badge_around hx.loc

/-- Inward unit normal, in the wall chart. -/
def inward (x : X) := -dr x

theorem inward_unit (hx : x ∈ Around) : inward x ⬝ᵥ inward x = 1 := by
  rw [inward,neg_dotProduct,dotProduct_neg,neg_neg,dr,dotProduct,Fin.sum_univ_succ]
  simp only [ktx_zero,zero_mul,zero_add,ktx_succ]
  exact Silk.sdir_unit hx

theorem dif_z (hx : x ∈ Around) (v) : HasDifZ z x v (inward x ⬝ᵥ v) := by
  rw [inward,neg_dotProduct,← zero_sub]
  exact (HasDifZ.const _).sub (Silk.hasDifZ_srad hx v)

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem velvet_tape {T : Type} [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]
    {u : X → A} (h : Velvet u) : tape.Crop 0 (fun _ x => u x) :=
  cloth (h.lift.mono badge_around)
    (fun _ hx => (h.hol (badge_around hx)).mono fun _ hy =>
      (mem_disc.mp hy.2).mono (by zprice []))
    (fun _ hx => h.price (badge_around hx))

theorem inward_tape : tape.Crop 0 (fun _ => inward) :=
  velvet_tape FrameTheory.velvet.dr.neg

theorem z_tape : tape.Crop (s 860) (fun _ => z) :=
  ⟨(velvet_tape FrameTheory.velvet.depth).rich, fun hx => hx.spot.wallThin.price⟩

theorem offset_tape : tape.Crop 0 (fun _ => offset) := by
  have h := Theory.offset_regular
  refine cloth (h.liftsOn.mono Theory.badge_yard) (fun _ hx => ?_) fun _ hx => hx.1
  refine (h.hol _ (Theory.badge_yard hx)).mono fun _ hy => ?_
  rw [kBall_eq_disc]; exact hy.2

theorem satin_disc {T : Type} [Reps A T] {u : Dial → X → A}
    (h : Satin u) {ξ} (hv : Vol ξ) (hx : x ∈ yard) :
    Hol (u ξ) (disc (c 174) x) :=
  (h.hol hv (.top _) hx).mono fun _ hy =>
    ⟨Theory.yard_wide hx hy, (mem_disc.mp hy).mono (by zprice [])⟩

variable {y : X}

theorem Spot.widerYard (hx : Spot b x) (hy : y ∈ disc (s 850) x) : y ∈ Capsule.yard :=
  Theory.yard_wide hx.yard ((mem_disc.mp hy).mono (by zprice []))

theorem Spot.widerDisk (hx : Spot b x) (hy : y ∈ disc (s 850) x) (σ) :
    disk σ y ∈ disc (s 845) (disk σ x) := by
  let h := Theory.disk_satin σ
  exact ((satin_disc h hx.volume hx.yard).high_sub_disc
    (fun _ ht => h.price hx.volume (Theory.yard_wide hx.yard ht))
    ((mem_disc.mp hy).mono (by zprice [])) mem_disc_self (mem_disc.mp hy)).mono (by zprice [])

theorem Spot.wider (hx : Spot b x) (hy : y ∈ disc (s 850) x)
    (hz : High (s 860) (z y)) : Spot b y := by
  let h := Theory.disk true (hx.widerYard hy)
  refine ⟨hx.volume,hx.boll,h.back ▸ Theory.on_badge hx.volume
    (Sew.enlarge hx.volume (hx.leg true).mem ((mem_disc.mp (hx.widerDisk hy true)).mono
      (by zprice []))) ?_⟩
  rw [h.chi]
  exact hz.sub_symm

theorem Garden.Crop.tangent {f : Plant Peg A} (hf : tape.Crop p f)
    (hx : Spot b x) {v} (he : inward x ⬝ᵥ v = 0) (hv : Price q v) :
    Price (p+q-s 850) (difZ (f b) x v) := by
  rw [inward,neg_dotProduct,neg_eq_zero] at he
  have hp : (0:ℝ) ≤ s 850 := by zprice []
  have hm : Set.MapsTo (Silk.retract (srad x)) (disc (s 850) x) (hoops (1+a₁) x) :=
    fun _ hy =>
      let ⟨ht,e⟩ := Silk.retract_mem hx.around hp hy
      ⟨(hx.wider ht (e.symm ▸ hx.wallThin)).loc, (mem_disc.mp ht).mono (by zprice [])⟩
  rw [← Silk.difZ_retract hx.around he (hf.holAt hx)]
  exact ((hf.panel.wide hx.volume hx.boll (.top _) hx.loc).comp
    (Silk.hol_retract hx.around hp _) hm).price_difZ_disc
      (fun _ hy => hf.price ⟨hx.volume,hx.boll,(hm hy).1⟩) mem_disc_self hv

/-- Outside the wave, with slack to absorb tiny shifts. -/
def Out (q : K) : Prop := ∀ q' : K, High 0 (q'-q) → 0.4 < |q'|

theorem Out.move {u v : K} (h : Out u) (e : High 0 (v-u)) : Out v :=
  fun _ he => h _ (he.sub_trans e)

theorem Out.far {u : K} (h : Out u) : 0.4 < |u| := h u (by simp)

theorem Out.of_gt {u : K} (h : 0.44 < |u|) : Out u := by
  intro v e
  have he : |u-v| < 0.04 := (abs_of_pos (by norm_num : (0:K) < 0.04)) ▸
    e.sub_symm.abs_lt (by zprice [])
  have h' := (abs_sub_abs_le_abs_sub u v).trans_lt he
  linarith only [h,h']

section
variable {Z : Type} {D : Garden Z}

theorem Garden.Crop.nearby {f : Plant Z K} (hf : D.Crop 0 f)
    {t} (hx : D.patch t x) (hy : y ∈ disc D.rate x) : High 0 (f t y - f t x) :=
  ((hf.hol hx).high_sub_disc (fun _ ht => hf.price (D.width hx ht)) hy mem_disc_self
    (mem_disc.mp hy)).mono (by simp)

def outside {f : Plant Z K} (hf : D.Crop 0 f) : D.Weed where
  has t x := Out (f t x)
  near hx ho := mem_of_superset (disc_mem_nhdsZ D.rate) fun _ hy =>
    ho.move (hf.nearby hx hy)

end

def fallow : tape.Weed := outside offset_tape

def distant (σ) : (leg σ).Weed := outside nick_crop

theorem Garden.patch.nick_shift (hx : (leg σ).patch a x) :
    High 0 (nick σ a x - off σ true a.dial a.angle x) :=
  (hx.iris.offset hx.mem).high (by norm_num)

theorem Spot.label_shift (hx : Spot b x) (σ θ) :
    High 0 (nick σ (b.atAngle θ) (disk σ x) - Capsule.offset x) :=
  (hx.atAngle σ θ).nick_shift.sub_trans ((Theory.hits hx.volume σ θ hx.loc).2.high (by zprice []))

theorem Garden.Seed.fasten {f : Plant Bobbin A} (hf : Seed (distant σ) p f) :
    Seed fallow p (fasten σ f) :=
  ⟨hf.toCrop.fasten, fun hx ho =>
    hf.off (hx.spot.leg σ) (Out.move ho (hx.spot.label_shift σ 0))⟩

theorem Garden.Seed.carry {T : Type} [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]
    {f : Plant Peg A} (hf : Seed fallow p f) (σ) :
    Seed (distant σ) p (carry σ f) :=
  ⟨hf.toCrop.carry σ, fun hx ho => hf.off hx.points
    (show Out (offset _) from by rw [hx.point_offset]; exact ho)⟩

end

/-!
# Normal integration on the tape
-/

open ZoomCalc Wave Wave.Pr Screen Filter Garden AxK
open Catalyst (Recipe Boll)
open scoped Matrix
open scoped FastAdd

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

-- Internal development towards RibbonTheory: we use a common workspace
-- (including calculus theories) in a group of lemmas.

set_option linter.unusedSectionVars false

variable [StrandTheory] [ArcTheory]

variable [Spoke] [ElemTheory] [IntegrationTheory] [GenericTheory]
variable [Wire] [WireOK] [DressBasic] [Batten]
variable {σ k : Bool} {a : Bobbin} {x : X}

open Screen.Pulse
variable [Cal.ZoomTheory] [GlyphTheory] [Channel.Theory]
open Capsule
variable [Capsule] [Hertz] [OK] [Capsule.Theory] [Pin]

open Drums (FrameTheory)
variable [FrameTheory]
variable {b : Peg} {p q : ℝ}

abbrev RollThin : Set K := {t | High (s 860) t}

/-- Point on the wall-normal line with specified depth. -/
def draw (x : X) (t : K) : X := x + (t - z x) • inward x

theorem draw_self (x : X) : draw x (z x) = x := by simp [draw]

theorem draw_eq (x : X) (t : K) : draw x t = Silk.retract (K.pi/2-t) x := by
  rw [draw,inward,Silk.retract,smul_neg,← neg_smul,neg_sub,z]; congr 2; ring

variable {t : K}

theorem thin_lt (ht : t ∈ RollThin) : 0 < K.pi/2-t :=
  sub_pos.mpr ((le_abs_self t).trans_lt (by
    rw [← abs_of_pos (show 0 < K.pi/2 from wallAngle_pos)]; exact High.abs_lt ht (by zprice [])))

theorem draw_disc (hx : x ∈ badge) (ht : t ∈ RollThin) : draw x t ∈ disc (s 860) x := by
  have hp := FrameTheory.velvet.dr.neg.price (badge_around hx)
  apply add_mem_disc
  exact ((High.sub ht hx.2).smul_price hp).mono (add_zero _).ge

namespace Spot
variable (hx : Spot b x)
include hx

theorem drawn (ht : t ∈ RollThin) : Spot b (draw x t) := hx.width (draw_disc hx.loc ht)

theorem draw_z (ht : t ∈ RollThin) : z (draw x t) = t := by
  rw [draw_eq,z,Silk.radius_retract hx.around (thin_lt ht).le,sub_sub_cancel]

theorem draw_i (ht : t ∈ RollThin) : inward (draw x t) = inward x := by
  unfold inward dr
  rw [draw_eq,Silk.radius_retract hx.around (thin_lt ht).le,
    Silk.sp_retract hx.around,inv_smul_smul₀ (thin_lt ht).ne']
  rfl

theorem redraw (ht : t ∈ RollThin) (u) : draw (draw x t) u = draw x u := by
  rw [draw,hx.draw_z ht,hx.draw_i ht,draw,add_assoc,← add_smul,add_comm (t-z x),
    sub_add_sub_cancel]; rfl

theorem draw_dif (ht : t ∈ RollThin) : HasDifZ (draw x) t 1 (inward (draw x t)) := by
  refine ((HasDifZ.const _).add ((HasDifZ.id.sub (.const _)).smul (.const _))).congr_value ?_
  rw [hx.draw_i ht]; simp

theorem draw_out (ht : t ∈ RollThin) (ho : fallow.has b x) : fallow.has b (draw x t) :=
  Out.move ho (offset_tape.nearby hx (draw_disc hx.loc ht))

end Spot

private theorem thin_seg (ht : t ∈ RollThin) : Set.uIcc 0 t ⊆ RollThin := by
  intro u hu
  apply High.of_abs_le ht
  exact abs_le.mpr ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans hu.1,
    hu.2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩

private theorem thin_near (ht : t ∈ RollThin) : NearZ t RollThin :=
  ⟨s 860,fun _ hu => by simpa using (mem_disc.mp hu).add ht⟩

private theorem unit_price {r} (hr : r ∈ (boxZ (0:K) 1).set) : Price 0 r := by
  rw [boxZ_set_k,Set.uIcc_of_le zero_le_one] at hr
  exact Price.one.of_abs_le (by rw [abs_of_nonneg hr.1,abs_one]; exact hr.2)

def squeeze (r : K) (x : X) := draw x (z x * r)

theorem thin_prod (hx : x ∈ badge) {r} (hr : Price 0 r) : z x * r ∈ RollThin :=
  (hx.2.mul_price hr).mono (add_zero _).ge

theorem squeeze_maps {r} (hr : Price 0 r) : Set.MapsTo (squeeze r) badge badge :=
  fun _ hx => Theory.badge_wide hx (draw_disc hx (thin_prod hx hr))

private theorem lifts_squeeze {U R : Type} [Reps U R] {S : Set U} {y : U → X} {r : U → K}
    (hy : LiftsOn y S) (hm : Set.MapsTo y S badge) (hr : LiftsOn r S) :
    LiftsOn (fun u => squeeze (r u) (y u)) S := by
  have hu := hm.mono_right badge_around
  have hz := FrameTheory.velvet.depth.lift.comp hy hu
  exact hy.add (((hz.mul hr).sub hz).smul (FrameTheory.velvet.dr.neg.lift.comp hy hu))

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f : Plant Peg A}

theorem Garden.Crop.squeeze (hf : tape.Crop p f) {r} (hr : Price 0 r) :
    tape.Crop p (fun b x => f b (squeeze r x)) := by
  refine (hf.panel.rebase (squeeze_maps hr)
    (lifts_squeeze .id (fun _ hx => hx) (.const r)) ?_).crop
    fun hx => hf.price (hx.drawn (thin_prod hx.loc hr))
  intro q hlo hhi x hx
  have hd : 0 ≤ q := (by zprice [] : (0:ℝ) ≤ 1 + 3 * a₁ / 5).trans hlo
  have hz := FrameTheory.velvet.depth.hol (badge_around hx)
  have hi := FrameTheory.velvet.dr.neg.hol (badge_around hx)
  refine ⟨(Hol.id.add (((hz.mul (.const r)).sub hz).smul hi)).mono fun _ hy =>
    disc_anti hd hy.2, fun y hy => ⟨squeeze_maps hr hy.1,?_⟩⟩
  have h (u) (hu : u ∈ badge) : High q (Unary.squeeze r u - u) :=
    (mem_disc.mp (draw_disc hu (thin_prod hu hr))).mono (hhi.trans (by zprice []))
  exact ((h y hy.1).sub_trans hy.2).sub_trans (h x hx).sub_symm

def spool (f : Plant Peg A) : Plant Peg A :=
  fun b x => ∫ᶻ r in 0..1, f b (squeeze r x)

def windup (f : Plant Peg A) : Plant Peg A := fun b x => z x • spool f b x

variable {T : Type} [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]

private theorem lifts_spool (hf : tape.Crop p f) (hx : Spot b x) :
    LiftsOn (fun r => f b (squeeze r x)) (boxZ (0:K) 1).set :=
  (hf.slow.lifts hx.volume).comp
    (.pair (.const b.recp) (lifts_squeeze (.const x) (fun _ _ => hx.loc) .id))
    fun _ hr => ⟨hx.boll, squeeze_maps (unit_price hr) hx.loc⟩

include T in
theorem Garden.Crop.spool (hf : tape.Crop p f) : tape.Crop p (spool f) := by
  have hh r (hr : r ∈ (boxZ (0:K) 1).set) := (hf.squeeze (unit_price hr)).panel
  refine Panel.crop ⟨?_,?_,?_,?_,?_⟩ ?_
  · intro _ hv
    apply LiftsOn.coord_iff.mp
    exact liftsOn_boxZ (.const _) (.const _)
      ((hf.slow.lifts hv).comp
        (.pair LiftsOn.id.fst.fst (lifts_squeeze LiftsOn.id.fst.snd (fun _ h => h.1.2)
          LiftsOn.id.snd))
        (fun _ h => ⟨h.1.1, squeeze_maps (unit_price h.2) h.1.2⟩))
  · intro _ hv hb _ hp _ hx _ hc d
    exact arc_integralZ_finite (fun _ hr => ((hh _ hr).wide hv hb hp hx).arc hc d)
      (fun _ ht => lifts_spool hf ⟨hv,hb,(d ht).1⟩)
  · intro _ hv _ hb _ hx _ hc d
    exact arc_integralZ_finite (fun _ hr => ((hh _ hr).hol hv hb hx).arc hc d)
      (fun _ ht => lifts_spool hf ⟨hv, Recipe.disc_subset hb (d ht), hx⟩)
  · intro _ hl _ hb _ hx
    exact arc_integralZ_finite (fun _ hr => (hh _ hr).line hl hb hx)
      (fun _ ht => lifts_spool hf ⟨hl.vol _ ht,hb,hx⟩)
  · intro _ _ _ hv hv' hφ _ hb _ hx
    exact integralZ_congr fun _ hr => (hh _ hr).twist hv hv' hφ hb hx
  · intro _ _ hx
    rw [← zero_add p]
    exact price_integralZ_finite (by rw [boxZ_mass_k,sub_zero]; exact .one)
      (lifts_spool hf hx) (fun _ hr => (hf.squeeze (unit_price hr)).price hx)

include T in
theorem Garden.Seed.spool (hf : Seed fallow p f) : Seed fallow p (spool f) := by
  refine ⟨hf.toCrop.spool, fun hx ho => ?_⟩
  rw [← integralZ_zero (boxZ (0:K) 1)]
  apply integralZ_congr
  intro r hr
  have ht := thin_prod hx.spot.loc (unit_price hr)
  exact hf.off (hx.spot.drawn ht) (hx.spot.draw_out ht ho)

include T in
theorem Garden.Crop.windup (hf : tape.Crop p f) : tape.Crop (s 860+p) (windup f) :=
  z_tape.smul hf.spool

include T in
theorem Garden.Seed.windup (hf : Seed fallow p f) : Seed fallow (s 860+p) (windup f) :=
  ⟨hf.toCrop.windup, fun hx ho => by rw [Unary.windup,hf.spool.off hx ho,smul_zero]⟩

theorem windup_wall (f : Plant Peg A) (b) (hz : z x = 0) : windup f b x = 0 :=
  by rw [windup,hz,zero_smul]

theorem windup_sub (f g : Plant Peg A) :
    windup (f-g) = windup f - windup g := by
  funext b x; simp only [Pi.sub_apply,windup,spool,integralZ_sub,smul_sub]

private theorem lifts_draw (hf : tape.Crop p f) (hx : Spot b x) :
    LiftsOn (fun t => f b (draw x t)) RollThin :=
  (hf.slow.lifts hx.volume).comp
    (.pair (.const b.recp)
      (.add (.const x) (.smul (.sub .id (.const (z x))) (.const (inward x)))))
    fun _ ht => ⟨hx.boll, (hx.drawn ht).loc⟩

include T in
theorem windup_eq (hf : tape.Crop p f) (hx : Spot b x) :
    windup f b x = ∫ᶻ t in 0..z x, f b (draw x t) := by
  have h := boxZ_scale (a:=(0:K)) (b:=1) (c:=z x) ((lifts_draw hf hx).mono
    (by rw [smul_zero,smul_eq_mul,mul_one,boxZ_set_k]; exact thin_seg hx.wallThin))
  rw [show Nat.card (Cart.Index K) = 1 from by change Nat.card Unit = _; simp,
    pow_one,smul_zero,smul_eq_mul,mul_one] at h
  exact h

def dip (f : Plant Peg A) : Plant Peg A := fun b x => difZ (f b) x (inward x)

theorem Garden.Crop.dip (hf : tape.Crop p f) : tape.Crop (p-s 860) (dip f) := by
  unfold Unary.dip
  simpa only [tape_rate,zero_add] using hf.along inward_tape

theorem Garden.Seed.dip (hf : Seed fallow p f) : Seed fallow (p-s 860) (dip f) :=
  ⟨hf.toCrop.dip, fun hx ho => (difZ_congr (hf.off_near hx ho) _).trans (difZ_const 0 _ _)⟩

theorem dif_draw (hf : tape.Crop p f) (hx : Spot b x) (ht : t ∈ RollThin) :
    HasDifZ (fun t => f b (draw x t)) t 1 (dip f b (draw x t)) :=
  (hx.draw_dif ht).comp (hf.holAt (hx.drawn ht))

include T in
theorem dip_windup (hf : tape.Crop p f) (hx : Spot b x) :
    dip (windup f) b x = f b x := by
  have he : (fun t => windup f b (draw x t)) =ᶠ[nhdsZ (z x)]
      fun t => ∫ᶻ u in 0..t, f b (draw x u) := by
    refine mem_of_superset (thin_near hx.wallThin) fun t ht => ?_
    change windup .. = _
    rw [windup_eq hf (hx.drawn ht),hx.draw_z ht]
    simp only [hx.redraw ht]
  have h := (difZ_congr he 1).trans (hasDifZ_primitive (lifts_draw hf hx)
    (thin_seg hx.wallThin) (thin_near hx.wallThin)).difZ
  rwa [(dif_draw hf.windup hx hx.wallThin).difZ,draw_self] at h

include T in
theorem windup_dip (hf : tape.Crop p f) (hx : Spot b x) :
    windup (dip f) b x = f b x - f b (draw x 0) := by
  rw [windup_eq hf.dip hx, integralZ_eq_sub
    ((lifts_draw hf hx).mono (thin_seg hx.wallThin))
    ((lifts_draw hf.dip hx).mono (thin_seg hx.wallThin)) ?_,draw_self]
  exact fun _ ht => dif_draw hf hx (thin_seg hx.wallThin (Set.uIoo_subset_uIcc_self ht))

def flatten (f : Plant Peg A) : Plant Peg A := fun b x => f b (draw x 0)

theorem Garden.Crop.flatten (hf : tape.Crop p f) : tape.Crop p (flatten f) :=
  (hf.squeeze Price.zero).congr fun _ => by rw [Unary.squeeze,mul_zero]; rfl

theorem Garden.Seed.flatten (hf : Seed fallow p f) : Seed fallow p (flatten f) :=
  ⟨hf.toCrop.flatten, fun hx ho => hf.off (hx.spot.drawn High.zero) (hx.spot.draw_out High.zero ho)⟩

theorem dip_flatten (hf : tape.Crop p f) (hx : Spot b x) :
    dip (flatten f) b x = 0 := by
  have he : (fun t => flatten f b (draw x t)) =ᶠ[nhdsZ (z x)] fun _ => flatten f b x :=
    mem_of_superset (thin_near hx.wallThin) fun _ ht => congrArg (f b) (hx.redraw ht 0)
  have h := (difZ_congr he 1).trans (difZ_const ..)
  rwa [(dif_draw hf.flatten hx hx.wallThin).difZ,draw_self] at h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary
