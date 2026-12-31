module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.FolioTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.RSiloInvoiceTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BYearPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# The static and actual accounts

Here we construct the invoice order of a campaign (in particular its
two static ledgers), and show how to prove the guarantees of `FolioTheory`
given a successful run — audited, wide at the cut, and peelable as
appropriate. The rest of the proof verifies these hypotheses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section

open ZoomCalc

section
variable [Request] [Design] [Forecast] [Zoom]
open Score Set

namespace Venue

namespace File

/-! ## Order and ledgers -/

variable (e : Venue) (r : Visitor e.toParcel) (s : OrderSheet e.y) (v : K)

abbrev plan := e.standing.plan
abbrev batch := (plan e).beforeRank e.j

/-- The guest and tone receipts. -/
def riders : Invoice.Riders (plan e) where
  guest _ := r.receipt v
  tone _ _ _ := Tuning.receipt e.page (e.tone v)

/-- All panels as well. -/
def order :=
  (riders e r v).order ((plan e).years e.standing.mileage)
    ((e.playCast r).tape v) (e.standing.play s v)

theorem toned : Invoice.Toned (e.standing.play s v) :=
  fun i _ _ h => congrArg (e.standing.panel s i v) (h _ (0 : Fin 1))

theorem stable : (order e r s v).Stable :=
  (toned e s v).stable _ _ _

/-- Panels at earlier ranks are unchanged. -/
theorem stays {e : Venue} {b s} (h : e.Stays b s)
    (θ : Clocks (plan e).tune.key) {c} (hc : c ∈ e.through e.j)
    (hlt : c.rank < e.j) (r : Visitor e.toParcel) :
    (order e r s v).panel ⟨.now,c,hc⟩ θ = ⟨e.y,c,e.nowStage v,b v c⟩ :=
  congrArg _ (congrFun (congrFun
    (h c fun hb => hlt.ne (Parcel.mem_active.mp hb).2) v) (θ e.standing.note))

theorem constant {e : Venue} {b s} (h : e.Stays b s) (r : Visitor e.toParcel) :
    (order e r s v).Constant (batch e) := by
  rintro ⟨_|_,c,hc⟩ hi θ θ'
  · rfl
  · have lt : c.rank < e.j := ((Crown.Plan.pen_through ..).mp hi).resolve_left (by simp)
    rw [stays v h θ hc lt, stays v h θ' hc lt]

theorem visit :
    Invoice.Ledger.visit (plan e) (order e r s v).guest =
      [.guest _ (r.receipt v)] := by
  rw [Invoice.Ledger.visit, dite_eq_left (show (plan e).visits by rfl)]
  rfl

/-- Later peel ends here. -/
theorem later {e : Venue} {b s} (h : e.Stays b s) (r : Visitor e.toParcel) :
    (order e r s v).take (batch e) 0 = e.ledger r b (e.below e.j) v := by
  have cut : (plan e).now.filter (fun c => c.rank < e.j) = e.below e.j := by
    ext
    change _ ∈ (e.through e.j).filter _ ↔ _
    rw [Finset.mem_filter, Parcel.mem_through, Parcel.mem_below]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩⟩
  refine ((order e r s v).take_through _ _).trans
    (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl (visit e r s v))
      (Invoice.Ledger.cells_congr cut ?_))
  exact fun _ _ hc => congrArg Invoice.Entry.pen
    (stays v h _ _ (Parcel.mem_below.mp hc).2 r)

/-- Early comparison at bare cut. -/
theorem early (g b) :
    (order e r (baseSheet e.y g b) v).take (plan e).bare 0 =
      e.ledger r b (e.through e.j) v := by
  rw [Invoice.Order.take_bare, Invoice.Order.ledger, Invoice.Ledger.collection, visit]
  rfl

/-! ## Actual run -/

open Plate Pen

/-- Where to find this run in the grammar. -/
structure Shelf (e : Venue) where
  hall : Score.Hall (Stamp e.toParcel) ℕ Unit
  lines : Lines (plan e).tune (Stamp e.toParcel) ℕ Unit
  cuts : Cuts (plan e).tune (Stamp e.toParcel) ℕ Unit
  inputs : Inputs (plan e).tune (Stamp e.toParcel) ℕ Unit

variable [Press] [Chief]
variable {e}

def run (h : Shelf e) : Peel.Show (plan e).tune (Stamp e.toParcel) ℕ where
  hall := h.hall
  lines := h.lines
  cuts := h.cuts
  inputs := h.inputs
  index := 0
  degree := e.y.depth
  receipts v := (order e r s v).receipts
  world := e.world

/-- Match the shelf with this play at the case of interest. -/
structure Reading (h : Shelf e) : Prop where
  score (v : K) : (run r s h).score v = (e.playCast r).score v
  ink (v : K) : (run r s h).ink v = (e.playCast r).ink s v
  audit (v : K) : ((run r s h).score v).Audit ((run r s h).ink v)
    e.y.depth (order e r s v).receipts e.world

namespace Reading

variable {r s} {h : Shelf e}

theorem metric (a : Reading r s h) :
    (run r s h).metric univ v = s.bed.cx v := by
  refine ((a.audit v).terminal _).trans ?_
  rw [a.ink]
  exact e.eval_series s v

theorem bed (a : Reading r s h) :
    (run r s h).g univ = s.bed := by
  funext v x i j
  rw [Peel.Show.g,a.metric]
  exact KC.ofK_re _

theorem payout_e (a : Reading r s h) :
    (run r s h).eff univ = (e.earn r s).1 := by
  funext v x
  rw [Peel.Show.eff, a.score, a.ink]
  exact (Cast.reply_fst ..).symm

theorem payout_h (a : Reading r s h) :
    (run r s h).action univ = (e.earn r s).2 := by
  funext v z
  rw [Peel.Show.action, a.score, a.ink]
  exact (Cast.reply_snd ..).symm

theorem payout_graph (a : Reading r s h) :
    (run r s h).graph univ = fun v => (e.payout r s v).graph := by
  unfold Peel.Show.graph Peel.Show.H
  rw [a.bed, a.payout_h]; rfl

end Reading

variable (e)

abbrev notes := (plan e).tune.cut (batch e)
abbrev bare := (plan e).tune.cut (plan e).bare

section
omit [Press] [Chief]
theorem notes_lower : IsLowerSet (notes e) :=
  Tune.cut_lower ((plan e).bare_beforeRank e.j).1

theorem bare_lower : IsLowerSet (bare e) :=
  Tune.cut_lower (plan e).lower_bare

theorem notes_bare : notes e ⊆ bare e :=
  fun _ ha => ((plan e).bare_beforeRank e.j).2 ha
end

abbrev premium : ℝ := 0.98 * e.y.cheap e.j

variable {e}

/-- Verification requirements. Quiet tone when air off. Premium
peel only when stock of retained pens is static. -/
structure Verification (l : Lease) (h : Shelf e) : Prop extends Reading r s h where
  valid (v : K) : (order e r s v).Valid e.world
  visible (v : K) : ((order e r s v).ledger 0).Visible e.world
  purified {v : K} {U q} : e.Ward s v U q →
    ((order e r s v).receipts.bill univ 0).Purified e.world U q ∧ q ≤ e.world.e
  ok : (run r s h).OK
  period {v v' : K} {t z} : e.group.Jump v v' t z → (run r s h).Period v v' t z
  width : (run r s h).Width e.afterWidth (batch e)
  tone (v : K) (x) : x ∉ l.air v → (run r s h).Quiet (bare e) v x
  still {v : K} {x} : e.Subdued l v x →
    ∀ y ∈ disc e.world.w x, (run r s h).Quiet (notes e) v y
  clear {v : K} {z} : z ∈ sphere → e.GlassReady v z →
    ((run r s h).reserve (batch e)).clear v z
  peel {coat} : e.Stays coat s →
    (run r s h).Stage (batch e) e.afterWidth e.plateWidth (premium e)
  price : e.burden ≤ premium e - 10^6 * e.world.w
  sound : e.Sound l.S s.bed
  tolerances : e.y.tol ≤ e.burden ∧ e.z.tol ≤ e.burden

namespace Verification

variable {r s} {l : Lease} {h : Shelf e}

section

variable [Peel.DirtyTheory] [RawTheory]

theorem ward {v : K} {U q} (a : Verification r s l h)
    (hw : e.Ward s v U q) (p) :
    Raw.PriceOn U p ((e.earn r s).1 v) →
    Raw.PriceOn U (min q (p + e.world.gain))
      (Raw.div (s.bed.cx v) ((e.earn r s).1 v)) := by
  rw [← a.payout_e, ← a.metric]
  obtain ⟨hp,hq⟩ := a.purified hw
  exact hp.recovers a.ok.ok hq ((a.audit v).layer isLowerSet_univ 0)

theorem earn_back {v : K} {U p q} (a : Verification r s l h)
    (hw : e.Ward s v U q) (hp : p + e.world.w ≤ q)
    (hend : Raw.PriceOn U p (e.payout r s v).E) :
    Raw.PriceOn U p ((run r s h).eff (notes e) v) := by
  obtain ⟨hpure,hq⟩ := a.purified hw
  change Raw.PriceOn U p ((e.earn r s).1 v) at hend
  rw [← a.payout_e] at hend
  exact (a.audit v).price_cut isLowerSet_univ (notes_lower _) (subset_univ _)
    hpure hq hp hend (fun _ _ => rfl)

end

variable [Peel.ShineTheory]

theorem film (a : Verification r s l h) :
    Prize.Film e.afterWidth e.world.r s.bed (fun v z => ((e.earn r s).2 v z).re) := by
  rw [← a.bed, ← a.payout_h]
  exact (a.ok.terminal a.width).film

end Verification

/-! ## Reading a static result -/

def printout (h : Shelf e) (cut : Set (plan e).tune.Note) : Prize K KC :=
  Prize.issue ((run r s h).g cut v) ((run r s h).eff cut v) ((run r s h).action cut v)

variable [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [ShellTheory]
variable [RawTheory] [Invoice.Guarantee]

/-- The frame in a `Slip` forces energy-graph agreement at full
price whenever we can validate an answer there ourselves. -/
theorem slide {g : Prize.BedFn K} {l : Invoice.Ledger} {W : World} {E H w p}
    (fr : Prize.Frame w p g (fun z => (H z).re))
    (ans : Invoice.Answer l W (Peel.castBed g) E H)
    (vis : l.Visible W) (band : fullBand ⊆ W.Ω) :
    Slip W l g (Prize.issue g E H) ∧ ∀ f, Slip W l g f →
      Close W.e f (Prize.issue g E H) := by
  refine ⟨⟨_,_,rfl,ans.layer,_,_,fr⟩, ?_⟩
  rintro _ ⟨E',H',rfl,lay,_,_,fr'⟩
  have ans' : Invoice.Answer l W (Peel.castBed g) E' H' := {ans with layer := lay}
  obtain ⟨ee,eh⟩ := ans'.agree_of_eq ans W.wide_univ W.views_univ
    (.univ ans.valid (.inl vis)) rfl
  refine ⟨Raw.priceOn_univ.mp ee, fun z hz => fr.compare fr' hz (by rw [sub_self]; exact High.zero) ?_⟩
  rw [← sub_zero ((H' _).re), ← fr.zero hz, ← KC.sub_re]
  exact (eh _ (band (fr.band_read hz))).re

namespace Verification

variable [Peel.ShineTheory] {r s} {l : Lease} {h : Shelf e}

theorem static_read (a : Verification r s l h)
    {u} (hu : (plan e).FullCut u) (hu' : notes e ⊆ (plan e).tune.cut u) {led}
    (eql : (order e r s v).take u 0 = led) :
    let c := (plan e).tune.cut u
    Slip e.world led ((run r s h).g c v) (printout r s v h c) ∧
      ∀ f, Slip e.world led ((run r s h).g c v) f →
        Close e.world.e f (printout r s v h c) := by
  subst led
  have shine := a.ok.shines.shining a.width (Tune.cut_lower hu.1) hu'
  refine slide (shine.film.frame v) ?_
    (fun _ he => a.visible v _ (Invoice.Order.take_subset he)) a.ok.port
  rw [shine.cast]
  exact (a.valid v).answer_take (a.audit v) hu 0

theorem entry {g b} (a : Verification r (baseSheet e.y g b) l h)
    (air : ∀ v, l.air v = ∅) (f)
    (slip : Slip e.world (e.ledger r b (e.through e.j) v) (g v) f) :
    Close e.world.e (e.payout r (baseSheet e.y g b) v) f := by
  let d := run r (baseSheet e.y g b) h
  have quiet (x) : d.Quiet (bare e) v x := a.tone _ _ (by simp [air])
  have pair (x) := a.ok.shines.exact (bare_lower _) (quiet x)
  have eq : g v = d.g (bare e) v := by
    funext x
    rw [show d.g (bare e) v x = (baseSheet e.y g b).bed v x from
      ((pair x).1.trans (congrFun (congrFun a.bed v) x))]
    simp [OrderSheet.bed,baseSheet]
  rw [eq] at slip
  have cl := (a.static_read v (plan e).bare_bare (notes_bare _) (early ..)).2 f slip
  constructor
  · change Price _ ((e.earn _ _).1 v - _)
    rw [← a.payout_e, ← funext (fun x => (pair x).2)]
    exact cl.density.sub_symm
  · intro z hz
    rw [Pi.sub_apply, ← congrFun a.payout_graph v]
    exact ((a.ok.quiet_graph a.width (bare_lower _) (notes_bare _) hz
      (fun x _ => quiet x)).sub_symm).sub_trans (cl.graph z hz).sub_symm

/-! ## Exit by peeling -/

theorem exit [Peel.Theory] [Peel.DirtyTheory] {b}
    (a : Verification r s l h) (hc : e.Stays b s) : ∃ g u, e.Exit r l b s g u := by
  let d := run r s h
  let bed := d.g (notes e)
  have stat (v) := a.static_read v ((plan e).bare_beforeRank e.j) Subset.rfl (later v hc r)
  have sh := a.ok.shining a.width
  have took := (a.peel hc).peel
  have change (v) : Price e.burden (bed v - s.bed v) := by
    rw [← a.bed]
    exact (took.bed v).mono a.price
  refine ⟨bed,fun v => printout r s v h (notes e), {
    slip := fun v => (stat v).1
    compare := fun v => (stat v).2
    sound := {
      healthy := sh.film.healthy
      width := sh.film.body
      turns := fun _ _ _ _ hj => sh.pushes (a.period hj)
      now := fun v x => ((change v x).mono a.tolerances.1).sub_trans (a.sound.now v x)
      ahead := fun v x => ((change v x).mono a.tolerances.2).sub_trans (a.sound.ahead v x)
    }
    uniform := sh.uniform
    joint := sh.joint
    like := fun _ _ _ _ hj => (sh.like (a.period hj)).2
    change := change
    close := ?_
    quiet := ?_
    quiet_graph := ?_
    ward := fun _ _ _ _ => a.earn_back
    bridge := ?_
  }⟩
  · intro v
    constructor
    · change Price _ (_ - (e.earn _ _).1 v)
      rw [← a.payout_e]
      exact (took.density v).mono a.price
    · rw [← congrFun a.payout_graph v]
      exact ((a.peel hc).paid v).mono a.price
  · intro v x quiet
    change _ ∧ _ = (e.earn _ _).1 v x
    rw [← a.bed, ← a.payout_e]
    exact a.ok.shines.exact (notes_lower _) (a.still quiet _ mem_disc_self)
  · intro v z hz quiet
    rw [← congrFun a.payout_graph v]
    exact a.ok.quiet_graph a.width (notes_lower _) Subset.rfl hz (a.still quiet)
  · rw [← a.payout_graph]
    intro P hP
    obtain ⟨Q,hQ,m⟩ := took.bridge hP
    exact ⟨Q,hQ, {
      same := m.same
      s := fun v => (m.s v).mono a.price
      target := fun v => (m.target v).mono a.price
      fit := fun hz hp g => m.fit hz hp (a.clear hz g)
      flat := fun hz q => m.flat hz (a.still q)
      keep := fun hj => m.keep (a.period hj)
    }⟩

end Verification
end File
end Venue

end

open Venue.File

theorem folioOfVerification [Peel.Theory] [Peel.DirtyTheory] [Peel.ShineTheory]
    [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [Plate.ShellTheory]
    [RawTheory] [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief] [Invoice.Guarantee]
    (h : ∀ [Zoom] {e : Venue} {r l s}, e.Campaign r l s → r.FolioReady →
      ∃ k, Verification r s l k) :
    FolioTheory where
  ward c rr := (h c rr).choose_spec.ward
  entry c rr air v := (h c rr).choose_spec.entry v air
  film c rr := (h c rr).choose_spec.film
  peel c rr := (h c rr).choose_spec.exit

end

/-!
## Optical guards

For later verification of the shelf hypotheses. At active notes, to
peel through a sphere aperture, we can use clearance evaluated on
the **nominal** shell; the glass germ extends even over the errors
involved in crossing with actual beds.

We only need the germ where a pad or mast is high, as appropriate
to the note. Where they are low we will use a quiet grammar property,
by stability of their values. This also preserves quiet locations
independently of the aperture. Tone is clear automatically.
-/

section
namespace Venue.File

open Pen Plate Set ZoomCalc

variable [Request] [Design] [Forecast] [Zoom] (e : Venue)

structure Window (g : Film) : Prop where
  layout : e.Horizon
  healthy (v x) : Healthy (g v x)
  near (v x) : Price e.y.tol (g v x - e.nom v x)
  lo : 0 < e.y.charge
  glass : 1000 * e.y.charge < e.y.tol
  tone : e.page.s 18000 ≤ e.y.tol
  cost : 0 ≤ e.dawn
  wide : e.y.tol ≤ e.world.w - e.dawn

variable {e} {g : Film} (w : Window e g)

namespace Window
include w

theorem wt : e.y.tol ≤ e.world.w := by linarith only [w.cost,w.wide]

theorem tol : 0 < e.y.tol := by linarith only [w.glass,w.lo]

variable {v : K} {y z : Pt K} {τ : K}

section
variable [Silo.Warden.LowTheory]

attribute [local irreducible] Prize.N

theorem nom_exact (hz : z ∈ band) : ExactPrice 0 (Prize.N (e.nom v) z) := by
  unfold Prize.N
  exact (w.layout.nom.healthy v _).root_exact hz

theorem shell_exact (hz : z ∈ band) :
    ExactPrice 0 (shell (Prize.N (e.nom v)) z).2 :=
  Prize.hang_band hz (w.nom_exact hz).price.neg

theorem match_self (hy : y ∈ band) (ht : Price e.world.w (τ + Prize.N (g v) y)) :
    Price e.y.tol (τ - -Prize.N (e.nom v) y) := by
  rw [← sub_neg_eq_add] at ht
  refine (ht.mono w.wt).sub_trans ?_
  rw [neg_sub_neg]
  apply Price.sub_symm
  unfold Prize.N
  exact (w.layout.nom.healthy v _).root_lip (w.healthy v _) hy (w.near v _)

open scoped Matrix

omit [Request] [Design] [Forecast] [Silo.Warden.LowTheory] w in
private theorem quad_bound {A : Rotate.RM} {p q : K4} {a}
    (ha : Price 0 A⁻¹) (hp : Price 0 p) (hz : quadForm A p = 0)
    (hq : Price a (q-p)) (h : 0 ≤ a) : Price a (quadForm A q) := by
  have : Price 0 q := by
    rw [← sub_add_cancel q p]; exact (hq.mono h).add hp
  rw [← sub_zero (quadForm A q), ← hz]
  unfold quadForm
  refine Price.sub_trans (b := p ⬝ᵥ A⁻¹ *ᵥ q) ?_ ?_
  · rw [← sub_dotProduct]
    zprice [this, hq, ha]
  · rw [← dotProduct_sub, ← Matrix.mulVec_sub]
    zprice [hp, hq, ha]

theorem tone_active [Tuning.Theory] (hy : y ∈ band)
    (ht : Price e.world.w (τ + Prize.N (g v) y)) :
    (e.pilot v).device.χ (hang y τ) = 1 := by
  have p := w.match_self hy ht
  have small : Price 0 τ := by
    rw [← sub_add_cancel τ (-Prize.N (e.nom v) y)]
    exact (p.mono w.tol.le).add (w.nom_exact hy).price.neg
  refine Tuning.Theory.active (Prize.hang_band hy small)
    (Price.mono ?_ w.tone)
  have h := w.layout.nom.healthy v y.1
  refine quad_bound h.inv_price (w.shell_exact (v := v) hy).price ?_ ?_ w.tol.le
  · unfold Prize.N
    exact h.root_quad _
  · change Price _ (ktx τ y.2 - ktx (-Prize.N (e.nom v) y) y.2)
    rw [← ktx_sub]
    exact p.ktx (by rw [sub_self]; exact .zero)

variable [ArcTheory]

theorem variation (v : K) (hz : z ∈ band) (hy : y ∈ disc e.world.w z) :
    Price e.y.tol (Prize.N (e.nom v) y - Prize.N (e.nom v) z) := by
  have j := Prize.joint_N w.cost w.layout.nom.healthy w.layout.nom.width
  suffices a : (v,y) ∈ disc e.dawn (v,z) ∧ Price e.world.w ((v,y) - (v,z)) by
    exact ((j.hol (v,z) hz).price_sub_disc
      (fun _ k => (w.nom_exact (disc_subset_band hz w.cost k.snd)).price)
      a.1 mem_disc_self a.2).mono (by rw [zero_add]; exact w.wide)
  have le : e.dawn ≤ e.world.w := by linarith only [w.wide,w.tol]
  have p : (v,y) ∈ disc e.world.w (v,z) := by
    rw [disc_prod]
    exact ⟨mem_disc_self,hy⟩
  exact ⟨disc_anti le p,(mem_disc.mp p).price⟩

theorem close (hz : z ∈ band) (hy : y ∈ disc e.world.w z)
    (ht : Price e.world.w (τ + Prize.N (g v) y)) :
    hang y τ ∈ disc (1000 * e.y.charge) (shell (Prize.N (e.nom v)) z) := by
  have pt : Price e.y.tol (τ - -Prize.N (e.nom v) z) := by
    refine (w.match_self (disc_subset_band hz (w.tol.le.trans w.wt) hy) ht).sub_trans ?_
    rw [neg_sub_neg]
    exact (w.variation v hz hy).sub_symm
  rw [disc_prod]
  refine ⟨disc_anti (w.glass.le.trans w.wt) hy.fst, mem_disc.mpr ?_⟩
  change High _ (ktx τ y.2 - ktx (-Prize.N (e.nom v) z) z.2)
  rw [← ktx_sub]
  exact (pt.high w.glass).ktx (disc_anti (w.glass.le.trans w.wt) hy.snd)

omit w [Silo.Warden.LowTheory] [ArcTheory] [Request] [Design] [Forecast] in
private theorem slice {f : (Unit → K) → Full K → K} {u x r}
    (h : Hol (Function.uncurry f) (disc r (u,x))) :
    Hol (f u) (disc r x) :=
  h.comp (.pair (.const u) .id) (fun _ k => by
    rw [disc_prod]; exact ⟨mem_disc_self,k⟩)

theorem extend {c} (hc : c ∈ e.now) (i) (hz : z ∈ band)
    (h : ∀ᶠ y in nhdsZ (shell (Prize.N (e.nom v)) z), (e.glass c v).χ i y = 1)
    (hy : y ∈ disc e.world.w z)
    (ht : Price e.world.w (τ + Prize.N (g v) y)) :
    (e.glass c v).χ i (hang y τ) = 1 := by
  let z' := shell (Prize.N (e.nom v)) z
  have reg : Hol ((e.glass c v).χ i) (disc (1000 * e.y.charge) z') := by
    have low : Low (e.gear c).b z'.2 := (w.shell_exact hz).low.mono w.lo.le
    exact slice (((w.layout.now_cell hc).deserves.χ i).hol (fun _ => v) z'.1 z'.2 low)
  exact reg.eqOn_disc_of_eventuallyEq (.const 1) h (w.close hz hy ht)

end

variable [ArcTheory]

private theorem below {f : (Unit → K) × K4 → K}
    (h : UniformZ e.y.charge f) (cost : ∀ z, f z ∈ Icc 0 1) {u x y}
    (lo : f (u,x) < 0.24) (hy : y ∈ disc e.world.w x) :
    f (u,y) < 1/4 := by
  have pair : (u,y) ∈ disc e.world.w (u,x) := by
    rw [disc_prod]; exact ⟨mem_disc_self,hy⟩
  have big : e.y.charge < e.world.w := by linarith only [w.wt,w.lo,w.glass]
  have cost' z : Price 0 (f z) := Price.one.of_abs_le (by
    rw [abs_of_nonneg (cost z).1,abs_one]; exact (cost z).2)
  have dif : High 0 (f (u,y) - f (u,x)) :=
    ((h.hol _).price_sub_disc (fun z _ => cost' z)
      (disc_anti big.le pair) mem_disc_self (mem_disc.mp pair).price).high
        (by rw [zero_add]; exact sub_pos.mpr big)
  have low : Low 0 (1/100 : K) := by zprice []
  have bd := dif.abs_lt low
  rw [abs_of_pos (by norm_num : (0:K) < 1/100)] at bd
  exact lt_of_lt_of_eq (lt_of_lt_of_le (sub_lt_iff_lt_add.mp (abs_lt.mp bd).2)
    (add_le_add le_rfl lo.le)) (by norm_num)

theorem pad {c} (hc : c ∈ e.now) (b) {x y}
    (lo : ((e.stave c v).wing b).chart.pad x < 0.24) (hy : y ∈ disc e.world.w x) :
    ((e.stave c v).wing b).chart.pad y < 1/4 :=
  let h := ((w.layout.now_cell hc).quality.wing b).chart
  w.below h.pad (fun z => (h.legal z.1).pad _) (u := fun _ => v) lo hy

theorem mast {c} (hc : c ∈ e.now) {x y}
    (lo : (e.mast c v).mark x < 0.24) (hy : y ∈ disc e.world.w x) :
    ¬(e.mast c v).Afloat y := by
  have h := (w.layout.now_cell hc).mast
  intro ha
  have q : (1:K)/4 ≤ (e.mast c v).mark y := by
    simpa only [map_div₀,map_one,map_ofNat] using ha (1/4) (by norm_num)
  exact not_lt.mpr q (w.below h.mark (fun z => (h.legal z.1).mark _) (u := fun _ => v) lo hy)

omit [ArcTheory] in
theorem tile {c} (hc : c ∈ e.now) {x}
    (hi : 0.24 ≤ (e.mast c v).mark x) :
    (e.stave c v).tiled = true := by
  have h := w.layout.now_cell hc
  rw [(h.legal v).tiled]
  by_contra hn
  have m : (e.mast c v).mark = 0 :=
    (h.mast.legal (fun _ => v)).untiled (Bool.eq_false_iff.mpr hn)
  rw [m, Pi.zero_apply] at hi
  norm_num at hi

end Window

variable [Press] [Chief] {r : Visitor e.toParcel} {s : OrderSheet e.y} {h : Shelf e}

abbrev mask (r : Visitor e.toParcel) (s : OrderSheet e.y) (a : (plan e).tune.Note) (v : K) :=
  ((order e r s v).receipts a 0).pilot.device.χ

inductive Guarded (r : Visitor e.toParcel) (s : OrderSheet e.y) (l : Lease)
    (h : Shelf e) (a : (plan e).tune.Note) (v : K) : Prop
  | tone (eq : mask r s a v = (e.pilot v).device.χ)
      (quiet : ∀ x, x ∉ l.air v → (run r s h).Silent a v x)
  | pad {c} (hc : c ∈ e.active e.j)
      (eq : mask r s a v = fun z => ((e.glass c v).χH z : KC))
      (quiet : ∀ x, (∀ b, ((e.stave c v).wing b).chart.pad x < 1/4) →
        (run r s h).Silent a v x)
  | mast {c} (hc : c ∈ e.active e.j)
      (eq : mask r s a v = fun z => ((e.glass c v).χT z : KC))
      (quiet : ∀ x, ¬(e.mast c v).Afloat x → (run r s h).Silent a v x)

variable [ArcTheory] {a : (plan e).tune.Note} {v : K} {l : Lease}

theorem Guarded.still (h₁ : Guarded r s l h a v) {x} (q : e.Subdued l v x)
    (w : Window e ((run r s h).g univ)) {y} (hy : y ∈ disc e.world.w x) :
    (run r s h).Silent a v y := by
  cases h₁ with
  | tone _ k => exact k y (q.air y hy)
  | pad hc _ k =>
    exact k y fun b => w.pad (Parcel.mem_active.mp hc).1 b (q.pad _ hc b) hy
  | mast hc _ k =>
    exact k y (w.mast (Parcel.mem_active.mp hc).1 (q.mast _ hc) hy)

theorem Guarded.clear [Tuning.Theory] [Silo.Warden.LowTheory]
    (h₁ : Guarded r s l h a v) {z} (hz : z ∈ sphere) (g : e.GlassReady v z)
    (w : Window e ((run r s h).g univ)) :
    (run r s h).Clear a v z := by
  have hz' := Peel.sphere_band hz
  cases h₁ with
  | tone eq =>
    right
    intro y hy τ ht
    change mask _ _ _ _ _ = _
    rw [eq]
    exact w.tone_active (Peel.sphere_band hy.1) ht
  | @pad c hc eq k =>
    have hc' := (Parcel.mem_active.mp hc).1
    by_cases b : ∃ b, 0.24 ≤ ((e.stave c v).wing b).chart.pad z.1
    · right
      obtain ⟨b,hb⟩ := b
      intro y hy τ ht
      have r : (e.glass c v).χH (hang y τ) = 1 :=
        w.extend hc' (some b) hz' (g.pad _ hc b hb) hy.2 ht
      change mask _ _ _ _ _ = _
      simp only [eq,r]; exact map_one (algebraMap K KC)
    · left
      push Not at b
      exact fun _ hy => k _ fun i => w.pad hc' i (b i) hy
  | @mast c hc eq k =>
    have hc' := (Parcel.mem_active.mp hc).1
    by_cases b : 0.24 ≤ (e.mast c v).mark z.1
    · right
      intro y hy τ ht
      have r : (e.glass c v).χT (hang y τ) = 1 :=
        w.extend hc' none hz' (g.mast _ hc (w.tile hc' b) b) hy.2 ht
      change mask _ _ _ _ _ = _
      simp only [eq,r]; exact map_one (algebraMap K KC)
    · left
      exact fun _ hy => k _ (w.mast hc' (lt_of_not_ge b) hy)

end Venue.File
end

/-! ## Expenditure comparisons -/

section
namespace Venue.File

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom]

structure Budget (e : Venue) : Prop where
  plate : 100 * e.afterWidth ≤ e.plateWidth
  width : e.plateWidth ≤ e.world.w
  reserve : e.world.w ≤ e.world.r
  deposit : 10^7 * e.world.w ≤ premium e
  room : premium e ≤ e.world.e
  price : e.burden ≤ premium e - 10^6 * e.world.w
  tolerances : e.y.tol ≤ e.burden ∧ e.z.tol ≤ e.burden
  ward : 11.5 * e.z.P 31 + 10^6 * e.world.w ≤ e.world.e
  aheadMargin (c) :
    0.99 * e.z.cheap c.rank + 10^6 * e.world.w ≤
      e.z.cheap c.rank - e.z.pen c 900000
  aheadWide (c) : e.y.aim e.j 10 ≤ e.z.pen c 0
  nowFee (c) : e.y.pen c 900000 ≤ e.y.f * Design.c 180

namespace Budget
open scoped XPay

omit [Zoom] in
private theorem widths (y : Year) (p : Year.Page) (i) :
    y.B0 ≤ y.width p i ∧ y.width p i ≤ y.x * c 150 :=
  ⟨(y.width_bounds ..).1, (y.width_bounds ..).2.le⟩

variable {e : Venue} (ho : e.Horizon)

include ho

theorem record : Budget e := by
  have hx : e.z.x = e.y.f := ho.long.2
  have hn : e.y.menu.Next e.z.menu := ho.long.1
  have g :
      e.plateWidth ≤ e.world.w ∧ e.world.w ≤ e.world.r ∧ 10^7 * e.world.w ≤ premium e ∧
      premium e ≤ e.world.e ∧ 10^6 * e.world.w ≤ 0.01 * e.y.cheap e.j ∧
      (e.y.tol ≤ e.burden ∧ e.z.tol ≤ e.burden) ∧
      11.5 * e.z.P 31 + 10^6 * e.world.w ≤ e.world.e := by
    dsimp only
    xpay e.y.pos [hx, hn, YearPrice.p_bounds e.y e.j, YearPrice.p_bounds e.z 31,
      widths e.y (Year.guardPage e.j) 10]
  obtain ⟨a,b,u,d,hp,f,g⟩ := g
  refine ⟨by yearprice [],a,b,u,d,?_,f,g,?_,?_,?_⟩
  · unfold burden premium
    linarith only [hp]
  · intro j
    have h : 10^6 * e.world.w + e.z.pen j 900000 ≤ 0.01 * e.z.cheap j.rank := by
      dsimp only
      xpay e.z.pos [YearPrice.p_bounds e.z j.rank, widths e.z (Year.penPage j) 900000]
    linarith only [h]
  · intro j
    xpay e.y.pos [hx, widths e.y (Year.aimPage e.j) 10, widths e.z (Year.penPage j) 0]
  · intro j
    xpay e.y.pos [widths e.y (Year.penPage j) 900000]

theorem window {w g} (h : e.Sound w g) : Window e g := by
  have hx : e.z.x = e.y.f := ho.long.2
  have p : 0 < e.y.charge ∧ 1000 * e.y.charge < e.y.tol ∧
      e.y.aim e.j 18000 ≤ e.y.tol ∧
      0 ≤ e.dawn ∧ e.y.tol ≤ e.world.w - e.dawn := by
    dsimp only
    xpay e.y.pos [hx, widths e.y (Year.aimPage e.j) 18000]
  obtain ⟨a,b,u,d,f⟩ := p
  exact ⟨ho,h.healthy,h.now,a,b,u,d,f⟩

end Budget

/-! ## Ward and premium pricing on the invoice -/

open Pen Invoice Set

variable {e : Venue} {r : Visitor e.toParcel} {s : OrderSheet e.y}
variable (b : Budget e)

omit [Zoom] in
private theorem nowWide (y : Year) (j : Year.Rank) (c : Year.Cell) (hc : c.rank ≤ j) :
    y.aim j 10 ≤ y.pen c 0 := by
  refine (y.page_lt ?_ 10 0).le
  rcases hc.eq_or_lt with rfl | h
  · exact Year.aim_lt_pen _
  · exact (Year.aim_lt_guard _).trans ((Year.guard_lt_aim h).trans (Year.aim_lt_pen _))

omit [Request] [Design] [Forecast] in
private theorem pale_zero {staff : Staff} (p : Snap staff K) {x} (hx : p.Clean x)
    (w d) : p.Pale w 0 d x where
  clean := hx
  test _ _ _ _ _ _ _ _ := by
    change (∃ v, Hol (fun _ => (0 : KC)) (disc v _)) ∧
      Price w (_ * difZ (fun _ => (0 : KC)) _ _)
    refine ⟨⟨0,.const _⟩, ?_⟩
    rw [difZ_const,mul_zero]
    exact Price.zero

variable [Press] [Chief] [Guarantee] {v : K} {U : Set K4} {q : ℝ}

include b in
theorem pure (valid : (order e r s v).Valid e.world)
    (hr : r.FolioReady) (hw : e.Ward s v U q) (θ) :
    ((order e r s v).ledger θ).Pure e.world U q := by
  intro p hp
  rcases Order.mem_ledger.mp hp with ⟨i,rfl⟩ | ⟨_,rfl⟩
  swap
  · exact .inl (hr.clean v e.j U hw.wide hw.cold q)
  have good := (valid.panel i θ).toGood
  rcases i with ⟨_|_,c,hc⟩
  · rcases hw.ahead c hc with clean | skip
    · exact .inl ⟨fun x h => (disc_anti (b.aheadWide c)).trans (hw.wide x h),
        fun x h => pale_zero _ (clean x h) _ _⟩
    · exact .inr ⟨(add_le_add_left hw.ceiling _).trans b.ward,
        good.expensive.mono ((add_le_add_left skip _).trans (b.aheadMargin c))⟩
  · have h := nowWide e.y _ c (Parcel.mem_through.mp hc).2
    exact .inl ⟨fun x hx => (disc_anti h).trans (hw.wide x hx),
      fun x hx => (hw.pale c hc x hx _).mono (add_le_add_right (b.nowFee c) q)⟩

omit [Press] [Chief] [Guarantee] in
theorem active {i : (plan e).Leaf} (hi : i.seat.packet ∉ batch e) :
    i.stand = .now ∧ i.cell ∈ e.active e.j := by
  rcases i with ⟨_|_,c,hc⟩
  · exact (hi ((Crown.Plan.pen_through ..).mpr (.inl rfl))).elim
  · have h := Parcel.mem_through.mp hc
    exact ⟨rfl, Parcel.mem_active.mpr ⟨h.1, h.2.eq_or_lt.resolve_right
      (fun lt => hi ((Crown.Plan.pen_through ..).mpr (.inr lt)))⟩⟩

theorem expensive (valid : (order e r s v).Valid e.world)
    (θ) {i : (plan e).Leaf} (hi : i.seat.packet ∉ batch e) :
    ((order e r s v).panel i θ).Expensive (premium e) := by
  refine (valid.panel i θ).toGood.expensive99.mono ?_
  obtain ⟨hs,ha⟩ := active hi
  rcases i with ⟨_|_,c,_⟩
  · cases hs
  · change premium e ≤ 0.99 * e.y.cheap c.rank
    have eq : c.rank = e.j := (Parcel.mem_active.mp ha).2
    rw [eq,premium]
    yearprice []

omit [Press] [Chief] [Guarantee] in
theorem visible (hr : r.FolioReady) (θ) :
    ((order e r s v).ledger θ).Visible e.world := by
  intro p hp
  rcases Order.mem_ledger.mp hp with ⟨i,rfl⟩ | ⟨_,rfl⟩
  · exact fun _ => Peel.band_disc (((order e r s v).panel i θ).key.pos _).le
  · exact hr.lit v

end Venue.File
end

/-!
# Settlement of a campaign

Verification of the accounts using the built grammar for the
board, including the tone.
-/

section

open ZoomCalc

section
variable [Request] [Design] [Forecast] [Zoom]

namespace Venue.File
open Score Pen Invoice Crown Set

variable [Press] [Chief]

/-- The concert of a campaign. -/
structure Concert (e : Venue) (r : Visitor e.toParcel) (l : Lease) (s : OrderSheet e.y) where
  task : e.Campaign r l s
  ready : r.FolioReady
  troupe : Troupe e e.standing l
  stack : (e.agent e.standing l).board.Stack
  ticket : troupe.Permit stack (e.playCast r)

namespace Concert

variable {e : Venue} {r : Visitor e.toParcel} {l : Lease} {s : OrderSheet e.y}
variable (c : Concert e r l s)
include c

abbrev user := c.troupe.user

def shelf : Shelf e where
  hall := (e.agent e.standing l).hall
  lines := c.user.lines 0
  cuts := (e.agent e.standing l).board.cuts c.stack
  inputs := c.troupe.input s

abbrev show_ := run r s c.shelf
abbrev case_ (v) := c.show_.atV v

theorem buys : e.standing.Buys e l (minimum e.y) s :=
  c.task.buys c.task.legal.board

theorem use : c.user.Use (e.standing.plays s) := c.ticket.use c.buys

/-! ## The order as issued -/

theorem fits (v) : (riders e r v).Fits c.user (e.standing.plays s) (c.case_ v) where
  guest := {
    pilot := fun h θ => (c.ticket.badge.assigned.pilot h (c.case_ v) θ).symm
    accepts := fun h => by
      unfold user
      rw [c.ticket.badge.assigned.single]
      refine ⟨rfl,?_⟩
      change Price _ ((r.single v).play - (r.single v).play)
      rw [sub_self]; exact Price.zero
  }
  pilot _ _ _ := rfl
  accepts _ _ _ := by
    change Receipt.Accepts _ _ (Clocks.focus _ (Series.eval _ 0) _)
    rw [Series.eval_zero, Clocks.focus_zero]
    exact Tuning.accepts_zero ..

theorem issued (v) :
    (riders e r v).issue c.user (e.standing.plays s) (c.case_ v) = order e r s v := by
  unfold Riders.issue user
  rw [c.ticket.badge.assigned.tape]
  rfl

section

variable [Invoice.Theory]

theorem statement (v) :
    Statement c.user (e.standing.plays s) (c.case_ v) (order e r s v) := by
  rw [← c.issued]
  exact (c.fits v).statement c.ticket.built c.use
    (.ordinary (c.ticket.paid c.buys _)) (toned e s v)

theorem valid (v) : (order e r s v).Valid e.world := (c.statement v).valid

theorem reading : Reading r s c.shelf where
  score v := c.ticket.badge.fitted c.ticket.built.toInstalled (c.case_ v)
  ink v := c.ticket.badge.input s (c.case_ v)
  audit v := by
    have eq : c.show_.score v = c.user.score (c.case_ v) := c.ticket.built.score _
    rw [eq]
    exact (c.statement v).audit

theorem pair {φ v v'} (h : (e.playCast r).PairSync s φ v v') :
    c.show_.Mirrored φ 1 v v' := by
  simp only [Peel.Show.Mirrored,show_,c.reading.score,c.reading.ink]
  exact h.eval

variable [Credit.Theory]

theorem period {v v' t z} (h : e.group.Jump v v' t z) : c.show_.Period v v' t z :=
  c.pair (c.task.spins.jump h)

theorem ok [Silo.Warden.LowTheory] : c.show_.OK where
  player := c.ticket.built.played c.use
  cap _ h := h
  aperture _ := Subset.rfl
  audit := c.reading.audit
  port := Subset.rfl
  real v := c.pair (c.task.spins.star v)
  dilation v := by
    have d := c.task.legal.dilation c.buys (fun _ => c.ready.sun)
    exact mem_nhdsZ_iff.mpr ⟨1, by
      intro y hy
      change c.show_.Mirrored _ _ _ _
      simp only [Peel.Show.Mirrored,show_,c.reading.score,c.reading.ink]
      refine ⟨_, (d _ _ ?_ ?_).eval fun _ h => h⟩
      · have h := (hy.high zero_lt_one).abs_lt ExactPrice.one.low
        rw [abs_one] at h
        exact neg_add_cancel (1:K) ▸ (lt_sub_iff_add_lt.mp (abs_lt.mp h).1)
      · simpa using ExactPrice.one.add (hy.high zero_lt_one)⟩
  healthy := by
    rw [show_,c.reading.bed]
    exact c.task.bed_sound.healthy

end

theorem budget : Budget e := Budget.record c.task.ok.toHorizon

theorem tone_width : e.page.s 800000 ≤ e.world.w :=
  (e.y.page_lt (Year.aim_lt_guard e.j) _ _).le.trans c.budget.width

section

variable [Invoice.Theory] [Guarantee]

theorem pay (v) {b} (h : e.Stays b s) :
    (order e r s v).CanPeel e.world (batch e) (premium e) where
  constant := constant v h r
  visible θ := Order.take_visible (visible c.ready θ) _
  pens _ hi θ := expensive (c.valid v) θ hi
  guest g hg := (hg ((plan e).guest_through _ g)).elim
  tone_firm := (c.statement v).tone
  tone_price _ _ _ := .zero

variable [RawTheory] [SkipTheory] [Tuning.Theory] [Credit.Theory] [Silo.Warden.LowTheory]

theorem purified {v U q} (h : e.Ward s v U q) :
    ((order e r s v).receipts.bill univ 0).Purified e.world U q ∧ q ≤ e.world.e := by
  have hw : e.world.OK := c.ok.ok
  constructor
  · refine (c.valid v).purified hw (File.pure c.budget (c.valid v) c.ready h) ?_ _
    have wide : Avg.Wide (e.page.s 160000) U := fun x hx =>
      (disc_anti (e.y.width_mono _ (by decide : 10 ≤ 160000))).trans (h.wide x hx)
    exact fun _ _ _ => Tuning.Theory.recovery (c.task.ok.proper v) c.tone_width wide _
  · exact h.ceiling.trans (le_trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) hw.pos.le)) c.budget.ward)

theorem stage [Avg.PassageTheory] {b} (h : e.Stays b s)
    (w : c.show_.Width e.afterWidth (batch e)) :
    c.show_.Stage (batch e) e.afterWidth e.plateWidth (premium e) where
  toOK := c.ok
  width := w
  pay := c.budget.plate
  ceiling := c.budget.width
  budget := c.budget.deposit
  room := c.budget.room
  premium v _ ha := (c.valid v).premium c.ok.ok c.budget.room
    ((plan e).bare_beforeRank e.j) (c.pay v h) ha 0
  lit v a _ := (c.valid v).lit c.ok.ok (visible c.ready 0) (fun _ _ =>
    Tuning.Theory.lit (c.task.ok.proper v) e.see c.tone_width) a

end

/-! ## Width in the grammar -/

theorem fee (p) (hp : p ∉ batch e) : (c.user.room p).fee ≤ e.afterWidth := by
  cases p using (plan e).packetCases with
  | guest h => exact (hp ((plan e).guest_through _ h)).elim
  | tone =>
    rw [User.room_tone]
    exact (e.y.page_lt (Year.aim_lt_guard e.j) _ _).le
  | pen i =>
    rw [User.room_pen]
    obtain ⟨hi,ha⟩ := active hp
    rcases i with ⟨_|_,d,hd⟩
    · cases hi
    · change e.y.pen d 999000 ≤ e.y.guardRate e.j 9
      rw [← show d.rank = e.j from (Parcel.mem_active.mp ha).2]
      exact (e.y.page_lt (Year.pen_lt_guard d) _ _).le

theorem width [Tuning.Theory] : c.show_.Width e.afterWidth (batch e) := by
  have lower := ((plan e).bare_beforeRank e.j).1
  have w := c.task.lease.width_hi.trans (e.y.page_lt (Year.aim_lt_guard e.j) _ 9).le
  refine ⟨e.y.width_pos .., c.budget.plate.trans (c.budget.width.trans c.budget.reserve),
    lower, ?_, ?_⟩
  · intro n f hn hf z
    refine c.ticket.built.stack.reach (U := fun _ => univ) lower ?_
      (fun _ hp => .inl (c.fee _ hp)) hn hf (0,z.2.1) z.1 z.2.2 trivial
    rw [c.ticket.built.last]
    exact (c.ticket.badge.fine.porch c.task.legal).reach w _
  · intro f hf z hz
    exact (c.ticket.badge.licensed.aperture.bandwidth.broad f hf (0,z.1) z.2 hz).mono
      (disc_anti (c.task.lease.angular.trans w))

/-! ## Suffix aperture check -/

theorem tone_silent (h j v x) (hx : x ∉ l.air v) :
    c.show_.Silent ((plan e).toneNote h j) v x := by
  intro n f hn hf θ z
  change (e.agent e.standing l).board.read
    (c.stack (Iio e.standing.seat.packet)) n f at hf
  rw [Troupe.pre_eq c.ticket.built.toInstalled] at hf
  change (e.film e.standing l).Mood _ _ _ at hf
  exact hf.mute hx _ _

theorem tone (v x) (hx : x ∉ l.air v) : c.show_.Quiet (bare e) v x := by
  intro a ha
  cases a using (plan e).noteCases with
  | pen i j => exact (ha ((plan e).pen_bare i)).elim
  | guest h => exact (ha ((plan e).guest_bare h)).elim
  | tone h j => exact c.tone_silent h j v x hx

variable [Invoice.Theory]

theorem mask_pen (i : (plan e).Leaf) (j : Fin 3) (v) :
    mask r s (i.seat.note j) v = (((e.agent e.standing l).rig 0 i).pilot j (c.case_ v) 0).device.χ := by
  rw [mask,(c.statement v).fit.pilot, User.lines_pen]
  rfl

theorem guard (v a) (ha : a ∉ notes e) : Guarded r s l c.shelf a v := by
  cases a using (plan e).noteCases with
  | guest h => exact (ha ((plan e).guest_through _ h)).elim
  | tone h j =>
    exact .tone (by rw [mask,Order.receipts_tone]; rfl) (c.tone_silent h j v)
  | pen i j =>
    have bonus := c.ticket.built.bonus i
    have eq := c.mask_pen i j v
    obtain ⟨hs,hc⟩ := active (i := i) ha
    rcases i with ⟨_|_,d,hd⟩
    · cases hs
    change d ∈ e.active e.j at hc
    rcases show j = 0 ∨ j = 1 ∨ j = 2 from by omega with rfl | rfl | rfl
    · refine .pad hc (eq.trans (bonus.hard.cut ..)) ?_
      exact fun _ h _ _ hn hf θ => (bonus.quiet hn hf h θ).1
    · refine .pad hc (eq.trans (bonus.mask.cut ..)) ?_
      exact fun _ h _ _ hn hf θ => (bonus.quiet hn hf h θ).2
    · refine .mast hc (eq.trans (bonus.tile.cut ..)) ?_
      exact fun _ h _ _ hn hf => bonus.calm hn hf h

variable [Silo.Warden.LowTheory]

theorem window : Window e (c.show_.g univ) := by
  rw [show_,c.reading.bed]
  exact Budget.window c.task.ok.toHorizon c.task.bed_sound

theorem verify [ArcTheory] [Tuning.Theory] [Credit.Theory]
    [Avg.PassageTheory] [RawTheory] [SkipTheory] [Invoice.Guarantee] :
    Verification r s l c.shelf where
  toReading := c.reading
  valid := c.valid
  visible _ := visible c.ready 0
  purified := c.purified
  ok := c.ok
  period := c.period
  width := c.width
  tone := c.tone
  still h _ hy _ ha := (c.guard _ _ ha).still h c.window hy
  clear hz g _ ha := (c.guard _ _ ha).clear hz g c.window
  peel h := c.stage h c.width
  price := c.budget.price
  sound := c.task.bed_sound
  tolerances := c.budget.tolerances

end Concert
end Venue.File

end

public theorem makeFolioTheory [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief]
    [Peel.Theory] [Peel.DirtyTheory] [Peel.ShineTheory]
    [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [Plate.ShellTheory]
    [Invoice.Guarantee] [Invoice.Theory] [Credit.Theory]
    [RawTheory] [SkipTheory] [ArcTheory] [Tuning.Theory] [Avg.PassageTheory] :
    FolioTheory := by
  refine folioOfVerification ?_
  intro _ e r l s h hr
  obtain ⟨t,g,hg⟩ := h.legal.admit
  let c : Venue.File.Concert e r l s := ⟨h,hr,t,g,hg⟩
  exact ⟨_,c.verify⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Credit.makeFolioTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit
