module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Roll
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Royalties
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Ops

/-!
Calibrated receipts from positive earnings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

open _root_.CategoryTheory DG DG.Brand Hall Carousel

open LatticeModifications Supply PIT Galley Podium Pelican Glyph Sweep UpperHalfPlane

set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {g : SSP.Gate a.br.W o.br.W}
    {Λ : Type} [Db.Law]
    {u : Arc e g} {p : SSP.Prize Λ g e.b.base (core r)}
    [Probe.PricingAPI] {s : ℕ → ℕ} {d : ℕ} {x y : Podium.Panel}
open Laureate Resolve

section

open Camera Replay
open scoped Ac
namespace Market

variable {X : Market u p s d x} {Y : Market u p s d y} {G : Grid}
    {M : Type} [GeneralizedBooleanAlgebra M]
    {b : Booking M e x y} {h : Offer M e g s d x y}

lemma Equipped.wash (t : X.Equipped) : Galley.Wash X.stencil := by
  refine ⟨t.cover,?_⟩
  have safe : X.stencil.route.Safe (Lab.orthant _) x.F.cone := by
    apply Lab.Stencil.safe_iff.mpr
    intro i
    apply Lab.orthant_nn.mpr
    intro j
    change 0 ≤ (((x.day s d).ray i j.val : ℚ) : ℝ)
    exact_mod_cast (t.paso.seat.ready.ok.pair.sun i).nonneg j.val
  have some : (fun _ => Complex.I) ∈ x.F.cone.tube :=
    Lab.orthant_tube.mpr fun _ => zero_lt_one
  obtain ⟨z,-,eq⟩ := t.cover some
  exact safe.enters (z := z) (eq.symm ▸ some)

lemma Equipped.good (t : X.Equipped) {L} (q : PencilLayout r L) : X.arch.leftCup.Good L :=
  t.paso.left.good q.valid q.roles

variable (tx : X.Equipped) (ty : Y.Equipped)
    (rep : h.Reports b X.arch Y.arch X.crew Y.crew)

abbrev Top (G : Grid) (b : Booking M e x y) :=
  ∀ t : Camera.Pixel G, b.ystop ≤ pixelBias y t

include ty rep in
lemma borrows (top : Top G b) : Y.Borrows G b.main :=
  fun t => (rep.left (ty.good .big) _ (top t)).1

abbrev Printed (b : Booking M e x y) (q : ℕ → Finpartition b.Ω) :=
  Camera.Press a.port a.recd x.F y.F (big r) b.left.lx b.left.ly b.left.recipe q

open Pelican.Bill Probe

include tx ty rep in
lemma calibrated {q : ℕ → Finpartition b.Ω} (press : Printed b q)
    (eq : b.xstop = pixelBias x (G.label 0)) (top : Top G b) (shot : Y.Shot G b.main)
    (v : Cell a x.F) (inner : b.crate.Core v.y.width) :
    ∃ W i, Calibrated X Y G b h ty shot (carrier v) W i ∧
      (shot.pose.receipt W _ (fun m =>
        Y.run.a.band b.main (tLUnit W).inv ≫ i.inv ≫ (h.cashSA.eval (carrier v)).cash m)).Paid q id := by
  let pkt := (tx.good .cache).tick (bundle _ b.xstop)
  let w := v.y.width + pkt.val.tag.width
  let A := X.arch.leftA.box v.y v.X (bundle _ b.xstop)
  obtain ⟨short,l,k,fit,p⟩ := rep.earns (tx.good .cache) v inner
  refine ⟨⟨_,short⟩,l.iso,⟨k,?_,p _⟩,?_⟩
  · have eq' : (Offer.view X.arch X.crew b.xstop).a = (X.read (G.label 0)).a := by
      rw [eq]; rfl
    rw [eq'] at fit
    exact fit
  · have spun : Woven a.port a.recd x.F w A :=
      ⟨cache r,a.bow.name x.F (cache r) v,pkt,PencilLayout.cache.valid,rfl,rfl⟩
    refine Camera.Press.paid_of_earns press Filter.tendsto_id
      (ty.good .big) shot.pose w A short (h.cashSA.eval (carrier v)) l.iso
      ty.wash spun (rep.hot (tx.good .cache) v inner)
      (fun t => (rep.left (ty.good .big) _ (top t)).2) ?_
    exact fun t => l.earns _ (rep.left (ty.good .big) _ (top t)).2

end Market

end

/-!
# Screening

From a cue sheet and positive reports to the final-pair film.
We obtain one camera at every schedule cell (using the same film).
Resolution loads from a whole core; readability is tested only on
its cells.
-/

section

open Camera Replay
open scoped Ac
open Probe
namespace Market

section
variable {G : Grid} {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M} {L R : Bill.Cast}
    {D : Bill.Duplex M L R (G.label 0)}

omit [Serre.Available] [Db.Law] [PricingAPI] in
lemma schedule (m : D.Matched Ω) (q : ℕ → Finpartition Ω) (V) :
    ScheduledAt D.lastTap q id (fun i => Bill.labels D.lastTap (q i).parts) V := by
  refine ⟨?_,fun t i => ⟨i.1,Mask.decides_part i.2,rfl⟩⟩
  have eq : (D.stage.tap Ω).app V = 𝟙 _ := (m.switch V).whole
  exact (congrArg R.left.map eq).trans (R.left.map_id _)

end

variable {X : Market u p s d x} {Y : Market u p s d y} {G : Grid}
    {M : Type} [GeneralizedBooleanAlgebra M]
    {b : Booking M e x y} {h : Offer M e g s d x y}
variable [PrismLaw] [InkLaw] [Rollout.Tools] [S.Pulls] [a.U.CI]
    [ApertureAPI] [FundingAPI] [Camera.ResolveLaw] [LengthComplete a.br.Ws.C]
    (tx : X.Equipped) (ty : Y.Equipped)

include tx ty in
lemma audition (n : ℕ)
    {D : Bill.Duplex M X.cast Y.cast (G.label n)} {coat : Y.Dress} {l : Y.Light}
    {tap : M → (h.slip.κ.tgt ⟶ h.slip.κ.tgt)} (book : CueSheet X Y b h D coat l tap)
    (eq : b.xstop = pixelBias x (G.label n)) :
    Audition X Y G b h n D := by
  cases n with
  | succ => trivial
  | zero =>
    intro d room rep core top bound q press z f floor
    have shot := ty.shoot d (borrows ty rep top)
    obtain ⟨F,loc,watch⟩ := roll book ty shot tx z f floor
    have staged := tx.staged ty book.matched floor loc bound d (squeeze r)
    refine Exists.elim (ResolveLaw.resolve (n := id)
        (tags := fun i => Bill.labels D.lastTap (q i).parts) (masks := Set.range D.lastTap)
        staged (tx.load room core) ?_) fun O h => ⟨O,F,loc,h⟩
    rintro _ ⟨y,inner,V,rfl⟩
    obtain ⟨W,i,g,paid⟩ := calibrated tx ty rep press eq top shot ⟨y,V⟩ inner
    obtain ⟨cool,see⟩ := watch _ W i g
    exact ResolveLaw.read staged paid (schedule book.matched q _) cool see

end Market

end

/-!
The exchange.
-/

section

open Camera Replay
open scoped Ac
open Emission Probe

theorem transaction
    [SlotLaw] [ArchLaw] [StrapLaw] [Years.SummerLaw]
    [PrismLaw] [Price.MultiPullAPI] [SealLaw] [SeatLaw]
    [WinchLaw] [InkLaw] [Price.Brody] [Probe.ComparisonAPI]
    [Rollout.Tools] [ApertureAPI] [FundingAPI] [Camera.ResolveLaw]
    [S.Pulls] [a.U.CI] [o.U.CI] [LengthComplete a.br.Ws.C]
    {X : Market u p s d x} {Y : Market u p s d y} (sx : X.Stock) (sy : Y.Stock) :
    ∃ δ > 0, Shop X Y δ := by
  have tx := sx.equip
  have ty := sy.equip
  obtain ⟨δ,pos,margin⟩ := tx.allowance
  refine ⟨δ,pos,?_⟩
  intro M _ k good G n b h stop stamp ρ p
  obtain ⟨fx,ix,px⟩ := tx.dress p
  obtain ⟨fy,iy,py⟩ := ty.dress p
  obtain ⟨D,feedback,exactL,l,tap,book⟩ := Market.play tx ty good margin stamp stop ix iy
  refine ⟨D,_,_,book.matched,exactL,?_,?_,feedback,Market.audition tx ty n book stop⟩
  · exact px ▸ ix.wages sx
  · exact py ▸ iy.wages sy

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas
