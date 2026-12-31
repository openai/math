module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sail
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Feeds.Gallop
import OAI.NumberTheory.Langlands.LatticeModifications.Part
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.FeedAbacus
import OAI.NumberTheory.Langlands.LatticeModifications.Certify
import OAI.NumberTheory.Langlands.LatticeModifications.Stairs
import OAI.NumberTheory.Langlands.LatticeModifications.FeedBeam
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Loaded

/-! # Sailing by feed interpolation -/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT _root_.CategoryTheory DG Probe Lab

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
variable {P : Playbill M D ι} {G : Graph}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Stencil σ ι}
variable {a : Leg P G (Line ℚ d)}

lemma Leg.Paid.high {r} (h : a.Paid s r) {n} (p : P.Stocked n) :
    a.roll.High := by
  intro x
  refine (p.high h.1.calibrated.pencil h.2 (a.seed.obj x)).mono fun t ht => ?_
  change P.edict.head.Live ((a.count.reset P).plate P (a.seed.obj x) t).tag at ht
  change P.edict.head.Live (a.count.plate P (a.seed.obj x) t).tag
  rw [Abacus.plate_tag] at ht ⊢
  exact ht

set_option backward.isDefEq.lazyProjDelta false

public theorem sailLaw [CanvasLaw] [CastLaw] [Test.RFLaw] : SailLaw where
  sail {I J D ι} _ {M N P Q G H σ} _ {d a b B v t L} m h := by
    obtain ⟨⟨_, p⟩, ⟨_, q⟩, s, x, y, r, u, cov, ha, hb, rp, up, l, e, eq⟩ := h
    have := p.rich.finite
    have left : ((P.scene L).sec m).Feeds (H := t.post.H) (a.rep L m) s t.left (x*r) :=
      (p.feeds m ha.1).post l rp
    have right : ((Q.scene L).sec m).Feeds (H := t.post.H) (b.rep L m) s t.right (y*u) :=
      (q.feeds m hb.1).post e up
    have hl : t.left.High := ha.high p.toStocked
    have hr : t.right.High := hb.high q.toStocked
    have c := p.valid.bench m
    have c' := q.valid.bench m
    refine ⟨right.crisp c' cov hr, ?_⟩
    intro dense k solves
    have target : ((Q.scene L).sec m).Feeds (H := t.post.H) k.rep s t.left (y*u) :=
      right.ride solves.ride
    have good := t.post.H.master.toGood
    rw [eq, ← one_mul (y*u)] at left
    unfold Leg.Dense at dense
    have part := dense.beam p.valid.ready (fun _ hz => q.valid.ready.complete m hz)
      cov good.metal (hl.positive _) (left.beam c good) (target.beam c' good)
    exact ⟨_, Venue.Passport.of_shows c c' (Route.enters_id _) (fun _ hz => part.1 hz), part.2⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
