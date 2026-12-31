module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.Balance
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.OneNight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Attic

/-!
# Casts yield deposits
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Entropy.Comparison _root_.Filter
open scoped PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

variable [Full B.R] {d : Press B}

open Press
variable {p : Nat.Primes}

variable [VerticalSystem] [HaveSun]

namespace Office

variable {o : Office d}

namespace Side

variable {t : o.Side}

private lemma on (rd : d.Ready)
    {s : o.StringSet p} {a : o.P} (hs : Sings s a)
    {k} (ht : ∀ i : d.c.Sky p, (r i).Tame Epoch.norming (t.strip i k)) :
    ∃ x : d.Frame p o.row, Nightly x ∧
      (∀ i, (x i).strip = t.part k s i) ∧
      (∀ i, image x i = (o.S i).mul (o.ray i a) (d.mark o.n i o.X (t.strip i k))) := by
  obtain ⟨v,hv⟩ := hs
  let x : d.Frame p o.row := fun i =>
    (d.screen o.n i).charts.mul (v i) ((d.w o.n i).scan o.mic (t.strip i k))
  have eq (i) : (x i).strip = t.part k s i := by
    have h := (d.w o.n i).frame_exact ((rd.scans _ _).admissible o.mic (ht i))
    unfold x Stand.scan
    rw [h]
    change (v i).strip.mul _ = _
    rw [(hv i).1]
    rfl
  refine ⟨x,⟨fun n j => t.stage k (s n) j, fun i n => ?_⟩,eq, fun i => ?_⟩
  · rw [eq]; rfl
  · rw [← (hv i).2]
    exact (d.k o.n i).map_mul _ _

lemma Cast.deposit (rd : d.Ready) (bt : t.Balanced) (hp : p ∈ o.E)
    {a : d.c.Fee p} (ha : t.Cast a) :
    d.c.Deposit p t.h a t.score := by
  obtain ⟨_,_,_,_,su,sv,su',sv',he⟩ := ha

  have lo := fun i => (bt.tame p hp i).1
  have hi := fun i => (bt.tame p hp i).2
  obtain ⟨x,nx,ex,ix⟩ := on rd su lo
  obtain ⟨y,ny,ey,iy⟩ := on rd sv hi
  obtain ⟨x',nx',ex',ix'⟩ := on rd su' lo
  obtain ⟨y',ny',ey',iy'⟩ := on rd sv' hi
  have il (i) : rk (t.low i) = 0 := (rd.scans _ _).rank o.mic (lo i)
  have ih (i) : rk (t.high i) = 0 := (rd.scans _ _).rank o.mic (hi i)
  have act (i) : image (acted y) i = (o.S i).act o.e (image y i) :=
    (d.k _ _).map_act ..
  have sc : Screen x (acted y) := by
    refine ⟨fun i => ?_,nx.ticket ny.act, ny.act.ticket nx⟩
    rw [act, ix,iy, LMS.rk_act, LMS.rk_mul,LMS.rk_mul, bt.rank, il,ih]
  have ref : Screen x' y' := by
    refine ⟨fun i => ?_,nx'.ticket ny', ny'.ticket nx'⟩
    rw [ix',iy',ray_zero rd,LMS.rk_mul,LMS.rk_mul,bt.ref,il,ih,LMS.rk_zero]
  have eq : t.score (p := p) = fun i => sq x (acted y) i - sq x' y' i := by
    funext i
    rw [Press.sq,Press.sq,act,ix,iy,ix',iy',ray_zero rd]
    rfl
  rw [eq]
  apply sc.deposit rd ref bt.pos
  intro J hJ i
  filter_upwards [he i J hJ] with n hn
  unfold gross
  change _ = (x i).strip.raw _ ((y i).strip.act o.e) _ _ - _
  rwa [ex,ey,ex',ey']

end Side

variable (o)
open Conservatory

structure Casts (w : d.c.Wires o.V.story) : Prop where
  left (p : Nat.Primes) (hp : p ∈ o.E) :
    o.lhs.Cast (fun J s => left d.c.ap (w J s) (stretch o.g J) p)
  right (p : Nat.Primes) (hp : p ∈ o.E) :
    o.rhs.Cast (fun J s => right d.c.ap (w J s) (stretch o.g J) p)

variable {o} [EvalRank]

lemma Casts.dividends (rd : d.Ready) (h : o.Authorized) {w : d.c.Wires o.V.story}
    (c : o.Casts w) (f : d.c.Financed o.g w) : o.Dividends :=
  ⟨w,f,
    fun p => (c.left p p.property).deposit rd (h.left_balanced rd) p.property,
    fun p => (c.right p p.property).deposit rd (h.right_balanced rd) p.property⟩

end Office
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
