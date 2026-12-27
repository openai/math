module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Songbird
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Verse.Coda
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.Rings


set_option autoImplicit false
set_option maxHeartbeats 40000

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph

open _root_.CategoryTheory CategoryTheory Limits
open P3.Vol P3.Paired Rec SharedCat Landing

open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound EchoChamber

variable {P : Probe.{0}} [P.Saturated]
  {W : Lat P}

namespace Rudder

variable (r : Rudder (P := P)) (h : Resonates W r.fee r.A)
include h

private lemma resonates_comb : Resonates W r.fee (fun p => Lat.pi (r.B p)) := by
  let : ∀ p, Fintype (r.Target p) := fun _ => Fintype.ofFinite _
  exact Resonates.pi (by simpa [Nat.card_eq_fintype_card] using r.count_mod)
    ((h.reindex r.toY).mono r.fee_poly)

private lemma resonates_aux : Resonates W r.fee r.aux :=
  h.image r.spoke (r.resonates_comb h) r.head_int

private lemma resonates_z : Resonates W intParam r.Z :=
  Resonates.box r.good ((r.resonates_aux h).mono <|
    r.grade.cost_base.abs.add (r.grade.cost_deg.congr r.grade_eq).moderate.ell)

end Rudder

namespace Seed

private lemma natural {X Y : Seed P} (hx : CanRing W X.out) (hy : CanRing W Y.out)
    (f : X ⟶ Y) : Natural W ((forget P).map f) :=
  let ⟨_, h⟩ := ((plant P).map f).srbound
  let ⟨_, pos, g⟩ := h.clear.at_index ()
  Natural.of_nsmul pos (Natural.of_integral hx hy (g () ()))

private lemma resonates_sum {x y : ℤ → Seed P}
    (hx : Resonates W intParam (fun i => (x i).out))
    (hy : Resonates W intParam (fun i => (y i).out)) :
    Resonates W intParam (fun i => (sum (x i) (y i)).out) := by
  change Resonates W intParam (fun i => Lat.pi (vals (x i) (y i)))
  refine Resonates.pi (.const _ _) (Resonates.cases (fun p => p.2 = true) ?_ ?_)
  · refine Resonates.congr (hx.reindex (Sigma.fst ∘ Subtype.val)) ?_
    intro p
    rw [p.property]
    rfl
  · refine Resonates.congr (hy.reindex (Sigma.fst ∘ Subtype.val)) ?_
    intro p
    rw [Bool.eq_false_iff.mpr p.property]
    rfl

end Seed

/-- Both lanes and slots can ring. -/
private structure Chord (W : Lat P) (N : Slots (Seed P)) : Prop where
  lanes : Resonates W intParam (fun i => (N.lane i).out)
  slots : Resonates W intParam (fun i => (N.term i).out)

private lemma chord_bench {x : ℤ → Seed P}
    (h : Resonates W intParam (fun i => (x i).out)) : Chord W (Seed.bench x) :=
  ⟨h, Seed.resonates_sum ((h.reindex (fun i => i-1)).mono (poly_minus _)) h⟩

private lemma Pre.Ready.chord {R : Slots (Seed P)} {a : Pre (Seed.raised R)} (h : a.Ready)
    (hp : Resonates W h.rudder.fee h.rudder.A)
    (sl : Sleeve R) (hr : Resonates W intParam (fun i => (sl.lane i).out)) :
    Chord W (h.kit sl).N :=
  chord_bench (Seed.resonates_sum hr (h.rudder.resonates_z hp))

namespace Roc

open Log

private lemma resonates_eval {I : Type} [Countable I] {u : I → ℝ} {X : I → Raw W.Λ}
    (h : W.tameΛ.integral.GoodObj u X) :
    Resonates W u (fun i => W.eval.obj (X i)) :=
  Resonates.evalRaw W.act X (ScaledModerate.zero_iff.mp (Raw.goodObj_iff.mp h.1).row)
    (fun i => W.intObj_Λ.mp (h.2 i))

variable {S : Stack (Raw W.Λ)}
  {q : Reactor (S.image (RCat.core W.tameΛ .H))}
  {L : Loft q} {ι : Type} [Fintype ι] {M : SCat W.tameΛ .H}
  (a : Roc ι M L) (p : IEmbed W.tameΛ (Lat.tameSys P) W.eval)

private lemma chord (h : Pre.Ready (R := Seed.raised (a.seeds p)) (a.glider p))
    (sl : Sleeve (a.seeds p)) (hr : Resonates W intParam (fun i => (sl.lane i).out)) :
    Chord W (h.kit (R := a.seeds p) (a := a.glider p) sl).N :=
  h.chord (R := a.seeds p) (a := a.glider p)
    (resonates_eval (RTame.obj a.cost.P.easy.lane)) sl hr

variable {a p}

private lemma ringers {sl : Sleeve (a.seeds p)} (k : a.Pack p sl)
    (h : Chord W k.N) (t : Tune p ι M)
    (hj : CanRing W (a.hold p).out) (hu : CanRing W t.chest.out) :
    (k.lyric t).Ringers W := by
  have l := h.lanes.single
  have s := h.slots.single
  exact {
    lane := h.lanes
    ringJ := hj
    ringU := hu
    slot i := Duet.ingress _
      (Seed.natural (l _) (s i) (k.N.sum i).inl)
      (Seed.natural (l _) (s i) (k.N.sum i).inr)
    seat := Seed.natural hj (s 0) k.throne.hom
    note := Seed.natural hu (s 1) (k.key t)
    a i := Seed.natural (l _) (l _) (k.after.blocks.a i)
    b i := Seed.natural (l _) (l _) (k.after.blocks.b i)
    c i := Seed.natural (l _) (l _) (k.after.blocks.c i)
    p i := Seed.natural (l _) (l _) (k.after.blocks.p i)
  }

end Roc

namespace Quorum.Call

theorem defaultLoad_ringers {B : Basin} {Y : Primary} {ι : Type} [Fintype ι]
    {Q : Quorum B Y ι} {s : Soundings} {S : Finset Nat.Primes} (h : Q.Call s S) :
    h.defaultLoad.verse.Ringers B.R.W := by
  refine Roc.ringers h.defaultLoad (h.roc.chord (Roc.index B.R.W_isControlled) h.ready h.sleeve ?_)
    (Nest.tune B ι)
    (.evalA (B.pool.J Y)) (.evalA (Nest.clutch B ι))
  exact Roc.resonates_eval (RTame.get h.gown_good.lane.source (fun _ => ()) (.const _ (0 : ℤ)))

end Quorum.Call

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph
