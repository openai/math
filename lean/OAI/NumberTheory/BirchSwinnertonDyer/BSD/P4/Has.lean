module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Scan.ScanRig

/-!
# Basic lifting rules

Evaluate on sections, test lifting on high sections, combine lifts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open Filter _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

variable {α I : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [Finite I] [LinearOrder I] {D : Dial b I T}


omit [Finite I] [LinearOrder I] [R.World] in
lemma Sonde.cuts_gate (s : Sonde R b B) (k : Gate b I) (D : Dial b I T) :
    s.cuts D (k.cuts D) = (k.key s.i).scuts s.p := by
  rw [WKey.scuts_eq, ← k.cuts_eval s.i D, List.map_map]
  rfl

lemma WOp.Single.admits_gate (s : Sonde R b B) (D : Dial b I T)
    {k : Gate b I} {x y} {f : WOp x y} (hs : f.Single (k.key s.i)) (ha : f.Avail) :
    f.Admits s.sense (s.cuts D (k.cuts D)) := by
  rw [Sonde.cuts_gate]
  exact hs.admits (ha.ready s.sense)

omit [Finite I] [LinearOrder I] [R.World] in
lemma Sonde.fee (s : Sonde R b B) {c : TT I} {d : T} (hc : c ≤ D.eval s.i d) :
    Txn.Fee (s.tw D) (s.tw D) d (STw.ofTT s.p c) :=
  Txn.fee_iff.mpr ((STw.ofTT s.p).monotone' hc)

namespace Station

variable {S : Station R B D} {k : Gate b I} {ps qs : List (Cut T)} {d d' e : T}
variable {x y z u v : α → Wrd I}
variable {f f' : ∀ i, WOp (x i) (y i)} {g : ∀ i, WOp (y i) (z i)} {j : ∀ i, WOp (u i) (v i)}


abbrev Slot.rig (hx : S.Slot ps x) (a : T) := hx.scan.rig a

variable (R B) in
/-- Sensor evaluations with fee bound. -/
def evalArrow (ps : List (Cut T)) (f : ∀ i, WOp (x i) (y i))
    (h : ∀ i, (f i).cost ≤ D.eval i d) :
    Scan.Arrow D
      (fun s : Sonde R b B => s.sense.slot (x s.i) (s.cuts D ps))
      (fun s => s.sense.slot (y s.i) (s.cuts D ps)) d where
  cost s := STw.ofTT s.p (f s.i).cost
  val s := (f s.i).eval s.sense (s.cuts D ps)
  fee s := s.fee (h s.i)

lemma has_high (hx : S.Slot ps x) (hy : S.Slot ps y)
    (hc : ∀ i, (f i).cost ≤ D.eval i d)
    (ha : ∀ s : Sonde R b B, (f s.i).Admits s.sense (s.cuts D ps))
    (h : ∀ᶠ a in D.rays.high, (hx.rig a).Lift (hy.rig (a + d))
      ((evalArrow R B ps f hc).app a _ le_rfl)) :
    S.Has ps d f :=
  ⟨hx, hy, hc, ha, hx.scan.lift_high hy.scan (evalArrow R B ps f hc) h⟩

namespace Has
variable (hf : S.Has ps d f)

abbrev arrow := evalArrow R B ps f hf.cost

lemma rel_arrow : hf.src.scan.Rel hf.tgt.scan (S.eval ps d f) hf.arrow :=
  hf.rel

lemma lift_arrow : hf.src.scan.Lift hf.tgt.scan hf.arrow :=
  ⟨_, hf.rel_arrow⟩

lemma lift_app (a b) (h) : (hf.src.rig a).Lift (hf.tgt.rig b) (hf.arrow.app a b h) :=
  hf.lift_arrow.app ..


lemma ap_app (a b) (h) :
    (hf.src.rig a).ap (hf.tgt.rig b) ((S.eval ps d f).Γ.app a b h) = hf.arrow.app a b h :=
  hf.rel_arrow.ap ..

lemma eval_unique (i)
    (h : ∀ s, (hf.src.test s).Rel (hf.tgt.test s) i ((f s.i).eval s.sense (s.cuts D ps))) :
    S.eval ps d f = i :=
  hf.rel_arrow.unique h

include hf

lemma relax (h : d ≤ d') : S.Has ps d' f :=
  ⟨hf.src, hf.tgt, fun i => (hf.cost i).trans ((D.eval i).monotone' h), hf.admits,
    _, fun s => (hf.rel s).relax_left h⟩

lemma eval_relax (h : d ≤ d') : S.eval ps d' f = (S.eval ps d f).relax h :=
  (hf.relax h).eval_unique _ (fun s => (hf.rel s).relax_left h)

variable (hg : S.Has ps e g)

lemma rel_comp (s : Sonde R b B) :
    (hf.src.test s).Rel (hg.tgt.test s) ((S.eval ps d f).comp (S.eval ps e g))
      (((f s.i).comp (g s.i)).eval s.sense (s.cuts D ps)) := by
  rw [WOp.eval_comp]
  exact ((hf.rel s).comp (hg.rel s)).relax le_rfl _
    (s.fee (by simpa using add_le_add (hf.cost s.i) (hg.cost s.i)))

include hg

lemma comp : S.Has ps (d + e) (fun i => (f i).comp (g i)) :=
  ⟨hf.src, hg.tgt, fun i => by simpa using add_le_add (hf.cost i) (hg.cost i),
    fun s => (hf.admits s).comp (hg.admits s),
    _, hf.rel_comp hg⟩


lemma eval_comp :
    S.eval ps (d + e) (fun i => (f i).comp (g i)) = (S.eval ps d f).comp (S.eval ps e g) :=
  (hf.comp hg).eval_unique _ (hf.rel_comp hg)

lemma eval_comp' (h : d + e ≤ d') :
    S.eval ps d' (fun i => (f i).comp (g i)) =
      ((S.eval ps d f).comp (S.eval ps e g)).relax h := by
  rw [(hf.comp hg).eval_relax h, hf.eval_comp hg]

end Has

namespace Slot
variable (hx : S.Slot ps x)

lemma rel_id (s : Sonde R b B) :
    (hx.test s).Rel (hx.test s) (Sat.id _) ((WOp.id _).eval s.sense (s.cuts D ps)) := by
  rw [WOp.eval_id]
  exact (Txn.Rel.id _).relax le_rfl _ (s.fee (by simp))

include hx

lemma id : S.Has ps 0 (fun i => .id (x i)) :=
  ⟨hx, hx, by simp, by simp, _, hx.rel_id⟩

lemma eval_id : S.eval ps 0 (fun i => .id (x i)) = Sat.id _ :=
  hx.id.eval_unique _ hx.rel_id

end Slot

namespace Works

lemma relax (hf : S.Works k d f) (h : d ≤ d') : S.Works k d' f :=
  ⟨hf.wf, hf.single, hf.avail, hf.has.relax h, fun hw => (hf.has_right hw).relax h⟩

lemma comp (hf : S.Works k d f) (hg : S.Works k e g) :
    S.Works k (d + e) (fun i => (f i).comp (g i)) :=
  ⟨hf.wf, fun i => (hf.single i).comp (hg.single i), fun i => (hf.avail i).comp (hg.avail i),
    hf.has.comp hg.has, fun hw => (hf.has_right hw).comp (hg.has_right hw)⟩


lemma rev (hf : S.Works k d f) : S.Works k.rev d f where
  wf := hf.wf.rev
  single i := by simpa using hf.single i
  avail := hf.avail
  has := by simpa using hf.has
  has_right hw := by simpa using hf.has_right hw

@[simp] lemma rev_iff : S.Works k.rev d f ↔ S.Works k d f :=
  ⟨fun h => by simpa only [Gate.rev_rev] using h.rev, rev⟩

end Works

variable (S) [S.Standard]

lemma valid_one (hx : S.Valid x) : S.Valid (fun _ => 1) :=
  Standard.one hx

lemma valid_mul (hx : S.Valid x) (hy : S.Valid y) : S.Valid (fun i => x i * y i) :=
  Standard.mul hx hy

lemma gate (hk : k.WF) (hx : S.Valid x) : S.Slot (k.cuts D) x :=
  Standard.gate hk hx

lemma id (hk : k.WF) (hx : S.Valid x) : S.Works k 0 (fun i => .id (x i)) :=
  ⟨hk, by simp, by simp, (S.gate hk hx).id,
    fun hw => (S.gate hk (S.valid_mul hx hw)).id⟩

end Station
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
