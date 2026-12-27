module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VectorTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Has
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ScanPt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PtLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Unit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat


@[expose] public section
noncomputable section

/-! ## Sensor operations at chosen fee -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WOp

open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}
variable {x y z u : Wrd I}

/-- Single-key available operation with a cost bound in sensor twists. -/
structure Keyed (p : Nat.Primes) (k : WKey I) (d : STw p I) (f : WOp x y) : Prop where
  single : f.Single k
  avail : f.Avail
  cost : STw.ofTT p f.cost ≤ d

namespace Keyed

variable {k : WKey I} {d e : STw p I} {f : WOp x y}

lemma comp {g : WOp y z} (hf : Keyed p k d f) (hg : Keyed p k e g) :
    Keyed p k (d + e) (f.comp g) :=
  ⟨by simp [hf.single, hg.single], hf.avail.comp hg.avail,
    by simpa using add_le_add hf.cost hg.cost⟩

lemma relax (hf : Keyed p k d f) (h : d ≤ e) : Keyed p k e f :=
  ⟨hf.single, hf.avail, hf.cost.trans h⟩

lemma id : Keyed p k 0 (.id x) :=
  ⟨by simp, by simp, by simp⟩

lemma of_glob (hf : Keyed p .glob d f) : Keyed p k d f :=
  ⟨fun _ h => .inl (by simpa using hf.single _ h), hf.avail, hf.cost⟩

variable [Finite I] [LinearOrder I] (S : Sense R p I)

/-- Action at the prescribed fee. As with `eval`, use for slots
imposing the Key requirement. -/
abbrev act (hf : Keyed p k d f) (ps : List (Cut (STw p I))) :
    Sat (S.slot x ps) (S.slot y ps) d :=
  (f.eval S ps).relax hf.cost

variable (ps : List (Cut (STw p I)))

lemma act_relax (hf : Keyed p k d f) (h : d ≤ e) :
    (hf.relax h).act S ps = (hf.act S ps).relax h :=
  (Sat.relax_relax ..).symm

lemma act_id :
    (id (k := k) (x := x)).act S ps = Sat.id _ := by
  simp [act, eval_id, Sat.relax_relax, Sat.relax_refl]

lemma act_comp {g : WOp y z} (hf : Keyed p k d f) (hg : Keyed p k e g) :
    (hf.comp hg).act S ps = (hf.act S ps).comp (hg.act S ps) := by
  simp [act, eval_comp, Sat.relax_relax, Sat.relax_comp]

variable {ps S}

lemma eq {g : WOp x y} (hf : Keyed p k d f) (hg : Keyed p k d g)
    (hk : k.WFAt p) (hp : k.scuts p = ps) (he : ∀ l, f.mat p l = g.mat p l) :
    hf.act S ps = hg.act S ps := by
  subst ps
  exact hf.single.eval_eq hg.single hk (hf.avail.ready S) (hg.avail.ready S)
    _ _ (fun _ _ => by simp [testMat, he])

lemma pt_eq {g : WOp x y} (hf : Keyed p k d f) (hg : Keyed p k e g)
    (hk : k.WFAt p) (hp : k.scuts p = ps) (h : d = e)
    (he : ∀ l, f.mat p l = g.mat p l) (v : Pt (S.slot x ps)) :
    (hf.act S ps).pt v = (hg.act S ps).pt v := by
  subst e; rw [hf.eq hg hk hp he]

lemma pt_le {g : WOp x y} (hf : Keyed p k d f) (hg : Keyed p k e g)
    (hk : k.WFAt p) (hp : k.scuts p = ps) (h : d ≤ e)
    (he : ∀ l, f.mat p l = g.mat p l) (v : Pt (S.slot x ps)) :
    (hf.act S ps).pt v ≤ (hg.act S ps).pt v := by
  rw [← (hf.relax h).eq hg hk hp he, act_relax S ps hf h]
  exact Sat.pt_relax _ h v

lemma sq {g : WOp y z} {i : WOp x u} {j : WOp u z} {a b : STw p I}
    (hf : Keyed p k d f) (hg : Keyed p k e g) (hi : Keyed p k a i) (hj : Keyed p k b j)
    (hk : k.WFAt p) (hp : k.scuts p = ps) (h : d + e = a + b)
    (he : ∀ l, g.mat p l * f.mat p l = j.mat p l * i.mat p l)
    (v : Pt (S.slot x ps)) :
    (hg.act S ps).pt ((hf.act S ps).pt v) = (hj.act S ps).pt ((hi.act S ps).pt v) := by
  simpa only [act_comp S ps hf hg, act_comp S ps hi hj, Sat.pt_comp] using
    (hf.comp hg).pt_eq (hi.comp hj) hk hp h (by simpa) v

lemma comp_eq_relax {g : WOp y x} (hf : Keyed p k d f) (hg : Keyed p k e g)
    (hk : k.WFAt p) (hp : k.scuts p = ps) (h : 0 ≤ d + e)
    (he : ∀ l, g.mat p l * f.mat p l = 1) :
    (hf.act S ps).comp (hg.act S ps) = (Sat.id _).relax h := by
  rw [← act_comp S ps hf hg, (hf.comp hg).eq (id.relax h) hk hp (by simpa),
    act_relax S ps (id (k := k) (x := x)) h, act_id]

lemma invertedBy {g : WOp y x} (hf : Keyed p k d f) (hg : Keyed p k e g)
    (hk : k.WFAt p) (hp : k.scuts p = ps) (h : 0 ≤ d + e)
    (he : ∀ l, g.mat p l * f.mat p l = 1) (he' : ∀ l, f.mat p l * g.mat p l = 1) :
    (hf.act S ps).InvertedBy (hg.act S ps) :=
  ⟨h, hf.comp_eq_relax hg hk hp h he, hg.comp_eq_relax hf hk hp _ he'⟩

abbrev xact (hf : Keyed p .glob d f) (S : Sense R p I) : Sat (S.X x) (S.X y) d :=
  hf.act S []

lemma admits (hf : Keyed p k d f) (hp : k.scuts p = ps) : f.Admits S ps := by
  subst ps
  exact hf.single.admits (hf.avail.ready S)

lemma qslot (hf : Keyed p .glob d f) :
    (hf.xact S).qslot ps = hf.act S ps := by
  change ((f.evalX S).relax hf.cost).qslot ps = _
  rw [Sat.relax_qslot, (hf.admits rfl).qslot_eval]

end Keyed
end BSD.P4.WOp

/-! ## Point criterion for arithmetic lifts -/

namespace BSD.P4.Station

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log

variable {α I : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [Finite I] [LinearOrder I] {D : Dial b I T}

variable {S : Station R B D} {ps : List (Cut T)}
variable {x y : α → Wrd I} {f : ∀ i, WOp (x i) (y i)}

namespace Slot

variable (h : S.Slot ps x) (s : Sonde R b B)
variable {qs : List (Cut (STw s.p I))} (e : s.cuts D ps = qs)

/-- Slot sensor test with cuts rewritten explicitly. -/
def meter (e : s.cuts D ps = qs) :
    Pt (S.slot x ps) → Pt (s.sense.slot (x s.i) qs) :=
  e ▸ (h.test s).pt

lemma flow_meter : Pt.Flow D.rays s.sense.rays (h.meter s e) := by
  subst qs
  exact (h.test s).flow (s.rays_tw D)

lemma meter_π (a : Pt (S.X x)) :
    h.meter s e (a.ap (QSlot.π _ ps)) =
      (((S.scan h.valid).test s).pt a).ap (QSlot.π _ qs) := by
  subst qs
  exact ((S.scan h.valid).natRel_π h.reg h.regSense s).pt a |>.symm

end Slot

/-- Single gate candidate. -/
structure Permit (S : Station R B D) (k : Gate b I) (d : T)
    {x y : α → Wrd I} (f : ∀ i, WOp (x i) (y i)) : Prop where
  wf : k.WF
  single (i : α) : (f i).Single (k.key i)
  avail (i : α) : (f i).Avail
  src : S.Slot (k.cuts D) x
  tgt : S.Slot (k.cuts D) y
  cost (i : α) : (f i).cost ≤ D.eval i d

variable {k : Gate b I} {d : T}

lemma Works.permit (h : S.Works k d f) : S.Permit k d f :=
  ⟨h.wf, h.single, h.avail, h.has.src, h.has.tgt, h.cost⟩

namespace Permit

variable (p : S.Permit k d f) (s : Sonde R b B)

include p in
lemma keyed : WOp.Keyed s.p (k.key s.i) (s.tw D d) (f s.i) :=
  ⟨p.single _, p.avail _, (STw.ofTT s.p).monotone' (p.cost _)⟩

/-- Desired point behavior. -/
def On (u : Pt (S.slot x (k.cuts D))) (v : Pt (S.slot y (k.cuts D))) : Prop :=
  ∀ s, ((p.keyed s).act s.sense _).pt ((p.src.test s).pt u) = (p.tgt.test s).pt v

lemma consistent : Pt.Consistent p.On := by
  intro _ _ _ _ h h' l e
  refine p.tgt.scan.le_pt e (fun s => ?_)
  change (p.tgt.test s).pt _ ≤ (p.tgt.test s).pt _
  rw [← h s, ← h' s]
  exact Sat.pt_mono _ ((p.src.test s).pt_mono l)

lemma has (r : ∀ a, Sat.Realizes p.On a (a + d)) :
    S.Has (k.cuts D) d f := by
  obtain ⟨g, hg⟩ := Sat.lift_pt d p.src.scan.pm.toIsSheaf p.tgt.scan.pm.toIsSheaf
    p.src.scan.pm.spannedHigh p.tgt.scan.pm.spannedHigh _ p.consistent r
  refine ⟨p.src, p.tgt, p.cost, fun s => (p.single _).admits_gate s D (p.avail _),
    g, fun s => p.src.scan.rel_of_pt p.tgt.scan s (fun u => ?_)⟩
  exact le_trans (Sat.pt_relax _ ((p.keyed s).cost) _) (hg u s).le

lemma sighted (h : S.Has (k.cuts D) d f) (u) : p.On u ((S.eval _ d f).pt u) := by
  intro s
  exact Pt.eq_of_common (Sat.pt_relax ..) ((h.rel s).pt u)
    (by simp)

lemma follows {qs} (e : s.cuts D (k.cuts D) = qs) (h : S.Has (k.cuts D) d f) (u) :
    ((p.keyed s).act s.sense qs).pt (p.src.meter s e u) =
      p.tgt.meter s e ((S.eval _ d f).pt u) := by
  subst qs
  exact p.sighted h u s

lemma hit (h : S.Has (k.cuts D) d f) {u v} (r : p.On u v) (e : u.deg + d = v.deg) :
    (S.eval _ d f).pt u = v :=
  Pt.eq_of_le (p.consistent (p.sighted h u) r le_rfl e.le) e

end Permit
end BSD.P4.Station

end OAI.NumberTheory.BirchSwinnertonDyer
