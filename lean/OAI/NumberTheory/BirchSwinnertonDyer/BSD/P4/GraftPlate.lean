module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DawnGlassGlass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Early

/-!
# Rigs on the early and wide routes, in the rank quotient

As distinct from Ferry, which has to compare readings and reindex
on the way through, here we reach the actual category of the rank
pair. Compatibility with readings uses a fitting Dawn.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory

namespace Rig

variable {P Q A B : Type*} [Category* P] [Category* Q] [Category* A] [Category* B]
    {F : P ⥤ A} {G : Q ⥤ B} {x y : A} (k : A ⥤ B)

structure Painted (u : Rig F x) (v : Rig F y)
    (p : Rig G (k.obj x)) (q : Rig G (k.obj y)) : Prop where
  lift {f} : u.Lift v f → p.Lift q (k.map f)
  back {g} : v.Lift u g → q.Lift p (k.map g)

namespace Painted

variable {k} {u : Rig F x} {v : Rig F y}
    {p : Rig G (k.obj x)} {q : Rig G (k.obj y)}
    (c : Painted k u v p q)
include c

lemma lsm {f} (h : u.LSM v f) : p.LSM q (k.map f) :=
  let ⟨_,t,e⟩ := h.exists_ret
  ⟨c.lift h.lift, _, c.back t, by rw [← k.map_comp,e,k.map_id]⟩

lemma lse {f} (h : u.LSE v f) : p.LSE q (k.map f) :=
  let ⟨_,t,e⟩ := h.exists_sec
  ⟨c.lift h.lift, _, c.back t, by rw [← k.map_comp,e,k.map_id]⟩

lemma iso {i} (h : u.LIso v i) : p.LIso q (k.mapIso i) :=
  ⟨c.lift h.hom, c.back h.inv⟩

end Painted
end Rig

namespace Factor
open P2 Log SharedCat Short CategoryTheory Limits ShelfSpot
open scoped NNReal

universe u v w h

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}
    {α β I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {S : Drapery.{u,v,w,h} R}
    (X : Dawn S.toHorizon) (C : Catalog R M n) {j : Job R M n b I S}
    {D E : OTb b I} {s t : Span b.u}

structure Suit (v : Sail j) where
  coat : v.Coat
  repr : coat.Represented

variable {v : Sail j} (r : Suit v)

@[instance_reducible]
def Suit.pull (q : β → α) : Suit (v.pull q) :=
  ⟨v.recoat r.coat q, r.repr.pull _ _⟩

section
omit [Finite I] [LinearOrder I]
variable (j)

abbrev Job.lim := X.hear b j.B

abbrev Job.kp {x} (z : Rig (saw R b j.B) x) (hz : z.Represented) :
    Rig (j.lim X) ((S.mist b j.B).obj x) :=
  X.glass z.rise (hz.pull _ _)

lemma Job.kp_paint {x y} {z : Rig (saw R b j.B) x} {w : Rig (saw ..) y}
    (hz : z.Represented) (hw : w.Represented) :
    Rig.Painted (S.mist b j.B) z w (j.kp X z hz) (j.kp X w hw) :=
  ⟨fun h => X.lift_glass _ _ (h.pull Prod.fst b.linLe_bump.le),
   fun h => X.lift_glass _ _ (h.pull Prod.fst b.linLe_bump.le)⟩

variable {j}

abbrev Suit.kw {x} (z : Rig (saw R b j.A) x) (hz : z.Represented) :
    Rig (j.lim X) (v.ferry.obj x) :=
  X.glass (z.boat r.coat) (hz.boat r.coat r.repr)

lemma Suit.paint {x y} {z : Rig (saw R b j.A) x} {w : Rig (saw ..) y}
    (hz : z.Represented) (hw : w.Represented) :
    Rig.Painted v.ferry z w (r.kw X z hz) (r.kw X w hw) :=
  ⟨fun h => X.lift_glass _ _ (h.boat r.coat),
   fun h => X.lift_glass _ _ (h.boat r.coat)⟩

end

variable (j) in
def Job.pmark' (d : j.Roomy D) (s) :
    Rig (j.lim X) (j.pq (mark j.x D s)) :=
  j.kp X _ (d.pm C s)

variable (j) in
abbrev Job.pmark (d : j.Wide D) := j.pmark' X C d.roomy

def Suit.ww (d : j.Early D) : Rig (j.lim X) (v.wq (wire D)) :=
  r.kw X _ (d.ow_repr C)

def Suit.wm' (d : j.Roomy D) (s) : Rig (j.lim X) (v.wq (mark j.x D s)) :=
  r.kw X _ (d.om C s)

abbrev Suit.wm (d : j.Early D) := r.wm' X C d.roomy

namespace Job

variable (j) (d : j.Wide D) (e : j.Wide E)

lemma pm_inc (z : mark j.x D s ≤ mark j.x E t) :
    (j.pmark X C d s).Lift (j.pmark X C e t) (j.pq.hop z) :=
  (j.kp_paint X (d.pm_repr C _) (e.pm_repr C _)).lift (j.pm_lift C z)

lemma pm_less (eq : D + (iarch j.x t).val = E) (le : t ≤ s)
    (d : j.Wide D) :
    (j.pmark X C e s).LSE (j.pmark X C e t) (j.pq.hop (short j.x E le)) :=
  (j.kp_paint X (e.pm_repr C _) (e.pm_repr C _)).lse (d.pm_short C eq le)

lemma pm_rear {u} (eq : D + (iarch j.x t).val = E) (add : s+t=u) :
    (j.pmark X C d s).LSM (j.pmark X C e u) (j.pq.hop (bar_tail eq add).first) :=
  (j.kp_paint X (d.pm_repr C _) (e.pm_repr C _)).lsm (d.pm_tail C eq add).1

lemma pm_clear (d : j.Roomy D) (e : j.Roomy E)
    (c : j.Clear D E) (s) :
    ∃ i, (j.pmark' X C d s).LIso (j.pmark' X C e s) i ∧ i.hom = j.pq.hop (mi j.x c.le s) :=
  let ⟨_,h,f⟩ := c.pm C s
  ⟨_, (j.kp_paint X (d.pm C _) (e.pm C _)).iso h, congrArg (S.mist b j.B).map f⟩

end Job

namespace Suit

variable (d : j.Early D) (e : j.Early E)

lemma inc (l : D ≤ E) :
    (r.ww X C d).LSM (r.ww X C e) (v.wq.hop (wi l)) :=
  (r.paint X (d.ow_repr C) (e.ow_repr C)).lsm (d.ow_lsm C l)

lemma mark_inc (z : mark j.x D s ≤ mark j.x E t) :
    (r.wm X C d s).Lift (r.wm X C e t) (v.wq.hop z) :=
  (r.paint X (d.om_repr C _) (e.om_repr C _)).lift (j.om_lift C z)

lemma read (s) :
    (r.ww X C d).Lift (r.wm X C d s) (v.wq.hop (rd ..)) :=
  (r.paint X (d.ow_repr C) (d.om_repr C _)).lift (j.om_read C s)

lemma detect (h : j.Detect D s) :
    (r.ww X C d).LSM (r.wm X C d s) (v.wq.hop (rd ..)) :=
  (r.paint X (d.ow_repr C) (d.om_repr C _)).lsm (d.om_detect C h)

include d in
lemma cut (eq : D + (iarch j.x s).val = E) :
    (r.ww X C e).LSE (r.wm X C e s) (v.wq.hop (rd ..)) :=
  (r.paint X (e.ow_repr C) (e.om_repr C _)).lse (d.om_cut C eq)

include d in
lemma less (eq : D + (iarch j.x t).val = E) (le : t ≤ s) :
    (r.wm X C e s).LSE (r.wm X C e t) (v.wq.hop (short j.x E le)) :=
  (r.paint X (e.om_repr C _) (e.om_repr C _)).lse (d.om_short C eq le)

lemma clear (d : j.Roomy D) (e : j.Roomy E)
    (c : j.Clear D E) (s) :
    ∃ i, (r.wm' X C d s).LIso (r.wm' X C e s) i ∧ i.hom = v.wq.hop (mi j.x c.le s) :=
  let ⟨_,h,f⟩ := c.om C s
  ⟨_, (r.paint X (d.om C _) (e.om C _)).iso h, congrArg v.ferry.map f⟩

end Suit

variable (u : Wing v)

structure Wing.Signal (d : j.Wide D) (s) : Prop where
  f : (j.pmark X C d s).Reads (r.wm X C d.early s)
    (j.pq.hop (rd ..)) (u.f d ≫ v.wq.hop (rd ..))
  g : (r.wm X C d.early s).Reads (j.pmark X C d.shift s)
    (v.wq.hop (rd ..)) (u.g d ≫ j.pq.hop (rd ..))

namespace Wing
variable {C u r}

lemma Ready.signal (fits : X.Fits (S := S)) {d : j.Wide D} (k : u.Ready C r.coat d s) :
    u.Signal X C r d s := by
  have a := (d.pm_repr C s).pull Prod.fst b.linLe_bump.le
  have b' := (d.shift.pm_repr C s).pull Prod.fst b.linLe_bump.le
  have c := (d.early.om_repr C s).boat r.coat r.repr
  obtain ⟨⟨f,lf,hf⟩,⟨g,lg,hg⟩⟩ := k.pass
  exact ⟨⟨f,fits.vitrify a c lf,hf⟩,⟨g,fits.vitrify c b' lg,hg⟩⟩

end Wing
end Factor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
