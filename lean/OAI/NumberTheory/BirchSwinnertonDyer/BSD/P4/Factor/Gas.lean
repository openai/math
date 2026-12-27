module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GraftPlate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Trail.Lintel

/-!
# The table of all markers computed by one choice of factorization

An entry specifies a twist payable for marking and the marker length.
Restriction, shortening, increasing twist, etc. give transitions.
For each entry we can boost high in width by a finite pin on x, which
doesn't change such marker spaces.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
open P2 Log SharedCat Short _root_.CategoryTheory CategoryTheory Limits ShelfSpot
open scoped NNReal

universe u v w h

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}
    {α β I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {S : Drapery.{u,v,w,h} R}
    (X : Dawn S.toHorizon) (C : Catalog R M n) {j : Job R M n b I S}
    {D E : OTb b I} {s t : Span b.u}

variable {l : Span b.u}

namespace Job

variable (j) in
structure Stop (l : Span b.u) where
  D : OTb b I
  room : j.Roomy D
  s : Span b.u
  le : s ≤ l

namespace Stop

def site (i : j.Stop l) := mark j.x i.D i.s

instance : Preorder (j.Stop l) := Preorder.lift site

def Order (j : Job R M n b I S) (l) : j.Stop l →o ShelfSpot b I :=
  ⟨site, fun _ _ e => e⟩

omit [Finite I] [LinearOrder I] in
lemma le_tw {i k : j.Stop l} (e : i ≤ k) : i.D ≤ k.D :=
  (stamp ((Order _ _).monotone e)).le

variable (i : j.Stop l)

def Funded : Prop := j.Wide (j.before i.D l)

omit [LinearOrder I] in
private lemma plus (d : Dose b.u b.u) (E) (h : j.Wide E) :
    j.Wide (E + (d.raise {j.x}).val) := by
  refine h.wideWith.add_null (fun _ _ => show (0 : Ctrl b.u Seam) ∈ _ from ?_)
    (Twist.width_nonneg (d.raise {j.x}).2)
  simp

def bump (d : Dose b.u b.u) : j.Stop l →o j.Stop l where
  toFun k := ⟨_, k.room.add rfl (d.temper {j.x}) (fun _ _ => Twist.width_nonneg (d.raise _).2 _),
              k.s, k.le⟩
  monotone' _ _ e := (shift _).monotone ((Order j _).monotone e)

omit [LinearOrder I] in
lemma le_bump (d) : i ≤ bump d i := le_shift i.site (d.raise {j.x}).2

lemma safe_bump (d) : j.Clear i.D (bump d i).D :=
  ⟨_,rfl, fun t => (Panel.armed_beacon j.x t).raise (j.safe t) d⟩

omit [LinearOrder I] in
lemma above (d) (h : i.Funded) : (bump d i).Funded := by
  change j.Wide (j.before (i.D + _) l)
  rw [before, add_sub_right_comm]
  exact plus d _ h

omit [LinearOrder I] in
lemma reaches : ∃ d, (bump d i).Funded := by
  obtain ⟨d, hd⟩ := ((i.room.before l).raise (fun _ => Short.Small.refl _)).exists
  refine ⟨d, ?_⟩
  change j.Wide (j.before (i.D + _) l)
  rw [before, add_sub_right_comm]
  exact hd.wide

end Stop

variable (j) in
abbrev stopP (l) := j.pq.along (Stop.Order j l)
variable (j) in
abbrev stopNext (l) := j.pq.along ((shift j.π.val).comp (Stop.Order j l))

end Job

abbrev Sail.stopW (v : Sail j) (l) := v.wq.along (Job.Stop.Order j l)

variable {v : Sail j} (r : Suit v)

variable (j) in
abbrev Job.ptab (l) : (j.stopP l).Table (j.lim X) :=
  ⟨fun i => j.pmark' X C i.room i.s⟩

variable (j) in
abbrev Job.ntab (l) : (j.stopNext l).Table (j.lim X) :=
  ⟨fun i => j.pmark' X C i.room.up i.s⟩

abbrev Suit.wtab (l) : (v.stopW l).Table (j.lim X) :=
  ⟨fun i => r.wm' X C i.room i.s⟩

namespace Job.Stop

variable (i : j.Stop l)

lemma p_go (d) : (j.ptab X C l).Go (i.le_bump d) :=
  j.pm_clear X C i.room (bump d i).room (i.safe_bump d) _

lemma n_go (d) : (j.ntab X C l).Go (i.le_bump d) :=
  j.pm_clear X C i.room.up (bump d i).room.up (i.safe_bump d).up _

lemma w_go (d) : (r.wtab X C l).Go (i.le_bump d) :=
  r.clear X C i.room (bump d i).room (i.safe_bump d) _

include X C r in
lemma braceW : Nonempty (Trail.Brace Funded (v.stopW l) i) :=
  let ⟨d,h⟩ := i.reaches
  ⟨⟨_,fun k => k.le_bump d,h, fun k => k.above d, fun k => (k.w_go X C r d).iso⟩⟩

include X C in
lemma braceN : Nonempty (Trail.Brace Funded (j.stopNext l) i) :=
  let ⟨d,h⟩ := i.reaches
  ⟨⟨_,fun k => k.le_bump d,h, fun k => k.above d, fun k => (k.n_go X C d).iso⟩⟩

end Job.Stop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
