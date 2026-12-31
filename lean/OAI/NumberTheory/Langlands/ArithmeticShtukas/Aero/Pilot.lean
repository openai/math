module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Pole
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Twin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme.Station

/-!
# A principal station in an absolute plan
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable (q p : Pole g K)

/-- Principal station and clearing for a pair of poles.

* `q` is the fixed pole; `p` will vary.
* `s.l` is at `q`, `s.k` at `p`.
* For a short spark `b`, the principal palette `box b` is at the
  exact `q` lag (also used as the vista reference).
* For **measurements** use the `p` salary at that spark;
  for a **Pairing** the `q` salary at the twin spark. -/
structure Pilot (q p : Pole g K) where
  s : Extreme.Station g.d.High
  clear : Donor K

namespace Pilot

variable {q p} (a : Pilot q p)

def v : Vista g K := ⟨q.lag a.s.l, a.clear⟩

def host : AbsPlan g K := ⟨a.v, [q.visit a.s.l, p.visit a.s.k]⟩

def box (b : Spark g) := q.atLag a.s.l b

structure Ok : Prop where
  distinct : q.d.p ≠ p.d.p
  left : q.Site a.s.l a.v
  right : p.Site a.s.k a.v

structure Valid (b : Spark g) : Prop extends Ok a where
  short : b.Short
  fits : (a.box b).All a.host.Fits

/-- Room for spanning sites (needed separately at the two poles). -/
structure Full (Y X : Galaxy g K) : Prop where
  left : q.Full Y a.v
  right : p.Full X a.v

lemma left_mem : q.visit a.s.l ∈ a.host.extra := List.mem_cons_self
lemma right_mem : p.visit a.s.k ∈ a.host.extra := List.mem_cons_of_mem _ List.mem_cons_self

variable {a} {b : Spark g}

lemma Ok.vista (h : a.Ok) : a.v.OK := h.left.vista

lemma Ok.host (h : a.Ok) : a.host.OK where
  vista := h.vista
  extra i hi := by
    rcases List.mem_cons.mp hi with rfl | hi'
    · exact h.left.visit
    rcases List.mem_singleton.mp hi' with rfl
    exact h.right.visit
  distinct := by
    simp [Pilot.host, AbsPlan.visits, List.pairwise_cons]
    exact ⟨⟨h.left.fresh.distinct, h.right.fresh.distinct⟩, h.distinct⟩
  few := le_rfl
  wall i hi ne := by
    rcases List.mem_cons.mp hi with rfl | hi'
    · exact (ne rfl).elim
    rcases List.mem_singleton.mp hi' with rfl
    exact (ne rfl).elim

lemma Valid.plain (h : a.Valid b) : (a.box b).All a.v.plain.Fits :=
  fun i => (h.fits i).vista.plain

lemma Valid.rightFits (h : a.Valid b) :
    (a.box b).All (p.cut a.s.k a.v).Fits :=
  fun i => (h.fits i).wall a.right_mem

end Pilot

/-- Fresh short spark for an auxiliary test. -/
structure Fresh (b c : Spark g) : Prop where
  short : c.Short
  slot : c.slot = b.slot
  disjoint : Disjoint c.face b.face

lemma exists_fresh {b : Spark g} (hb : b.Short) : ∃ c, Fresh b c := by
  obtain ⟨c, hc, hd, he⟩ := b.exists_copy b.face
  exact ⟨c, ⟨(he _).mpr hb.short, (he _).mpr hb.rat⟩, hc, hd⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
