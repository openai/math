module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Manifest
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lander.Park

/-!
# An outing with helper subcamps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}


variable {H : Type} {X : UFrame H} {M : Manifest V X}
    {x y z : Lander g K s H} {v : H → Vista g K}
    {p : Spark g}

/-- Simultaneous campaigns on the row index (with absolute hosts) and the expanded land. -/
structure Camp (M : Manifest V X) (v : H → Vista g K) where
  out : LongPlan g K H
  land : LongPlan g K J

namespace Camp

variable (C : Camp M v)

structure Secure : Prop where
  out : C.out.Shelter X v
  land : C.land.OK V
  fields (j) : C.land.acre j = C.out.acre (M.row j)

structure OpenTo (d : H → g.d.Leg → ℝ) : Prop where
  out : C.out.Rotates X v d
  land : C.land.Rotates V (v ∘ M.row) (d ∘ M.row)

structure Shares (C' : Camp M v) : Prop where
  out : C.out.Cuts C'.out
  land : C.land.Cuts C'.land

abbrev plan := C.out.plan v

abbrev field : County g K J := .long C.land
abbrev grounds := C.field.district
abbrev row (k) := (County.absolute (I := MainIdx) (C.plan k)).district

lemma Shares.opens {C C' : Camp M v} {d} (h : C.Shares C') (u : C.OpenTo d) :
    C'.OpenTo d :=
  ⟨h.out.rotates u.out, h.land.rotates u.land⟩


abbrev joint (M : Manifest V X) (v : H → Vista g K) (x y : Lander g K s H) : Camp M v :=
  ⟨x.remote y v, (x.map M.row).remote (y.map M.row) (v ∘ M.row)⟩

abbrev solo (M : Manifest V X) (v : H → Vista g K) (x : Lander g K s H) : Camp M v :=
  ⟨x.solo v, (x.map M.row).solo (v ∘ M.row)⟩

lemma left : (joint M v x y).Shares (solo M v x) :=
  ⟨Lander.cuts_left, Lander.cuts_left⟩

lemma right : (joint M v x y).Shares (solo M v y) :=
  ⟨Lander.cuts_right, Lander.cuts_right⟩

variable (M) (h : x.Parks y X v)
include h

lemma joint_secure : (joint M v x y).Secure :=
  ⟨h.shelter, (h.map M.proj).remote_ok, fun _ => rfl⟩

lemma left_secure : (solo M v x).Secure :=
  ⟨(Lander.cuts_left.shelter h.shelter),
    (Lander.cuts_left.shelter (h.map M.proj).shelter).ok, fun _ => rfl⟩

lemma right_secure : (solo M v y).Secure :=
  ⟨(Lander.cuts_right.shelter h.shelter),
    (Lander.cuts_right.shelter (h.map M.proj).shelter).ok, fun _ => rfl⟩

lemma opens : (joint M v x y).OpenTo x.lag :=
  ⟨h.rotates, (h.map M.proj).rotates⟩

end Camp
end OAI.NumberTheory.Langlands.ArithmeticShtukas
