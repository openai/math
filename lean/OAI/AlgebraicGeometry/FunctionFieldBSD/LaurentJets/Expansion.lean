module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Axis
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Board

/-!
# Strict Laurent expansion: specification

`Panel.expn` gives the Laurent expansion of a raw scalar (see `HasExpansion`).
Used to identify sections and principal parts with the two lattices in
the Laurent vector space.

Inputs here: existence, uniqueness and compatibility — `ExpansionLaw`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ} (P : Panel k d)


/-- Map with the expansion and compatibility properties. -/
structure Expansion where
  map (n : ℕ) : letI := (P.baseD n).algR0; (P.D n).R0 →ₐ[k] Jet k (Mark d) n
  spec {n} (r : (P.D n).R0) (z) : P.HasExpansion r z ↔ map n r = z
  x (n) : map n (P.xR0 n) = Jet.x
  axis (b n) : map n (P.axisR0 b n) = Jet.axis b
  cut {m n} (h : m ≤ n) (r) :
    map m ((P.X.thickIncl P.F.x h).r0 r) = Jet.cut h (map n r)
  tilt {q m n} [NeZero q] (T : P.Tilt q) (o : T.Over) (h : m ≤ q*n) (r) :
    map m ((T.onD h).r0 r) = Jet.inflate q h (map n r)

class ExpansionLaw : Prop where
  nonempty : ∀ {k : Type} [Field k] [IsAlgClosed k] {d : ℕ} (P : Panel k d), Nonempty P.Expansion

variable [ExpansionLaw] {n : ℕ}

def expansion : P.Expansion := Classical.choice (ExpansionLaw.nonempty P)

/-- Expansion of a raw scalar. -/
def expn (n : ℕ) : (P.D n).R0 →+* Jet k (Mark d) n :=
  letI := (P.baseD n).algR0
  (P.expansion.map n).toRingHom

lemma hasExpansion_iff {r : (P.D n).R0} {z} : P.HasExpansion r z ↔ P.expn n r = z :=
  P.expansion.spec ..

lemma hasExpansion_expn (r : (P.D n).R0) : P.HasExpansion r (P.expn n r) :=
  P.hasExpansion_iff.mpr rfl

lemma vert_expn (r : (P.D n).R0) : (P.expn n r).Vert 0 := (P.hasExpansion_expn r).vert

lemma expn_spR0 (x : k) :
    P.expn n ((P.baseD n).spR0 x) = algebraMap _ _ x :=
  letI := (P.baseD n).algR0
  (P.expansion.map n).commutes x

lemma expn_smul (c : k) (r : (P.D n).R0) :
    letI := (P.baseD n).algR0
    P.expn n (c • r) = c • P.expn n r :=
  letI := (P.baseD n).algR0
  map_smul (P.expansion.map n) c r

@[simp] lemma expn_xR0 : P.expn n (P.xR0 n) = Jet.x := P.expansion.x _

@[simp] lemma expn_axisR0 (b) : P.expn n (P.axisR0 b n) = Jet.axis b := P.expansion.axis ..

lemma expn_cut {m} (h : m ≤ n) (r) :
    P.expn m ((P.X.thickIncl P.F.x h).r0 r) = Jet.cut h (P.expn n r) :=
  P.expansion.cut ..

lemma expn_tilt {q m} [NeZero q] (T : P.Tilt q) (o : T.Over) (h : m ≤ q*n) (r) :
    P.expn m ((T.onD h).r0 r) = Jet.inflate q h (P.expn n r) :=
  P.expansion.tilt T o ..

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Expansion map on sections. -/
def secExp (E : (P.D n).TB I) :
    E.sec (P.baseD n) →ₗ[k] (I → Jet k (Mark d) n) := by
  letI := (P.baseD n).algR0
  exact (LinearMap.pi fun i ↦ ((P.expansion.map n).toLinearMap.comp
    (LinearMap.proj i)).comp (Submodule.subtype _))

lemma secExp_apply (E : (P.D n).TB I) (s : E.sec (P.baseD n)) (i : I) :
    P.secExp E s i = P.expn n (s.val i) := rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
