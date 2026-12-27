module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Lake.Riffle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Wrap.Turn

/-!
Comparison zigzag after taking cones.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Lake
open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

open BSDSpec.Laurent Impact BSDSpec.Laurent.Layers Replay Opposite Wrap

variable {D : Type 1} [LargeCategory D] [Abelian D]

section

variable {V : Type} [Finite V] {J : Type 1} [LargeCategory J]

variable (V D) in
abbrev cone : Back V D ⥤ Cpx D := turn V D ⋙ (evaluation _ _).obj .star

/-- Cone diagram for a family of complexes with incoming arrows. -/
abbrev lake (X : Pool D V J) : J ⥤ Cpx D :=
  X.wing.flip ⋙ cone D V

abbrev run {X Y : Pool D V J} (a : Route X Y) : lake X ⟶ lake Y :=
  Functor.whiskerRight ((flipFunctor _ _ _).map a.wing) (cone D V)

lemma quasi_run {X Y : Pool D V J} (a : Route X Y) (j : J)
    (hc : QuasiIso (a.center.app j)) (hz : ∀ v, QuasiIso ((a.zone v).app j)) :
    QuasiIso ((run a).app j) := by
  apply quasi_turn
  rintro ⟨(_|v)⟩
  · exact hc
  · exact hz v

variable {L : Type} [SmallCategory L]

lemma lake_extend (X : Pool D V J) :
    lake (extendPool L X) = (repeatOn L J _).obj (lake X) := rfl

end

section

variable {J : Type 1} [LargeCategory J]

/-- Three-step zigzag; middle step only required to be
quasi-isomorphism where adequate. -/
structure Rapids (ok : J → Prop) (X Y : J ⥤ Cpx D) where
  bank : J ⥤ Cpx D
  deep : J ⥤ Cpx D
  start : X ⟶ bank
  step : deep ⟶ bank
  finish : deep ⟶ Y
  qstart (j) : QuasiIso (start.app j)
  qstep (j) : ok j → QuasiIso (step.app j)
  qfinish (j) : QuasiIso (finish.app j)

def Rapids.prepend {ok : J → Prop} {X Y Z : J ⥤ Cpx D}
    (a : Rapids ok X Y) (i : Z ≅ X) : Rapids ok Z Y where
  __ := a
  start := i.hom ≫ a.start
  qstart j := by
    rw [NatTrans.comp_app]
    have := a.qstart j
    infer_instance

end

variable {V : Type} [Finite V] {E : Type 1} [LargeCategory E]
  [Preadditive E] {F : V → Type 1} [∀ v, LargeCategory (F v)] [∀ v, Preadditive (F v)]
  {res : ∀ v, E ⥤ F v}
  {S : Finset Nat.Primes} {Q : Type} [Group Q] [TopologicalSpace Q]
  {R : V → Type} [∀ v, Group (R v)] [∀ v, TopologicalSpace (R v)]
  {loc : ∀ v, R v →ₜ* Q}
  {t : Tableau S loc} {r : Rack S loc res} {art pg : Side res D}
  {e : Route art pg} {d : ℤ}
  (s : Stage t r e d)
variable {J : Type 1} [LargeCategory J] {p : J ⥤ E}

namespace Course
variable {s} {u : Springs p art} (c : Course s u)

/-- The section cone, over the product category. -/
abbrev complex : (Level Q)ᵒᵖ × J ⥤ Cpx D :=
  lake c.model

def zigzagRaw :
    Rapids (fun z ↦ Adequate t r d (p.obj z.2) z.1.unop)
      (lake (extendPool (Level Q)ᵒᵖ u.pool)) c.complex where
  bank := lake (target s u)
  deep := lake c.middle
  start := run (pour s u)
  step := run c.step
  finish := run c.finish
  qstart z := quasi_run (pour s u) z (s.fromArtQE z.1 (op .star) (p.obj z.2))
    (fun v ↦ (inferInstance : QuasiIso (𝟙 ((u.water v).obj z.2))))
  qstep z ok := quasi_run c.step z (s.stepQE z.1 (op .star) (p.obj z.2) ok trivial)
    (fun v ↦ (inferInstance : QuasiIso (𝟙 ((u.water v).obj z.2))))
  qfinish z := quasi_run c.finish z (s.finishQE z.1 (op .star) (p.obj z.2))
    (fun v ↦ c.quasi v z.2)

def zigzag :
    Rapids (fun z ↦ Adequate t r d (p.obj z.2) z.1.unop)
      ((repeatOn (Level Q)ᵒᵖ J _).obj (lake u.pool)) c.complex :=
  c.zigzagRaw.prepend (eqToIso (lake_extend _).symm)

end Course

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Lake
