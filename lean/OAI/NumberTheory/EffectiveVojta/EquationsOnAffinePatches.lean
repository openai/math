module

public import OAI.NumberTheory.EffectiveVojta.ChartTransitions
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.SolutionSearch
import OAI.NumberTheory.EffectiveVojta.Patch.PrincipalOpens
import OAI.NumberTheory.EffectiveVojta.FinitePresentations
import OAI.NumberTheory.EffectiveVojta.ManySortedModel.ArithmeticTransfer
import OAI.NumberTheory.EffectiveVojta.ManySortedModel.SearchCorrectness
import OAI.NumberTheory.EffectiveVojta.Extraction.Dictionary
import OAI.NumberTheory.Transcendence.Geo.Point.Residue

/-!
# Equations on other affine patches

The cut includes the complement of its chosen patch. Given equations on
another patch and a recipe describing the transition, `Equations.run`
searches for a list of polynomials defining the same closed set there.
The criterion `Fits` uses only field operations. The geometry guarantees
existence and identifies the zero locus. See `Equations.run_partrec`
and `Equations.correct`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Equations
open AlgebraicGeometry CategoryTheory ManySortedModel

/-- Minimal polynomial, patch arity and equations, transition recipe and cut equation. -/
public abbrev Data := (Coeff × EqPatch) × (Recipe × Poly)

structure Context where
  F : Type
  [field : Field F]
  [char : CharZero F]

abbrev fam : Fam Context := ⟨tag% "eq.field", Context.F, by
  intro c; let := c.field; exact ⟨(0 : c.F)⟩⟩

local instance (c : Context) : Field (fam c) := c.field
local instance (c : Context) : CharZero (fam c) := c.char

/-- Desired behavior on all field points. -/
def Fits (c : Context) (i : Data) (L : List Poly) : Prop :=
  ∀ β : fam c, i.1.1.eval β = 0 →
  ∀ xs, i.1.2.Holds β xs →
    ((∀ ys ∈ i.2.1.eval β xs, i.2.2.eval β ys = 0) ↔
      ∀ p ∈ L, p.eval β xs = 0)

def Goal (i : Data) (L : List Poly) : Prop := ∀ c, Fits c i L
def Bad (c : Context) (i : Data) (L : List Poly) : Prop := ¬ Fits c i L

set_option synthInstance.maxSize 2048 in -- nested code type
/-- One fixed theory to read arbitrary codes in fields. -/
def event : Event fun M : ManySortedModel Context =>
    ∀ i L, Goal i L → ¬ M.test Bad i L := by
  at_generic M =>
  have := here% (basic Context)
  have := here% (fieldLaws fam)
  rintro ⟨⟨k, n, ps⟩, r, p⟩ L h
  rw [test, here% (quote_prod (Coeff × EqPatch) (Recipe × Poly)),
    here% (quote_prod Coeff EqPatch), here% (quote_prod Recipe Poly),
    here% (quote_prod ℕ (List Poly)), here% quote_nat]
  suffices
      ∀ β : M.ty fam, M.evalCoeff (M.quote k) β = 0 →
      ∀ xs, M.llength (A := fam) xs = (n : M.N) ∧ M.eqs (M.quote ps) β xs →
        ((∀ ys, M.evalRecipe (M.quote r) β xs ys → M.evalPoly (M.quote p) β ys = 0) ↔
          M.eqs (M.quote L) β xs) by
    revert this
    transfer
    exact fun _ _ _ _ _ _ _ good bad => bad good
  rintro β hb X ⟨hlen, he⟩
  obtain ⟨xs, hxs, rfl⟩ := here% (exists_list fam) n X hlen
  rw [here% (Coeff.shadow fam)] at hb
  have eqs := here% (Poly.shadow_eqs fam)
  have recp := here% (Recipe.shadow fam)
  have eval := here% (Poly.shadow fam)
  rw [eqs] at he ⊢
  refine Iff.trans ?_ (h { F := M.ty fam } β hb xs ⟨hxs, he⟩)
  constructor
  · intro h' ys hy
    exact (eval p β ys).symm.trans (h' _ ((recp ..).mpr ⟨_, hy, rfl⟩))
  · intro h' Y hy
    obtain ⟨ys, hm, rfl⟩ := (recp ..).mp hy
    exact (eval p β ys).trans (h' ys hm)

def request : Request (fun i => ∃ L, Goal i L) Bad where
  U M := ∀ i L, Goal i L → ¬ M.test Bad i L
  evt := event
  ready := by
    rintro i ⟨L, h⟩
    exact ⟨{L}, fun _ u f => u _ _ h (f L rfl), by simp⟩

/-- Explicit configuration (literal syntax DAG). Not intended for writing out
unshared, printing, compilation or evaluation in Lean. -/
public noncomputable def config : Config := explicit_value% request.cfg

theorem extract : config = request.cfg := by explicit_rfl

theorem traceOk : Traceable request.trail := by agree_dict

/-- Algorithm: use the explicit configuration with first-order validity search. -/
@[expose] public def run : Data →. List Poly := config.solve

public theorem run_partrec : Partrec run := config.solve_partrec

theorem works (i : Data) (hi : ∃ L, Goal i L) :
    ∃ L ∈ run i, Goal i L := by
  rw [run, extract]
  obtain ⟨_, h⟩ := Part.dom_iff_mem.mp (request.halts i hi)
  exact ⟨_, h, fun c => not_not.mp (request.sound traceOk i _ h c)⟩

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
  {target portal : Patch π} {α : K} {r : Recipe}

/-- Field criterion for the portal exception. -/
theorem on_points (hr : target.Transition portal α r) (p : Poly)
    {F : Type} [Field F] [Algebra K F] (x : X.pt F)
    (hx : π.pt x = Sp.pt (algebraMap K F)) (ht : x.support ∈ target.U) :
    (∀ ys ∈ r.eval (algebraMap K F α) (target.coord x),
      p.eval (algebraMap K F α) ys = 0) ↔
        x.support ∉ portal.outside α p := by
  have h := hr x ht
  rw [hx, Sp.toRingHom_pt] at h
  simp only [h, portal.mem_outside _ _ hx]
  constructor
  · exact fun he ⟨hy, hn⟩ => hn (he _ ⟨hy, rfl⟩)
  · rintro he ys ⟨hy, rfl⟩
    exact not_not.mp (fun hn => he ⟨hy, hn⟩)

variable [NumberField K] {k : Coeff} {q : EqPatch}
  (hk : k.Represents α) (hq : q.Encodes α target)
  (hr : target.Transition portal α r)

include hk hq hr

theorem goalExists [LocallyOfFiniteType π] [QuasiCompact π] (p : Poly) :
    ∃ L, Goal ((k, q), r, p) L := by
  obtain ⟨L, hL⟩ := target.exists_equations_code hk _
    (portal.outside α p).isOpen.isClosed_compl
  refine ⟨L, ?_⟩
  intro c β hb xs hxs
  obtain ⟨f, rfl⟩ := hk.lift β hb
  let := f.toAlgebra
  obtain ⟨x, hx, ht, rfl⟩ := (hq.2 xs).mp hxs
  exact (on_points hr p x hx ht).trans (hL x hx ht)

/-- Compute equations for the exception specified by the single portal equation,
on another patch. Requires the usual finite-type assumptions and presentations
of the coefficient field and that patch, and transition to the portal. -/
public theorem correct [LocallyOfFiniteType π] [QuasiCompact π] (p : Poly) :
    ∃ L ∈ run ((k, q), r, p), ∀ z ∈ target.U,
      z ∉ portal.outside α p ↔ ∀ t ∈ L, z ∉ target.outside α t := by
  obtain ⟨L, h, hL⟩ := works _ (goalExists hk hq hr p)
  refine ⟨L, h, ?_⟩
  intro z
  rw [← Scheme.pt.support_ptRes z]
  intro hz
  let x := X.ptRes z
  let F : Type := X.residueField z
  let : Algebra K F := (π.pt x).toRingHom.toAlgebra
  have hx : π.pt x = Sp.pt (algebraMap K F) := (Sp.pt_toRingHom _).symm
  have : CharZero F := charZero_of_injective_ringHom (algebraMap K F).injective
  have eqv := (on_points hr p x hx hz).symm.trans
    (hL { F := F } _ (hk.eval_map _) _ ((hq.2 _).mpr ⟨x, hx, hz, rfl⟩))
  exact eqv.trans (forall₂_congr fun t _ => by
    rw [target.mem_outside _ _ hx, and_iff_right hz, not_ne_iff])

end OAI.NumberTheory.EffectiveVojta.Equations
