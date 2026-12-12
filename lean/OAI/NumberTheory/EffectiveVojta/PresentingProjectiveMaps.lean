module

public import Mathlib.NumberTheory.NumberField.Basic
public import OAI.NumberTheory.EffectiveVojta.AffinePatch
public import OAI.NumberTheory.Transcendence.Geo.Proj.Vector
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine
import OAI.NumberTheory.EffectiveVojta.PolynomialEncoding
import OAI.NumberTheory.EffectiveVojta.Patch.SimultaneousFractions

/-!
# Presenting maps to projective space

On an affine patch, every morphism to projective space can be presented
by local polynomial tuples on principal opens. Correctness of the
coordinates on every stalk determines the morphism on such an open.
For validity of the resulting recipe it suffices to check field points.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open PSpace (Rep)

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
variable {ι : Type} {n : ℕ}

/-- A local law tuple: the polynomial defining a principal open,
then the homogeneous coordinates on it. -/
structure LocalLaw (n : ℕ) where
  q : Poly
  ps : Fin n → Poly

def LocalLaw.clause (l : LocalLaw n) : Clause :=
  (0, [], [l.q], List.ofFn l.ps)

section
variable (a : Patch π) (α : K) (j : X ⟶ PSpace ι) (e : Fin n ≃ ι)

def LocalLaw.domain (l : LocalLaw n) : X.Opens :=
  a.outside α l.q

def LocalLaw.Good (l : LocalLaw n) : Prop :=
  ∀ x ∈ l.domain a α,
    Rep (j.pt (X.ptOs x))
      (fun i => a.eval ((l.ps (e.symm i)).val α a.n) x)

/-- Literal local presentation. -/
def LocalLaws (r : Recipe) : Prop :=
  ∃ L : List (LocalLaw n),
    (∀ l ∈ L, l.Good a α j e) ∧
    (∀ x ∈ a.U, ∃ l ∈ L, x ∈ l.domain a α) ∧
    r = L.map LocalLaw.clause

end

theorem LocalLaw.Good.eval {a : Patch π} {α : K} {j : X ⟶ PSpace ι}
    {e : Fin n ≃ ι} {l : LocalLaw n} (hl : l.Good a α j e)
    {F : Type} [Field F] (x : X.pt F) (hx : x.support ∈ a.U) :
    let vs := l.clause.eval ((π.pt x).toRingHom α) (a.coord x)
    (x.support ∈ l.domain a α → vs.Nonempty) ∧ vs ⊆
      {v | ∃ u : Fin n → F, Rep (j.pt x) (u ∘ e.symm) ∧ List.ofFn u = v} := by
  let read (p : Poly) := x.eval (a.eval (p.val α a.n))
  have eval (p : Poly) :
      p.eval ((π.pt x).toRingHom α) (a.coord x) = read p :=
    (Poly.eval_ofFn' ..).trans (a.chart.eval_ev ..).symm
  have emits (v : List F) :
      v ∈ l.clause.eval ((π.pt x).toRingHom α) (a.coord x) ↔
      x.support ∈ l.domain a α ∧ List.ofFn (read ∘ l.ps) = v := by
    have hd : x.support ∈ l.domain a α ↔ read l.q ≠ 0 :=
      (and_iff_right hx).trans
        (((a.chart.reg_eval _ _ hx).mem_unitOpen.trans
          (isUnit_map_iff x.evalOs _).symm).trans isUnit_iff_ne_zero)
    simp [LocalLaw.clause, Clause.eval, eval, hd, List.map_ofFn, Function.comp_def, eq_comm]

  constructor
  · exact fun hd => ⟨_, (emits _).mpr ⟨hd, rfl⟩⟩
  · intro v hv
    obtain ⟨hd, he⟩ := (emits _).mp hv
    have h := (hl _ hd).map x.evalOs
    rw [← Scheme.pt.pt_map, x.ptOs_map_evalOs] at h
    exact ⟨read ∘ l.ps, h, he⟩

theorem LocalLaws.eval {a : Patch π} {α : K} {j : X ⟶ PSpace ι}
    {e : Fin n ≃ ι} {r : Recipe} (h : LocalLaws a α j e r)
    {F : Type} [Field F] (x : X.pt F) (hx : x.support ∈ a.U) :
    let vs := r.eval ((π.pt x).toRingHom α) (a.coord x)
    vs.Nonempty ∧ vs ⊆
      {v | ∃ u : Fin n → F, Rep (j.pt x) (u ∘ e.symm) ∧ List.ofFn u = v} := by
  rcases h with ⟨L, hL, hcov, rfl⟩
  constructor
  · obtain ⟨l, hl, hd⟩ := hcov _ hx
    obtain ⟨v, hv⟩ := ((hL l hl).eval x hx).1 hd
    exact ⟨v, _, List.mem_map.mpr ⟨_, hl, rfl⟩, hv⟩
  · rintro v ⟨c, hc, hv⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
    exact ((hL l hl).eval x hx).2 hv

variable [NumberField K] (a : Patch π) {α : K} {c : Coeff}

private theorem through
    (hα : c.Represents α) (j : X ⟶ PSpace ι) (e : Fin n ≃ ι)
    {x : X} (hx : x ∈ a.U) :
    ∃ l : LocalLaw n, l.Good a α j e ∧ x ∈ l.domain a α := by
  -- A tuple of homogeneous coordinates regular near x.
  obtain ⟨u, hu⟩ := (j.lineMap (PSpace.O1 ι)).exists_frame' x
  let v i := j.rawMap (PSpace.X i)
  let s i := (u⁻¹).val * v (e i)
  have hs i : X.RegAt x (s i) :=
    hu.frame_iff'.mp ((PSpace.generates_pull_X j).reg _ x)
  -- Clear denominators.
  obtain ⟨q, p, hq, eq⟩ := a.exists_fraction hx s hs (fun _ => True) (by simp)
  obtain ⟨q', rfl⟩ := Poly.val_surjective hα _ q
  choose ps hp using fun i => Poly.val_surjective hα _ (p i)

  refine ⟨⟨q', ps⟩, ?_, hx, (a.chart.reg_eval _ _ hx).mem_unitOpen.mpr hq⟩
  intro y hy
  have hq' := Scheme.isUnit_of_mem_unitOpen hy.2
  have hu' := Pi.isUnit_iff.mp (u⁻¹).isUnit y
  have h : Rep (j.pt (X.ptOs y)) (fun i => v i y) :=
    (PSpace.hasCoords_pull_X j).rep_ptOs y
  convert h.unit_smul (hq'.mul hu').unit using 1
  symm
  funext i
  change (_ * _ * _ = a.eval ((ps (e.symm i)).val _ _) y)
  dsimp only at hp
  rw [mul_assoc, hp, ← (eq _ hy.1 hq').2]
  dsimp only [s]
  rw [Pi.mul_apply, e.apply_symm_apply]

theorem exists_localLaws
    (hα : c.Represents α) (j : X ⟶ PSpace ι) (e : Fin n ≃ ι) :
    ∃ r : Recipe, LocalLaws a α j e r := by
  let S := {l : LocalLaw n // l.Good a α j e}
  obtain ⟨s, hs⟩ := a.aff.isCompact.elim_finite_subcover
    (fun l : S => (l.val.domain a α : Set X))
    (fun _ => (LocalLaw.domain ..).isOpen) (by
      intro x hx
      obtain ⟨l, hl, hd⟩ := through a hα j e hx
      exact Set.mem_iUnion.mpr ⟨⟨l, hl⟩, hd⟩)
  refine ⟨_, s.toList.map Subtype.val, ?_, ?_, rfl⟩
  · intro l hl
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hl
    exact l.property
  · intro x hx
    obtain ⟨l, hl, hx⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact ⟨_, List.mem_map.mpr ⟨_, Finset.mem_toList.mpr hl, rfl⟩, hx⟩

end OAI.NumberTheory.EffectiveVojta
