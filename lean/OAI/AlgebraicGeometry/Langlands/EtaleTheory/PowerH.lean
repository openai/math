module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sh
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.KPower
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Pre
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafStep
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Descent

/-!
# Absolute Frobenius pullback

For coefficients A over a space of characteristic p, there is a natural
map A → A.pull (power n) by restriction. The induced map on cohomology
agrees with pullback by power n. In particular for constant coefficients
this pullback is the identity.

Proof: consider two maps from derived A to derived (A.pull (power n)),
namely (1) derived restriction and (2) restriction of derived A. Both
agree after precomposition by unit. The target has descent, so at global
sections the two maps agree on cohomology.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory

variable {X : Spc}

namespace Coeff

lemma Hom.uniq {S : Site} {A B C : Coeff X} {f : A.Hom B} (hf : f.Local S)
    {g g' : B.Hom C} (h : g.comp f = g'.comp f) (hC : C.Descent S)
    (i x) : g.atX.H i x = g'.atX.H i x := by
  apply (hC.enter i).1
  rw [← g.HH_enter, ← g'.HH_enter]
  obtain ⟨y,hy⟩ := (hf.qi i).2 (B.enter S i x)
  rw [← hy]
  change ((g.HH S i).comp (f.HH S i)) y = ((g'.HH S i).comp (f.HH S i)) y
  rw [← comp_HH, ← comp_HH, h]

variable {p : ℕ} [Fact p.Prime] (h : InChar p X) (n : ℕ)

/-- Frobenius restriction map. -/
def power (A : Coeff X) : A.Hom (A.pull (h.power n)) where
  app u := A.res _ ((h.pull u).natural h u n)
  natural u v i x := by
    change (A.res (u := u ≫ h.power n) v rfl).f i _ =
       (A.res _ ((h.pull (v ≫ u)).natural h _ n)).f i ((A.res v rfl).f i x)
    rw [res_res, res_res]
    congr 2
    exact A.res_congr (((h.pull (v ≫ u)).natural (h.pull u) v n).symm)

lemma Hom.power {A B : Coeff X} (f : A.Hom B) :
    (B.power h n).comp f = (f.pull (h.power n)).comp (A.power h n) := by
  ext U u i x
  exact f.res _ ((h.pull u).natural h u n) i x

theorem pullH_power (S : Site) (A : Coeff X) (i x) :
    A.pullH S (h.power n) i x = (A.power h n).HH S i x :=
  Hom.uniq (A.local_unit S)
    (g := (A.derived S).power h n) (g' := (A.power h n).derived S)
    (((A.unit S).power h n).trans ((A.power h n).derived_unit S).symm)
    ((A.pull (h.power n)).descent_derived S) i x

end Coeff

variable {S : Site}

namespace Sh

open Site

variable (A : Sh S X)

/-- Comparing transport with restriction of a section. -/
lemma step_res {U V : Spc} {u : U ⟶ X} {v : V ⟶ X}
    (f : V ⟶ U) (w : f ≫ u = v) (s : A.sec u)
    (r : S.Pt U) (q : S.Pt V)
    (a : Pt.Step (r.map u) (q.map v)) (ha : a.σ ≫ r.x = q.x ≫ f) :
    A.step a (s.val r) = (A.psh.res f w s).val q := by
  subst v
  exact A.step_section (q := q.map f) ⟨a.σ,ha⟩ s.property

end Sh

open Site

variable {p : ℕ} [Fact p.Prime] (h : InChar p X) (n : ℕ)

/-- The pⁿ-power step. -/
@[simps]
def InChar.step (q : S.Pt X) : Pt.Step q (q.map (h.power n)) :=
  ⟨_,(h.pull q.x).natural h q.x n⟩

namespace Sh

variable (A : Sh S X)

lemma power_res {U : Spc} (u : U ⟶ X) (s : A.sec u) (q : S.Pt U) :
    A.step (h.step n (q.map u)) (s.val q) =
    (A.psh.res _ ((h.pull u).natural h u n) s).val q :=
  A.step_res _ ((h.pull u).natural h u n) s q q (h.step n (q.map u))
    ((h.pull (q.x ≫ u)).natural (h.pull u) q.x n)

/-- Frobenius restriction, given on stalks by the pⁿ-power step. -/
def power : A.Hom (A.pull (h.power n)) where
  pt q := A.step (h.step n q)
  mem := by
    intro U u s hs
    rw [funext (A.power_res h n u ⟨s,hs⟩)]
    exact Subtype.property _

lemma power_pt (q) : (A.power h n).pt q = A.step (h.step n q) := rfl

lemma power_one :
    (A.power h n).psh.one = A.psh.one.power h n := by
  ext U u i x
  cases i
  · exact Subtype.ext (funext (A.power_res h n u x))
  · rfl

theorem pullH_power (i x) :
    A.pullH (h.power n) i x = (A.power h n).H i x := by
  change _ = (A.power h n).psh.one.HH S i x
  rw [power_one]
  exact A.psh.one.pullH_power ..

lemma const_power (S : Site) (M : Ab) :
    (const S X M).power h n = (const S X M).id := by
  ext q x
  exact (const S X M).step_global (h.step n q) (const_mem (M := M) S (𝟙 X) x)

theorem const_pullH_power (S : Site) (M : Ab) (i x) :
    (const S X M).pullH (h.power n) i x = x := by
  rw [pullH_power, const_power]
  exact DFunLike.congr_fun (id_H i) x

end Sh
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
