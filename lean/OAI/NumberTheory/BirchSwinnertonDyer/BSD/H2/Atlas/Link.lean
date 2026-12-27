module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Atlas.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Cost.CostENN

/-!
# Linking an atlas of predicates to the metric bodies of its labels

On each local window: identify its complete lattice of emissions with
the interval in the local shifted space. Respect volumes, reduction
of generic cuts. Require a minimal compatibility of transport: the
induced transport must preserve scalar upper bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Atlas
open _root_.CategoryTheory CategoryTheory SharedCat H.Restrict

variable {L : Type*} [Category* L] [Preadditive L] {V : Type} {wt : V → ℝ}
variable (A : Atlas.{0} L wt) (B : ∀ X, Body (A.Emit X) wt)

structure Link where
  ht {X} (x : A.Emit X) : A.ht x.ofDual = Cost.enn ((B X).cost x)

  loc (v : V) {D : ℝ} (h : 0 ≤ D) {X} (x : A.LocalEmit v D X) : (B X).L v
  loc_mem (v : V) {D} (h : 0 ≤ D) {X} (x : A.LocalEmit v D X) :
    loc v h x ∈ Set.Icc 0 (shift D 0)
  loc_le (v : V) {D} (h : 0 ≤ D) {X} {x y : A.LocalEmit v D X} :
    loc v h x ≤ loc v h y ↔ x ≤ y
  onto (v : V) {D} (h : 0 ≤ D) {X} {z : (B X).L v} :
    z ∈ Set.Icc 0 (shift D 0) → ∃ x, loc v h x = z
  vol_loc (v : V) {D} (h : 0 ≤ D) {X} (x : A.LocalEmit v D X) :
    vol (loc v h x) = size x
  loc_reduce (v : V) {D} (h : 0 ≤ D) {X} (x : A.Emit X) :
    loc v h (A.reduce v D x) = (B X).red v D x

  scalar (v : V) {D} (h : 0 ≤ D) {X Y} (a : X ⟶ Y) {d : ℝ} (hd : d ∈ Set.Icc 0 D)
    {y : A.LocalEmit v D Y} (hy : loc v h y ≤ shift d 0) :
    loc v h (A.travel v D a y) ≤ shift d 0

namespace Link

variable {A B}
variable {L' : Type*} [Category* L'] [Preadditive L']

def precomp (s : A.Link B) (F : L' ⥤ L) [F.Additive] :
    (A.precomp F).Link (fun X => B (F.obj X)) where
  ht _ := s.ht _
  loc v _ h _ := s.loc v h
  loc_mem v _ h _ := s.loc_mem v h
  loc_le v _ h := s.loc_le v h
  onto v _ h := s.onto v h
  vol_loc v _ h _ := s.vol_loc v h
  loc_reduce v _ h _ := s.loc_reduce v h
  scalar v _ h _ _ a := s.scalar v h (F.map a)

end Link
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Atlas
