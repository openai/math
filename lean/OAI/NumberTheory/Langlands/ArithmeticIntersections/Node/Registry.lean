module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Mesh.StrictLimit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Stack
public import OAI.NumberTheory.Langlands.Requests

/-!
# Marked legacy operations in the stack limit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open Filter LabelCat Meters.Stack
open scoped Ac SG

section
variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C] {G : SG.{0,0}}
variable (u : Ultrafilter I) (L : LabelCat C G) [L.Law]
variable (D : I → Ac.{0}) [∀ i, Tensor (D i)] [∀ i, Rows (D i)]
namespace Mesh
variable {u L D} {J : Type}

@[instance_reducible]
def reindex (M : Mesh L D) (r : J → I) : Mesh L (fun j => D (r j)) where
  atom j := M.atom (r j)
  grade A j := M.grade A (r j)
  map A B j := M.map A B (r j)

lemma Strict.reindex {M : Mesh L D} (h : M.Strict u) {r : J → I}
    {v : Ultrafilter J} (hr : Tendsto r v u) :
    (M.reindex r).Strict v where
  active_dim A := hr.eventually (h.active_dim A)
  same g := hr.eventually (h.same g)
  one := hr.eventually h.one
  mul A B := hr.eventually (h.mul A B)
  sum g := hr.eventually (h.sum g)
  id A := hr.eventually (h.id A)
  seq A B E f g := hr.eventually (h.seq A B E f g)
  tensor A B E H f g := hr.eventually (h.tensor A B E H f g)
  inl g := hr.eventually (h.inl g)
  inr g := hr.eventually (h.inr g)
  assoc A B E := hr.eventually (h.assoc A B E)
  braid A B := hr.eventually (h.braid A B)
  lunit A := hr.eventually (h.lunit A)
  runit A := hr.eventually (h.runit A)

end Mesh
end

variable {I : Type} {U : UFrame I} {C : Ac.{0}} [Tensor C] [Rows C] {G : I → SG.{0,0}}
variable (K : ∀ i, LabelCat C (G i)) [∀ i, (K i).Law]
variable (L : LabelCat C (sg U G)) [L.Law]

def stackLimit : Row.Limit U.ultra (fun i => (K i).cat) L.cat :=
  (stack_strict K L).limit

lemma rep_atom (A) (s : sg U G) :
    (stackLimit K L).Rep (fun i => (K i).rMk A (s i)) (L.rMk A s) :=
  .of_forall fun _ => ⟨rfl, rfl⟩

lemma rep_old (A) :
    (stackLimit K L).Rep (fun i => (K i).inclR.row A) (L.inclR.row A) :=
  rep_atom K L A _

lemma rep_sensor (s : sg U G) :
    (stackLimit K L).Rep (fun i => (K i).sensorRow (s i)) (L.sensorRow s) :=
  rep_atom K L 1 s

lemma map_atom {s t : sg U G} (A B : Row C) (f : Mor A.obj B.obj)
    {p : GA s t} {i q} (h : Shows i p q) :
    (stackMesh K L).map (L.rMk A s) (L.rMk B t) i
      (L.single (L.pure_atom ..) (L.pure_atom ..) p f) =
    (K i).single ((K i).pure_atom A.obj (s i)) ((K i).pure_atom B.obj (t i)) q f := by
  change (stackGauge K L).pull _ _ _ (dm _ _ _ _ _) = _
  refine Gauge.pull_eq _ _ _ _ (by exact .aid _) ?_
  erw [Gauge.beta_atom, Gauge.beta_atom, Mor.seq_aid, Mor.aid_seq]
  exact (dm_single K (L.rMk A s) (L.rMk B t) h _).symm

lemma map_pair {s t u : sg U G} (A B E : Row C)
    (f : Mor (A.obj ⊗ₒ B.obj) E.obj)
    {p : GA (s ⋄₉ t) u} {i q} (h : Shows i p q) :
    (stackMesh K L).map (L.rMk A s * L.rMk B t) (L.rMk E u) i
      (L.single ((L.pure_atom A.obj s).mul (L.pure_atom B.obj t))
        (L.pure_atom E.obj u) p f) =
    (K i).single (((K i).pure_atom A.obj (s i)).mul ((K i).pure_atom B.obj (t i)))
      ((K i).pure_atom E.obj (u i)) q f := by
  change (stackGauge K L).pull _ _ _ (dm _ _ _ _ _) = _
  refine Gauge.pull_eq _ _ _ _ (by exact .aid _) ?_
  erw [Gauge.beta_atom, Gauge.beta_mul, Gauge.beta_atom, Gauge.beta_atom,
    tMap_aid, Mor.seq_aid, Mor.aid_seq,
    dm_single K (L.rMk A s * L.rMk B t) (L.rMk E u) h, single_seq]
  symm
  apply single_congr
  · exact GA.id_seq _
  · exact Mor.aid_seq _

private lemma paint_old (A B : Row C) (f : Mor A.obj B.obj) :
    (stack_strict K L).Paint (L.inclR.row A) (L.inclR.row B)
      (L.incl.map f) (fun i => (K i).incl.map f) :=
  (showid (sg U G).one).mono fun _ h => map_atom K L A B f h

lemma mark_old {A B} (e : Row.Iso A B) :
    ∀ᶠ i in U.f, (stackLimit K L).Mark (L.inclR.rowIso e) i ((K i).inclR.rowIso e) := by
  filter_upwards [paint_old K L A B e.hom] with i h
  exact Mesh.Strict.mark_of h (.refl _)

lemma mark_old_mul (A B) :
    ∀ᶠ i in U.f, (stackLimit K L).Mark (L.inclR.mulIso A B) i ((K i).inclR.mulIso A B) := by
  filter_upwards [showrUnit (sg U G).one] with i h
  exact Mesh.Strict.mark_of (map_pair K L A B (A * B) (aid _) h) (.refl _)

lemma mark_sensor_map {s t : sg U G} (e : GA s t) {i g} (h : Shows i e g) :
    (stackLimit K L).Mark (L.sensorMap e) i ((K i).sensorMap g) :=
  Mesh.Strict.mark_of (map_atom K L 1 1 (aid _) h) (.refl _)

lemma mark_sensor_mul (s t : sg U G) :
    ∀ᶠ i in U.f, (stackLimit K L).Mark (L.sensorMul s t) i ((K i).sensorMul (s i) (t i)) := by
  filter_upwards [showid (s ⋄₉ t)] with i h
  exact Mesh.Strict.mark_of (map_pair K L 1 1 1 (tRUnit _).hom h) (.refl _)

lemma mark_old_sum {A B} (h : Row.Same A B) :
    ∀ᶠ i in U.f, (stackLimit K L).Mark (L.inclR.sumIso h) i ((K i).inclR.sumIso h) := by
  have p : (stack_strict K L).Paint
      (L.inclR.same h).sum (L.inclR.row h.sum)
      (L.inclR.sumIso h).hom (fun i => ((K i).inclR.sumIso h).hom) :=
    (((stack_strict K L).pfst (L.inclR.same h)).seq
        (paint_old K L A h.sum bip.inl)).add
      (((stack_strict K L).psnd (L.inclR.same h)).seq (paint_old K L B h.sum bip.inr))
  filter_upwards [p] with i hi using Mesh.Strict.mark_of hi (.refl _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node
