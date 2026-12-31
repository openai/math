module

public import OAI.Geometry.Langlands.EF.Shrink.Wiring
public import OAI.Geometry.Langlands.EF.Shrink.Fuse.Totals
public import OAI.Geometry.Langlands.EF.Shrink.Shape.Instance
public import OAI.Geometry.Langlands.EF.Shrink.Fuse.Expansion

/-!
# Expansion on original strands

Demand identification yields the old contraction. Substituting rule
identities gives a dyadic expansion (`Expansion`) of that integer: a term
for each record tuple, given by the network on joint and supply strands.
This stage doesn't see the placement or pins.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Shrink

open scoped Classical
open Fuse

namespace Tile

/-- Read a message at any width (defaulting on mismatch). -/
def read (n : ℕ) (x : Wire) : BitStr n :=
  if h : x.1 = n then h ▸ x.2 else fun _ => false

theorem read_ok (n : ℕ) (x : BitStr n) : read n ⟨n, x⟩ = x := by
  simp [read]

namespace Stamp

variable {t : Tile} {x : t.Dem → ℕ} (s : t.Stamp x)

/-- Stamp table on incident ports, supplied with (possibly more) wire data. -/
def entry (v : t.Node) (a : t.Dem → Bool → Wire) (b : t.Sup → Bool → Wire) : ℤ :=
  s.table v
    (fun e => read _ (a e.val.1 e.val.2))
    (fun e => read _ (b e.val.1 e.val.2))

theorem abs_entry (v : t.Node) (a b) : |s.entry v a b| ≤ 1 := s.ternary ..

theorem entry_congr (v : t.Node) {a a' : t.Dem → Bool → Wire} {b b' : t.Sup → Bool → Wire}
    (ha : ∀ e z, t.dport e z = v → a e z = a' e z)
    (hb : ∀ e z, t.sport e z = v → b e z = b' e z) :
    s.entry v a b = s.entry v a' b' :=
  congrArg₂ (s.table v)
    (funext fun e => congrArg _ (ha _ _ e.property))
    (funext fun e => congrArg _ (hb _ _ e.property))

theorem total_entry (a : t.Dem → Bool → Wire) :
    total s.y (fun b => ∏ v, s.entry v a (fun e _ => b e)) =
      s.value (fun e z => read _ (a e z)) := by
  simp only [total_eq, entry, msg, read_ok, value]

end Stamp
end Tile

namespace Shape

open Tile

variable {d k d' s : ℕ} (S : Shape d k d' s) {G : Base d k}
variable {r : S.Rules} {x : G.OldArc → ℕ}

def jWidth (x : G.OldArc → ℕ) (j : S.Joint G) : ℕ := x j.1

def strandWidth (q : S.Recs r x) : S.Strand G → ℕ := Sum.elim (S.jWidth x) (S.y q)

theorem sum_strandWidth (q : S.Recs r x) :
    ∑ w, S.strandWidth q w = (s + 1) * (∑ a, x a) + S.width q := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type_right]
  simp [strandWidth, jWidth, width]

/-- Weight from the old sites on joint wires. -/
def oldWeight (t : G.Old → Table d) (j : S.Joint G → Wire) : ℤ :=
  ∏ v, t v (fun a => j (S.endJoint (v, a) false)) (fun a => j (S.endJoint (v, a) true))

def demWires (j : S.Joint G → Wire) (u : S.pat.events.Obj G)
    (e : (S.pat.kind u).Dem) (z : Bool) : Wire :=
  j (S.atJoint ⟨u, e⟩ z)

def nodeWeight (q : S.Recs r x) (j : S.Joint G → Wire) (b : S.pat.Sup G → Wire)
    (n : S.pat.Node G) : ℤ :=
  (S.stamp q n.1).entry n.2 (S.demWires j n.1) (fun e _ => b ⟨n.1, e⟩)

def strandWeight (t : G.Old → Table d) (q : S.Recs r x) (w : S.Strand G → Wire) : ℤ :=
  S.oldWeight t (w ∘ Sum.inl) * ∏ n, S.nodeWeight q (w ∘ Sum.inl) (w ∘ Sum.inr) n

def strandTotal (t : G.Old → Table d) (q : S.Recs r x) : ℤ :=
  total (S.strandWidth q) (S.strandWeight t q)

theorem abs_strandTotal (t : G.Old → Table d) (q : S.Recs r x)
    (ht : ∀ v a b, |t v a b| ≤ 1) :
    |S.strandTotal t q| ≤ 2 ^ ((s + 1) * (∑ a, x a) + S.width q) := by
  rw [← S.sum_strandWidth]
  apply abs_total
  intro w
  apply abs_mul_one
  · exact abs_prod_one (fun _ => ht ..)
  · exact abs_prod_one (fun _ => Stamp.abs_entry ..)

/-- Joint assignment yields demand tips. -/
def tip (a : Payload (S.jWidth x)) (u : S.pat.events.Obj G) : Tips (S.demand x u) :=
  fun e z => a (S.atJoint ⟨u, e⟩ z)

theorem total_nodeWeight (q : S.Recs r x) (a : Payload (S.jWidth x)) :
    total (S.y q) (fun b => ∏ n, S.nodeWeight q (msg a) b n) =
      ∏ u, (S.stamp q u).value (S.tip a u) := by
  simp only [Fintype.prod_sigma]
  let factor (u : S.pat.events.Obj G) (b : (S.pat.kind u).Sup → Wire) :=
    ∏ v, (S.stamp q u).entry v (S.demWires (msg a) u) (fun e _ => b e)
  refine (total_sigma (S.y q) factor).trans (Finset.prod_congr rfl fun u _ => ?_)
  refine (Stamp.total_entry (S.stamp q u) (S.demWires (msg a) u)).trans (congrArg _ ?_)
  funext e z
  exact read_ok _ _

def jointCoeff (t : G.Old → Table d) (a : Payload (S.jWidth x)) : ℤ :=
  S.oldWeight t (msg a)

theorem strand_item (t : G.Old → Table d) (q : S.Recs r x) :
    S.strandTotal t q =
      item (S.jointCoeff t) (fun u a => (S.stamp q u).value (S.tip a u)) := by
  rw [strandTotal, total_sum, total_eq, item]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (total_mul (S.y q) (S.jointCoeff t a) (fun b => ∏ n, S.nodeWeight q (msg a) b n)).trans
    (congrArg _ (S.total_nodeWeight q a))

/-- Inject old messages as assignments constant along each chain. -/
def flatMsg (a : Payload x) : Payload (S.jWidth x) := fun j => a j.1

theorem delta_flatMsg (a : Payload x) (u : S.pat.events.Obj G) :
    delta (S.tip (S.flatMsg a) u) = 1 :=
  ite_eq_left fun _ => rfl

theorem flatMsg_range (j : Payload (S.jWidth x)) (h : ∀ u, delta (S.tip j u) ≠ 0) :
    j ∈ Set.range S.flatMsg := by
  have pair (a : G.OldArc) (i : Fin s) : j (a, i.castSucc) = j (a, i.succ) := by
    let pairAt (p : G.OldArc × Fin s) := j (p.1, p.2.castSucc) = j (p.1, p.2.succ)
    change pairAt (a, i)
    obtain ⟨⟨u, e⟩, hp⟩ := (S.chain G).surjective (a, i)
    rw [← hp]
    specialize h u
    unfold delta at h
    split at h
    · rename_i h'
      exact h' e
    · contradiction
  refine ⟨fun a => j (a, 0), ?_⟩
  funext p
  rcases p with ⟨a, i⟩
  change j (a, 0) = j (a, i)
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => exact ih.trans (pair a i)

/-- Using the identity tensor in each event simply forces constant messages. -/
theorem old_item (x : G.OldArc → ℕ) (t : G.Old → Table d) :
    contract G.oldRot.symm x t =
      item (S.jointCoeff (x := x) t) (fun u j => delta (S.tip j u)) := by
  rw [contract_total, total_eq, item]
  refine Fintype.sum_of_injective (S.flatMsg (x := x)) ?_ _ _ ?_ ?_
  · exact fun y z h => funext fun a => congrFun h (a, 0)
  · intro j hj
    obtain ⟨u, hu⟩ := not_forall.mp (mt (S.flatMsg_range j) hj)
    rw [Finset.prod_eq_zero (Finset.mem_univ u) (not_ne_iff.mp hu), mul_zero]
  · intro y
    rw [Finset.prod_eq_one (fun _ _ => S.delta_flatMsg ..), mul_one]
    rfl

/-- Apply the rule identities in this multilinear form. -/
theorem strand_expansion {C B : ℕ} (hr : S.RulesOK r C B)
    (x : G.OldArc → ℕ) (t : G.Old → Table d) :
    Expansion (contract G.oldRot.symm x t)
      (S.strandTotal (r := r) (x := x) t) S.p S.n := by
  rw [S.old_item x t, funext (S.strand_item t (r := r) (x := x))]
  let stamp (u) (i : S.SlotRec r x u) := (r _).stamp _ i
  exact item_expansion _ _
    (fun u a i => (stamp u i).value (S.tip a u))
    (fun u i => (stamp u i).p) (fun u i => (stamp u i).n)
    (fun u a => (hr _).exactSum _ (S.tip a u))
    (fun u a => (hr _).integral _ (S.tip a u))

end Shape

end OAI.Geometry.Langlands.EF.Shrink
