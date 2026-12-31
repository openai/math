module

public import OAI.Geometry.Langlands.EF.Shrink.Strands
public import OAI.Geometry.Langlands.EF.Shrink.Views
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Spatial fusion

Rearranging the strand total as one network contraction at the new
sites. The placement induces a grouping of factors;
the wiring becomes new arcs and hidden wires, with the hidden wires
summed out at each site. See also `Wiring`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Shrink

namespace Shape.Loom

open Fuse

variable {d k d' s : ℕ} {S : Shape d k d' s} {b : Bool}
variable {G : Base d k} {x : G.OldArc → ℕ} {r : S.Rules} {P : Type}
variable (L : S.Loom b)

/-! ### Widths on posts -/

def postWidth (q : S.Recs r x) : L.Post G → ℕ :=
  Function.extend L.addr (S.strandWidth q) (fun _ => 0)

theorem postWidth_addr (q : S.Recs r x) (w) :
    L.postWidth q (L.addr w) = S.strandWidth q w :=
  L.addr_injective.extend_apply ..

theorem postWidth_zero (q : S.Recs r x) (p) (h : p ∉ Set.range L.addr) :
    L.postWidth q p = 0 :=
  Function.extend_apply' _ _ _ h

theorem postWidth_inl (q : S.Recs r x) (a) :
    L.postWidth q (.inl a) = S.outWidth q b a := by
  by_cases h : a ∈ Set.range (S.release b G)
  · obtain ⟨u, rfl⟩ := h
    rw [← L.addr_exposed, postWidth_addr, outWidth_release]
    rfl
  · rw [postWidth_zero _ _ _ (L.arc_free h), outWidth_zero _ _ _ _ h]

def height (q : S.Recs r x) (o : S.New G) :=
  ∑ i, L.postWidth q (.inr (o, i))

theorem sum_height (q : S.Recs r x) :
    ∑ o, L.height q o ≤ (s + 1) * (∑ a, x a) + S.width q := by
  rw [← S.sum_strandWidth q, Fintype.sum_of_injective _ L.addr_injective _ _
    (L.postWidth_zero q) (fun w => (L.postWidth_addr q w).symm)]
  rw [Fintype.sum_sum_type]
  apply le_add_left
  rw [Fintype.sum_prod_type]
  exact le_rfl

theorem height_le (q : S.Recs r x) {M : ℕ} (hx : ∀ a, x a ≤ M)
    (hy : ∀ u, S.y q u ≤ M) (o : S.New G) :
    L.height q o ≤ Fintype.card L.Hidden * M := by
  have h (p) : L.postWidth q p ≤ M := by
    by_cases hp : p ∈ Set.range L.addr
    · obtain ⟨w, rfl⟩ := hp
      rw [postWidth_addr]
      rcases w with j | u
      · exact hx j.1
      · exact hy u
    · rw [postWidth_zero _ _ _ hp]
      exact Nat.zero_le _
  exact (Finset.sum_le_sum (fun i _ => h _)).trans (by simp)

/-! ### Local factors -/

def oldFactor (T : G.Old → P → Table d)
    (v : G.Old) (pin : S.PinSlot → P) (u : L.Port → Wire) : ℤ :=
  T v (pin (S.pinSlot b G v))
    (fun i => u (L.endPort (v, i) false))
    (fun i => u (L.endPort (v, i) true))

def nodeFactor (q : S.Recs r x) (n : S.pat.Node G) (u : L.Port → Wire) : ℤ :=
  (S.stamp q n.1).entry n.2
    (fun e z => u (L.demPort ⟨n.1, e⟩ z))
    (fun e z => u (L.supPort ⟨n.1, e⟩ z))

def siteFactor (T : G.Old → P → Table d) (q : S.Recs r x) (o : S.New G)
    (pin : S.PinSlot → P) (u : L.Port → Wire) : ℤ :=
  pool (S.send b G) o (fun v => L.oldFactor T v pin u) *
  pool (S.place b G) o (fun n => L.nodeFactor q n u)

def feed (out inp : Fin d' → Wire) (hid : L.Hidden → Wire) : L.Port → Wire
  | .out i => out i
  | .inp i => inp i
  | .hid i => hid i

/-- Raw fused table before taking digits. Hidden messages are summed locally. -/
def raw (T : G.Old → P → Table d) (q : S.Recs r x) (o : S.New G)
    (pin : S.PinSlot → P) : Table d' := fun out inp =>
  total (fun i => L.postWidth q (.inr (o, i)))
    (fun hid => L.siteFactor T q o pin (L.feed out inp hid))

theorem abs_raw (T : G.Old → P → Table d)
    (hT : ∀ v p out inp, |T v p out inp| ≤ 1) (q : S.Recs r x) (o pin out inp) :
    |L.raw T q o pin out inp| ≤ 2 ^ L.height q o := by
  apply abs_total
  intro hid
  apply abs_mul_one
  · exact abs_pool (fun v => hT ..)
  · exact abs_pool (fun n => Tile.Stamp.abs_entry ..)

/-! ### Identity -/

def postWeight (T : G.Old → P → Table d) (q : S.Recs r x)
    (pins : S.New G → S.PinSlot → P) (u : L.Post G → Wire) : ℤ :=
  ∏ o, L.siteFactor T q o (pins o) (u ∘ L.back o)

theorem feed_back (o : S.New G) (a : S.NewArc G → Wire)
    (hid : S.New G × L.Hidden → Wire) :
    Sum.elim a hid ∘ L.back o =
      L.feed (fun i => a (o, i)) (fun i => a ((S.rot b G).symm (o, i)))
        (fun i => hid (o, i)) := by
  funext p
  cases p <;> rfl

theorem post_total (T : G.Old → P → Table d) (q : S.Recs r x)
    (pins : S.New G → S.PinSlot → P) :
    total (L.postWidth q) (L.postWeight T q pins) =
      contract (S.rot b G).symm (S.outWidth q b) (fun o => L.raw T q o (pins o)) := by
  rw [total_sum, contract_total, funext (L.postWidth_inl q)]
  refine congrArg _ (funext fun a => ?_)
  let f o hid := L.siteFactor T q o (pins o) (L.feed
    (fun i => a (o, i)) (fun i => a ((S.rot b G).symm (o, i))) hid)
  refine Eq.trans ?_ (total_prod (fun p => L.postWidth q (.inr p)) f)
  refine congrArg _ (funext fun hid => ?_)
  exact Finset.prod_congr rfl (fun o _ => congrArg _ (L.feed_back o a hid))

theorem node_back (q : S.Recs r x) (n : S.pat.Node G) (u : L.Post G → Wire) :
    L.nodeFactor q n (u ∘ L.back (S.place b G n)) =
      S.nodeWeight q ((u ∘ L.addr) ∘ Sum.inl) ((u ∘ L.addr) ∘ Sum.inr) n := by
  rcases n with ⟨t, v⟩
  simp only [nodeFactor, nodeWeight]
  apply Tile.Stamp.entry_congr
  · rintro e z rfl
    exact congrArg u (L.back_demPort ⟨t, e⟩ z)
  · rintro e z rfl
    exact congrArg u (L.back_supPort ⟨t, e⟩ z)

theorem post_weight (T : G.Old → P → Table d) (q : S.Recs r x)
    (pins : G.Old → P) (pins' : S.New G → S.PinSlot → P)
    (hp : ∀ v, pins' (S.send b G v) (S.pinSlot b G v) = pins v)
    (u : L.Post G → Wire) :
    L.postWeight T q pins' u =
      S.strandWeight (fun v => T v (pins v)) q (u ∘ L.addr) := by
  simp only [postWeight, siteFactor]
  rw [Finset.prod_mul_distrib, pooled, pooled, strandWeight]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun n _ => L.node_back q n u)
  unfold oldWeight
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [oldFactor, hp]
  refine congrArg₂ _ (funext fun i => ?_) (funext fun i => ?_)
  · exact congrArg u (L.back_endPort (v, i) false)
  · exact congrArg u (L.back_endPort (v, i) true)

/-- The strand total reappears as a new contraction (before digitization). -/
theorem contract_raw (T : G.Old → P → Table d) (q : S.Recs r x)
    (pins : G.Old → P) (pins' : S.New G → S.PinSlot → P)
    (hp : ∀ v, pins' (S.send b G v) (S.pinSlot b G v) = pins v) :
    contract (S.rot b G).symm (S.outWidth q b) (fun o => L.raw T q o (pins' o)) =
      S.strandTotal (fun v => T v (pins v)) q := by
  rw [← post_total]
  exact total_pad _ _ _ L.addr_injective (L.postWidth_addr q) (L.postWidth_zero q)
    _ _ (L.post_weight T q pins pins' hp)

end Shape.Loom

end OAI.Geometry.Langlands.EF.Shrink
