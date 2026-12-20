module

public import OAI.NumberTheory.BSD.C11.E.Grid.Coherent
public import OAI.NumberTheory.BSD.C11.E.Conv.Power
public import OAI.NumberTheory.BSD.C11.E.Conv.Row
import OAI.NumberTheory.BSD.C11.E.Grid.Tensor

/-!
# Row compatibility under refinements and products

Auxiliary lemmas for section-degree convolution. Refinements give
exactly the same sections. A product receives the tensor product
of sections. Also sector data compatibility.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

namespace Grid
variable {k I J T : Type} [Field k] {C : Stage} {X : C.Obj}

lemma vec_subgrid (g : Grid k I X) (L : Code k J T) (π : I → J) :
    (g.subgrid π).vec L = g.vec (L.reindex π) := by
  apply le_antisymm
  · intro v hv
    refine vec_induction hv (fun s x => g.column_mem (L.reindex π) (fun i => s (π i)) x)
      (fun _ _ _ _ a b => add_mem a b)
  · obtain ⟨A, ⟨r⟩⟩ := L.interp
    let r' : (L.reindex π).Interp A := ⟨fun j i => r.col j (π i), fun i => r.sum (π i)⟩
    intro v hv
    have : v = ∑ j : A, (g.subgrid π).column L (r.col j) (v j) :=
      funext fun t => by rw [Finset.sum_apply]; exact (vec_interp hv r' t).symm
    rw [this]
    exact sum_mem fun _ _ => column_mem ..

lemma vec_iso {g : Grid k I X} {g' : Grid k J X} {L : Code k I T} {L' : Code k J T}
    (h : g.vec L = g'.vec L') :
    ∃ i : g.obj L ≅ₒ g'.obj L', ∀ t, g'.eval L' t ∘ₒ i.hom = g.eval L t := by
  refine ⟨⟨⟨fun v => ⟨v.val, (le_of_eq h) v.property⟩, g'.isHom L' fun t => (g.eval L t).ok⟩,
    fun _ _ e => Subtype.ext (congrArg (fun x : g'.obj L' => x.val) e),
    fun v => ⟨⟨v.val, (ge_of_eq h) v.property⟩, rfl⟩⟩, fun _ => rfl⟩

end Grid

namespace D

variable {C : Stage} {X Y : C.Obj}

namespace Display

variable {P Q R S U V : Type} [Fintype P] [Fintype Q] [Fintype R]
variable {L : Lines P S} {M : Lines Q U} {N : Lines R V}
variable {x : P → ℤ} {y : Q → ℤ} {z : R → ℤ}
variable {g : Display X P S}

@[expose] def restr (j : P → Q) (e : U → S) (p : Site Q U) : Site P S :=
  (e p.1, p.2 ∘ j)

lemma Amplifies.same [Finite S] [Finite U] [AtlasGap] {g' : Display X Q U}
    {j : P → Q} {e : U → S} (h : g.Amplifies g' id j e) (hL : L.Good) (hM : M.Good)
    (hx : y ∘ j = x) (hy : ∀ i, i ∉ Set.range j → y i = 0)
    (hline : ∀ p, L.path x (restr j e p) = M.path y p)
    (H : ℤ × Tors) :
    (g.row L x H).Same (g'.row M y H) := by
  subst x
  have hg : g.grid = g'.grid.subgrid (restr j e) :=
    Grid.ext (RingHom.ext (fun a => h.rho a))
  have hc : (L.code (y ∘ j) H).reindex (restr j e) = M.code y H :=
    Code.ext (funext fun p => by
      rw [Code.fiber_reindex, hL.fiber_code, hM.fiber_code, hline])
  obtain ⟨i, hi⟩ := Grid.vec_iso (show g.grid.vec (L.code (y ∘ j) H) = g'.grid.vec (M.code y H)
    from by rw [hg, Grid.vec_subgrid, hc])
  refine ⟨i, fun t => ?_⟩
  have hs : g.shift (-stepBy (y ∘ j) t) = g'.shift (-stepBy y t) :=
    h.shift (-stepBy y t) (fun q hq => by simp [stepBy, hy _ hq])
  exact congrArg₂ (· ∘ₒ ·) hs.symm (hi t)

variable [C.Tensor]

/-- The two path systems occur on disjoint blocks of axes, combining
to the third. Sector projections need not be surjective. -/
structure Join (g : Display X P S) (L : Lines P S) (g' : Display Y Q U) (M : Lines Q U)
    (g'' : Display (X ⊗ₒ Y) R V) (N : Lines R V)
    (j : P → R) (e : V → S) (k : Q → R) (f : V → U) : Prop where
  cover (i : R) : i ∈ Set.range j ↔ i ∉ Set.range k
  left : g.Amplifies g'' (· ⊗ₕ Y.id) j e
  right : g'.Amplifies g'' (X.id ⊗ₕ ·) k f
  line (z p) : N.path z p =
    L.path (z ∘ j) (restr j e p) + M.path (z ∘ k) (restr k f p)
  q (z s) : N.q s z = L.q (e s) (z ∘ j) + M.q (f s) (z ∘ k)

variable {g' : Display Y Q U} {g'' : Display (X ⊗ₒ Y) R V}
variable {j : P → R} {e : V → S} {k : Q → R} {f : V → U}
variable (h : g.Join L g' M g'' N j e k f)
include h

lemma Join.shift (b : R → Tors) :
    g''.shift b = g.shift (b ∘ j) ⊗ₕ g'.shift (b ∘ k) := by
  let b₁ := (Set.range j).indicator b
  let b₂ := (Set.range k).indicator b
  have he : b = b₁ + b₂ := by
    funext i
    by_cases hi : i ∈ Set.range k <;> simp [b₁, b₂, Set.indicator, h.cover, hi]
  conv_lhs => rw [he]
  have hl : b₁ ∘ j = b ∘ j := funext fun _ => Set.indicator_of_mem (Set.mem_range_self _) b
  have hr : b₂ ∘ k = b ∘ k := funext fun _ => Set.indicator_of_mem (Set.mem_range_self _) b
  rw [g''.shift_add, ← h.left.shift b₁ (fun _ hi => Set.indicator_of_notMem hi _),
    ← h.right.shift b₂ (fun _ hi => Set.indicator_of_notMem hi _), hl, hr]
  exact (Hom.tens_comp ..).symm

variable [Finite S] [Finite U] [Finite V] [AtlasGap]

open scoped AuxGeom.AuxFast in
lemma Join.product (hL : L.Good) (hM : M.Good) (hN : N.Good)
    (z : R → ℤ) (a b : ℤ) :
    (g.row L (z ∘ j) (a, 0)).Product (g'.row M (z ∘ k) (b, 0)) (g''.row N z (a + b, 0)) := by
  have hp : Grid.Product g.grid g'.grid g''.grid (restr j e) (restr k f) :=
    ⟨fun v => (h.left.rho v).symm, fun v => (h.right.rho v).symm⟩
  obtain ⟨m, hm⟩ := hp.sections (L := L.code (z ∘ j) (a, 0))
    (M := M.code (z ∘ k) (b, 0)) (N := N.code z (a + b, 0)) (fun p => by
      rw [hL.fiber_code, hM.fiber_code, hN.fiber_code, h.line, twist_zero,
        twist_zero, twist_zero, add_smul, add_add_add_comm (L.path ..) (M.path ..)]
      exact fun _ hs _ ht => AuxGeom.ΓOn.mul hs ht)
  refine ⟨m, fun t => (congrArg₂ (· ∘ₒ ·) (h.shift (-stepBy z t)) (hm t)).trans
    (Hom.tens_comp ..).symm⟩

end Display
end D

namespace PowGrid.Coherent
open D

variable {C : Stage} [C.Tensor] [C.TensorVol] [C.Strict] [Slot.Core C]
variable {X : C.Obj} {α P S : Type} [Fintype P]
variable {g : PowGrid X α P S}

theorem one_same [Lines.PowerAPI] [AtlasGap] [Fintype α] [DecidableEq α] [Finite S]
    (h : g.Coherent) {L : Lines P S} (hL : L.Good)
    (y : Unit × P → ℤ) (H : ℤ × Tors) :
    (g.one.row L (y ∘ Prod.mk ()) H).Same
      ((g.word (.one ..)).row (L.power Unit) y H) :=
  h.one.same hL (hL.power Unit) rfl (fun i hi => (hi ⟨i.2, rfl⟩).elim)
    (fun p => by rw [L.power_path, Fintype.sum_unique]; rfl) H

theorem add_join (h : g.Coherent) (L : Lines P S) (w v : Word X α) :
    (g.word w).Join (L.power w.idx) (g.word v) (L.power v.idx)
      (g.word (w.add v)) (L.power (w.idx ⊕ v.idx))
      (Prod.map Sum.inl id) (fun s => s ∘ Sum.inl)
      (Prod.map Sum.inr id) (fun s => s ∘ Sum.inr) where
  cover i := by rcases i with ⟨i|i, p⟩ <;> simp [Set.mem_range]
  left := h.add_left w v
  right := h.add_right w v
  line z p := by
    rw [L.power_path, Fintype.sum_sum_type, L.power_path, L.power_path]
    rfl
  q z s := by
    rw [L.power_q, Fintype.sum_sum_type, L.power_q, L.power_q]
    rfl

end PowGrid.Coherent
end OAI.NumberTheory.BSD.C11
