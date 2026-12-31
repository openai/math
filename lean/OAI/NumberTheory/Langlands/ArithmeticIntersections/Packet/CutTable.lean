module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRect

/-!
# Tensor tables and graph operations

Pairing tables along first key corresponds to pairing points after contraction
when second keys are bare. Preliminary whiskering of products, diagonals,
reversal and kernels (prior to rank theory).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
variable {S : PP Mat} {D E : Table S} {R X Y : Cut S}

namespace Table
open Key

def pair (D E : Table S) : Table S :=
  fun p => Pt.pair (D.col p.2) (E.col p.2) p.1

@[simp] theorem col_pair (D E : Table S) (l) :
    (pair D E).col l = Pt.pair (D.col l) (E.col l) := rfl

@[simp] theorem row_pair_left (D E : Table S) (k) :
    (pair D E).row (pushBit 0 k) = D.row k := rfl

@[simp] theorem row_pair_right (D E : Table S) (k) :
    (pair D E).row (pushBit 1 k) = E.row k := rfl

def fst (D : Table S) : Table S := fun p => D (pushBit 0 p.1, p.2)
def snd (D : Table S) : Table S := fun p => D (pushBit 1 p.1, p.2)

@[simp] theorem fst_pair (D E : Table S) : (pair D E).fst = D := rfl
@[simp] theorem snd_pair (D E : Table S) : (pair D E).snd = E := rfl

@[simp] theorem pair_eta (D : Table S) : pair D.fst D.snd = D := by
  funext p
  rcases p with ⟨k, l⟩
  cases k using Key.cases <;> rfl

instance : Zero (Table S) := ⟨fun _ => 0⟩

@[simp] theorem contract_zero : (0 : Table S).contract = 0 := by
  apply Pt.ext
  intro r
  rw [contract_apply, Pt.zero_apply]
  exact finsum_eq_zero_of_forall_eq_zero fun _ => ite_self ..

theorem Each.mono {X' Y'} (h : D.Each X Y) (hx : X ≤ X') (hy : Y ≤ Y') :
    D.Each X' Y' := ⟨fun _ => hx (h.1 _), fun _ => hy (h.2 _)⟩

theorem pair_each :
    (pair D E).Each R Y ↔
      (∀ l, Pt.pair (D.col l) (E.col l) ∈ R) ∧
      (∀ k, D.row k ∈ Y) ∧ (∀ k, E.row k ∈ Y) := by
  constructor
  · exact fun h => ⟨h.1, fun k => h.2 (pushBit 0 k), fun k => h.2 (pushBit 1 k)⟩
  · rintro ⟨hc, hD, hE⟩
    refine ⟨hc, fun k => ?_⟩
    cases k using Key.cases
    · rw [row_pair_left]; exact hD _
    · rw [row_pair_right]; exact hE _

theorem Each.fst (h : D.Each R Y) : D.fst.Each R.dom Y :=
  ⟨fun l => ⟨(D.col l).snd, (D.col l).pair_eta.symm ▸ h.1 l⟩, fun k => h.2 (pushBit 0 k)⟩

theorem Each.snd (h : D.Each R Y) : D.snd.Each R.ran Y :=
  ⟨fun l => ⟨(D.col l).fst, (D.col l).pair_eta.symm ▸ h.1 l⟩, fun k => h.2 (pushBit 1 k)⟩

theorem pair_each_prod {Z} :
    (pair D E).Each (X.prod Z) Y ↔ D.Each X Y ∧ E.Each Z Y := by
  rw [pair_each]
  constructor
  · rintro ⟨hc, hD, hE⟩
    exact ⟨⟨fun l => (hc l).1, hD⟩, ⟨fun l => (hc l).2, hE⟩⟩
  · rintro ⟨hD, hE⟩
    exact ⟨fun l => ⟨hD.1 l, hE.1 l⟩, hD.2, hE.2⟩

theorem pair_each_diag :
    (pair D E).Each X.diag Y ↔ D.Each X Y ∧ D = E := by
  rw [pair_each]
  constructor
  · rintro ⟨hc, hD, -⟩
    exact ⟨⟨fun l => (hc l).1, hD⟩, funext fun (k, l) =>
      congrArg (fun x : Pt S => x k) (hc l).2⟩
  · rintro ⟨hD, rfl⟩
    exact ⟨fun l => ⟨hD.1 l, rfl⟩, hD.2, hD.2⟩

theorem pair_each_rev :
    (pair D E).Each R.rev Y ↔ (pair E D).Each R Y := by
  rw [pair_each, pair_each, @and_comm (∀ k, D.row k ∈ Y) _]
  rfl

theorem pair_zero_each :
    (pair D 0).Each R Y ↔ D.Each R.ker Y := by
  rw [pair_each, and_iff_left (show ∀ k, (0 : Table S).row k ∈ Y from fun _ => Y.zero_mem)]
  rfl

theorem zero_pair_each :
    (pair 0 D).Each R Y ↔ D.Each R.mulVal Y := by
  rw [pair_each, and_iff_right (show ∀ k, (0 : Table S).row k ∈ Y from fun _ => Y.zero_mem)]
  rfl

private theorem finsum_reindex {ι M : Type} [AddCommMonoid M] (e : ι → ι)
    (he : Function.Injective e) {f g : ι → M}
    (hs : ∀ i, g i ≠ 0 → i ∈ Set.range e)
    (h : ∀ i, f i = g (e i)) :
    ∑ᶠ i, f i = ∑ᶠ i, g i := by
  rw [finsum_congr h, ← finsum_mem_range he, finsum_mem_def]
  apply finsum_congr
  intro i
  by_cases hi : i ∈ Set.range e
  · rw [Set.indicator_of_mem hi]
  · rw [Set.indicator_of_notMem hi, not_not.mp (mt (hs i) hi)]

private theorem push_add (i k) {l : Key} (hl : l.2 = 0) :
    pushBit i k + l = pushBit i (k+l) := by
  rcases l with ⟨a, b⟩
  change b = 0 at hl
  subst b
  refine Prod.ext rfl ?_
  change (pushBit i k).2 + 0 = _
  rw [add_zero, show k + (a, 0) = (k.1+a, k.2) by exact Prod.ext rfl (add_zero _)]
  rfl

private theorem contract_push (h : D.Each R Y) (hy : Y.Bare)
    (i) (he : ∀ k l, E (k, l) = D (pushBit i k, l)) (r) :
    E.contract r = D.contract (pushBit i r) := by
  classical
  have hz (k l : Key) (hl : l.2 ≠ 0) : D (k, l) = 0 := hy (h.2 k) l hl
  rw [contract_apply, contract_apply]
  apply finsum_reindex (fun p => (pushBit i p.1, p.2))
  · rintro ⟨k, l⟩ ⟨k', l'⟩ h
    simpa using h
  · rintro ⟨k, l⟩ hn
    simp only [ne_eq, ite_eq_right_iff, not_forall] at hn
    obtain ⟨hr, hn⟩ := hn
    have hl := not_not.mp (mt (hz k l) hn)
    refine ⟨(pop k, l), ?_⟩
    rw [← pushBit_pop k, push_add _ _ hl] at hr
    change (pushBit i (pop k), l) = (k, l)
    rw [← (pushBit_inj.mp hr).1, pushBit_pop]
  · rintro ⟨k, l⟩
    dsimp only
    rw [he]
    by_cases hl : l.2 = 0
    · rw [push_add i k hl]
      exact if_congr (by rw [pushBit_inj]; exact (and_iff_right rfl).symm) rfl rfl
    · rw [hz _ _ hl, ite_self, ite_self]

theorem Each.contract_fst (h : D.Each R Y) (hy : Y.Bare) :
    D.fst.contract = D.contract.fst :=
  Pt.ext (contract_push h hy 0 (fun _ _ => rfl))

theorem Each.contract_snd (h : D.Each R Y) (hy : Y.Bare) :
    D.snd.contract = D.contract.snd :=
  Pt.ext (contract_push h hy 1 (fun _ _ => rfl))

theorem Each.contract_pair (h : (pair D E).Each R Y) (hy : Y.Bare) :
    (pair D E).contract = Pt.pair D.contract E.contract :=
  Pt.pair_ext (h.contract_fst hy).symm (h.contract_snd hy).symm

theorem Each.mem (h : D.Each X Y) : D.contract ∈ X ⊗ᵤ Y := ⟨_, h, rfl⟩

theorem Each.mem_pair (h : (pair D E).Each R Y) (hy : Y.Bare) :
    Pt.pair D.contract E.contract ∈ R ⊗ᵤ Y := h.contract_pair hy ▸ h.mem

end Table
namespace Cut

theorem pair_mem_tensor {x y : Pt S} (hy : Y.Bare) :
    Pt.pair x y ∈ R ⊗ᵤ Y ↔
      ∃ D E : Table S, (D.pair E).Each R Y ∧ D.contract = x ∧ E.contract = y := by
  constructor
  · rintro ⟨D, h, e⟩
    refine ⟨D.fst, D.snd, by simpa, ?_, ?_⟩
    · rw [h.contract_fst hy, e]; rfl
    · rw [h.contract_snd hy, e]; rfl
  · rintro ⟨D, E, h, rfl, rfl⟩
    exact h.mem_pair hy

theorem prod_tensor (hy : Y.Bare) (X Z : Cut S) :
    X.prod Z ⊗ᵤ Y = (X ⊗ᵤ Y).prod (Z ⊗ᵤ Y) := by
  apply ext_pair
  intro x z
  rw [pair_mem_tensor hy, pair_mem_prod]
  simp only [Table.pair_each_prod]
  constructor
  · rintro ⟨_, _, ⟨h, k⟩, rfl, rfl⟩
    exact ⟨h.mem, k.mem⟩
  · rintro ⟨⟨_, h, rfl⟩, ⟨_, k, rfl⟩⟩
    exact ⟨_, _, ⟨h, k⟩, rfl, rfl⟩

theorem diag_tensor (hy : Y.Bare) (X : Cut S) :
    X.diag ⊗ᵤ Y = (X ⊗ᵤ Y).diag := by
  apply ext_pair
  intro x z
  rw [pair_mem_tensor hy, pair_mem_diag]
  simp only [Table.pair_each_diag]
  constructor
  · rintro ⟨_, _, ⟨h, rfl⟩, rfl, rfl⟩
    exact ⟨h.mem, rfl⟩
  · rintro ⟨⟨_, h, rfl⟩, rfl⟩
    exact ⟨_, _, ⟨h, rfl⟩, rfl, rfl⟩

theorem rev_tensor (hy : Y.Bare) (R : Cut S) :
    R.rev ⊗ᵤ Y = (R ⊗ᵤ Y).rev := by
  apply ext_pair
  intro x z
  rw [pair_mem_rev, pair_mem_tensor hy, pair_mem_tensor hy]
  simp only [Table.pair_each_rev]
  exact ⟨fun ⟨_, _, h, e, f⟩ => ⟨_, _, h, f, e⟩, fun ⟨_, _, h, e, f⟩ => ⟨_, _, h, f, e⟩⟩

theorem ker_tensor_le (hy : Y.Bare) (R : Cut S) :
    R.ker ⊗ᵤ Y ≤ (R ⊗ᵤ Y).ker := by
  rintro _ ⟨D, h, rfl⟩
  exact (pair_mem_tensor hy).mpr ⟨D, 0, Table.pair_zero_each.mpr h, rfl, Table.contract_zero⟩

theorem mulVal_tensor_le (hy : Y.Bare) (R : Cut S) :
    R.mulVal ⊗ᵤ Y ≤ (R ⊗ᵤ Y).mulVal := by
  rintro _ ⟨D, h, rfl⟩
  exact (pair_mem_tensor hy).mpr ⟨0, D, Table.zero_pair_each.mpr h, Table.contract_zero, rfl⟩

theorem dom_tensor_ge (hy : Y.Bare) (R : Cut S) :
    (R ⊗ᵤ Y).dom ≤ R.dom ⊗ᵤ Y := by
  rintro x ⟨y, h⟩
  obtain ⟨D, E, k, rfl, rfl⟩ := (pair_mem_tensor hy).mp h
  exact k.fst.mem

theorem ran_tensor_ge (hy : Y.Bare) (R : Cut S) :
    (R ⊗ᵤ Y).ran ≤ R.ran ⊗ᵤ Y := by
  rintro y ⟨x, h⟩
  obtain ⟨D, E, k, rfl, rfl⟩ := (pair_mem_tensor hy).mp h
  exact k.snd.mem

variable {s t : Set Key}

theorem ker_tensor_of (hy : Y.Bare) (hr : R.ran.In s) (ht : Y.In t)
    (hd : DirectKeys s t) :
    R.ker ⊗ᵤ Y = (R ⊗ᵤ Y).ker := by
  refine le_antisymm (ker_tensor_le hy _) ?_
  intro x hx
  obtain ⟨D, E, h, rfl, e⟩ := (pair_mem_tensor hy).mp hx
  have hi : E.In s t := h.snd.in_of hr ht
  have he : E = 0 := hi.eq_of_contract_eq (fun _ _ => rfl) hd (by rw [e, Table.contract_zero])
  subst E
  exact (Table.pair_zero_each.mp h).mem

theorem mulVal_tensor_of (hy : Y.Bare) (hr : R.dom.In s) (ht : Y.In t)
    (hd : DirectKeys s t) :
    R.mulVal ⊗ᵤ Y = (R ⊗ᵤ Y).mulVal := by
  refine le_antisymm (mulVal_tensor_le hy _) ?_
  intro x hx
  obtain ⟨D, E, h, e, rfl⟩ := (pair_mem_tensor hy).mp hx
  have hi : D.In s t := h.fst.in_of hr ht
  have he : D = 0 := hi.eq_of_contract_eq (fun _ _ => rfl) hd (by rw [e, Table.contract_zero])
  subst D
  exact (Table.zero_pair_each.mp h).mem

end Cut
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
