module
public import OAI.NumberTheory.BSD.C10.Match.Numbers
public import OAI.NumberTheory.BSD.C08.Slot.Nary
import OAI.NumberTheory.BSD.C08.Slot.Canonical

/-!
# Induction on ribbons

Every ribbon on nonempty site set comes from the atom by juxtaposition
and reindexing with spectator padding. The standard ribbon on a given
pair set sends to every other ribbon with that pair set.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C10.Ribbon
open ShaFiniteness ShaFiniteness.Stage
open scoped Matrix

variable {C : Stage} [C.Tensor] {D E F : C.Obj}
    {P P' Q I J : Type}

structure Sends (d : Ribbon D E P I) (d' : Ribbon D F Q J)
    (f : P ≃ Q) (e : I ≃ J) (p : Slot E F) : Prop where
  order (i b) : e (d.order (i,b)) = d'.order (f i,b)
  atPair (i) : p.comp (d.atPair i) = d'.atPair (f i)

variable [Slot.Core C]

@[simps!]
def atom (D : C.Obj) : Ribbon D D Unit Bool where
  order := Equiv.punitProd Bool
  atPair _ := Slot.id D
  joint := Slot.joint_subsingleton _

def append (d : Ribbon D E P I) (d' : Ribbon D F Q J) :
    Ribbon D (E ⊗ₒ F) (P ⊕ Q) (I ⊕ J) where
  order := (Equiv.sumProdDistrib ..).trans (d.order.sumCongr d'.order)
  atPair := Sum.elim (fun i => (Slot.left E F).comp (d.atPair i))
    (fun i => (Slot.right E F).comp (d'.atPair i))
  joint := by
    apply (d.joint.sum_tens d'.joint).of_supported_singleton id Function.injective_id
    rintro (i | i) <;> exact Slot.supported_singleton _ (id _)

abbrev stack (D : C.Obj) (P : Type) [Finite P] : C.Obj :=
  Obj.tensor fun _ : P => D

@[simps]
def standard (D : C.Obj) (P : Type) [Finite P] : Ribbon D (stack D P) P (P × Bool) where
  order := .refl _
  atPair := Slot.single _
  joint := Slot.joint_single _

variable (d : Ribbon D E P I)

theorem from_atom (f : Unit ≃ P) :
    ∃ e p, (atom D).Sends d f e p := by
  refine ⟨(atom D).order.symm.trans ((f.prodCongr (.refl _)).trans d.order),
    d.atPair (f ()), ⟨fun _ _ => rfl, fun _ => Slot.comp_id _⟩⟩

theorem from_standard [Finite Q] (f : Q ≃ P) :
    ∃ p, (standard D Q).Sends d f ((f.prodCongr (.refl _)).trans d.order) p :=
  ⟨Slot.join _ (d.joint.reindex f f.injective),
    ⟨fun _ _ => rfl, Slot.join_comp_single _ _⟩⟩

theorem from_standard_append [Finite P'] [Finite Q] (f : (P' ⊕ Q) ≃ P) :
    ∃ e p, ((standard D P').append (standard D Q)).Sends d f e p := by
  obtain ⟨p,h⟩ := d.from_standard f
  let s := (standard D P').append (standard D Q)
  refine ⟨s.order.symm.trans ((f.prodCongr (.refl _)).trans d.order),
    p.comp (.iso (Obj.tensorSum (fun _ : P' ⊕ Q => D)).symm), ?_, ?_⟩
  · intro i b
    rw [Equiv.trans_apply]
    rw [s.order.symm_apply_apply]
    rfl
  · intro i
    rw [← h.atPair, Slot.comp_assoc]
    congr 1
    cases i
    · exact Slot.iso_tensorSum_symm_comp_inl (fun _ => D) _
    · exact Slot.iso_tensorSum_symm_comp_inr (fun _ => D) _

theorem build
    (M : ∀ {P I : Type} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
      [Nonempty I] {E : C.Obj}, Ribbon D E P I → Prop)
    (base : M (atom D))
    (tens : ∀ {P Q I J : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
      [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
      {E F} {d : Ribbon D E P I} {d' : Ribbon D F Q J},
        M d → M d' → M (d.append d'))
    (push : ∀ {P Q I J : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
      [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
      {E F} {d : Ribbon D E P I} {d' : Ribbon D F Q J} {f e p},
        M d → d.Sends d' f e p → M d')
    [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I] [Nonempty I] :
    M d := by
  induction hn : Fintype.card P using Nat.strong_induction_on generalizing P I E with
  | h n ih =>
    have : Nonempty P := ⟨(d.order.symm (Classical.ofNonempty)).1⟩
    have hP : 0 < Fintype.card P := Fintype.card_pos
    match n with
    | 0 => omega
    | 1 =>
      obtain ⟨_,_,h⟩ := d.from_atom (Fintype.equivOfCardEq (by simp [hn]))
      exact push base h
    | m+2 =>
      let f : (Unit ⊕ Fin (m+1)) ≃ P := Fintype.equivOfCardEq (by simp [hn]; omega)
      obtain ⟨_,_,h⟩ := d.from_standard_append f
      refine push (tens ?_ ?_) h
      · exact ih 1 (by omega) _ (by simp)
      · exact ih (m+1) (by omega) _ (by simp)

variable (d' : Ribbon D F Q J)

theorem append_order_left (i b) :
    (d.append d').order (.inl i, b) = .inl (d.order (i,b)) := rfl

theorem append_order_right (i b) :
    (d.append d').order (.inr i, b) = .inr (d'.order (i,b)) := rfl

theorem append_sites_left (i) :
    (d.append d').sites (.inl i) = (d.sites i).trans .inl := rfl

theorem append_sites_right (i) :
    (d.append d').sites (.inr i) = (d'.sites i).trans .inr := rfl

theorem append_atPair_left (i) :
    (d.append d').atPair (.inl i) = (Slot.left _ _).comp (d.atPair i) := rfl

theorem append_atPair_right (i) :
    (d.append d').atPair (.inr i) = (Slot.right _ _).comp (d'.atPair i) := rfl

omit [Slot.Core C] in
theorem Sends.sites {d : Ribbon D E P I} {d' : Ribbon D F Q J} {f e p}
    (h : d.Sends d' f e p) (i) :
    (d.sites i).trans e.toEmbedding = d'.sites (f i) :=
  Function.Embedding.ext fun b => h.order i b

theorem atom_sites (D : C.Obj) (i) : (atom D).sites i = .refl _ := rfl

theorem atom_mu (D : C.Obj) (q : QHerm Bool) : (atom D).mu q = q := by
  apply QHerm.ext_eval
  intro x
  rw [mu, QHerm.eval_blocks, Fintype.sum_unique]
  rfl

variable [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  [Fintype I] [Fintype J]

theorem append_mu (q : QHerm Bool) (x y) :
    ((d.append d').mu q).eval (Matrix.fromRows x y) = (d.mu q).eval x + (d'.mu q).eval y := by
  simp only [mu, QHerm.eval_blocks, Fintype.sum_sum_type]
  rfl

omit [Slot.Core C] in
theorem Sends.mu {d : Ribbon D E P I} {d' : Ribbon D F Q J} {f e p}
    (h : d.Sends d' f e p) (q : QHerm Bool) (y) :
    (d'.mu q).eval y = (d.mu q).eval (y.submatrix e id) := by
  simp only [Ribbon.mu, QHerm.eval_blocks, Equiv.symm_symm]
  rw [← f.sum_comp]
  refine Finset.sum_congr rfl fun i _ => congrArg q.eval ?_
  ext b _ : 1
  simp only [Matrix.submatrix_apply, h.order, id_eq]

end OAI.NumberTheory.BSD.C10.Ribbon
