module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Printed
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Printing on a window by tensor padding
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet PP

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

namespace Press

local notation "D" => WallDom.rat

variable {C : Sheet} [C.Length] [C.Tensor] {b : Blocks}
  {M : Meter W} [Monoid M.S.Lane] {d : State W P E} {q : Braid M.S}
  {r : Rep M.Q C} {F : C.Map (W.R P)}
  (h : Press b d q r F) {s t : Finset ℕ} {A B : HMat ℕ} {p : Wall ℤ}


theorem tensor_natural {C : Sheet} [C.Tensor] {X Y : C.Ob} {f}
    (hf : f :ₒ X ⟶ Y) :
    Natural X.tensorRight Y.tensorRight (fun S => S.id * f) where
  on _ := Arr.On.mul ⟨rfl,rfl⟩ hf
  square g := by
    rw [Ob.tensorRight_arr,Ob.tensorRight_arr,
      ← hf.src, ← hf.tgt, ← Arr.mul_eq_comp, ← Arr.mul_eq_comp']

include h in
theorem extend {R : Sheet} {G H : C.Map R} [G.Total] [G.PP] [H.Total] [H.PP]
    {f g} (hf : Natural G H f) (hg : Natural G H g)
    (eq : ∀ l, f (r.ob l) = g (r.ob l)) (S) : f S = g S :=
  congrArg (·.app S)
    (h.free.trans_ext (η := hf.trans) (θ := hg.trans) eq)

variable [F.Total] [F.PP] [F.LengthPreserving]
  [C.Rectangle] [C.ProductLength]
local notation "a₀" => W.ract P

abbrev printPad (s : Finset ℕ) (A : HMat ℕ) :=
  F.comp (h.Y.X s A).tensorRight

theorem print_pad (hs : ↑s ⊆ b.pool) (hA : (D s).Valid A) :
    IsPad d r (offset s A) (h.printPad s A) where
  rep := by
    apply Rep.ext
    · funext l
      change F.ob (r.ob l * r.ob (h.strand s A)) = _
      rw [← h.strict.mul,h.eval.ob,play_mul h.coeff]
      change (d.atWidth M (h.stencil s A).dev).ob l ⋆[a₀] M.coeff.ob 1 = _
      rw [h.stencil_dev hs hA,h.coeff.one,(a₀).unit_ob]
    · funext l l' e
      change F.arr (r.arr e * (r.ob (h.strand s A)).id) = _
      rw [← h.strict.right,h.eval.arr,play_right h.coeff]
      change (d.atWidth M (h.stencil s A).dev).arr e ⋆[a₀] (M.coeff.ob 1).id = _
      rw [h.stencil_dev hs hA,h.coeff.one,Ob.id_one,(a₀).unit_arr]
  rk S := by
    change (F.ob (S * h.Y.X s A)).rk = _
    rw [F.rk_ob (F.dom_all _),Ob.rk_mul,
      ← h.eval_X hs hA,F.rk_ob (F.dom_all _)]

variable [C.Ab] [C.Biexact]

/-- Deck using the tensor padding functors on the desired window. -/
def Prints (k : Deck C W P) : Prop :=
  ∀ ⦃A⦄, (D b.s).Valid A → k.pad (offset b.s A) = h.printPad b.s A

theorem printed_deck : ∃ k, h.Prints k ∧ Pads d r k := by
  obtain ⟨k,hk⟩ := h.studio.1
  have ex (A) :
      ∃ (G : C.Map (W.R P)) (_ : G.Total) (_ : G.PP),
        (Width A → IsPad d r A G) ∧
        (∀ B, (D b.s).Valid B → A = offset b.s B → G = h.printPad b.s B) := by
    by_cases has : ∃ B, (D b.s).Valid B ∧ A = offset b.s B
    · obtain ⟨B,hB,rfl⟩ := has
      exact ⟨_,inferInstance,inferInstance,fun _ => h.print_pad b.sub hB,
        fun _ _ e => congrArg _ (add_left_cancel e)⟩
    · exact ⟨k.pad A,inferInstance,inferInstance,fun v => hk v,
        fun _ v e => (has ⟨_,v,e⟩).elim⟩
  choose pad tot pp ok using ex
  exact ⟨{pad := pad, total := tot, pp := pp},
    fun A hA => (ok _).2 A hA rfl,fun A => (ok A).1⟩

variable {k : Deck C W P} {π : Projections W E} {x : Movie k E}

omit [F.LengthPreserving] [C.ProductLength] in
theorem print_wall (pr : h.Prints k) (hx : Records d r π x)
    (S) (hA : (D b.s).Valid A) (hp : (D b.s).Step p) :
    F.arr (S.id * h.Y.d b.s p A) = ((x.frame S).window b.s).d p A := by
  have allow : (Atom.wall p).Valid := allowed_of_step hp
  have n := x.step_nat allow (offset_width hA)
  rw [Atom.go_wall, ← offset_add,pr hA,pr (hA.step hp)] at n
  exact h.extend ((tensor_natural (h.Y_on b.sub hA hp)).map F) n
    (fun l => (h.eval_d_left b.sub hA hp l).trans (hx.step allow (offset_width hA) l).symm) S

end Press
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
