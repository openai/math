module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Press
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.PrintDeck
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.PrintLaws
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals

/-!
# Strict supply reads vertical packets
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet PP

section
variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

namespace Press

local notation "D" => WallDom.rat

variable {C : Sheet} [C.Length] [C.Tensor] {b : Blocks}
  {M : Meter W} [Monoid M.S.Lane] {d : State W P E} {q : Braid M.S}
  {r : Rep M.Q C} {F : C.Map (W.R P)}
  (h : Press b d q r F) {s t : Finset ℕ} {A B : HMat ℕ} {p : Wall ℤ}

include h in
theorem export_nat {R : Sheet} [R.Ab]
    {G H : C.Map R} [H.Total] [H.PP]
    (e : r.map G = r.map H) {f} (n : Natural G G f) :
    ∃ η : H.Trans H, ∀ l, η.app (r.ob l) = f (r.ob l) := by
  apply h.free.trans
  rw [← e]
  exact ⟨fun _ => n.on _,fun _ _ _ => n.square_on (h.free.valid _)⟩

private theorem natural_earlier {C G R : Sheet} [C.Tensor] {F : C.Map R} {g : R.Map G}
    {X Y : C.Ob} [F.Total] [g.Total]
    (η : ((g.comp (F.comp Y.tensorRight))).Trans ((g.comp (F.comp Y.tensorRight)))) :
    let H := g.comp (F.comp (X*Y).tensorRight)
    Natural H H (fun S => η.app (S*X)) where
  on S := by
    have v := η.on (S*X)
    simp only [Map.comp_ob,Ob.tensorRight_ob] at *
    rwa [← mul_assoc S X Y]
  square f := by
    simp only [Map.comp_arr,Ob.tensorRight_arr,Ob.id_mul, ← mul_assoc]
    exact (Natural.of_trans η).square_on
      (show f * X.id :ₒ f.src * X ⟶ f.tgt * X from Arr.On.mul ⟨rfl,rfl⟩ ⟨rfl,rfl⟩)

theorem view_mul (π : Projections W E) (hs : ↑s ⊆ b.pool) (ht : ↑t ⊆ b.pool)
    (disj : Disjoint s t) (hA : (D s).Valid A) (hB : (D t).Valid B)
    {v} (hv : PacketRow t v) (j w g u l) :
    atView M π (offset t B) j w v g u (l * h.strand s A) =
      atView M π (offset (s ∪ t) (A+B)) j w v g u l := by
  unfold atView
  simp only [Prod.fst_mul,Prod.snd_mul,strand,mul_one]
  rw [Lane.stack_mul,h.stencil_stack hs ht disj hA hB,
    Lane.arity_mul,h.stencil_arity hs hA]
  congr 1
  congr 1
  apply hv.cols.renR_congr
  intro i hi
  rw [Arity.up_add,Grid.floorArity_up (ht.trans h.base) disj hi]
  rfl

variable [F.Total] [F.PP] [F.LengthPreserving]
  [C.Rectangle] [C.ProductLength] [C.Ab] [C.Biexact]

theorem reads {k : Deck C W P} (pr : h.Prints k) {x : Movie k E}
    {π} (hx : Records d r π x) :
    Reads b h.Y F (fun S => (x.frame S).window b.s) := by
  have sl : ↑b.l ⊆ b.pool := fun _ hi => b.sub (b.left hi)
  have sr : ↑b.r ⊆ b.pool := fun _ hi => b.sub (b.right hi)
  intro B v hB hv j w g u
  have eq : r.map (k.slot (offset b.r B) j w) =
      r.map (finallyAt F (h.Y.X b.r B) (.slot j w)) :=
    congrArg (fun r' => Rep.map r' (W.gv P (.slot j w)))
      ((hx.pads (offset_width hB)).rep.trans (h.print_pad sr hB).rep.symm)
  have row : Row v := ⟨_,hv⟩
  obtain ⟨η,eqη⟩ := h.export_nat eq (x.view_nat (offset_width hB) row j w g u)
  refine ⟨η,fun A hA S => ?_⟩
  have both : (D b.s).Valid (A+B) := valid_union hA hB
  have n := x.view_nat (offset_width both) row j w g u
  unfold Deck.slot at n
  rw [pr both] at n
  unfold printPad at n
  have mul : h.Y.X b.l A * h.Y.X b.r B = h.Y.X b.s (A+B) :=
    h.Y_prod sl sr b.disj hA hB
  rw [← mul] at n
  refine congrArg Arr.im (h.extend (natural_earlier η) n ?_ S)
  intro l
  rw [h.Y_X b.l A, ← h.strict.mul,eqη,hx.view (offset_width hB) row,hx.view (offset_width both) row]
  exact h.view_mul π sl sr b.disj hA hB hv ..

end Press
end

public theorem use_press : UsePress where
  use := by
    intro W _ P _ E C _ _ _ _ _ _ _ b M _ d q r F _ _ _ h
    obtain ⟨k,pr,pads⟩ := h.printed_deck
    obtain ⟨_,x,hx,star⟩ := h.studio.2 k pads
    refine ⟨h.Y, fun S => (x.frame S).window b.s,
      h.Y_std,fun _ _ => h.Y_mul ..,h.Y_triangle,
      fun S => (star S).valid.basic _,?_,?_,
      fun _ {_ _} hp hA => h.print_wall pr hx _ hA hp,h.reads pr hx⟩
    · intro S t ht
      exact congrFun (star S).cost (CashIdx.price b.s t ht)
    · intro S A hA
      exact congrArg (fun G => Map.ob G S) (pr hA).symm

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
