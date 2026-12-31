module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Deck.DeckTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Deck.DeckGrade

/-!
# Row dimensions and shuffles
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Deck

open Stage
open scoped Classical

variable {F : Type} [Field F]
variable {B : Type} {X Y Z X' Y' Z' : Stage B} {K : ℕ+}
  {g h k : Grade B}

def Pure (X : Stage B) (g : Grade B) : Prop :=
  ∀ ⦃K⦄ (i : X.idx K), weight (X.board i) = mass g

lemma unit_pure : Pure (B := B) unit 1 := fun _ _ => rfl

namespace Pure
variable (x : Pure X g) (y : Pure Y h)

lemma board (x : Pure X g) (i : X.I K) : X.board i.val = standard (mass g) :=
  i.normal.trans (congrArg _ (x _))

lemma full {X' : Stage B} {g' : Grade B} (x : Pure X g) (x' : Pure X' g') (e : g = g')
    (M : Sample F X X') (bd : MatBD .fast M) : ∃ a : Arrow F X X', a.ev = M :=
  Arrow.full M bd (fun _ i j ne => (ne (by rw [x'.board,x.board,e])).elim)

include x y in
lemma tensor : Pure (X.tensor Y) (g*h) := fun _ i =>
  (weight_union _ _ i.disj).trans (congrArg₂ (· + ·) (x _) (y _))

/-- Form the tensor index by transporting to the two component boards. -/
def pair (x : Pure X g) (y : Pure Y h) (m : Sh g h) (i : X.I K) (j : Y.I K) :
    (X.tensor Y).I K where
  val := ⟨X.act m.L i.val, Y.act m.R j.val,
    by simpa [x.board,y.board] using m.disj⟩
  normal := by
    change Normal (X.board _ ∪ Y.board _)
    simpa [x.board,y.board] using normal_std (mass g + mass h)

/-- Tensor indices on pure grades. -/
def mulI (x : Pure X g) (y : Pure Y h) (K : ℕ+) :
    Sh g h × X.I K × Y.I K ≃ (X.tensor Y).I K where
  toFun t := pair x y t.1 t.2.1 t.2.2
  invFun k :=
    (⟨_,_,x k.val.l,y k.val.r,k.val.disj,(x.tensor y).board k⟩,
      X.norm k.val.l,Y.norm k.val.r)
  left_inv := by
    rintro ⟨m,i,j⟩
    ext : 2 <;> simp [pair,x.board,y.board]
  right_inv _ := I.ext (Pair.ext (X.act_inv _ _) (Y.act_inv _ _))

lemma ev_tensor {g' h' : Grade B} (x' : Pure X' g') (y' : Pure Y' h')
    (gx : g = g') (hy : h = h') (a : Arrow F X X') (b : Arrow F Y Y')
    (m i j m' i' j') :
    (a.tensor b).ev K (pair x' y' m' i' j') (pair x y m i j) =
    if m' = Equiv.cast (congrArg₂ Sh gx hy) m then a.ev K i' i * b.ev K j' j else 0 := by
  subst g' h'
  change a.m K (X'.act m'.L _) (X.act m.L _) *
    b.m K (Y'.act m'.R _) (Y.act m.R _) = if m' = m then _ else _
  split
  · subst m'; rw [a.shift,b.shift]; rfl
  · rename_i ne
    by_contra hn
    apply ne
    apply Mix.ext
    · simpa [x'.board,x.board] using a.support (left_ne_zero_of_mul hn)
    · simpa [y'.board,y.board] using b.support (right_ne_zero_of_mul hn)

variable (F)

lemma ev_assoc (z : Pure Z k) (n : Sh (g*h) k) (m : Sh g h)
    (v : Sh g (h*k)) (w : Sh h k) (t : Matches n m v w) (i j l q) :
    ((Perm.assoc X Y Z).hom F).ev K q ((x.tensor y).pair z n (x.pair y m i j) l) =
    if q = x.pair (y.tensor z) v i (y.pair z w j l) then 1 else 0 := by
  apply Arrow.Sends.ev
  convert (Perm.assoc X Y Z).sends _
  symm
  refine Pair.ext ?_ (Pair.ext ?_ ?_)
  · change X.act n.L (X.act m.L i.val) = X.act v.L i.val
    rw [← act_mul]; exact X.act_eq _ _ _ (by rw [x.board,t.first])
  · change Y.act n.L (Y.act m.R j.val) = Y.act v.R (Y.act w.L j.val)
    rw [← act_mul, ← act_mul]; exact Y.act_eq _ _ _ (by rw [y.board,t.second])
  · change Z.act n.R l.val = Z.act v.R (Z.act w.R l.val)
    rw [← act_mul]; exact Z.act_eq _ _ _ (by rw [z.board,t.third])

lemma ev_braid (m i j q) :
    ((Perm.braid X Y).hom F).ev K q (x.pair y m i j) =
    if q = y.pair x (flip m) j i then 1 else 0 := by
  apply Arrow.Sends.ev
  exact (Perm.braid X Y).sends _

lemma ev_lunit (m i j q) :
    ((Perm.lunit X).hom F).ev K q (unit_pure.pair x m i j) =
    if q = j then 1 else 0 := by
  apply Arrow.Sends.ev
  convert (Perm.lunit X).sends _
  exact (X.act_one _).symm.trans
    (X.act_eq 1 m.R j.val (by rw [x.board,move_one,m.move_R,m.r_all rfl]))

lemma ev_runit (m i j q) :
    ((Perm.runit X).hom F).ev K q (x.pair unit_pure m i j) =
    if q = i then 1 else 0 := by
  apply Arrow.Sends.ev
  convert (Perm.runit X).sends _
  exact (X.act_one _).symm.trans
    (X.act_eq 1 m.L i.val (by rw [x.board,move_one,m.move_L,m.l_all rfl]))

end Pure

def regI (K : ℕ+) : Fin K.val ≃ reg.I (B := B) K :=
  constI (fun K => Fin K.val) ⟨fun _ => inferInstance,.fin⟩ K

@[instance_reducible]
def oneI (K : ℕ+) : Unique (unit.I (B := B) K) :=
  (constI _ _ _).symm.unique

def dim (X : Stage B) (g : Grade B) : ℝ :=
  Fintype.card (X.I 1) / (base g 1).val

def Card (X : Stage B) (g : Grade B) (n : ℕ+) : Prop :=
  ∀ K, Fintype.card (X.I K) = n.val * (base g K).val

structure Active (X : Stage B) (g : Grade B) : Prop where
  pure : Pure X g
  card : ∃ n, Card X g n

lemma Card.dim_eq {n} (c : Card X g n) : dim X g = n.val := by
  rw [dim, c, Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)]

lemma Active.dim_nat (x : Active X g) : ∃ n : ℕ, dim X g = n :=
  ⟨_,x.card.choose_spec.dim_eq⟩

lemma Active.dim_pos (x : Active X g) : 0 < dim X g := by
  rw [x.card.choose_spec.dim_eq]; positivity

lemma Active.count (x : Active X g) (K : ℕ+) :
    (Fintype.card (X.I K) : ℝ) = dim X g * (base g K).val := by
  obtain ⟨n,c⟩ := x.card; rw [c,c.dim_eq,Nat.cast_mul]

lemma card1 (x : Pure X g) (c : Card X g 1) :
    Active X g ∧ dim X g = 1 := ⟨⟨x,1,c⟩,by simp [c.dim_eq]⟩

lemma unit_data : Active (B := B) unit 1 ∧ dim (B := B) unit 1 = 1 :=
  card1 unit_pure (fun K => by let := oneI (B := B) K; simp)

lemma reg_data : Active (B := B) reg red ∧ dim (B := B) reg red = 1 :=
  card1 (fun _ _ => rfl) (fun K => by rw [← Fintype.card_congr (regI K)]; simp)

lemma bath_data (b : B) :
    Active (bath b) (letter b) ∧ dim (bath b) (letter b) = 1 :=
  card1 (fun _ _ => rfl) (fun K => by let := bathI b K; simp)

set_option backward.isDefEq.respectTransparency.types false in
lemma tensor_data (x : Active X g) (y : Active Y h) :
    Active (X.tensor Y) (g*h) ∧ dim (X.tensor Y) (g*h) = dim X g * dim Y h := by
  obtain ⟨m,cm⟩ := x.card
  obtain ⟨n,cn⟩ := y.card
  have c : Card (X.tensor Y) (g*h) (m*n) := fun K => by
    rw [← Fintype.card_congr (x.pure.mulI y.pure K), Fintype.card_prod,Fintype.card_prod,
      base_mul,cm,cn]
    simp only [PNat.mul_coe,count,Sh]
    ac_rfl
  exact ⟨⟨x.pure.tensor y.pure,_,c⟩,by simp [c.dim_eq,cm.dim_eq,cn.dim_eq]⟩

lemma plus_data (x : Active X g) (y : Active Y g) :
    Active (X.plus Y) g ∧ dim (X.plus Y) g = dim X g + dim Y g := by
  obtain ⟨m,cm⟩ := x.card
  obtain ⟨n,cn⟩ := y.card
  have c : Card (X.plus Y) g (m+n) := fun K => by
    rw [← Fintype.card_congr (plusI X Y K), Fintype.card_sum,cm,cn,← add_mul]; rfl
  refine ⟨⟨?_,_,c⟩,by simp [c.dim_eq,cm.dim_eq,cn.dim_eq]⟩
  rintro K (i|j)
  · exact x.pure i
  · exact y.pure j

lemma dim_iso [CharZero F] (a : Arrow F X Y) (b : Arrow F Y X)
    (ab : a.seq b = Arrow.id _) (ba : b.seq a = Arrow.id _) :
    dim X g = dim Y g := by
  have h := Matrix.trace_mul_comm (b.ev 1) (a.ev 1)
  rw [← Arrow.ev_seq, ← Arrow.ev_seq, ab, ba] at h
  simp only [Arrow.ev_id,Matrix.trace_one] at h
  rw [dim,dim,Nat.cast_injective h]

end Deck
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
