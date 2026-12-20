module
public import OAI.NumberTheory.BSD.C02.Spray.Pool

/-!
Construction of the reading in a Panel.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

open Filter Topology
open scoped Classical

namespace SprayRoom

lemma rel_center {F : Format Arena2} (h : F.supp ⊆ {0}) (s) (i j) :
    F.rel s i j ↔ (s = 0 → i = j) := by
  constructor
  · rintro e rfl
    apply F.sep
    intro t
    by_contra n
    have hs : t = 0 := h ⟨i,j,n⟩
    exact n (hs ▸ e)
  · intro e
    by_contra n
    exact n (by rw [e (h ⟨i,j,n⟩)])

lemma box_center {F : Format Arena2} (h : F.supp ⊆ {0}) : F.IsBox :=
  fun x => ⟨x 0,fun s => (rel_center h ..).mpr (fun e => by rw [e])⟩

open Mist Filter

universe u
variable {I : Type u} {K : Type} [Field K] {c : Canvas I K}
variable {A D : Row I} {B C : Slot} {x y z : Mist c.U K B A}

lemma put_center {b : ℝ}
    (hx : x.Centered) (hy : y.Centered) (h : x.Gets c.toAtmos y b) :
    put c x ≤ put c (y.shift (fun _ => b)) := by
  apply put_wit
  refine Wit.of_local (hx.mono fun _ => box_center)
    (hy.mono fun _ h => Format.isBox_shift _ |>.mpr (box_center h)) ?_
  intro ε hε
  filter_upwards [hx,hy,h (ε+b) (by linarith)] with i hx hy ⟨m,e,d⟩
  refine ⟨m,e,Format.isLocal_site 0 ?_,?_⟩
  · intro j k j' k' e f
    exact congrArg₂ (fun p q => m p q) ((rel_center hx ..).mp e rfl)
      ((rel_center hy ..).mp f rfl)
  · intro j k
    change (_ : WithBot ℝ) ≤ ↑(ε + ((y i).fmt.score k + b) - (x i).fmt.score j)
    rw [add_comm _ b, ← add_assoc]
    exact d ..

/-- The origin is natural for integral matrices. -/
lemma push_origin (B : Slot) {m : Mat c.toAtmos D A} (hm : m.Integral) :
    push m (put c (.origin c.U K B A)) ≤ put c (.origin c.U K B D) := by
  rw [push_put]
  apply put_wit
  refine Wit.of_local (.of_forall fun _ => Format.isBox_atom _ _ _)
    (.of_forall fun _ => Format.isBox_atom _ _ _) ?_
  intro ε hε
  filter_upwards [hm ε hε] with i hi
  let n : Matrix ↥(A i * B) ↥(D i * B) K :=
    Matrix.of fun x y => if x.2 = y.2 then m i y.1 x.1 else 0
  refine ⟨n,?_,Format.isLocal_atom ..,?_⟩
  · rintro ⟨a,b⟩ b' d
    simp only [post, origin, Spray.post, Spray.origin, Spray.core]
    simp [n]
    rw [Fintype.sum_eq_single a]
    · exact if_congr ⟨fun e => congrArg Prod.snd e, fun e => by rw [e]⟩ rfl rfl
    · intro k ne; exact ite_eq_right fun e => ne (congrArg Prod.fst e.symm)
  · intro j k
    change (_ : WithBot ℝ) ≤ ↑(ε + 0 - 0)
    simp only [n, Matrix.of_apply, add_zero, sub_zero]
    split
    · exact hi ..
    · simp

lemma push_mono (m : ∀ i, Matrix (D i) (A i) K) :
    Monotone (push m : Pool c B A → _) := by
  intro x y
  obtain ⟨_,rfl⟩ := put_surj x
  obtain ⟨_,rfl⟩ := put_surj y
  exact fun h => Reach.post h m

lemma push_one (x : Pool c B A) :
    push (1 : Mat c.toAtmos A A) x = x := by
  obtain ⟨x,rfl⟩ := put_surj x
  rw [push_put]
  exact put_point fun i => (x i).post_one

lemma push_mul {E : Row I} (m : Mat c.toAtmos D E) (n : Mat c.toAtmos E A)
    (x : Pool c B A) :
    push (m*n : Mat c.toAtmos D A) x = push m (push n x) := by
  obtain ⟨x,rfl⟩ := put_surj x
  rw [push_put,push_put,push_put]
  exact put_point fun i => (x i).post_mul ..

lemma push_add (m n : Mat c.toAtmos D A) (x : Pool c B A) :
    push (m+n : Mat c.toAtmos D A) x ≤ push m x ⊔ push n x := by
  obtain ⟨x,rfl,h⟩ := put_dense x
  rw [push_put,push_put,push_put, ← put_merge _ _ _ 0,
    ← put_expand c (Mist.merge ..)]
  exact put_wit (.post_add h (.merge_fst _ (show (x.post m).Dense from h) _) (.merge_snd _ _ (show (x.post n).Dense from h)))

lemma push_perm (c : Canvas I K) (e : Row.Iso A D) (x : Mist c.U K B A) :
    push (Mat.perm c.toAtmos e) (put c x) = put c (x.reindex e) := by
  rw [push_put]
  exact put_point fun i => (x i).post_perm (e i)

/-! ## Scalar and score shifts -/

lemma push_scalar_dense (hx : x.Dense) {z : I → K} {b} (hz : c.toAtmos.Weigh z b)
    {s} (hs : Tendsto s c.U (𝓝 b)) :
    push (Mat.scalar A hz) (put c x) ≤ put c (x.shift s) := by
  rw [push_put]
  apply put_wit
  apply Wit.of_local
  · exact hx
  · exact hx
  intro ε hε
  filter_upwards [hz (b+ε/2) (by linarith),
    hs.eventually (le_mem_nhds (show b-ε/2 < b by linarith))] with i hi hs
  let F := (x i).fmt
  let m : Matrix F F K := z i • 1
  refine ⟨m, ?_, ?_, ?_⟩
  · intro j k a
    change ((x i).post (z i • (1 : Matrix (A i) (A i) K))).val j k a =
      ∑ l, m j l * (x i).val l k a
    rw [Spray.post_scalar_val]
    simp [m,Matrix.one_apply]
  · change F.IsLocal F m
    have h : F.IsLocal F (1 : Matrix F F K) := Format.isLocal_one
    exact (ExtendedRiemannHypothesis.View.pure_const _ (z i)).mul h
  · intro j k
    change (c.tariff i).scalar (m j k) ≤ ↑(ε + (F.score k + s i) - F.score j)
    rw [show m = z i • 1 from rfl, Matrix.smul_apply, Matrix.one_apply]
    split
    · subst j; rw [smul_eq_mul,mul_one]
      exact hi.trans (WithBot.coe_le_coe.mpr (by linarith))
    · simp

lemma push_scalar (x : Mist c.U K B A) {z : I → K} {b} (hz : c.toAtmos.Weigh z b)
    {s} (hs : Tendsto s c.U (𝓝 b)) :
    push (Mat.scalar A hz) (put c x) ≤ put c (x.shift s) := by
  rw [← put_expand c x]
  refine (push_scalar_dense x.dense_expanded hz hs).trans_eq <| put_each fun i => ?_
  exact Format.Match.shift (x i).match_expanded.symm _

lemma push_rate (x : Mist c.U K B A) {z : I → Kˣ} {b} (hz : c.toAtmos.Rate z b)
    {s} (hs : Tendsto s c.U (𝓝 b)) :
    put c (x.shift s) = push (Change.scalar A hz).hom (put c x) := by
  refine le_antisymm ?_ (push_scalar x hz.1 hs)
  rw [← push_one (put c (x.shift s)), ← (Change.scalar A hz).hom_inv, push_mul]
  apply push_mono
  refine (push_scalar (x.shift s) hz.2 hs.neg).trans_eq <| put_each fun i => ?_
  exact .equiv (Equiv.refl _) (fun _ _ _ => .rfl)
    (fun _ => (add_neg_cancel_right ..).symm) (fun _ _ _ => rfl)

lemma push_free {z : I → K} (hz : c.toAtmos.Weigh z 0) (x : Pool c B A) :
    push (Mat.scalar A hz) x ≤ x := by
  obtain ⟨x,rfl⟩ := put_surj x
  refine (push_scalar x hz tendsto_const_nhds).trans_eq <| put_each fun i => ?_
  exact .equiv (Equiv.refl _) (fun _ _ _ => .rfl)
    (fun _ => (add_zero _).symm) (fun _ _ _ => rfl)

/-! ## Assembly -/

variable {S : Type}

lemma tensor_sup (x x' : Pool c B A) (y : Pool c C D) :
    tensor (x ⊔ x') y = tensor x y ⊔ tensor x' y := by
  obtain ⟨x,rfl⟩ := put_surj x
  obtain ⟨x',rfl⟩ := put_surj x'
  obtain ⟨y,rfl⟩ := put_surj y
  rw [← put_merge _ _ _ y.tags,tensor_put,tensor_put,tensor_put,← put_merge _ _ _ y.tags]
  exact put_each fun i => Spray.merge_kron _ _ _ _ _ (y.supp_tags i)

@[implicit_reducible]
def panel (c : Canvas I K) (D : Catalog S) : Panel c.toAtmos D where
  T R A := Pool c R.slot A
  post m := push m
  o R A := put c (.origin c.U K R.slot A)
  via e := pass e.perm
  ten x y := tensor x y
  post_one x := push_one x
  post_mul m n x := push_mul m n x
  post_zero x := by
    obtain ⟨x,rfl⟩ := put_surj x
    rw [push_put]
    exact put_each (y := 0) fun i => (x i).post_zero _
  post_add m n x := push_add m n x
  post_sup m x y := by
    obtain ⟨x,rfl⟩ := put_surj x
    obtain ⟨y,rfl⟩ := put_surj y
    rw [← put_merge _ _ _ 0,push_put,push_put,push_put,← put_merge _ _ _ 0]
    exact put_point fun i => (x i).post_merge ..
  post_scalar hz x := push_free hz x
  post_o R _ hm := push_origin R.slot hm
  via_refl x := by
    obtain ⟨x,rfl⟩ := put_surj x
    rfl
  via_trans r s x := by
    obtain ⟨x,rfl⟩ := put_surj x
    rfl
  via_mono r := by
    intro x y
    obtain ⟨x,rfl⟩ := put_surj x
    obtain ⟨y,rfl⟩ := put_surj y
    exact fun h => Reach.remap h _
  via_post r m x := by
    obtain ⟨x,rfl⟩ := put_surj x
    rfl
  via_o r := by
    rw [pass_put]
    exact put_each fun _ => Spray.remap_origin ..
  via_prod_ten r s x y := by
    obtain ⟨x,rfl⟩ := put_surj x
    obtain ⟨y,rfl⟩ := put_surj y
    rfl
  post_kron_ten m n x y := by
    obtain ⟨x,rfl⟩ := put_surj x
    obtain ⟨y,rfl⟩ := put_surj y
    simp only [tensor_put, push_put]
    exact put_point fun _ => Spray.post_kron ..
  ten_o R T A B := by
    erw [tensor_put]
    exact put_each fun _ => Spray.kron_origin ..
  ten_sup_left x y z := tensor_sup x y z
  ten_comm x y := by
    obtain ⟨x,rfl⟩ := put_surj x
    obtain ⟨y,rfl⟩ := put_surj y
    simp only [tensor_put, pass_put, push_perm]
    exact put_each fun i => (x i).kron_comm (y i)
  ten_assoc x y z := by
    obtain ⟨x,rfl⟩ := put_surj x
    obtain ⟨y,rfl⟩ := put_surj y
    obtain ⟨z,rfl⟩ := put_surj z
    simp only [tensor_put, pass_put, push_perm]
    exact put_each fun i => (x i).kron_assoc (y i) (z i)
  ten_o_one x := by
    obtain ⟨x,rfl⟩ := put_surj x
    simp only [tensor_put, pass_put, push_perm]
    exact put_each fun i => (x i).kron_unit

variable [CharZero K]

lemma push_token [c.toAtmos.Air] (x : Mist c.U K B A)
    {s : I → ℝ} {t} (hs : Tendsto s c.U (𝓝 t)) :
    put c (x.shift s) = push (Change.token c.toAtmos A t).hom (put c x) :=
  push_rate x (c.toAtmos.rate_token t) hs

@[implicit_reducible]
def take (c : Canvas I K) [c.toAtmos.Air] (D : Catalog S) :
    Read c.toAtmos D where
  P := panel c D
  emit _ _ x := put c x
  emit_match _ := put_match
  emit_matchLE _ := put_matchLE
  emit_origin _ _ := rfl
  emit_zero _ _ := rfl
  emit_shift _ _ x := push_token x
  emit_kron _ _ _ _ _ _ := rfl
  emit_merge _ _ t x y := put_merge _ x y t
  emit_post _ _ _ _ _ := rfl
  emit_reindex _ _ _ e x := (push_perm c e x).symm
  emit_remap _ _ := rfl
  emit_center_le _ := fun hx hy h => (put_center hx hy h).trans_eq
    (push_token _ tendsto_const_nhds)

end SprayRoom
end OAI.NumberTheory.BSD.C02
