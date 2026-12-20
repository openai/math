module
public import OAI.NumberTheory.BSD.C02.Spray.Bill
public import OAI.NumberTheory.BSD.C02.Spray.Prize

/-!
Finite pairings and probes. A probe reduces to an ordinary pairing,
closing off any extra legs against an arbitrary tester with more ordinary legs.
Splitting a pairing via the row at any intermediate point bounds the fare.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

namespace SprayRoom

open Format
open scoped Classical SprayWeather

variable {K : Type} [Field K] {A B : Slot}

omit [Field K] in
lemma offset_rel (j : ℝ) (x : Spray K B A) (s) (i k) :
    (x.offset j).fmt.rel s i k ↔ x.fmt.rel (s - wall j) i k :=
  ⟨fun h => h _ (sub_add_cancel ..), by rintro h a rfl; rwa [add_sub_cancel_right] at h⟩

lemma contract_matchLE (j : ℝ) {x x' : Spit K A} {y y' : Spray K B A}
    (hx : x.MatchLE x') (hy : y.MatchLE y') :
    (Spray.field j x y).MatchLE (Spray.field j x' y')
      (Spray.contract j x y) (Spray.contract j x' y') :=
  MatchLE.prod (hx.map (·+wall j)) hy (fun u v b => ∑ a, u () a * v b a)
    (by intro; ext; simp) (by intro; ext; simp)

lemma contract_o (j : ℝ) (y : Spray K B A) (a : A) (z : y.fmt) (b : B) :
    Spray.contract j (.origin ..) y ((a,()),z) b = y.val z b a := by
  rw [Spray.contract, Fintype.sum_eq_single a]
  · simp [Spray.origin, Spray.core]
  · intro d ne
    rw [show (Spray.origin K 1 A).val _ () d = 0 from
      ite_eq_right fun h => ne (congrArg Prod.fst h.symm), zero_mul]

lemma contract_o_zero (j : ℝ) (y : Spray K B A) :
    Spray.contract j (.origin ..) y = 0 ↔ y.val = 0 := by
  constructor
  · intro h
    funext z b a
    rw [← contract_o j, h]
    rfl
  · intro h
    funext ⟨⟨a,_⟩,z⟩ b
    exact (contract_o j y a z b).trans (by rw [h]; rfl)

lemma contract_ow (j : ℝ) (x : Spit K A) (a : A) (z : x.fmt) (d b : B) :
    Spray.contract j x (.origin ..) (z,(a,d)) b = x.val z () a * if d = b then 1 else 0 := by
  rw [Spray.contract, Fintype.sum_eq_single a]
  · exact congrArg (_ * ·) (if_congr ⟨fun h => congrArg Prod.snd h,
      fun h => congrArg (Prod.mk a) h⟩ rfl rfl)
  · intro e ne
    rw [show (Spray.origin K B A).val _ b e = 0 from
      ite_eq_right fun h => ne (congrArg Prod.fst h.symm), mul_zero]

lemma contract_right (j : ℝ) (x : Spit K A) (a : A) (z : x.fmt) :
    Spray.contract j x (Spray.origin K 1 A) (z,(a,())) () = x.val z () a := by
  simp [contract_ow]

variable {c : HeckeWeil.T.Tariff K} (P : HeckeWeil.T.Price Arena2 c)

def fare (j : ℝ) (x y : Spit K A) : WithBot ℝ :=
  (Spray.field j x y).cost P (Spit.contract j x y)

lemma fare_bot [c.Full] (j : ℝ) (x y : Spit K A) :
    fare P j x y = ⊥ ↔ Spit.contract j x y = 0 :=
  cost_bot ..

lemma fare_right_bot [c.Full] (j : ℝ) (x : Spit K A)
    (h : fare P j x (.origin ..) = ⊥) : x.val = 0 := by
  funext z _ a
  exact (contract_right j x a z).symm.trans (congrFun ((fare_bot ..).mp h) _)

lemma fare_left [c.Full] (j : ℝ) (y : Spit K A) :
    fare P j (.origin ..) y =
      (atom (wall j) A * y.fmt).cost P (fun i => y.val i.2 () i.1) := by
  symm
  apply Match.cost_eq
  apply Match.of_equiv (Equiv.prodCongr (Equiv.prodPUnit _).symm (Equiv.refl _))
  · intro s i k
    refine and_congr ((offset_rel ..).trans ?_) .rfl
    exact imp_congr sub_eq_zero (Equiv.prodPUnit A).symm.injective.eq_iff
  · exact fun _ => rfl
  · exact fun _ => contract_o ..

lemma fare_right (hna : ¬c.arch) (a b : ℝ) (x : Spit K A) :
    fare P a x (.origin ..) =
      ((atom (wall b) A).dual * (x.offset (a+b)).fmt).cost P
        (fun i => x.val i.2 () i.1) := by
  have := c.full_of_nonarch hna
  symm
  let o := Spray.origin K 1 A
  let F := Spray.field a x o
  calc
    _ = (F.map (·+wall b)).cost P (Spit.contract a x o) := by
      apply Match.cost_eq
      apply Match.of_equiv ((Equiv.prodComm ..).trans
        (Equiv.prodCongr (Equiv.refl _) (Equiv.prodPUnit _).symm))
      · intro s i k
        have e : ∀ u v, (F.map (·+wall b)).rel s u v ↔ F.rel (s - wall b) u v :=
          fun _ _ => ⟨fun h => h _ (sub_add_cancel ..), by rintro h z rfl; rwa [add_sub_cancel_right] at h⟩
        refine (e ..).trans (and_comm.trans (and_congr
          (imp_congr sub_eq_zero (Equiv.prodPUnit A).symm.injective.eq_iff)
          ((offset_rel ..).trans (Iff.trans ?_ (offset_rel ..).symm))))
        rw [map_add, add_comm (wall a), sub_add_eq_sub_sub]
        rfl
      · intro i
        change x.fmt.score i.2 + 0 = -0 + x.fmt.score i.2
        simp
      · exact fun _ => contract_right ..
    _ = _ := P.score_transl hna F.sep F.valid _ _

theorem fare_split (hna : ¬c.arch) (a b : ℝ) (x y : Spit K A) :
    fare P (a+b) x y ≤ fare P a x (.origin ..) + fare P b (.origin ..) y := by
  have := c.full_of_nonarch hna
  rw [fare_right P hna a b, fare_left, ← cost_mul]
  let F := atom (wall b) A
  let G := (x.offset (a+b)).fmt
  let t : (F.dual*F*(G*y.fmt)) → K :=
    fun i => x.val i.2.1 () i.1.1 * y.val i.2.2 () i.1.2
  apply (cost_eval P hna (isBox_atom _ _ _) t _ (fun _ => rfl)).trans_eq
  apply Match.cost_eq
  exact (emb_cross ..).match_equiv (fun _ => rfl)

lemma fare_left_bill (hna : ¬c.arch) (j : ℝ) {x x' : Spit K A}
    (hd : x'.fmt.IsBox) {m} (hm : x.By x' m) (y : Spit K A) :
    fare P j x y ≤ fare P j x' y + bill P x'.fmt x.fmt m := by
  rw [add_comm, ← bill_translate P hna (wall j)]
  apply cost_bill P hna (hd.map _) (G := (x.offset j).fmt) m
  intro z w
  change (∑ a, x.val z () a * y.val w () a) =
    ∑ z', m z z' * ∑ a, x'.val z' () a * y.val w () a
  simp_rw [hm _ _ _, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

@[implicit_reducible]
def tested (y : Spray K B A) (G : Format Arena2)
    (L : G → (B → K) →ₗ[K] K) : Spit K A where
  fmt := y.fmt * G
  val z _ a := L z.2 (fun b => y.val z.1 b a)

lemma tested_by {y y' : Spray K B A} {m} (hm : y.By y' m)
    (G : Format Arena2) (L : G → (B → K) →ₗ[K] K) (z g a) :
    (tested y G L).val (z,g) () a =
      ∑ w, m z w * (tested y' G L).val (w,g) () a := by
  have e : (fun b => y.val z b a) = ∑ w, m z w • fun b => y'.val w b a := by
    ext b; simp [hm _ _ _]
  simp only [tested,e,map_sum,map_smul,smul_eq_mul]

lemma fare_tested [c.Full] (j : ℝ) (x : Spit K A) (y : Spray K B A)
    (G : Format Arena2) (L : G → (B → K) →ₗ[K] K) :
    fare P j x (tested y G L) =
      (y.fmt * (G * (x.offset j).fmt)).cost P
        (fun z => Spit.contract j x (tested y G L) (z.2.2,(z.1,z.2.1))) := by
  apply Match.cost_eq
  let X := (x.offset j).fmt
  refine Format.Match.trans ((emb_comm X (y.fmt * G)).match_equiv
    (u := fun (z : (y.fmt * G * X)) => Spit.contract j x (tested y G L) (z.2,z.1)) (fun _ => rfl)) ?_
  exact (emb_assoc ..).match_equiv (fun _ => rfl)

lemma fare_right_bill (hna : ¬c.arch) (j : ℝ) (x : Spit K A) {y y' : Spray K B A}
    (hd : y'.fmt.IsBox) {m} (hm : y.By y' m)
    (G : Format Arena2) (L : G → (B → K) →ₗ[K] K) :
    fare P j x (tested y G L) ≤ fare P j x (tested y' G L) + bill P y'.fmt y.fmt m := by
  have := c.full_of_nonarch hna
  rw [fare_tested, fare_tested, add_comm]
  apply cost_bill P hna hd m
  rintro z ⟨g,w⟩
  change (∑ a, x.val w () a * (tested y G L).val (z,g) () a) =
    ∑ z', m z z' * ∑ a, x.val w () a * (tested y' G L).val (z',g) () a
  simp_rw [tested_by hm, Finset.mul_sum, mul_left_comm _ (m _ _)]
  exact Finset.sum_comm

lemma probe_fare {I : Type*} (C : Canvas I K) (i : I) (j : ℝ)
    {D : Catalog Arena2} (r : Rack D) {A : Row I}
    (x : Stream K 1 A) (y : Stream K r.slot A)
    (G : Format Arena2) (L : G → (r → K) →ₗ[K] K) :
    C.probe i G L (Stream.pairTile r j x y) =
      fare (C.price i) j (x i) (tested (y i) G L) := by
  change ((Spray.field j (x i) (y i)) * G).cost (C.price i) _ = _
  apply Match.cost_eq
  apply (emb_assoc ..).match_equiv
  rintro ⟨⟨w,z⟩,g⟩
  change (∑ a, (x i).val w () a * L g (fun b => (y i).val z b a)) =
    L g (Spray.contract j (x i) (y i) (w,z))
  have e : Spray.contract j (x i) (y i) (w,z) =
      ∑ a, (x i).val w () a • fun b => (y i).val z b a := by
    ext b; simp [Spray.contract]
  rw [e]
  simp

lemma contract_post (j : ℝ) {D : Slot} (m : Matrix A D K)
    (x : Spit K A) (y : Spray K B D) :
    Spray.contract j x (y.post m) = Spray.contract j (x.post m.transpose) y := by
  funext i b
  simp only [Spray.contract,Spray.post,Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma contract_product (j : ℝ) {D E : Slot}
    (x : Spit K A) (x' : Spit K D) (y : Spray K B A) (y' : Spray K E D) :
    (Spray.field j (x.prod x') (y.kron y')).Match
      (Spray.field j x y * Spray.field j x' y')
      (Spray.contract j (x.prod x') (y.kron y'))
      (fun i b => Spray.contract j x y i.1 b.1 * Spray.contract j x' y' i.2 b.2) := by
  apply Match.of_equiv (Equiv.prodProdProdComm ..)
  · intro s i k
    refine and_and_and_comm.trans (and_congr (Iff.trans ?_ (offset_rel ..).symm) Iff.rfl)
    exact and_congr (offset_rel ..) (offset_rel ..)
  · exact fun _ => add_add_add_comm ..
  · intro i
    funext b
    rw [Spray.contract,Spray.contract,Spray.contract,Finset.sum_mul]
    erw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).trans
      (Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..)

lemma contract_wire (B : Slot) (j : ℝ) (x : Spit K A) :
    (Spray.field j x (.origin K B A)).Match
      (Spray.field j x (.origin K 1 A) * atom (0 : Arena2) B)
      (Spray.contract j x (.origin ..))
      (fun i b => Spit.contract j x (.origin ..) i.1 * if (i.2 : B) = b then 1 else 0) := by
  let e : x.fmt × (A × B) ≃ (x.fmt × (A × Unit)) × B := {
    toFun i := ((i.1,(i.2.1,())),i.2.2)
    invFun k := (k.1.1,(k.1.2.1,k.2))
    left_inv _ := rfl
    right_inv _ := rfl
  }
  apply Match.of_equiv e
  · intro s i k
    refine and_assoc.trans (and_congr Iff.rfl ?_)
    change ((s = 0 → (i.2.1,()) = (k.2.1,())) ∧ (s = 0 → i.2.2 = k.2.2)) ↔ (s = 0 → i.2 = k.2)
    erw [Prod.ext_iff (x := i.2)]
    simp [imp_and]
  · exact fun _ => add_zero _
  · rintro ⟨z,⟨a,d⟩⟩
    funext b
    rw [contract_ow]
    exact congrArg (· * _) (contract_right j x a z)

lemma fare_shared [c.Full] (j : ℝ) (A : Slot) :
    fare P j (.origin K 1 A) (.origin ..) =
      (shared {wall j,0} (by simp) A).cost P (fun _ => 1) := by
  rw [fare_left]
  symm
  apply Match.cost_eq
  refine Emb.match_of (e := fun a => (a,(a,()))) ⟨?_,?_⟩ ?_ ?_
  · intro s a b
    change ((s = wall j → (a : A) = b) ∧ (s = 0 → ((a : A),()) = ((b : A),()))) ↔ _
    rw [rel_shared]
    simp only [Finset.mem_insert,Finset.mem_singleton,or_imp,Prod.mk.injEq,and_true]
  · exact fun _ => zero_add _
  · exact fun _ => ite_eq_left rfl
  · rintro ⟨a,y⟩ h
    exact ⟨a,congrArg (Prod.mk a) (by_contra fun ne => h (ite_eq_right (Ne.symm ne)))⟩

end SprayRoom
end OAI.NumberTheory.BSD.C02
