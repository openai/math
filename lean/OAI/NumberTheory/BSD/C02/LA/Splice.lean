module
public import OAI.NumberTheory.BSD.C02.LA.Note

/-!
# Rearranging tensor slots

Strong matching, with actual equivalence of slots.
We use this instead of equalities for coherence.
-/

set_option autoImplicit false
@[expose] public noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.BSD.C02.Silk

variable {S T A B C K : Type}
variable {I : Type} [Fintype I] [DecidableEq I] {L : I → Type}

/-- The same tensor up to relabeling slots. -/
def Splice (x y : Silk S A) : Prop :=
  ∃ e : x.slot ≃ y.slot, x.loc.Local y.loc e ∧
    (∀ i, x.val i = y.val (e i)) ∧
    (∀ i, x.w i = y.w (e i))

namespace Splice

section
variable {x y z : Silk S A}

lemma refl (x : Silk S A) : x.Splice x :=
  ⟨.refl _, fun _ _ _ h => h, fun _ => rfl, fun _ => rfl⟩

lemma of_eq (h : x = y) : x.Splice y := h ▸ refl _

lemma symm (h : x.Splice y) : y.Splice x := by
  obtain ⟨e,he,hv,hw⟩ := h
  exact ⟨e.symm, he.symm, fun i => by rw [hv, e.apply_symm_apply],
    fun i => by rw [hw, e.apply_symm_apply]⟩

lemma trans (h : x.Splice y) (k : y.Splice z) : x.Splice z := by
  obtain ⟨e,he,hv,hw⟩ := h
  obtain ⟨f,kf,kv,kw⟩ := k
  exact ⟨e.trans f, kf.comp he, fun i => (hv i).trans (kv _), fun i => (hw i).trans (kw _)⟩

lemma map (h : x.Splice y) (f : A → B) : (x.map f).Splice (y.map f) :=
  let ⟨e,he,hv,hw⟩ := h
  ⟨e, he, fun i => congrArg _ (hv i), hw⟩

lemma join {a b : Silk S B} (h : x.Splice y) (k : a.Splice b) (f : A → B → C) :
    (x.join a f).Splice (y.join b f) :=
  let ⟨e,he,hv,hw⟩ := h
  let ⟨g,kg,kv,kw⟩ := k
  ⟨e.prodCongr g, fun s _ _ h => ⟨he s h.1, kg s h.2⟩,
    fun i => congrArg₂ _ (hv i.1) (kv i.2), fun i => congrArg₂ _ (hw i.1) (kw i.2)⟩

lemma send (h : x.Splice y) (f : S → T) : (x.send f).Splice (y.send f) :=
  let ⟨e,he,hv,hw⟩ := h
  ⟨e, he.map _, hv, hw⟩

lemma scale (h : x.Splice y) (r : ℝ) : (x.scale r).Splice (y.scale r) :=
  let ⟨e,he,hv,hw⟩ := h
  ⟨e, he, hv, fun i => congrArg _ (hw i)⟩

lemma dilate [SMul ℝ S] (h : x.Splice y) (r : ℝ) : (x.dilate r).Splice (y.dilate r) :=
  (h.send _).scale _

lemma prod [Mul A] {a b : Silk S A} (h : x.Splice y) (k : a.Splice b) :
    (x.prod a).Splice (y.prod b) :=
  h.join k _

lemma bonus (h : x.Splice y) (r : ℝ) : (x.bonus r).Splice (y.bonus r) :=
  let ⟨e,he,hv,hw⟩ := h
  ⟨e, he, hv, fun i => congrArg (· + r) (hw i)⟩

end

lemma pi [CommMonoid A] {x y : I → Silk S A} (h : ∀ i, (x i).Splice (y i)) :
    (pi x).Splice (pi y) := by
  choose e he hv hw using h
  exact ⟨Equiv.piCongrRight e, fun s _ _ h i => he i s (h i),
    fun _ => Finset.prod_congr rfl (fun i _ => hv i _),
    fun _ => Finset.sum_congr rfl (fun i _ => hw i _)⟩

lemma reindex {x y : Silk S (A → K)} (h : x.Splice y) (e : A ≃ B) :
    (x.reindex e).Splice (y.reindex e) :=
  h.map _

lemma kron [Mul K] {x y : Silk S (A → K)} {a b : Silk S (B → K)}
    (h : x.Splice y) (k : a.Splice b) :
    (x.kron a).Splice (y.kron b) :=
  h.join k _

lemma kronPi [CommMonoid K] {x y : ∀ i, Silk S (L i → K)} (h : ∀ i, (x i).Splice (y i)) :
    (kronPi x).Splice (kronPi y) :=
  pi (fun i => (h i).map _)

lemma cross [Mul K] [AddCommMonoid K] [Fintype A] {x y a b : Silk Arena2 (A → K)}
    (h : x.Splice y) (k : a.Splice b) (H : ℝ) :
    (cross H x a).Splice (cross H y b) :=
  (h.send _).join k _

end Splice

lemma offset_kron [Mul K] (x : Silk Arena2 (A → K)) (y : Silk Arena2 (B → K)) (H : ℝ) :
    offset H (x.kron y) = (offset H x).kron (offset H y) :=
  send_join ..

lemma offset_kronPi [CommMonoid K] (x : ∀ i, Silk Arena2 (L i → K)) (H : ℝ) :
    offset H (kronPi x) = kronPi (fun i => offset H (x i)) :=
  send_pi ..

lemma splice_cross_kron [CommSemiring K] [Fintype A] [Fintype B] (H : ℝ)
    (x y : Silk Arena2 (A → K)) (a b : Silk Arena2 (B → K)) :
    (cross H (x.kron a) (y.kron b)).Splice ((cross H x y).prod (cross H a b)) := by
  unfold cross
  rw [offset_kron]
  generalize offset H x = x'
  generalize offset H a = a'
  refine ⟨.prodProdProdComm ..,
    fun _ _ _ h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩, ?_, fun _ => add_add_add_comm ..⟩
  rintro ⟨⟨i,j⟩,k,m⟩
  change (∑ r : A × B, x'.val i r.1 * a'.val j r.2 * (y.val k r.1 * b.val m r.2)) =
    (∑ r, x'.val i r * y.val k r) * ∑ r, a'.val j r * b.val m r
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

lemma splice_cross_kronPi [CommSemiring K] [∀ i, Fintype (L i)] (H : ℝ)
    (x y : ∀ i, Silk Arena2 (L i → K)) :
    (cross H (kronPi x) (kronPi y)).Splice (pi fun i => cross H (x i) (y i)) := by
  unfold cross
  rw [offset_kronPi]
  let z := fun i => offset H (x i)
  refine ⟨(Equiv.arrowProdEquivProdArrow I _ _).symm,
    fun _ _ _ h i => ⟨h.1 i, h.2 i⟩, ?_, fun _ => (Finset.sum_add_distrib).symm⟩
  rintro ⟨j, k⟩
  change (∑ r, (kronPi z).val j r * (kronPi y).val k r) =
    ∏ i, ∑ a, (z i).val (j i) a * (y i).val (k i) a
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [val_kronPi z j r, val_kronPi y k r, Finset.prod_mul_distrib]

lemma cross_reindex [Mul K] [AddCommMonoid K] [Fintype A] [Fintype B] (H : ℝ)
    (x y : Silk Arena2 (A → K)) (e : A ≃ B) :
    cross H (x.reindex e) (y.reindex e) = cross H x y :=
  same rfl rfl (funext fun i =>
    e.symm.sum_comp (fun a => x.val i.1 a * y.val i.2 a))

section

lemma reindex_refl (x : Silk S (A → K)) :
    x.reindex (.refl _) = x := rfl

lemma reindex_reindex (x : Silk S (A → K)) (e : A ≃ B) (f : B ≃ C) :
    (x.reindex e).reindex f = x.reindex (e.trans f) := rfl

lemma reindex_dilate [SMul ℝ S] (x : Silk S (A → K)) (e : A ≃ B) (r : ℝ) :
    (x.reindex e).dilate r = (x.dilate r).reindex e := rfl

variable [CommMonoid K] {R : I → Type}

lemma kronPi_reindex (x : ∀ i, Silk S (L i → K)) (e : ∀ i, L i ≃ R i) :
    kronPi (fun i => (x i).reindex (e i)) = (kronPi x).reindex (Equiv.piCongrRight e) := by
  refine same rfl rfl ?_
  funext j a
  exact (val_kronPi (fun i => (x i).reindex (e i)) j a).trans
    (val_kronPi x j (fun i => (e i).symm (a i))).symm

lemma splice_kronPi_kron (x : ∀ i, Silk S (L i → K)) (y : ∀ i, Silk S (R i → K)) :
    (kronPi fun i => (x i).kron (y i)).Splice
      (((kronPi x).kron (kronPi y)).reindex (Equiv.arrowProdEquivProdArrow I L R).symm) := by
  refine ⟨Equiv.arrowProdEquivProdArrow I _ _,
    fun _ _ _ h => ⟨fun i => (h i).1, fun i => (h i).2⟩, ?_, fun _ => Finset.sum_add_distrib⟩
  intro j
  funext a
  change _ = (kronPi x).val (fun i => (j i).1) (fun i => (a i).1) *
    (kronPi y).val (fun i => (j i).2) (fun i => (a i).2)
  rw [val_kronPi, val_kronPi, val_kronPi]
  exact Finset.prod_mul_distrib

end

section
variable (K) [CommMonoidWithZero K] (U V : Slot) (U' : I → Slot)

lemma splice_record_kron (s : S) :
    ((record K U s).kron (record K V s)).Splice (record K (U * V) s) := by
  refine ⟨Equiv.refl _, fun _ _ _ h e => Prod.ext (h.1 e) (h.2 e),
    ?_, fun _ => zero_add _⟩
  rintro ⟨i,j⟩
  funext ⟨a,b⟩
  change (if i = a then 1 else 0) * (if j = b then 1 else 0) =
    (@ite K ((i,j) = (a,b)) (Classical.propDecidable _) 1 0)
  by_cases hi : i = a <;> simp [hi]

lemma splice_record_kronPi (s : S) :
    (kronPi fun i => record K (U' i) s).Splice (record K (.of (∀ i, U' i)) s) := by
  refine ⟨Equiv.refl _, fun _ _ _ h e => funext fun i => h i e,
    ?_, fun _ => Finset.sum_const_zero⟩
  intro j
  funext a
  rw [val_kronPi]
  change (∏ i, if j i = a i then 1 else 0) = (@ite K (j = a) (Classical.propDecidable _) 1 0)
  simp [Fintype.prod_ite_zero, funext_iff]

lemma splice_record_reindex (s : S) (e : U ≃ V) :
    ((record K U s).reindex e).Splice (record K V s) := by
  refine ⟨e, fun _ _ _ h k => congrArg _ (h k), ?_, fun _ => rfl⟩
  intro i
  funext a
  change (if i = e.symm a then 1 else 0) = (if e i = a then (1:K) else 0)
  simp only [← e.eq_symm_apply]

lemma splice_staff_reindex (h : ℝ) (e : U ≃ V) :
    ((staff K U h).reindex e).Splice (staff K V h) := by
  unfold staff
  rw [Nat.card_congr e]
  exact ((splice_record_reindex K U V _ e).prod (splice_record_reindex K U V _ e)).bonus _

section
variable {K}

lemma splice_kron_prod (x y : Silk S (A → K)) (a b : Silk S (B → K)) :
    ((x.prod y).kron (a.prod b)).Splice ((x.kron a).prod (y.kron b)) :=
  ⟨.prodProdProdComm ..,
    fun _ _ _ h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩,
    fun _ => funext fun _ => mul_mul_mul_comm ..,
    fun _ => add_add_add_comm ..⟩

lemma kron_bonus (x : Silk S (A → K)) (a : Silk S (B → K)) (r t : ℝ) :
    (x.bonus r).kron (a.bonus t) = (x.kron a).bonus (r+t) :=
  same rfl (funext fun _ => add_add_add_comm ..) rfl

end

lemma splice_staff_kron (h : ℝ) :
    ((staff K U h).kron (staff K V h)).Splice (staff K (U * V) h) := by
  unfold staff
  have hd (R : Slot) : (Nat.card R : ℝ) ≠ 0 := by rw [Nat.card_eq_fintype_card]; positivity
  rw [kron_bonus, show Nat.card ↥(U*V) = _ from Nat.card_prod _ _,
    Nat.cast_mul, Real.log_mul (hd U) (hd V), add_mul, neg_add, add_div]
  exact ((splice_kron_prod ..).trans
    ((splice_record_kron ..).prod (splice_record_kron ..))).bonus _

end

end OAI.NumberTheory.BSD.C02.Silk
