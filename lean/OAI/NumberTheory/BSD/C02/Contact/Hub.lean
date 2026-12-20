module
public import OAI.NumberTheory.BSD.C02.Contact.Routes

/-!
# Hub estimates

Places above arbitrary transverse points.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Contact

open HeckeWeil Prism T
open scoped Classical

open Real Filter Topology

lemma hub_dist_lim (a : Spot) :
    Tendsto (fun J => dist (hub J) (cloud 1 a) - J) atTop (𝓝 0) := by
  simpa [width_pair, width_singleton] using width_hub 1 (Finset.singleton_nonempty a)

lemma above_cost (a : Spot) (J : ℝ) :
    Tendsto (fun K => dist (hub J + cloud 1 a) (hub K) - K) atTop (𝓝 (-J)) := by
  rw [← zero_sub]
  refine (((hub_dist_lim a).comp
    (tendsto_atTop_add_const_right _ (-J) tendsto_id)).sub_const J).congr ?_
  intro K
  simp only [Function.comp_apply, id_eq]
  rw [show hub (K + -J) = hub K - hub J by simp [hub, ← WithLp.toLp_sub, ← sub_eq_add_neg],
    dist_eq_norm, sub_sub (hub K), ← dist_eq_norm, dist_comm]
  ring

lemma cloud_norm (a : Spot) : ‖cloud 1 a‖ = ‖a‖ := by simp [cloud]

lemma cloud_zero : cloud 1 0 = 0 := by simp [cloud]

lemma above_dist (a b : Spot) (J : ℝ) :
    dist (hub J + cloud 1 a) (cloud 1 b) = √(J^2 + dist a b ^ 2) := by
  rw [WithLp.prod_dist_eq_of_L2]
  simp [hub, cloud]

variable {P : Price Site cold} {A : Slot}

/-- Post a packet at a row place. -/
@[reducible] def post (F : Packet ℚ A) (a : Site) (w : A → ℝ := 0) : Feat ℚ :=
  (Feature.atom a w LinearMap.proj : Feat ((A → ℚ) →ₗ[ℚ] ℚ)).onF F

lemma sale_post {F : Packet ℚ A} (h : F.Stock cold) (J w) :
    sale P (post F (hub J) w) = F.fee P J w :=
  Feature.run_fee h J w

def size (A : Slot) : ℝ := Fintype.card A

lemma size_pos (A : Slot) : 0 < size A := by unfold size; positivity

lemma size_ge (A : Slot) : 1 ≤ size A := by
  unfold size
  exact_mod_cast Fintype.card_pos (α := A)

lemma log_nonneg_size (A : Slot) : 0 ≤ log (size A) := log_nonneg (size_ge A)

lemma size_sum (A B : Slot) : size (A + B) = size A + size B := by simp [size]

lemma size_mul (A B : Slot) : size (A * B) = size A * size B := by simp [size]

lemma raw_limit {F : Packet ℚ A} (h : F.Stock cold) :
    Tendsto (fun J => F.fee P J 0 - J * log (size A)) atTop (𝓝 (F.book P (fair A))) := by
  refine (Feature.book_limit h .fair).congr ?_
  intro J
  rw [sub_eq_add_neg, ← Feature.fee_const h]
  simp [Feature.normFee, fair, size, Nat.card_eq_fintype_card]

lemma book_le {F : Packet ℚ A} (h : F.Stock cold) (J : ℝ) (a : Spot) {r : ℝ}
    (hr : sale P (post F (hub J + cloud 1 a)) ≤ (r + J * log (size A) : ℝ)) :
    F.book P (fair A) ≤ r := by
  let x := hub J + cloud 1 a
  have hu : Tendsto (fun K => r + (J + (dist x (hub K) - K)) * log (size A))
      atTop (𝓝 r) := by
    simpa using (((above_cost a J).const_add J).mul_const (log (size A))).const_add r
  refine le_of_tendsto_of_tendsto' (raw_limit h) hu fun K => ?_
  have H : F.fee P K 0 ≤ (r + J * log (size A)) + dist x (hub K) * log (size A) := by
    rw [← EReal.coe_le_coe_iff, ← sale_post h, EReal.coe_add]
    apply le_trans _ (add_le_add hr le_rfl)
    exact relay_sale x _ (I := A) (Equiv.refl _) Prod.fst (fun _ _ h => h.1 rfl)
      (fun _ _ _ h k => ⟨k,h.2⟩) (fun _ => rfl) (fun _ => rfl)
  exact sub_le_iff_le_add.mpr (H.trans_eq (by ring))

structure Shows (F : Packet ℚ A) (g : Gen ℚ A) where
  e : F.X ≃ g.X
  rel (a i j) : F.v.rel a i j ↔ (g.view.map (cloud 1)).rel a (e i) (e j)
  s (i) : F.s i = g.s (e i)
  val (i k) : F.val i k = g.T k (e i)

namespace Shows
variable {F : Packet ℚ A} {g : Gen ℚ A}

lemma hub_eq (w : Shows F g) (h : F.Stock cold) (J : ℝ) :
    P.hubPrice 1 g J = F.fee P J 0 := by
  let H : Feat ℚ := {
    X := A × g.X
    v := g.place 1 (hub J)
    sep := fun _ _ e => Prod.ext ((e _).1 rfl) (g.sep (fun a => (e _).2 a rfl))
    s := g.s ∘ Prod.snd
    hs := (g.hs.map _).comap Prod.snd (fun _ _ _ e => e.2)
    val := g.tensor }
  have hh : sale P (post F (hub J)) = sale P H := by
    refine sale_match id (Equiv.prodCongr (Equiv.refl _) w.e)
      ⟨fun a i j => and_congr Iff.rfl (w.rel ..), fun _ _ => ⟨_,rfl⟩,
      fun i _ => (Equiv.surjective _ i), fun _ => w.val .., ?_⟩
    exact fun i _ => (zero_add (F.s i.2)).trans (w.s _)
  have : Finite H.X := inferInstanceAs (Finite (A × g.X))
  rw [sale_post h, sale_finite] at hh
  change H.score P = _
  revert hh
  cases H.score P
  · simp
  · simp [eq_comm]

lemma vol_eq (w : Shows F g) (h : F.Stock cold) :
    P.vol 1 g = F.book P (fair A) := by
  have hc : cold.c = 0 := ite_eq_right id
  simp [Price.vol, show Nonempty A from inferInstance, w.hub_eq h, hc, Nat.card_eq_fintype_card]
  exact (raw_limit h).limUnder_eq

end Shows

end OAI.NumberTheory.BSD.C02.Contact
