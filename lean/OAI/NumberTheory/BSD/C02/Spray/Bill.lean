module
public import OAI.NumberTheory.BSD.C02.Shear.FmtPrice
public import OAI.NumberTheory.BSD.C02.Spray.Weather

/-!
Cost of ordinary matrices as tensors. Nonarchimedean tariff.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

open scoped Classical SprayWeather Kronecker
open HeckeWeil.T

namespace Format

variable {S K : Type} [Field K]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {c : Tariff K} (P : Price S c)
variable {F G H : Format S}

theorem cost_add_bound (na : ¬ c.arch) {s : Finset S} (ne : s.Nonempty)
    (supp : F.supp ⊆ ↑s) {x y : F → K} {b : WithBot ℝ}
    (hx : F.cost P x ≤ b) (hy : F.cost P y ≤ b) :
    F.cost P (x+y) ≤ b + ↑(width s * Real.log 2) := by
  have := c.full_of_nonarch na
  let t : Bool → F → K := fun k => if k then x else y
  have h := P.score_sum_le F.sep F.valid ne supp t
  have e : c.c = 0 := c.c_nonarch na
  rw [e, add_zero, mul_zero, zero_mul, WithBot.coe_zero, add_zero] at h
  rw [show x+y = ∑ k, t k by simp [t]]
  have bnd : ∀ k, F.cost P (t k) ≤ b := by
    rintro (_|_)
    · exact hy
    · exact hx
  exact h.trans (by simpa [cost] using ExtendedRiemannHypothesis.soft_le_add_log_card (width_nonneg s) bnd)

def bill (F G : Format S) (m : Matrix G F K) : WithBot ℝ :=
  (G * F.dual).cost P (fun i => m i.1 i.2)

theorem bill_local (na : ¬ c.arch) (hf : F.IsBox) (hg : G.IsBox)
    {m : Matrix G F K} {b} (hl : F.IsLocal G m) (hb : F.Bounds G c.scalar m b) :
    bill P F G m ≤ ↑b :=
  cost_le_matrix P hf hg na hl hb

theorem bill_add (na : ¬ c.arch) {s : Finset S} (ne : s.Nonempty)
    (sf : F.supp ⊆ ↑s) (sg : G.supp ⊆ ↑s) {m n : Matrix G F K} {b : WithBot ℝ}
    (hx : bill P F G m ≤ b) (hy : bill P F G n ≤ b) :
    bill P F G (m+n) ≤ b + ↑(width s * Real.log 2) :=
  cost_add_bound P na ne (by rw [supp_mul]; exact Set.union_subset sg sf) hx hy

/-- Consuming an ordinary box and its dual by contraction. -/
theorem cost_eval (na : ¬ c.arch) (hf : F.IsBox)
    (t : (F.dual*F*G) → K) (u : G → K) (hu : ∀ i, u i = ∑ a : F, t ((a,a),i)) :
    G.cost P u ≤ (F.dual*F*G).cost P t := by
  have := c.full_of_nonarch na
  let m : Matrix (1 : Format S) (F.dual*F) K :=
    Matrix.of (fun _ p => if (p.1 : F) = p.2 then 1 else 0)
  have loc : (F.dual*F).IsLocal 1 m := by
    exact ExtendedRiemannHypothesis.View.pure_eq (V := (1 * (F.dual * F)).view) (W := F.view)
      (f := fun p => p.2.1) (g := fun p => p.2.2) F.sep
      (fun _ _ _ h => h.2.1) (fun _ _ _ h => h.2.2)
  have bnd : (F.dual*F).Bounds 1 c.scalar m 0 := by
    rintro _ ⟨a,b⟩
    change c.scalar (if (a : F) = b then 1 else 0) ≤ _
    split
    · subst b; simp
    · simp
  calc
    _ = (1 * G).cost P (fun i => u i.2) :=
      ((G.emb_oneMul.match_equiv (fun _ => rfl)).cost_eq P).symm
    _ ≤ (F.dual*F*G).cost P t + ↑(0:ℝ) := by
      apply cost_op P (IsBox.mul (isBox_dual.mpr hf) hf) isBox_one na loc bnd
      intro _ i
      rw [hu, sum_mul_slot]
      simp [m]
      rfl
    _ = _ := by simp

/-- A matrix acts across a box in an arbitrary context, charging its bill. -/
theorem cost_bill (na : ¬ c.arch) (hf : F.IsBox) (m : Matrix G F K)
    (t : (F*H) → K) (u : (G*H) → K)
    (hu : ∀ y i, u (y,i) = ∑ a, m y a * t (a,i)) :
    (G*H).cost P u ≤ bill P F G m + (F*H).cost P t := by
  have := c.full_of_nonarch na
  let n : (F.dual*G) → K := fun i => m i.2 i.1
  have b : (F.dual*G).cost P n = bill P F G m := by
    unfold bill
    apply Match.cost_eq
    exact (F.dual.emb_comm G).match_equiv (fun _ => rfl)
  let z : (F.dual*F*(G*H)) → K := fun i => m i.2.1 i.1.1 * t (i.1.2,i.2.2)
  rw [← b, ← cost_mul]
  apply (cost_eval P na hf z u (fun i => hu i.1 i.2)).trans_eq
  apply Match.cost_eq
  exact (emb_cross F.dual F G H).match_equiv (fun _ => rfl)

theorem bill_mul (na : ¬ c.arch) (hg : G.IsBox) (m : Matrix H G K) (n : Matrix G F K) :
    bill P F H (m*n) ≤ bill P G H m + bill P F G n :=
  cost_bill P na hg m _ _ (fun _ _ => rfl)

theorem bill_kron [c.Full] {F' G' : Format S}
    (m : Matrix G F K) (n : Matrix G' F' K) :
    bill P (F*F') (G*G') (m ⊗ₖ n) = bill P F G m + bill P F' G' n := by
  unfold bill
  rw [← cost_mul]
  apply Match.cost_eq
  refine .of_equiv (Equiv.prodProdProdComm ..) (fun _ _ _ => and_and_and_comm) ?_
    (fun _ => rfl)
  rintro ⟨⟨x,y⟩,⟨a,b⟩⟩
  change G.score x + -F.score a + (G'.score y + -F'.score b) =
    G.score x + G'.score y + -(F.score a + F'.score b)
  abel

theorem bill_translate (na : ¬ c.arch) (s : S) (m : Matrix G F K) :
    bill P (F.map (·+s)) (G.map (·+s)) m = bill P F G m := by
  have := c.full_of_nonarch na
  let H := G*F.dual
  refine Eq.trans ?_ (P.score_transl na H.sep H.valid (fun i => m i.1 i.2) s)
  change _ = (H.map (·+s)).cost P _
  unfold bill
  apply Match.cost_eq
  refine .of_equiv (Equiv.refl _) ?_ (fun _ => rfl) (fun _ => rfl)
  intro a i j
  exact ⟨fun h => ⟨fun _ e => (h _ e).1, fun _ e => (h _ e).2⟩,
    fun h _ e => ⟨h.1 _ e, h.2 _ e⟩⟩

end Format
end OAI.NumberTheory.BSD.C02
