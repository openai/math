module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol.Fee


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Patterns.Campaign
open scoped Classical
open BSD.P2 Protocol

variable {S : Type} [SemilatticeInf S] {v : S → ℝ}

structure Zone (S : Type) where
  gens : Finset S
  live : gens.Nonempty

def Zone.has (A : Zone S) (t : WithBot S) : Prop :=
  ∃ s ∈ A.gens, ↑s ≤ t

def Zone.base (A : Zone S) : S := A.gens.inf' A.live id

/-- Finite-reader form of the entropy inequality, with consistent
rates on nonempty finite sets. Empty-set rates may depend on the
ambient finite set. -/
structure Rule (v : S → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ v s
  rates (D : Finset S) : ∃ w, EntropyIneq w ∧
    ∀ A ⊆ D, ∀ h : A.Nonempty, w A = v (A.inf' h id)

structure Pocket (S : Type) where
  zone : Zone S
  X : Type
  [fin : Fintype X]
  p : Protocol.Dist X

attribute [instance] Pocket.fin

structure Bank (S : Type) where
  I : Type
  [fin : Fintype I]
  pocket : I → Pocket S

attribute [instance] Bank.fin

namespace Bank

variable (B C : Bank S)

abbrev Ω := ∀ i, (B.pocket i).X

def see (t : WithBot S) (x z : B.Ω) : Prop :=
  ∀ i, (B.pocket i).zone.has t → x i = z i

lemma see_bot (x z : B.Ω) : B.see ⊥ x z := by
  rintro i ⟨s,-,h⟩
  simp at h

def credit (v : S → ℝ) :=
  ∑ i, v (B.pocket i).zone.base * (B.pocket i).p.cost ⊥

def dist : Protocol.Dist B.Ω := Dist.pi fun i => (B.pocket i).p

@[instance_reducible]
def sum : Bank S where
  I := B.I ⊕ C.I
  pocket := Sum.elim B.pocket C.pocket

lemma credit_sum (v : S → ℝ) :
    (B.sum C).credit v = B.credit v + C.credit v := by
  change (∑ _ : B.I ⊕ C.I, _) = _
  rw [Fintype.sum_sum_type]
  rfl

omit [SemilatticeInf S]

def split : (B.sum C).Ω ≃ B.Ω × C.Ω :=
  Equiv.sumPiEquivProdPi _

abbrev left (x) := (B.split C x).1
abbrev right (x) := (B.split C x).2

lemma mass (x) :
    (B.sum C).dist.mass x = B.dist.mass (B.left C x) * C.dist.mass (B.right C x) := by
  change (∏ i : B.I ⊕ C.I, _) = _
  rw [Fintype.prod_sum_type]
  rfl

variable {B C}

def joint (H : Setoid B.Ω) (K : Setoid C.Ω) : Setoid (B.sum C).Ω :=
  H.comap (B.left C) ⊓ K.comap (B.right C)

lemma joint_bot : joint (B := B) (C := C) ⊥ ⊥ = ⊥ :=
  Setoid.ext fun _ _ =>
    ⟨fun h => (B.split C).injective (Prod.ext h.1 h.2), fun e =>
      (show _ = _ from e) ▸ (joint _ _).refl' _⟩

lemma joint_top : joint (B := B) (C := C) ⊤ ⊤ = ⊤ :=
  Setoid.ext fun _ _ => ⟨fun _ => trivial, fun _ => ⟨trivial,trivial⟩⟩

lemma avg_joint (f : B.Ω → ℝ) (g : C.Ω → ℝ) :
    (B.sum C).dist.avg (fun x => f (B.left C x) * g (B.right C x)) =
      B.dist.avg f * C.dist.avg g := by
  unfold Dist.avg
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (B.split C) _ _ fun x => ?_
  rw [mass]
  exact mul_mul_mul_comm ..

lemma pr_joint (H : Setoid B.Ω) (K : Setoid C.Ω) (x) :
    (B.sum C).dist.pr (fun z => joint H K z x) =
      B.dist.pr (fun z => H z (B.left C x)) * C.dist.pr (fun z => K z (B.right C x)) := by
  unfold Dist.pr Protocol.event
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (B.split C) _ _ fun z => ?_
  change (@ite ℝ (H (B.left C z) _ ∧ K (B.right C z) _) (Classical.propDecidable _) _ _) =
    (@ite ℝ (H (B.left C z) _) _ _ _) * (@ite ℝ (K (B.right C z) _) _ _ _)
  rw [mass]
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, ← ite_and]
  split_ifs with h k k
  · rfl
  · exact (k h.symm).elim
  · exact (h k.symm).elim
  · rfl

lemma cost_joint (H : Setoid B.Ω) (K : Setoid C.Ω) :
    (B.sum C).dist.cost (joint H K) = B.dist.cost H + C.dist.cost K := by
  let f (x) := -Real.log (B.dist.pr fun z => H z x)
  let g (x) := -Real.log (C.dist.pr fun z => K z x)
  have lp : (B.sum C).dist.avg (fun x => f (B.left C x)) = B.dist.cost H := by
    simpa only [Dist.avg_const,mul_one] using! avg_joint f (fun _ : C.Ω => 1)
  have rp : (B.sum C).dist.avg (fun x => g (B.right C x)) = C.dist.cost K := by
    simpa only [Dist.avg_const,one_mul] using! avg_joint (fun _ : B.Ω => 1) g
  rw [← lp,← rp]
  unfold Dist.cost Dist.avg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [f,g]
  rw [pr_joint H K x, Real.log_mul (B.dist.pr_class_pos ..).ne' (C.dist.pr_class_pos ..).ne', neg_add,
    mul_add]

lemma update_left (H : Setoid B.Ω) (K : Setoid C.Ω) (y : Setoid B.Ω) :
    joint H K ⊓ y.comap (B.left C) = joint (H ⊓ y) K :=
  Setoid.ext fun _ _ =>
    ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩, fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

lemma update_right (H : Setoid B.Ω) (K : Setoid C.Ω) (y : Setoid C.Ω) :
    joint H K ⊓ y.comap (B.right C) = joint H (K ⊓ y) :=
  Setoid.ext fun _ _ =>
    ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩, fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩

lemma fee_left (H : Setoid B.Ω) (K : Setoid C.Ω) (y : Setoid B.Ω) :
    (B.sum C).dist.fee (joint H K) (y.comap (B.left C)) = B.dist.fee H y := by
  rw [Dist.fee, Dist.fee, update_left, cost_joint, cost_joint]
  abel

lemma fee_right (H : Setoid B.Ω) (K : Setoid C.Ω) (y : Setoid C.Ω) :
    (B.sum C).dist.fee (joint H K) (y.comap (B.right C)) = C.dist.fee K y := by
  rw [Dist.fee, Dist.fee, update_right, cost_joint, cost_joint]
  abel

end Bank

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Patterns.Campaign
