module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Query
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Slow

/-!
# Baseline geometry complexity
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


namespace Deck

variable (D : Deck)

/-- Baseline through positive layers 1…limit (layers and prefix
depth are unrelated). -/
def limit := ⌊D.quota / D.σ⌋₊

/-- An extra-fine lattice for subdivision tests. -/
def fine := 100*(D.limit+1)

/-- All mesh nodes used at baseline are in this supply. -/
def stock := Node.rack D D.fine (Free.T + 2)

/-- Total mesh size upper bound (number of increments over leaves). -/
def work : ℝ := D.n * (D.stock.card : ℝ)

def chargeCap : ℝ := D.n * (2 * (D.fine : ℝ)+1)

lemma fine_pos : 0 < D.fine := by unfold fine; omega

lemma limit_le_fine : D.limit ≤ D.fine := by unfold fine; omega

lemma mesh_small : D.mesh D.fine ≤ D.mesh D.limit / 1000 := by
  have h : 1000 * (8 * (D.limit + 1 : ℝ) * (D.limit + 2 : ℝ)) ≤
      8 * (D.fine + 1 : ℝ) * (D.fine + 2 : ℝ) := by
    unfold fine
    push_cast
    nlinarith
  unfold mesh
  rw [div_div, mul_comm _ (1000:ℝ)]
  have := D.σ_pos
  gcongr

end Deck

namespace Slow

lemma quota : Slow Deck.quota := n.div (const (by norm_num))

lemma limit : Slow (fun D => D.limit) := (quota.div σ_inv).floor

lemma fine : Slow (fun D => D.fine) := by
  unfold Deck.fine
  push_cast
  exact (const (by norm_num)).mul (limit.add one)

lemma mesh_inv : Slow (fun D => (D.mesh D.fine)⁻¹) :=
  inv_div σ_inv (((const (by norm_num)).mul (fine.add one)).mul
    (fine.add (const (by norm_num))))

lemma stock : Slow (fun D => D.stock.card) := by
  have h : 0 ≤ Free.T + 2 := by linarith [Free.T_ge]
  exact ((fine.add one).mul (((const (by norm_num)).mul
    ((const h).div mesh_inv)).add (const (by norm_num)))).of_le
    (fun _ => Nat.cast_nonneg _) (fun D => Node.card_rack _ _ h)

lemma work : Slow Deck.work := n.mul stock

lemma chargeCap : Slow Deck.chargeCap := n.mul (((const (by norm_num)).mul fine).add one)

end Slow

variable {D : Deck} {A : Pack D} {J : Finset ℕ} {d : Dial D} {q : Query A J} {i : ℕ}

structure Node.Neutral (p : Node D) : Prop where
  layer : p.s ≤ D.limit
  pos : ∀ x ∈ p.hull, 0 ≤ x
  le : ∀ x ∈ p.hull, x ≤ Free.T + 1

namespace Node.Neutral

variable {p p' : Node D}

lemma lower (h : p.Neutral) (hle : p' ≤ p) : p'.Neutral :=
  ⟨(s_mono hle).trans h.layer,
   fun x hx => h.pos x (hull_mono hle hx),
   fun x hx => h.le x (hull_mono hle hx)⟩

lemma stock (h : p.Neutral) : p ∈ D.stock := by
  rw [Deck.stock, mem_rack, abs_of_nonneg (h.pos _ p.center_mem)]
  exact ⟨h.layer.trans D.limit_le_fine,by linarith [h.le _ p.center_mem]⟩

end Node.Neutral

def Query.Neutral (q : Query A J) : Prop :=
  ∀ i ∈ A.leaves J, (q i).Neutral

lemma Query.Neutral.lower {p : Query A J} (h : q.Neutral) (hle : p ≤ q) :
    p.Neutral :=
  fun i hi => (h i hi).lower (Vec.val_le hle i)

lemma Pack.leaves_card (A : Pack D) (hj : J ⊆ D.base) :
    ((A.leaves J).card : ℝ) ≤ D.n := by
  exact_mod_cast Finset.card_le_card ((A.leaves_sub _).trans hj)

lemma Query.Neutral.charge (h : q.Neutral) (hj : J ⊆ D.base) :
    (q.charge : ℝ) ≤ D.chargeCap := by
  calc
    _ ≤ ∑ _i ∈ A.leaves J, (2*(D.fine : ℝ)+1) := by
      rw [Query.charge, Nat.cast_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      exact_mod_cast (q i).charge_bounds.2.trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ((h i hi).layer.trans D.limit_le_fine)) 1)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (A.leaves_card hj) (by positivity)

structure Dial.Baseline (d : Dial D) : Prop where
  budget : d.budget = D.quota
  cap : ∀ i, d.cap i ≤ Free.T + 1

lemma Dial.Baseline.level (h : d.Baseline) : d.level = D.limit := by
  rw [Dial.level,h.budget]; rfl

lemma Dial.X.neutral (h : d.X q) (hb : d.Baseline) : q.Neutral :=
  fun i hi => ⟨(h.layer hi).trans_eq hb.level,
    fun x hx => (h.leaves i hi x hx).pos.le,
    fun x hx => (h.leaves i hi x hx).2.trans (hb.cap i)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
