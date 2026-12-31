module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Probe
public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Packing
import Mathlib.Tactic.Linarith

/-!
# Split and pack join probe costs
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join.Probe

open Finset Function

variable {H L : Type} [Fintype H] [Lattice L] [BoundedOrder L] [Ranked L]

public theorem split {x y z : Probe H L} {a b : L}
    (d : Disjoint a b) (xa : ∀ i j, x i j ≤ a)
    (yb : ∀ i j, y i j ≤ b) (eq : ∀ i j, x i j ⊔ y i j = z i j)
    (h0 : rk (⊥ : L) = 0) :
    x.cost + y.cost = z.cost := by
  have add {c f} (hc : c ≤ a) (hf : f ≤ b) :
      rk (c ⊔ f) = rk c + rk f := by
    rw [← rk_sup_add_rk_inf, (d.mono hc hf).eq_bot, h0, add_zero]
  let r (p : L × L) (w : L) := p.1 ≤ a ∧ p.2 ≤ b ∧ p.1 ⊔ p.2 = w
  have sup : ∀ {p q u v}, r p u → r q v → r (p ⊔ q) (u ⊔ v) := by
    rintro _ _ _ _ ⟨pc,pf,rfl⟩ ⟨qc,qf,rfl⟩
    exact ⟨sup_le pc qc, sup_le pf qf, sup_sup_sup_comm ..⟩
  have inf : ∀ {p q u v}, r p u → r q v → r (p ⊓ q) (u ⊓ v) := by
    rintro ⟨j,k⟩ ⟨l,m⟩ _ _ ⟨pc,pf,rfl⟩ ⟨qc,qf,rfl⟩
    change j ≤ a at pc
    change k ≤ b at pf
    change l ≤ a at qc
    change m ≤ b at qf
    have e : j ⊓ l ≤ a := inf_le_of_left_le pc
    have f : k ⊓ m ≤ b := inf_le_of_left_le pf
    refine ⟨e, f, eq_of_le_of_rk_ge
      (le_inf (sup_le_sup inf_le_left inf_le_left)
        (sup_le_sup inf_le_right inf_le_right)) ?_⟩
    change rk ((j ⊔ k) ⊓ (l ⊔ m)) ≤ rk (j ⊓ l ⊔ k ⊓ m)
    rw [add e f]
    have h := rk_sup_add_rk_inf (j ⊔ k) (l ⊔ m)
    rw [sup_sup_sup_comm, add (sup_le pc qc) (sup_le pf qf), add pc pf, add qc qf] at h
    linarith only [h, rk_sup_add_rk_inf j l, rk_sup_add_rk_inf k m]
  let w : Probe H (L × L) := fun i j => (x i j, y i j)
  obtain ⟨h,g⟩ := rel (w:=w) (z:=z) r sup inf (fun i j => ⟨xa i j,yb i j,eq i j⟩)
  have ad {p u} (hp : r p u) : rk p.1 + rk p.2 = rk u := by
    rw [← add hp.1 hp.2.1, hp.2.2]
  have xa := (through (w:=w) (z:=x) Prod.fst (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl))
  have yb := (through (w:=w) (z:=y) Prod.snd (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl))
  unfold cost gap
  rw [← xa.1, ← xa.2, ← yb.1, ← yb.2, ← ad h, ← ad (inf h g)]
  exact sub_add_sub_comm ..

private theorem packed1
    {N : ℕ} (w : ℝ × ℝ → Probe H L)
    (le : ∀ {p}, Fits N p → ∀ j k, w p j k ≤ w p .root .root)
    (inf : ∀ {p q}, Fits N p → Fits N q → ∀ j k,
      w p j k ⊓ w q j k = w (p ⊓ q) j k)
    (f : Node H → Node H → ℝ)
    (eq : ∀ {p}, Fits N p → ∀ j k, rk (w p j k) = f j k * padding p)
    (h0 : rk (⊥ : L) = 0) :
    Packed N (fun p => (w p).cost) := by
  have mono {p q} (hp : Fits N p) (hq : Fits N q) (pq : p ≤ q) (j k) :
      w p j k ≤ w q j k := by
    rw [← inf_eq_left, inf hp hq, inf_eq_left.mpr pq]
  have dead {p} (hp : Fits N p) (ne : p.1 ≤ -p.2) (j k) : w p j k = ⊥ := by
    symm
    apply eq_of_le_of_rk_ge bot_le
    rw [eq hp, h0, padding, max_eq_right (by linarith), mul_zero]
  refine ⟨fun _ => cost_nonneg _, ?_, ?_⟩
  · intro p hp ne
    rw [cost, gap_eq_zero, corners, dead hp ne, dead hp ne, sup_idem]
    exact bot_le
  intro a b c ha ab bc hc
  have fits {s t : ℝ} (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ span N) : Fits N (t,-s) := by
    simp only [Fits, neg_neg]
    exact ⟨⟨hs.trans st,ht⟩,hs,st.trans ht⟩
  have hx := fits ha ab (bc.trans hc)
  have hy := fits (ha.trans ab) bc hc
  have hz : Fits N (c,-a) := ⟨hy.1,hx.2⟩
  have d (j k) : w (b,-a) j k ⊓ w (c,-b) j k = ⊥ := by
    rw [inf hx hy]
    refine dead (hx.inf hy) ?_ ..
    change b ⊓ c ≤ -(-a ⊓ -b)
    exact inf_le_of_left_le (le_neg.mpr inf_le_right)
  refine split (disjoint_iff.mpr (d .root .root)) (le hx) (le hy) ?_ h0
  intro j k
  apply eq_of_le_of_rk_ge
  · exact sup_le (mono hx hz ⟨bc, le_rfl⟩ _ _)
      (mono hy hz ⟨le_rfl, neg_le_neg ab⟩ _ _)
  · have h := rk_sup_add_rk_inf (w (b,-a) j k) (w (c,-b) j k)
    rw [d, h0, add_zero, eq hx, eq hy] at h
    rw [h, eq hz, ← mul_add]
    apply le_of_eq
    congr 1
    dsimp [padding]
    rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith

public theorem tiled {μ : Type} [Fintype μ] [DecidableEq μ] {N : ℕ}
    (w : (μ → ℝ × ℝ) → Probe H L)
    (le : ∀ {p}, Inside N p → ∀ j k, w p j k ≤ w p .root .root)
    (inf : ∀ {p q}, Inside N p → Inside N q → ∀ j k,
      w p j k ⊓ w q j k = w (p ⊓ q) j k)
    (f : Node H → Node H → ℝ)
    (eq : ∀ {p}, Inside N p → ∀ j k,
      rk (w p j k) = f j k * ∏ i, padding (p i))
    (h0 : rk (⊥ : L) = 0) :
    Tiled N (fun p => (w p).cost) := by
  intro J hj i
  have h {x} (hx : Fits N x) : Inside N (update J i x) := by
    intro t
    by_cases ht : t = i
    · simpa [ht]
    · simpa [ht] using hj t
  refine packed1 (fun x => w (update J i x))
    (fun hx => le (h hx)) ?_ (fun j k => f j k * ∏ t ∈ univ.erase i, padding (J t)) ?_ h0
  · intro x y hx hy j k
    have upd : update J i x ⊓ update J i y = update J i (x ⊓ y) := by
      funext t
      by_cases ht : t = i <;> simp [ht]
    rw [inf (h hx) (h hy), upd]
  · intro x hx j k
    rw [eq (h hx), ← prod_erase_mul _ _ (mem_univ i), update_self, mul_assoc]
    congr 2
    apply prod_congr rfl
    intro t ht
    rw [update_of_ne (mem_erase.mp ht).1]

end OAI.NumberTheory.Langlands.BlochKato.TP.Join.Probe
