module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankBasic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

universe v u₀

namespace BSD.Depth


/-! ## Excursions with polynomial slope bounds -/

namespace RChain

abbrev sumPref {n : ℕ} (t : Fin n → ℝ) (v : Fin (n+1)) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < v.val), t k

@[simp] lemma sumPref_first {n : ℕ} (t : Fin n → ℝ) : sumPref t fstV = 0 := by simp [sumPref]

@[simp] lemma sumPref_last {n : ℕ} (t : Fin n → ℝ) : sumPref t lastV = ∑ k, t k := by simp [sumPref]

lemma sumPref_step {n : ℕ} (t : Fin n → ℝ) (v : Fin n) :
    sumPref t (tgt v) = sumPref t (src v) + t v := by
  have he : (Finset.univ.filter (fun k : Fin n => k.val < (tgt v).val)) =
      insert v (Finset.univ.filter (fun k : Fin n => k.val < (src v).val)) := by
    ext
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    omega
  unfold sumPref
  rw [he, Finset.sum_insert (by simp), add_comm]

end RChain

variable {I J : Type} {n : I → ℕ}

open RChain

structure RChain (u : I → ℝ) (l : ∀ i, Fin (n i) → Label) : Prop where
  K : Poly (fun z : Σ i, Fin (n i) => u z.1) (fun z => (l z.1 z.2).K)
  exp_neg_a : Poly (fun z : Σ i, Fin (n i+1) => u z.1)
    (fun z => Real.exp (-sumPref (fun k => (l z.1 k).a) z.2))
  exp_b : Poly (fun z : Σ i, Fin (n i+1) => u z.1)
    (fun z => Real.exp (sumPref (fun k => (l z.1 k).b) z.2))

namespace RChain

variable {u : I → ℝ} {l : ∀ i, Fin (n i) → Label}

theorem reindex (h : RChain u l) (f : J → I) :
    RChain (fun j => u (f j)) (fun j => l (f j)) :=
  ⟨h.K.comp (fun z : Σ j, Fin (n (f j)) => ⟨f z.1,z.2⟩),
   h.exp_neg_a.comp (fun z : Σ j, Fin (n (f j)+1) => ⟨f z.1,z.2⟩),
   h.exp_b.comp (fun z : Σ j, Fin (n (f j)+1) => ⟨f z.1,z.2⟩)⟩

theorem mono (h : RChain u l) {v} (hv : Poly v u) : RChain v l :=
  ⟨h.K.mono (hv.comp Sigma.fst), h.exp_neg_a.mono (hv.comp Sigma.fst),
    h.exp_b.mono (hv.comp Sigma.fst)⟩

theorem poly_K (h : RChain u l) : Poly u (fun i => (Label.chain (l i)).K) := by
  obtain ⟨p,hp⟩ := (h.exp_neg_a.comp
    (fun z : Σ i, Fin (n i) => ⟨z.1,src z.2⟩)).mul h.K
  refine ⟨p+1, fun i => ?_⟩
  rw [Growth.add_apply, Growth.one_apply, abs_of_pos (Label.chain _).pos]
  simp only [Label.chain]
  split
  · exact (Finset.sup'_le _ _ (fun k _ => (le_abs_self _).trans (hp ⟨i,k⟩))).trans
      (le_add_of_nonneg_right zero_le_one)
  · exact le_add_of_nonneg_left (p.nonneg _)

theorem regular (h : RChain u l)
    (hn : Poly u (fun i => n i))
    (hl : Regular (fun p : Σ i, Fin (n i) => u p.1) (fun p => l p.1 p.2)) :
    RRegular u (fun i => Label.chain (l i)) where
  toRegular := Regular.chain hn hl
  exp_neg_a := by simpa using h.exp_neg_a.comp (fun i => ⟨i,lastV⟩)
  exp_b := by simpa using h.exp_b.comp (fun i => ⟨i,lastV⟩)
  poly_K := h.poly_K

section
variable {n : ℕ}

/-- Sharp excursion bounds at bounded path penalty. -/
theorem vertex (l : Fin n → Label) (x : Fin (n+1) → ℝ)
    {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ k, -(l k).phi (x (src k)) (x (tgt k)) ≤ p)
    (v : Fin (n+1)) :
    let E := n * ((Label.chain l).K * p)
    let F := Real.exp (sumPref (fun k => (l k).b) v)
    let G := Real.exp (-(Label.chain l).a)
    max (-x v) 0 ≤ F * (max (-x fstV) 0 + E) ∧
      max (x v) 0 ≤ F * (G * max (x lastV) 0 + E) := by
  intro E F G
  choose t ht he using (fun k => (l k).delay_choice (x (tgt k)))
  have hf : Real.exp (sumPref t v) ≤ F :=
    Real.exp_le_exp.mpr (Finset.sum_le_sum fun k _ => (ht k).2)
  have hg : Real.exp (-sumPref t lastV) ≤ G :=
    Real.exp_le_exp.mpr (neg_le_neg (by
      rw [sumPref_last, Label.chain_a]; exact Finset.sum_le_sum fun k _ => (ht k).1))
  let z k := Real.exp (-sumPref t k) * x k
  have first : z fstV = x fstV := by unfold z; rw [sumPref_first]; simp
  let B := (Label.chain l).K * p
  have hb : 0 ≤ B := mul_nonneg (Label.chain l).pos.le hp
  have step k : z (src k) - z (tgt k) ≤ B := by
    calc
      _ = Real.exp (-sumPref t (src k)) *
            (x (src k) - (l k).s (x (tgt k))) := by
        unfold z; rw [sumPref_step, neg_add, Real.exp_add, he]; ring
      _ ≤ Real.exp (-sumPref t (src k)) * (p * (l k).K) :=
        mul_le_mul_of_nonneg_left (Label.phi_iff.mp (h k)).1 (Real.exp_pos _).le
      _ ≤ _ := by
        rw [mul_comm p, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right (le_trans ?_ ((Label.chainBound_chain l).budget k)) hp
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg
          (Finset.sum_le_sum fun j _ => (ht j).1))) (l k).pos.le
  have mono : Monotone (fun k => z k + k.val * B) := by
    refine Fin.monotone_iff_le_succ.mpr (fun k => ?_)
    change z (src k) + k.val * B ≤ z (tgt k) + _
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith [step k]
  have start := mono (show fstV ≤ v from Nat.zero_le _)
  have stop := mono (show v ≤ lastV from Nat.le_of_lt_succ v.isLt)
  simp only [first,Nat.cast_zero,zero_mul,add_zero] at start
  change z v + v.val * B ≤ z lastV + E at stop
  have bp : 0 ≤ v.val * B := by positivity
  have be : v.val * B ≤ E :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ v.isLt)) hb
  have eq : x v = Real.exp (sumPref t v) * z v := by
    simp [z, ← mul_assoc, ← Real.exp_add]
  have hE := bp.trans be
  rw [eq, ← mul_neg]
  constructor
  · refine max_le (le_trans (mul_le_mul_of_nonneg_left (by
      linarith [le_max_left (-x fstV) 0]) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right hf (by positivity))) (by positivity)
  · have fin : z lastV ≤ G * max (x lastV) 0 :=
      (mul_le_mul_of_nonneg_left (le_max_left ..) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right hg (le_max_right ..))
    refine max_le (le_trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right hf (by positivity))) (by positivity)

end

end RChain

/-- Additional costs allowed in regimes H and G are affordable. -/
structure Regime.Pay (r : Regime) (u x y : I → ℝ) : Prop where
  neg (hr : r ≠ .L) : Poly u (fun i => max (-x i) 0)
  pos (hr : r = .G) : Poly u (fun i => max (y i) 0)

namespace Regime.Pay

variable {u v x y : I → ℝ} {r : Regime}

theorem reindex (h : r.Pay u x y) (f : J → I) :
    r.Pay (fun j => u (f j)) (fun j => x (f j)) (fun j => y (f j)) :=
  ⟨fun hr => (h.neg hr).comp f, fun hr => (h.pos hr).comp f⟩

theorem mono (h : r.Pay u x y) (hv : Poly v u) : r.Pay v x y :=
  ⟨fun hr => (h.neg hr).mono hv, fun hr => (h.pos hr).mono hv⟩

theorem param (h : r.Pay u x y) {b} (hb : Poly u b) :
    Poly u (fun i => r.param (b i) (x i) (y i)) := by
  cases r
  · exact hb
  · exact hb.add (h.neg (by decide))
  · exact (hb.add (h.neg (by decide))).add (h.pos rfl)

theorem edges
    {l : ∀ i, Fin (n i) → Label} {z : ∀ i, Fin (n i+1) → ℝ}
    (hz : r.Pay u (fun i => z i fstV) (fun i => z i lastV))
    (hn : Poly u (fun i => n i))
    (hl : r ≠ .L → RChain u l)
    {p : I → ℝ} (hp : Poly u p) (hp0 : ∀ i, 0 ≤ p i)
    (h : ∀ i k, -(l i k).phi (z i (src k)) (z i (tgt k)) ≤ p i) :
    r.Pay (fun q : Σ i, Fin (n i) => u q.1)
      (fun q => z q.1 (src q.2)) (fun q => z q.1 (tgt q.2)) := by
  by_cases hr : r = .L
  · exact ⟨fun h => (h hr).elim, by subst r; simp⟩
  let Q := Σ i, Fin (n i)
  have e := hn.mul ((hl hr).poly_K.mul hp)
  have g : Poly u (fun i => Real.exp (-(Label.chain (l i)).a)) :=
    by simpa using (hl hr).exp_neg_a.comp (fun i => ⟨i,lastV⟩)
  constructor
  · intro _
    refine (((hl hr).exp_b.comp (fun q : Q => ⟨q.1,src q.2⟩)).mul
      (((hz.neg hr).add e).comp Sigma.fst)).of_le' fun q => ?_
    rw [abs_of_nonneg (by positivity)]
    exact (RChain.vertex (l q.1) (z q.1) (hp0 q.1) (h q.1) _).1
  · intro hr'
    refine (((hl hr).exp_b.comp (fun q : Q => ⟨q.1,tgt q.2⟩)).mul
      (((g.mul (hz.pos hr')).add e).comp Sigma.fst)).of_le' fun q => ?_
    rw [abs_of_nonneg (by positivity)]
    exact (RChain.vertex (l q.1) (z q.1) (hp0 q.1) (h q.1) _).2

end Regime.Pay

theorem Entry.pay {S T : I → Shape} (u : I → ℝ) (r : Regime) :
    r.Pay (rparam u r : Entry S T → ℝ) (fun e => e.dx) (fun e => e.dy) := by
  constructor
  · intro hr
    refine (Poly.refl _).of_le' fun e => ?_
    rw [abs_of_nonneg (by positivity)]
    exact (le_add_of_nonneg_left (param_nonneg u e)).trans
      (Regime.param_mono (by cases r; contradiction; all_goals decide : Regime.H ≤ r) _ _ _)
  · rintro rfl
    refine (Poly.refl _).of_le' fun e => ?_
    rw [abs_of_nonneg (by positivity)]
    exact le_add_of_nonneg_left (Entry.rparam_nonneg u .H e)

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
