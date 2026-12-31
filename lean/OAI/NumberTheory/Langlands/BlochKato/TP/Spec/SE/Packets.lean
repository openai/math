module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Climate
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Trial

/-!
# Preparing packets

Gapped radial slicing of inputs; transverse shift and padding of outputs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


open Filter Topology

theorem lower_pos {I : Type*} [Finite I] {f : I → ℝ} (h : ∀ i, 0 < f i) :
    ∃ b > 0, ∀ i, b < f i := by
  apply Eventually.exists (f := 𝓝[>] (0:ℝ))
  exact (eventually_mem_nhdsWithin).and (eventually_all.mpr fun i =>
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (h i)))

theorem raise_pos {I : Type*} [Finite I] (f : I → ℝ) :
    ∃ b > 0, ∀ i, f i < b :=
  ((eventually_gt_atTop (0:ℝ)).and
    (eventually_all.mpr fun i => eventually_gt_atTop (f i))).exists

variable {ι σ κ : Type}

/-- Seeds assigned to inputs; radial gaps needed only within each input. -/
structure Tranches (κ : Type) (P : σ → Rect ι) where
  q : κ → Rect ι
  parent : κ → σ
  sub (i) : walls (q i) ≤ walls (P (parent i))
  gap {i j} : parent i = parent j → i ≠ j →
    (q i).hi < (q j).lo ∨ (q j).hi < (q i).lo

def Tight (δ : ℝ) (q : Rect ι) : Prop := q.hi ≤ (1 + δ) * q.lo

variable [Fintype ι]

private def area (w : Band ι) (x : ℝ) : ℝ :=
  let d := Fintype.card ι
  (x^d)⁻¹ / d * ∏ i, max ((w i).1 + (w i).2) 0

private theorem mass_area (q : Rect ι) : q.mass = area q.box q.lo - area q.box q.hi := by
  rw [Rect.mass]
  dsimp [area]
  rw [sub_div, sub_mul]

private theorem area_limit {x : ℝ → ℝ} {w : ℝ → Band ι}
    (hx : ContinuousAt x 0) (hw : ContinuousAt w 0) (hp : 0 < x 0) :
    ContinuousAt (fun r => area (w r) (x r)) 0 := by
  simp only [area, div_eq_mul_inv]
  apply ContinuousAt.mul (by fun_prop (disch := positivity))
  apply tendsto_finsetProd
  intro i _
  change ContinuousAt (fun r => max ((w r i).1 + (w r i).2) 0) 0
  have h := continuousAt_pi.mp hw i
  exact (h.fst.add h.snd).max continuousAt_const

private theorem split_packet (q : Rect ι) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ (n : ℕ) (t : Fin n → Rect ι),
      (∀ i, walls (t i) ≤ walls q) ∧
      (∀ i, Tight δ (t i)) ∧
      (∀ i j, i < j → (t i).hi < (t j).lo) ∧
      q.mass - ε ≤ ∑ i, (t i).mass := by
  rcases q.le.eq_or_lt with h|h
  · refine ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    simpa [mass_area, h] using he.le
  have hl := q.pos
  obtain ⟨n,hn⟩ := exists_nat_gt ((q.hi - q.lo)/(δ*q.lo))
  have hn' : 0 < (n:ℝ) := lt_trans (by have := sub_pos.mpr h; positivity) hn
  let b := (q.hi - q.lo)/n
  have hb : 0 < b := div_pos (by linarith) hn'
  have hb' : b < δ*q.lo := by
    rw [div_lt_iff₀ (by positivity)] at hn
    exact (div_lt_iff₀ hn').mpr (by rwa [mul_comm])
  let u := fun k : ℕ => q.lo + k*b
  have u₀ : u 0 = q.lo := by simp [u]
  have un : u n = q.hi := by dsimp [u,b]; rw [mul_div_cancel₀ _ hn'.ne']; ring
  have um : Monotone u := by intro i j hij; dsimp [u]; gcongr
  have ul k : q.lo ≤ u k := u₀ ▸ um (Nat.zero_le k)
  have step k : u (k+1) = u k + b := by simp [u, add_mul, add_assoc]
  let cost := fun (r : ℝ) (i : ℕ) => area q.box (u i) - area q.box (u (i+1) - r)
  let total r := ∑ i : Fin n, cost r i
  have h₀ : total 0 = q.mass := by
    dsimp [total]
    rw [mass_area, Fin.sum_univ_eq_sum_range]
    simpa [cost,u₀,un] using Finset.sum_range_sub' (fun i => area q.box (u i)) n
  have lim : ContinuousAt total 0 :=
    tendsto_finsetSum _ fun i _ => tendsto_const_nhds.sub
      (area_limit (x := fun r => u (i.val+1) - r)
        (by fun_prop) continuousAt_const (by simpa using hl.trans_le (ul _)))
  have ok := lim.eventually (lt_mem_nhds (show q.mass - ε < total 0 by linarith))
  have good : ∀ᶠ r in 𝓝[>] (0:ℝ), (0 < r ∧ r < b) ∧ q.mass - ε < total r :=
    (eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb))).and
      (ok.filter_mono nhdsWithin_le_nhds)
  obtain ⟨r,⟨hr,hr'⟩,ht⟩ := good.exists
  refine ⟨n, fun i => ⟨u i, u (i.val+1)-r, hl.trans_le (ul _), by rw [step]; linarith, q.box⟩,
    ?_, ?_, ?_, ?_⟩
  · rintro i ⟨_|_, _|_⟩
    · exact neg_le_neg (ul _)
    · exact (sub_le_self _ hr.le).trans ((um i.isLt).trans un.le)
    · exact le_rfl
    · exact le_rfl
  · intro i
    change u (i.val+1) - r ≤ (1+δ)*u i
    rw [step]
    linarith only [hb', hr, mul_le_mul_of_nonneg_left (ul i) hd.le]
  · exact fun _ _ hij => (sub_lt_self _ hr).trans_le (um hij)
  · simp only [mass_area]
    rw [mass_area] at ht
    exact ht.le

theorem tranches_exist [Fintype σ] {P : σ → Rect ι} {a δ : ℝ}
    (hm : a < ∑ i, (P i).mass) (hd : 0 < δ) :
    ∃ (κ : Type) (_ : Fintype κ) (t : Tranches κ P),
      (∀ i, Tight δ (t.q i)) ∧ a < ∑ i, (t.q i).mass := by
  have hc : Continuous (fun ε => ∑ i, ((P i).mass - ε)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    fun_prop
  have ok : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ a < ∑ i, ((P i).mass - ε) :=
    eventually_mem_nhdsWithin.and (((hc.tendsto 0).mono_left
      nhdsWithin_le_nhds).eventually (lt_mem_nhds (by simpa)))
  obtain ⟨ε,he,he'⟩ := ok.exists
  choose n t hs ht hg hb using fun i => split_packet (P i) hd he
  refine ⟨Σ i, Fin (n i), inferInstance,
    ⟨fun x => t x.1 x.2, Sigma.fst, fun _ => hs _ _, ?_⟩, fun _ => ht .., ?_⟩
  · rintro ⟨i,r⟩ ⟨j,s⟩ h hne
    change i = j at h
    subst j
    rcases lt_or_gt_of_ne (show r ≠ s by rintro rfl; contradiction) with h|h
    · exact .inl (hg i _ _ h)
    · exact .inr (hg i _ _ h)
  · rw [Fintype.sum_sigma]
    exact he'.trans_le (Finset.sum_le_sum fun i _ => hb i)

/-- Pad output boxes after shifting; preserve strict mass budget for all
sufficiently small η. -/
theorem padded {τ : Type} [Fintype τ] (Q : τ → Rect ι) (n : τ → ℕ)
    (K M : ℝ) (hM : 0 < M) {a : ℝ} (hm : (∑ j, (Q j).mass) < a) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∃ q : τ → Rect ι,
      (∀ j k, walls (q j) k = shifted K (Q j) (n j) k + M * η) ∧
      (∑ j, (q j).mass) < a := by
  let l j r := (Q j).lo - M*r
  let u j r := (Q j).hi + M*r
  let w (j : τ) (r : ℝ) : Band ι :=
    ((Q j).box + n j • offset K) + fun _ => (M*r, M*r)
  let cost j r := area (w j r) (l j r) - area (w j r) (u j r)
  have width j x : area (w j 0) x = area (Q j).box x := by
    dsimp [area]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    simp [w, offset, nsmul_eq_mul]
    ring
  have h₀ j : cost j 0 = (Q j).mass := by simp [cost,l,u,width,mass_area]
  have hl j : ContinuousAt (l j) 0 := by dsimp [l]; fun_prop
  have hp j : 0 < l j 0 := by simpa [l] using (Q j).pos
  have lim j : Tendsto (cost j) (𝓝 0) (𝓝 (Q j).mass) := by
    have hw : ContinuousAt (w j) 0 := by dsimp [w]; fun_prop
    have hu : ContinuousAt (u j) 0 := by dsimp [u]; fun_prop
    rw [← h₀]
    exact (area_limit (hl j) hw (hp j)).sub
      (area_limit hu hw (by simpa [u] using (Q j).pos.trans_le (Q j).le))
  have ok := (tendsto_finsetSum Finset.univ (fun j _ => lim j)).eventually
    (gt_mem_nhds hm)
  have lp : ∀ᶠ r in 𝓝 0, ∀ j, 0 < l j r :=
    eventually_all.mpr fun j => (hl j).eventually (lt_mem_nhds (hp j))
  filter_upwards [eventually_mem_nhdsWithin, ok.filter_mono nhdsWithin_le_nhds,
    lp.filter_mono nhdsWithin_le_nhds] with η he hcost hlp
  have le j : l j η ≤ u j η := by dsimp [l,u]; linarith [(Q j).le, mul_pos hM he]
  refine ⟨fun j => ⟨_,_, hlp j, le j, w j η⟩, ?_, ?_⟩
  · rintro j ⟨_|_, _|_⟩
    · simp [walls, shifted, edges, l, sub_eq_add_neg, add_comm]
    · rfl
    · rfl
    · rfl
  · simp only [mass_area]
    exact hcost

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
