module
public import OAI.NumberTheory.Beal.Cone.Limit
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y Z : Type} {b c : Body L X}

/-- Body on words. -/
@[expose] def power (b : Body L X) (n : ℕ) : Body L (Fin n → X) :=
  ∑ i, b.comap (fun x => x i)

theorem power_add (b c : Body L X) (n : ℕ) :
    power (b+c) n = power b n + power c n := by
  simp only [power,comap_add,Finset.sum_add_distrib]

theorem batch_power (b : Body L X) {n : ℕ} (s : Finset (Fin n → X)) :
    b.batch s = (power b n).comap Subtype.val := by
  simp only [power,batch,comap_sum,comap_comap,Function.comp_def]

theorem frame_power {d : ℝ} (h : b.FrameLE c d) (n : ℕ) :
    (power b n).FrameLE (power c n) (n*d) := by
  simpa [power] using frame_sum Finset.univ
    (fun (i : Fin n) _ => h.comap (fun x : Fin n → X => x i))

theorem Holds.power (h : Holds b c) (n : ℕ) : Holds (power b n) (power c n) := by
  rw [Holds, ← power_add, h.eq]

abbrev word (f : X → Y) (n : ℕ) (x : Fin n → X) := f ∘ x

abbrev words (R : Rows X) (n : ℕ) := Rows.pi (fun _ : Fin n => R)

variable [Finite X]

theorem power_taps (L : PriceModel) (S : Finset Plane) (f : X → Y) (n : ℕ) :
    power (taps L S f) n = taps L S (word f n) := by
  simp only [power,comap_taps]
  exact (taps_split _ (fun _ _ => funext_iff)).symm

theorem power_tap (L : PriceModel) (X : Type) [Finite X] (p : Plane) (n : ℕ) :
    power (tap L p (id : X → X)) n = tap L p id := by
  rw [← taps_singleton, power_taps,taps_singleton]
  rfl

theorem power_backed (b : Body L X) (R : Rows X) (r : ℝ) (n : ℕ) :
    power (b.backed R r) n = (power b n).backed (words R n) r :=
  (backed_pi ..).symm

theorem holds_common (L : PriceModel) (R : Rows X) (r : ℝ) :
    Holds (view L (R.backs r)) (tap L (up (-r)) id) :=
  holds_view.mono (view_mono _ (R.backs_has r).copy_le)

private theorem full_gen (a : Plane) :
    (tap L a (id : X → X)).Gen (Fam.basis (.atom a X) id) :=
  view_gen_basis _ _ _ _ (by ext; simp)

private theorem full_total (a : Plane) (t : Fam L.K X) (x : X) (j : t.idx) :
    ((Fam.basis (.atom a X) id).tmul t).total (x,j) = t.coeff x j := by
  let := Fintype.ofFinite X
  simp [Fam.total_apply, Fam.tmul,Fam.basis]

variable [Nonempty X]

theorem ord_power (hb : b.Sep) (n : ℕ) : (power b n).ord = n * b.ord := by
  rw [power, ord_pi (fun _ => hb)]; simp

/-- With a tap of the full assignment, one can locally project to any subset. -/
theorem ord_injection [Finite Y] [Nonempty Y] {a : Plane} (h : Holds b (tap L a id))
    {e : Y → X} (he : Function.Injective e) :
    (b.comap e).ord ≤ b.ord := by
  have k : (tap L a id).comap e = tap L a id := by
    rw [comap_tap,Function.id_comp,← taps_singleton,← taps_singleton]
    exact taps_congr (fun _ _ => he.eq_iff)
  rw [← h.eq,add_comm b,comap_add,k,← WithBot.coe_le_coe,
    ← val_ord ((full_gen a).add b.out_gen) ((sep_tap _).add_right _),
    ← val_ord ((full_gen a).add (b.out_gen.comap e)) ((sep_tap _).add_right _)]
  apply L.price.val_le_of_pull (f := fun p => (e p.1,p.2))
  · exact fun _ _ _ h => ⟨fun ha => congrArg e (h.1 ha),h.2⟩
  · rintro ⟨x,j⟩
    rw [full_total,full_total]

theorem ord_batch_le (b : Body L X) (R : Rows X) (r : ℝ) {n : ℕ}
    {s : Finset (Fin n → X)} (hs : s.Nonempty) :
    ((b.backed R r).batch s).ord ≤ n * (b.backed R r).ord := by
  have := hs.to_subtype
  rw [batch_power,← ord_power (sep_backed ..), power_backed]
  exact ord_injection ((holds_common ..).left _) Subtype.val_injective

private theorem partition {t : Fam L.K X} (hb : b.Sep) (ht : b.Gen t)
    {U : Finset Plane} (hu : U.Nonempty) (hl : t.lay.supp ⊆ U)
    {J : Type} [Fintype J] (c : X → J) :
    ∃ (j : J) (s : Finset X), s.Nonempty ∧ (∀ x ∈ s, c x = j) ∧
      b.ord ≤ (b.comap (Subtype.val : s → X)).ord + Flat.width U * Real.log (Fintype.card J) := by
  let := Fintype.ofFinite X
  let s (j : J) := Finset.univ.filter (fun x => c x = j)
  let T (j : J) : t.idx → L.K := (t.comap (Subtype.val : s j → X)).total
  have es : ∑ j, T j = t.total := by
    funext i
    rw [Finset.sum_apply,Fam.total_apply,← Finset.sum_fiberwise _ c]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact (Fam.total_apply ..).trans ((s j).sum_attach (fun x => t.coeff x i))
  obtain ⟨j,hn,h⟩ := L.price.exists_term_real hu hl (T := T)
    (by rw [es]; exact total_ne_zero ht hb)
  refine ⟨j,s j,?_,fun x hx => (Finset.mem_filter.mp hx).2,?_⟩
  · by_contra k
    have : IsEmpty (s j) := ⟨fun x => k ⟨x,x.2⟩⟩
    exact hn (funext fun i => (Fam.total_apply ..).trans (Fintype.sum_empty ..))
  · rw [ord_eq ht,ord_eq (ht.comap _)]
    rw [es] at h; exact h

/-- With boundedly many colors on words of each length, some nonempty
monochromatic projection retains essentially full price. -/
theorem monochromatic {J : Type} [Fintype J] (hb : b.Sep)
    (c : ∀ n, (Fin n → X) → J) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (s : Finset (Fin n → X)) (j : J), 0 < n ∧ s.Nonempty ∧ (∀ w ∈ s, c n w = j) ∧
      n * (b.ord - ε) ≤ (b.batch s).ord := by
  let U := insert 0 b.out.lay.finite_supp.toFinset
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (Flat.width U * Real.log (Fintype.card J) / ε))
  obtain ⟨hn,hcost⟩ := max_lt_iff.mp hn
  have hgen := gen_sum (fun (i : Fin n) => b.out_gen.comap (fun x : Fin n → X => x i))
  obtain ⟨j,s,hs,hj,h⟩ := partition (b := power b n) (sep_pi (fun _ => hb)) hgen
    (U := U) (Finset.insert_nonempty ..) ((b.out.lay.supp_pow n).trans (by simp [U])) (c n)
  rw [ord_power hb,← batch_power] at h
  refine ⟨n,s,j,Nat.cast_pos.mp hn,hs,hj,?_⟩
  linear_combination h + ((div_lt_iff₀ hε).mp hcost).le

end OAI.NumberTheory.Beal.Cone.Proof
