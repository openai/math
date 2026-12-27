module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArrayPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ordinary

/-!
# Bounds via power tests

Trial = finite selector at one power, with score lower bound. It gives an
ordinary test (masked powered tensor) using the image rectangle.
Tests amplify to multiples. Thus, `ep_eval_cap`: can prove caps up to errors
logarithmic in power length. Also elementary price calculations not yet
needing the sector lemma; e.g., product lower bound by amplifying trials
to synchronized lengths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF

open BSD.H

variable {P Q K I J : Type} [Field K]
variable (p : TF P K)

lemma ep_on_bot [Finite I] (F : Format P I) (a : I → K) :
    p.on F a = ⊥ ↔ a = 0 :=
  (p.eq_bot_iff _).trans not_not

lemma ep_on_read [Finite I] [Finite J] (F : Format P I) (a : I → K)
    (G : Format P J) (b : J → K)
    (f : I → J) (hf : F.Morph G f) (ha : ∀ i, a i = b (f i)) :
    p.on F a ≤ p.on G b := by
  rw [funext ha]
  exact p.read_le (b := Box.of F) (c := Box.of G) b f hf

lemma ep_on_pi {N : Type} [Fintype N] {ι : N → Type} [∀ n, Finite (ι n)]
    (F : ∀ n, Format P (ι n)) (a : ∀ n, ι n → K) :
    p.on (Format.pi F) (fun i => ∏ n, a n (i n)) = ∑ n, p.on (F n) (a n) := by
  simp_rw [← finprod_eq_prod_of_fintype, ← finsum_eq_sum_of_fintype]
  exact p.pi (fun n => Ten.of (F n) (a n))

lemma ep_on_sub [Finite I] (F : Format P I) (a : I → K)
    {s : Set I} (hs : F.Rect s) :
    p.on (F.sub hs) (fun i => a i) = p.on F (s.indicator a) := by
  let e : Box.Emb (Box.of (F.sub hs)) (Box.of F) :=
    ⟨Subtype.val, Iff.rfl⟩
  let u (i : s) := a i
  have h : s.indicator a = e.extend u := by
    funext i
    by_cases hi : i ∈ s
    · rw [Set.indicator_of_mem hi]
      exact (e.extend_apply u ⟨_,hi⟩).symm
    · rw [Set.indicator_of_notMem hi]
      exact (e.extend_of_not_mem u (by rintro ⟨i,rfl⟩; exact hi i.2)).symm
  rw [h]
  exact (p.apply_extend e u).symm

lemma ep_scale_nat {n : ℕ} (hn : 0 < n) (x) :
    wbScale n x = n • x := by
  induction x
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [succ_nsmul]
  · rw [wbScale_coe, ← WithBot.coe_nsmul, nsmul_eq_mul]

lemma ep_cancel_nat {n : ℕ} (hn : 0 < n) {x y : WithBot ℝ} :
    n • x ≤ n • y ↔ x ≤ y := by
  rw [← ep_scale_nat hn, ← ep_scale_nat hn, wbScale_le (by positivity)]

variable [Finite I] [Finite J] (L : Layout P I) (a : I → K)

/-- Test via a selector at length N. -/
def Trial (N : Type) [Fintype N] (z : WithBot ℝ) : Prop :=
  ∃ (J : Type) (_ : Finite J) (G : Format P J) (f : J → N → I) (c : ℝ),
    G.Morph (Format.pi fun _ => L.fmt) f ∧
    (∀ j, c ≤ ∑ n, L.score (f j n)) ∧
    Fintype.card N • z ≤ p.on G (fun j => ∏ n, a (f j n)) + c

variable {p L a} {z : WithBot ℝ} {N : Type} [Fintype N]

lemma Trial.rect (h : p.Trial L a N z) :
    ∃ (s : Set (N → I)) (c : ℝ),
      (Format.pi fun _ => L.fmt).Rect s ∧
      (∀ i ∈ s, c ≤ ∑ n, L.score (i n)) ∧
      Fintype.card N • z ≤ p.on (Format.pi fun _ => L.fmt)
        (s.indicator fun i => ∏ n, a (i n)) + c := by
  obtain ⟨J,_,G,f,c,hf,hc,h⟩ := h
  refine ⟨_,c,G.rect_univ.image hf, ?_, h.trans (add_le_add_left
    (p.ep_on_read _ _ _ _ _ hf (fun j => by rw [Set.indicator_of_mem]; exact ⟨_,True.intro,rfl⟩)) _)⟩
  rintro _ ⟨j,_,rfl⟩
  exact hc j

lemma Trial.test [Nonempty N] (h : p.Trial L a N z) : p.Test L a z :=
  ⟨N,inferInstance,inferInstance,h.rect⟩

lemma Test.trial (h : p.Test L a z) :
    ∃ (N : Type) (_ : Fintype N) (_ : Nonempty N), p.Trial L a N z := by
  obtain ⟨N,_,_,s,c,hs,hc,h⟩ := h
  rw [← p.ep_on_sub _ _ hs] at h
  exact ⟨N,_,inferInstance,s,inferInstance,_,Subtype.val,c,Format.morph_sub hs,fun i => hc _ i.2,h⟩

lemma Test.bound (h : p.Test L a z) (d : ℝ) (hd : ∀ i, L.score i ≤ d) :
    z ≤ p.on L.fmt a + d := by
  obtain ⟨N,_,_,J,_,G,f,c,hf,hc,h⟩ := h.trial
  refine (ep_cancel_nat (Fintype.card_pos (α := N))).mp (h.trans ?_)
  cases isEmpty_or_nonempty J with
  | inl _ =>
    rw [(p.ep_on_bot _ _).mpr (by ext i; exact isEmptyElim i), WithBot.bot_add]
    exact bot_le
  | inr hJ =>
    rw [smul_add, ← WithBot.coe_nsmul]
    obtain ⟨j⟩ := hJ
    apply add_le_add
    · refine (p.ep_on_read _ _ _ (fun i => ∏ n, a (i n)) _ hf (fun _ => rfl)).trans ?_
      rw [p.ep_on_pi]; simp
    · apply WithBot.coe_le_coe.mpr
      apply (hc j).trans
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun n _ => hd (f j n))

variable (p L a)

lemma test_bddAbove : BddAbove {z | p.Test L a z} := by
  obtain ⟨d,hd⟩ := (Set.finite_range L.score).bddAbove
  exact ⟨_,fun _ h => Test.bound h d (fun i => hd ⟨i,rfl⟩)⟩

lemma ep_eval_le {z} (h : ∀ x, p.Test L a x → x ≤ z) : p.eval L a ≤ z :=
  csSup_le' h

lemma ep_trial_gain (G : Format P J) (f : J → N → I) [Nonempty N]
    (hf : G.Morph (Format.pi fun _ => L.fmt) f)
    {c : ℝ} (hc : ∀ j, c ≤ ∑ n, L.score (f j n)) :
    p.on G (fun j => ∏ n, a (f j n)) + c ≤ Fintype.card N • p.eval L a := by
  let u := wbScaleIso (Fintype.card N) (Nat.cast_pos.mpr Fintype.card_pos)
  let b := p.on G (fun j => ∏ n, a (f j n)) + c
  rw [← ep_scale_nat Fintype.card_pos]
  change b ≤ u _
  apply u.symm_apply_le.mp
  apply le_csSup (test_bddAbove ..)
  refine Trial.test (N := N) ⟨J,inferInstance,_,_,_,hf,hc,?_⟩
  rw [← ep_scale_nat Fintype.card_pos]
  exact (u.apply_symm_apply b).le

lemma ep_rect_gain [Nonempty N] {s : Set (N → I)}
    (hs : (Format.pi fun _ => L.fmt).Rect s)
    {c : ℝ} (hc : ∀ i ∈ s, c ≤ ∑ n, L.score (i n)) :
    p.on (Format.pi fun _ => L.fmt) (s.indicator fun i => ∏ n, a (i n)) + c ≤
      Fintype.card N • p.eval L a := by
  rw [← ep_on_sub _ _ _ hs]
  exact p.ep_trial_gain L a _ _ (Format.morph_sub hs) fun i => hc _ i.2

lemma ep_single_gain (G : Format P J) (f : J → I) (hf : G.Morph L.fmt f)
    {c : ℝ} (hc : ∀ j, c ≤ L.score (f j)) :
    p.on G (fun j => a (f j)) + c ≤ p.eval L a := by
  simpa using p.ep_trial_gain L a G (fun j (_ : Unit) => f j)
    (fun _ _ _ e _ => hf e) (c := c) (by simpa)

lemma eval_const_impl (F : Format P I) (c : ℝ) :
    p.eval (F.layout c) a = p.on F a + c :=
  le_antisymm (p.ep_eval_le _ _ fun _ h => h.bound _ (fun _ => le_rfl))
    (p.ep_single_gain (F.layout c) a F id F.morph_id (fun _ => le_rfl))

lemma entry_le_eval_impl (i) :
    p.logVal (a i) + L.score i ≤ p.eval L a := by
  rw [← p.scalar]
  exact p.ep_single_gain L a (Format.tiny P Unit) (fun _ => i)
    (Format.morph_const i) (fun _ => le_rfl)

lemma eval_eq_bot_impl : p.eval L a = ⊥ ↔ a = 0 := by
  constructor
  · intro h
    funext i
    simpa [h] using p.entry_le_eval_impl L a i
  · rintro rfl
    obtain ⟨d,hd⟩ := (Set.finite_range L.score).bddAbove
    apply le_bot_iff.mp
    refine p.ep_eval_le L 0 fun _ h => (h.bound d (fun i => hd ⟨i,rfl⟩)).trans ?_
    rw [(p.ep_on_bot _ _).mpr rfl,WithBot.bot_add]

variable {p L a}

omit [Finite I] in
/-- Repeat a trial to a multiple of its length. -/
lemma Trial.amplify (h : p.Trial L a N z) (M : Type) [Fintype M]
    (hm : Fintype.card N ∣ Fintype.card M) :
    p.Trial L a M z := by
  obtain ⟨J,_,G,f,c,hf,hc,h⟩ := h
  obtain ⟨k,hk⟩ := hm
  let e : M ≃ Fin k × N := Fintype.equivOfCardEq (by simp [hk,mul_comm])
  refine ⟨Fin k → J,inferInstance,Format.pi fun _ => G,
    fun x m => f (x (e m).1) (e m).2,k • c,?_,?_,?_⟩
  · intro _ _ _ hx m
    exact hf (hx _) _
  · intro x
    rw [e.sum_comp (fun w => L.score (f (x w.1) w.2)),Fintype.sum_prod_type]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc (x i))
  · simp_rw [fun (x : Fin k → J) => e.prod_comp (fun w => a (f (x w.1) w.2)),Fintype.prod_prod_type]
    rw [p.ep_on_pi (fun _ : Fin k => G) (fun _ j => ∏ n, a (f j n)),hk,mul_comm, mul_smul,WithBot.coe_nsmul]
    simpa [smul_add] using nsmul_le_nsmul_right h k

open Filter Topology

lemma ep_le_of_log_loss {x y : WithBot ℝ} (C : ℝ) {k : ℕ} (hk : 0 < k)
    (h : ∀ n : ℕ, 0 < n → k ∣ n →
      n • x ≤ n • y + ↑(C * Real.log (n+1))) :
    x ≤ y := by
  induction x
  · exact bot_le
  rename_i x
  induction y
  · have := h k hk dvd_rfl
    rw [← WithBot.coe_nsmul, ← ep_scale_nat hk] at this
    simp [-WithBot.coe_mul] at this
  rename_i y
  rw [WithBot.coe_le_coe]
  let f (n : ℕ) := k*(n+1)
  have hf : Tendsto (fun n => (f n : ℝ)+1) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    exact_mod_cast show n ≤ f n + 1 from by dsimp [f]; nlinarith
  have hh : Tendsto (fun n => C * (Real.log ((f n : ℝ)+1) / ((f n : ℝ)+1)) +
      (x-y)/((f n : ℝ)+1)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hf).const_mul C).add
        (tendsto_const_nhds.div_atTop (a := x-y) hf)
  apply sub_nonpos.mp
  apply ge_of_tendsto' hh
  intro n
  rw [← mul_div_assoc, ← add_div, le_div_iff₀ (by positivity)]
  have := h (f n) (by dsimp [f]; positivity) (dvd_mul_right ..)
  simp only [← WithBot.coe_nsmul, ← WithBot.coe_add, WithBot.coe_le_coe,nsmul_eq_mul] at this
  linarith

/-- General evaluation cap via rectangles with logarithmic loss. -/
lemma ep_eval_cap (p : TF P K) (L : Layout P I) (a : I → K) (C : ℝ) {z : WithBot ℝ}
    (h : ∀ (n : ℕ) [NeZero n] (s : Set (Fin n → I)) (c : ℝ),
      (Format.pi fun _ => L.fmt).Rect s → (∀ i ∈ s, c ≤ ∑ k, L.score (i k)) →
      p.on (Format.pi fun _ => L.fmt) (s.indicator fun i => ∏ k, a (i k)) + c ≤
        n • z + ↑(C * Real.log (n+1))) :
    p.eval L a ≤ z := by
  apply p.ep_eval_le
  intro x hx
  obtain ⟨N,_,_,hx⟩ := hx.trial
  refine ep_le_of_log_loss C (Fintype.card_pos (α := N)) fun n hn hd => ?_
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨s,c,hs,hc,hx⟩ := (hx.amplify (Fin n) (by simpa)).rect
  rw [Fintype.card_fin] at hx
  exact hx.trans (h n s c hs hc)

variable (p L a)

lemma ep_test_closed {s : Set (WithBot ℝ)} (hs : IsClosed s)
    (h : ∀ x, p.Test L a x → x ∈ s) :
    p.eval L a ∈ s := by
  refine closure_minimal (s := {x | p.Test L a x}) (fun _ => h _) hs
    (csSup_mem_closure ?_ (test_bddAbove ..))
  exact ⟨⊥,Unit,inferInstance,inferInstance,∅,0,fun _ _ _ _ h => h.elim,
    fun _ h => h.elim,by simp⟩

lemma Test.le {p : TF P K} {L : Layout P I} {a} (h : p.Test L a z) : z ≤ p.eval L a :=
  le_csSup (test_bddAbove ..) h

private lemma eval_shift_lower (d : ℝ) :
    p.eval L a + d ≤ p.eval (L.shift d) a := by
  refine p.ep_test_closed L a (isClosed_le (continuous_id'.add continuous_const) continuous_const)
    (fun x hx => Test.le ?_)
  obtain ⟨N,_,_,s,c,hs,hc,h⟩ := hx
  change p.Test _ _ (x + d)
  refine ⟨N,inferInstance,inferInstance,s,c + Fintype.card N • d,hs,fun i hi => ?_,?_⟩
  · simpa [Finset.sum_add_distrib] using add_le_add_left (hc i hi) (Fintype.card N • d)
  · rw [smul_add,WithBot.coe_add,WithBot.coe_nsmul, ← add_assoc]
    exact add_le_add_left h _

lemma eval_shift_impl (d : ℝ) :
    p.eval (L.shift d) a = p.eval L a + d := by
  refine le_antisymm ?_ (p.eval_shift_lower ..)
  have h := p.eval_shift_lower (L.shift d) a (-d)
  rw [show (L.shift d).shift (-d) = L from Layout.ext rfl (by ext; simp)] at h
  simpa [add_assoc, ← WithBot.coe_add] using add_le_add_left h ↑d

lemma ep_scale_nsmul (u : ℝ) (n : ℕ) (x) :
    wbScale u (n • x) = n • wbScale u x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, wbScale_add,ih,succ_nsmul]

private lemma eval_scale_lower (u : ℝ) (hu : 0 < u) :
    wbScale u (p.eval L a) ≤ (p.scale u hu).eval (L.scale u) a := by
  refine p.ep_test_closed L a (isClosed_le (continuous_wbScale hu) continuous_const)
    (fun x hx => Test.le ?_)
  obtain ⟨N,_,_,s,c,hs,hc,h⟩ := hx
  refine ⟨N,inferInstance,inferInstance,s,u*c,hs,fun i hi => ?_,?_⟩
  · simp only [Layout.scale_score, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hc i hi) hu.le
  · have := wbScale_mono hu.le h
    rw [ep_scale_nsmul, wbScale_add, wbScale_coe] at this
    exact this

lemma ep_eval_scale (u : ℝ) (hu : 0 < u) :
    (p.scale u hu).eval (L.scale u) a = wbScale u (p.eval L a) := by
  refine le_antisymm ?_ (p.eval_scale_lower ..)
  rw [← wbScale_le (inv_pos.mpr hu), ← wbScale_mul, inv_mul_cancel₀ hu.ne', wbScale_one]
  simpa [scale_scale,hu.ne',
    show (L.scale u).scale u⁻¹ = L from Layout.ext rfl (by ext; simp [hu.ne'])] using
    (p.scale u hu).eval_scale_lower (L.scale u) a u⁻¹ (inv_pos.mpr hu)

lemma ep_eval_pullCoeff {k : Type} [Field k] (f : k →+* K) (a : I → k) :
    (p.pullCoeff f).eval L a = p.eval L (fun i => f (a i)) := by
  have key {N : Type} [Fintype N] (s : Set (N → I)) :
      (p.pullCoeff f).on (Format.pi fun _ => L.fmt)
        (s.indicator fun i => ∏ n, a (i n)) =
      p.on (Format.pi fun _ => L.fmt) (s.indicator fun i => ∏ n, f (a (i n))) := by
    change p.on _ (fun i => f ((s.indicator fun i => ∏ n, a (i n)) i)) = _
    congr 1
    funext i
    by_cases h : i ∈ s <;> simp [h]
  simp_rw [eval,Test,key]

variable (M : Layout P J) (b : J → K)

lemma ep_on_prod (F : Format P I) (G : Format P J) :
    p.on (F.prod G) (fun x => a x.1 * b x.2) = p.on F a + p.on G b :=
  p.mul (Ten.of F a) (Ten.of G b)

lemma ep_eval_prod_lower :
    p.eval L a + p.eval M b ≤ p.eval (L.prod M) (fun x => a x.1 * b x.2) := by
  refine p.ep_test_closed L a (isClosed_le (continuous_id'.add continuous_const) continuous_const)
    fun x hx => p.ep_test_closed M b (isClosed_le (continuous_const.add continuous_id') continuous_const)
      fun y hy => Test.le ?_
  change p.Test _ _ (x+y)
  obtain ⟨N,_,_,hx⟩ := hx.trial
  obtain ⟨N',_,_,hy⟩ := hy.trial
  obtain ⟨U,_,F,f,c,hf,hc,hx⟩ := hx.amplify (N × N') (by simp)
  obtain ⟨V,_,G,g,d,hg,hd,hy⟩ := hy.amplify (N × N') (by simp)
  refine Trial.test (N := N × N')
    ⟨U × V,inferInstance,F.prod G,fun w n => (f w.1 n,g w.2 n),c + d,?_,?_,?_⟩
  · intro _ _ _ h n
    exact ⟨hf h.1 n,hg h.2 n⟩
  · intro w
    simp only [Layout.prod_score,Finset.sum_add_distrib]
    exact add_le_add (hc _) (hd _)
  · rw [smul_add,WithBot.coe_add]
    refine (add_le_add hx hy).trans ?_
    simp only [Finset.prod_mul_distrib]
    rw [add_add_add_comm, ← p.ep_on_prod]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF
