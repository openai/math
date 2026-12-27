module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Infinite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Convex

/-!
# Sum and convexity

Ordinary LSE bound via expanding powers: at a score sector, use the
unscored ordinary sum bound on the words; each word sector bounded
by eval via selector and product.

For disjoint blocks we need the reverse LSE inequality. The unscored
sector also gives equality on the words. Thus per sector the word LSE
(on restricted words) is bounded by the whole powered-sum value.
Take LSE over sectors losing at most log number of stamps. In the other
direction LSE over sectors of each restricted word dominates the
unrestricted word by ordinary sum. Switch sums to conclude the inequality
with log loss; divide by power length and take limit.

Convexity via realizing layouts as pullbacks on a common finer format,
then tests homogeneous for all separable totals on that common format.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF

open BSD.H

variable {P Q K I J : Type} [Field K]
variable (p : TF P K)

variable {T : Type} [Fintype T]

section
variable [Finite I] {L : Layout P I}

lemma eval_sum_le_impl (s : Finset P) (hs : L.fmt.On s)
    (a : T → I → K) :
    p.eval L (fun i => ∑ t, a t i) ≤ lse (p.width s) (fun t => p.eval L (a t)) := by
  classical
  apply p.ep_eval_cap _ _ 0
  intro n _ r c hr hc
  rw [zero_mul, WithBot.coe_zero,add_zero, ← p.ep_on_sub _ _ hr]
  let G := (Format.pi fun _ => L.fmt).sub hr
  have hG : G.On s := fun _ h _ _ _ => hs _ h _ _
  let b (w : Fin n → T) (i : r) := ∏ k, a (w k) (i.val k)
  refine (add_le_add_left (p.ep_on_sum_le G hG _ b (fun _ => Fintype.prod_sum _)) _).trans ?_
  rw [← lse_add, ← lse_words]
  apply lse_mono
  intro w
  rw [← p.eval_pi_impl (fun _ => L) (fun k => a (w k))]
  refine p.ep_single_gain (Layout.pi fun _ => L)
    (fun i => ∏ k, a (w k) (i k)) G Subtype.val (Format.morph_sub hr) ?_
  exact fun i => hc _ i.2

lemma ep_lse_flip {S : Type} [Finite S] (w : ℝ) (a : S → T → WithBot ℝ) :
    lse w (fun s => lse w (fun t => a s t)) =
      lse w (fun t => lse w (fun s => a s t)) := by
  rw [← lse_prod w (fun i : S × T => a i.1 i.2),
      ← lse_prod w (fun i : T × S => a i.2 i.1)]
  exact lse_equiv _ _ _ (Equiv.prodComm ..) (fun _ => rfl)

lemma lse_sector_le (s : Finset P) (hn : s.Nonempty) (hs : L.fmt.On s)
    (a : T → I → K)
    (hd : ∀ x ∈ s, ∀ i j, L.fmt.agrees x i j →
      ∀ r t, a r i ≠ 0 → a t j ≠ 0 → r = t)
    (v : Set I) (hv : L.fmt.Rect v)
    (c : ℝ) (hc : ∀ i ∈ v, L.score i = c) :
    lse (p.width s) (fun t => p.eval L (v.indicator (a t))) ≤
      p.eval L (fun i => ∑ t, a t i) := by
  let G := L.fmt.sub hv
  have hG : G.On s := fun _ h _ _ => hs _ h _ _
  have he (t : T) :
      p.eval L (v.indicator (a t)) = p.on G (fun i => a t i) + c := by
    rw [p.ep_on_sub _ _ hv]
    exact p.ep_eval_on _ _ (fun i h => hc i (of_not_not (fun g => h (Set.indicator_of_notMem g _))))
  have key :
      p.on G (fun i => ∑ t, a t i) =
      lse (p.width s) (fun t => p.on G (fun i => a t i)) := by
    have : (fun i : v => ∑ t, a t i) = ∑ᶠ t, fun i : v => a t i := by
      ext; simp [finsum_eq_sum_of_fintype]
    rw [this]
    exact p.finsum_eq_lse (b := Box.of G) hn hG _
      (fun x hx _ _ _ _ ha hb e => hd x hx _ _ e _ _ ha hb)
  simp only [he,lse_add, ← key]
  exact p.ep_single_gain L (fun i => ∑ t, a t i) _ _ (Format.morph_sub hv)
    (fun i => (hc _ i.2).ge)

theorem eval_sum_impl (s : Finset P) (hn : s.Nonempty) (hs : L.fmt.On s)
    (a : T → I → K)
    (hd : ∀ x ∈ s, ∀ i j, L.fmt.agrees x i j →
      ∀ r t, a r i ≠ 0 → a t j ≠ 0 → r = t) :
    p.eval L (fun i => ∑ t, a t i) = lse (p.width s) (fun t => p.eval L (a t)) := by
  classical
  refine le_antisymm (p.eval_sum_le_impl s hs a)
    (ep_le_of_log_loss (p.width s * Nat.card I) (Nat.zero_lt_succ 0) ?_)
  intro n _ _
  let M := Layout.pi (fun _ : Fin n => L)
  have hM : M.fmt.On s := Format.pi_on fun _ => hs
  let b (w : Fin n → T) (i : Fin n → I) := ∏ k, a (w k) (i k)
  let := Fintype.ofFinite (Stamps L.fmt n)
  rw [← lse_words]
  have hsplit (w : Fin n → T) :
      ∑ k, p.eval L (a (w k)) ≤
        lse (p.width s) (fun c : Stamps L.fmt n => p.eval M ((ep_fiber L.fmt c).indicator (b w))) := by
    calc
      _ = p.eval M (b w) := (p.eval_pi_impl (fun _ => L) (fun k => a (w k))).symm
      _ = p.eval M (fun i => ∑ c, (ep_fiber L.fmt c).indicator (b w) i) :=
        congrArg _ (funext (ep_fiber_sum L.fmt _))
      _ ≤ _ := p.eval_sum_le_impl s hM _
  refine (lse_mono _ hsplit).trans ?_
  rw [ep_lse_flip]
  apply lse_stamps_le _ (p.width_nonneg s)
  intro c
  refine (p.lse_sector_le s hn hM b ?_ _ (ep_fiber_rect L.fmt c) (M.score c.out)
    (fun i hi => ep_same_fiber hi (show c.out ∈ ep_fiber L.fmt c from c.out_eq) L.sep)).trans ?_
  · intro x hx i j e r t hi hj
    exact funext fun k => hd x hx _ _ (e k) _ _
      (Finset.prod_ne_zero_iff.mp hi k (Finset.mem_univ k))
      (Finset.prod_ne_zero_iff.mp hj k (Finset.mem_univ k))
  · have hsum := p.eval_pi_impl (fun _ : Fin n => L) (fun _ i => ∑ t, a t i)
    simp only [Fintype.prod_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at hsum
    exact hsum.le

lemma ep_eval_singleton [DecidableEq I] (L : Layout P I) (i : I) :
    p.eval L (fun j => if i = j then 1 else 0) = ↑(L.score i) := by
  apply le_antisymm
  · let F := Format.tiny P Unit
    have h : p.eval (F.layout (L.score i)) (fun _ => 1) = ↑(L.score i) := by
      rw [eval_const_impl]
      change p (Ten.scalar 1) + _ = _
      simp
    rw [← h]
    refine (p.eval_kernel_impl (F.layout (L.score i)) (fun _ => 1) _ _ (δ := 0)
      (fun _ j => if i = j then 1 else 0) ?_ ?_ ?_).trans (by simp)
    · exact Format.Sep.delta _ _ (Format.morph_const _) Format.morph_snd
    · intro _ j
      by_cases e : i = j <;> simp [e]
    · simp [finsum_eq_sum_of_fintype]
  · simpa using p.entry_le_eval_impl L (fun j => if i = j then 1 else 0) i

theorem eval_wire_impl [DecidableEq I] (x y : P) (c d : I → ℝ) :
    p.eval ((Layout.leg x c).prod (Layout.leg y d))
      (fun i => if i.1 = i.2 then 1 else 0) =
    lse (p.dist x y) (fun i => ↑(c i + d i)) := by
  classical
  let := Fintype.ofFinite I
  have he : (fun i : I × I => if i.1 = i.2 then (1:K) else 0) =
      (fun i : I × I => ∑ t, if (t,t) = i then (1:K) else 0) := by
    ext ⟨r,t⟩
    simp [ite_and]
  rw [he,p.eval_sum_impl {x,y} (by simp) _ (fun t i => if (t,t) = i then 1 else 0)]
  · simp only [width_pair,ep_eval_singleton]; rfl
  · intro z hz i j e r t hi hj
    simp at hi hj
    subst i j
    simp at hz
    rcases hz with rfl | rfl
    · exact e.1 rfl
    · exact e.2 rfl
  · exact (Format.leg_on (by simp) _).prod (Format.leg_on (by simp) _)

end

theorem price_sum_le_impl {L : Layout P I}
    (s : Finset P) (hs : L.fmt.On s)
    (a : T → I → K) (c : T → WithBot ℝ)
    (hc : ∀ t, p.price L (a t) ≤ wbIncl (c t)) :
    p.price L (fun i => ∑ t, a t i) ≤ wbIncl (lse (p.width s) c) := by
  apply price_le
  intro r _ hr
  apply wbIncl.monotone
  refine (p.eval_sum_le_impl (L := L.sub hr) s (fun _ h _ _ => hs _ h _ _) _).trans ?_
  exact lse_mono _ fun t => wbIncl.le_iff_le.mp ((p.eval_sub_le_price L (a t) hr).trans (hc t))

theorem price_leg_impl (x : P) (c : I → ℝ) (a : I → K) :
    p.price (Layout.leg x c) a = ⨆ i, wbIncl (p.logVal (a i)) + ↑(c i) := by
  apply le_antisymm _ (iSup_le (fun i => p.entry_le_price_impl (Layout.leg x c) a i))
  apply EReal.le_of_forall_lt_iff_le.mp
  intro z hz
  refine le_trans (p.price_kernel_impl (L := Layout.tiny P Unit 0) (a := fun _ => 1)
    (δ := z) (fun _ i => a i) ?_ ?_ (fun _ => Set.toFinite _) ?_) ?_
  · apply Format.Local.sep (p := x)
    exact fun _ _ e => congrArg a (e.2 rfl)
  · intro _ i
    have hi : wbIncl (p.logVal (a i)) + c i ≤ ↑z := (iSup_le_iff.mp hz.le) i
    simpa only [Layout.tiny_score,Layout.leg_score, add_zero, ← EReal.coe_sub,
      wbIncl_le_coe] using (EReal.le_sub_iff_add_le (.inl (by simp)) (.inl (by simp))).mpr hi
  · simp [finsum_eq_sum_of_fintype]
  · rw [price_tiny_impl _ _ _ ()]
    simp

section
variable [PseudoMetricSpace P] (hp : p.Realizes) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
include hp hu

lemma pull_interp_on [Finite I] (F : Format (Ride P u) I) (a : I → K) :
    (p.pull Ride.z).on F a ≤
      wbScale (1-u) ((p.pull Ride.x).on F a) + wbScale u ((p.pull Ride.y).on F a) := by
  unfold TF.on
  simp only [pull_apply]
  by_cases h : (Ten.of F a).NZ
  · rw [← p.coe_real (by simpa : ((Ten.of F a).push Ride.z).NZ),
      ← p.coe_real (by simpa : ((Ten.of F a).push Ride.x).NZ),
      ← p.coe_real (by simpa : ((Ten.of F a).push Ride.y).NZ),
      wbScale_coe,wbScale_coe, ← WithBot.coe_add, WithBot.coe_le_coe]
    refine p.convex _ _ _ _ hu (fun r => ?_) (fun r => ?_)
    · rw [hp,hp,r.step.1]
    · rw [hp,hp,_root_.dist_comm,r.step.2]
  · rw [(p.eq_bot_iff _).mpr (by simpa)]
    exact bot_le

variable (F : Format (Ride P u) I) {x y z : I → ℝ}
  (hx : F.ASep x) (hy : F.ASep y) (hz : F.ASep z)
  (h : ∀ i, z i = (1-u)*x i + u*y i)
include h

lemma pull_interp_eval [Finite I] (a : I → K) :
    (p.pull Ride.z).eval ⟨F,z,hz⟩ a ≤
      wbScale (1-u) ((p.pull Ride.x).eval ⟨F,x,hx⟩ a) +
      wbScale u ((p.pull Ride.y).eval ⟨F,y,hy⟩ a) := by
  apply eval_homog
  intro n _ J _ G f i hf hs _
  have ha := wbScale_mono (sub_nonneg.mpr hu.2)
    ((p.pull Ride.x).trial_fin ⟨F,x,hx⟩ a f hf (fun j => (hs j hx).ge))
  have hb := wbScale_mono hu.1
    ((p.pull Ride.y).trial_fin ⟨F,y,hy⟩ a f hf (fun j => (hs j hy).ge))
  rw [smul_add, ← ep_scale_nsmul, ← ep_scale_nsmul]
  refine le_trans ?_ (add_le_add ha hb)
  rw [wbScale_add,wbScale_add,wbScale_coe,wbScale_coe,add_add_add_comm, ← WithBot.coe_add]
  exact add_le_add (p.pull_interp_on hp hu _ _)
    (by simp [h, Finset.sum_add_distrib,Finset.mul_sum])

lemma pull_interp_price (a : I → K) :
    (p.pull Ride.z).price ⟨F,z,hz⟩ a ≤
      ↑(1-u) * (p.pull Ride.x).price ⟨F,x,hx⟩ a +
      u * (p.pull Ride.y).price ⟨F,y,hy⟩ a := by
  apply price_le
  intro s _ hs
  have hle := p.pull_interp_eval hp hu (F.sub hs) (hx.comp _ (Format.morph_sub hs))
    (hy.comp _ (Format.morph_sub hs)) (hz.comp _ (Format.morph_sub hs))
    (fun _ => h _) (fun i => a i)
  refine (wbIncl.monotone hle).trans ?_
  rw [wbIncl_add]
  apply add_le_add
  · exact (ep_wbIncl_scale_le _).trans (mul_le_mul_of_nonneg_left
      (eval_sub_le_price _ ⟨F,x,hx⟩ a hs) (by exact_mod_cast sub_nonneg.mpr hu.2))
  · exact (ep_wbIncl_scale_le _).trans (mul_le_mul_of_nonneg_left
      (eval_sub_le_price _ ⟨F,y,hy⟩ a hs) (by exact_mod_cast hu.1))
end

variable [PseudoMetricSpace P] (hp : p.Realizes) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
  {L M N : Layout P I}
include hp hu

theorem eval_interp_impl [Finite I] (h : Layout.Interp u L M N) (a : I → K) :
    p.eval N a ≤ wbScale (1-u) (p.eval L a) + wbScale u (p.eval M a) := by
  cases L; cases M; cases N
  obtain ⟨⟨F,rfl,rfl,rfl,hx,hy,hz⟩,he⟩ := h
  have := p.pull_interp_eval hp hu F hx hy hz he a
  rw [ep_eval_pull,ep_eval_pull,ep_eval_pull] at this
  exact this

theorem price_interp_impl (h : Layout.Interp u L M N) (a : I → K) :
    p.price N a ≤ ↑(1-u) * p.price L a + u * p.price M a := by
  cases L; cases M; cases N
  obtain ⟨⟨F,rfl,rfl,rfl,hx,hy,hz⟩,he⟩ := h
  have := p.pull_interp_price hp hu F hx hy hz he a
  rw [price_pull_impl,price_pull_impl,price_pull_impl] at this
  exact this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF
