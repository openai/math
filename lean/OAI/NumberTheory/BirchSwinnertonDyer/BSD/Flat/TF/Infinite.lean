module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.Sector

/-!
# Infinite arrays

Prices are suprema over finite rectangles. Selectors have rectangular
ranges, so many finite bounds pass directly. For example, to handle a
finite rectangle in the product of two arrays, select in each finite
coordinate range then take those arrays' product (alternatively, duplicate
both factors over the rectangle itself). Kernel actions restrict to
finite hulls by row-finiteness on the relevant terms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF

open BSD.H

variable {P Q K I J : Type} [Field K]
variable (p : TF P K)

variable {L : Layout P I} {M : Layout P J} {a : I → K} {b : J → K}

lemma ep_eval_select_price [Finite J] (f : J → I) (hf : M.fmt.Morph L.fmt f)
    (hb : ∀ j, b j = a (f j))
    (hc : ∀ j, b j ≠ 0 → M.score j ≤ L.score (f j)) :
    wbIncl (p.eval M b) ≤ p.price L a := by
  let s := f '' Set.univ
  have : Finite s := (Set.finite_univ.image f).to_subtype
  refine le_trans ?_ (p.eval_sub_le_price L a (M.fmt.rect_univ.image hf))
  apply wbIncl.monotone
  exact p.eval_select_impl (fun j => ⟨_,j,True.intro,rfl⟩) (fun _ _ _ e => hf e) hb hc

theorem price_select_impl (f : J → I) (hf : M.fmt.Morph L.fmt f)
    (hb : ∀ j, b j = a (f j))
    (hc : ∀ j, b j ≠ 0 → M.score j ≤ L.score (f j)) :
    p.price M b ≤ p.price L a :=
  price_le (fun _ _ hs => p.ep_eval_select_price _ (hf.comp (Format.morph_sub hs))
    (fun _ => hb _) (fun _ => hc _))

theorem price_mono_impl {L' : Layout P I} (he : L.fmt = L'.fmt)
    (h : ∀ i, a i ≠ 0 → L.score i ≤ L'.score i) :
    p.price L a ≤ p.price L' a :=
  p.price_select_impl id (by rw [he]; exact L'.fmt.morph_id) (fun _ => rfl) h

lemma ep_sum_subtype (f : I → K) {s : Set I}
    (h : Function.support f ⊆ s) :
    ∑ᶠ i, f i = ∑ᶠ i : s, f i := by
  rw [finsum_set_coe_eq_finsum_mem, finsum_mem_def]
  apply finsum_congr
  intro i
  by_cases hi : i ∈ s
  · rw [Set.indicator_of_mem hi]
  · rw [Set.indicator_of_notMem hi]
    exact of_not_not (fun g => hi (h g))

theorem price_kernel_impl {δ : ℝ} (k : I → J → K)
    (hs : (L.fmt.prod M.fmt).Sep (fun x => k x.1 x.2))
    (hc : ∀ i j, p.logVal (k i j) ≤ ↑(δ + L.score i - M.score j))
    (hf : ∀ j, (Function.support (fun i => a i * k i j)).Finite)
    (hb : ∀ j, b j = ∑ᶠ i, a i * k i j) :
    p.price M b ≤ p.price L a + δ := by
  apply price_le
  intro t _ ht
  let s := L.fmt.hull (⋃ j : t, Function.support (fun i => a i * k i j))
  have : Finite s := (L.fmt.finite_hull (Set.finite_iUnion fun _ => hf _)).to_subtype
  have hr : L.fmt.Rect s := L.fmt.rect_hull _
  refine le_trans ?_ (add_le_add_left (p.eval_sub_le_price L a hr) _)
  rw [← wbIncl_coe, ← wbIncl_add]
  apply wbIncl.monotone
  refine p.eval_kernel_impl _ _ _ _ (fun i j => k i j) ?_ (fun _ _ => hc _ _) ?_
  · refine hs.comp (fun x : s × t => (x.1,x.2)) ?_
    exact fun _ _ _ e => e
  · exact fun j => (hb j).trans (ep_sum_subtype _ fun _ hi =>
      L.fmt.subset_hull _ (Set.mem_iUnion.mpr ⟨j,hi⟩))

variable (L M a b)

theorem price_face_impl {G : Type} [AddCommMonoid G] [LinearOrder G]
    [IsOrderedCancelAddMonoid G]
    (d : I → G) (c : G) (hd : L.fmt.ASep d) (hs : ∀ i, a i ≠ 0 → d i ≤ c) :
    p.price L ({i | d i = c}.indicator a) ≤ p.price L a := by
  apply price_le
  intro s _ hr
  refine le_trans ?_ (p.eval_sub_le_price L a hr)
  apply wbIncl.monotone
  exact p.ep_eval_face _ _ _ c (hd.comp _ (Format.morph_sub hr)) (fun _ => hs _)

theorem price_eq_eval_impl [Finite I] :
    p.price L a = wbIncl (p.eval L a) := by
  refine le_antisymm (price_le (fun s _ hs => wbIncl.monotone ?_))
    (p.ep_eval_select_price id (L.fmt.morph_id) (fun _ => rfl) (fun _ _ => le_rfl))
  exact p.eval_select_impl _ (Format.morph_sub hs) (fun _ => rfl) (fun _ _ => le_rfl)

theorem entry_le_price_impl (i) :
    wbIncl (p.logVal (a i)) + L.score i ≤ p.price L a := by
  rw [← wbIncl_coe, ← wbIncl_add]
  refine le_trans ?_ (p.eval_sub_le_price L a (L.fmt.rect_singleton i))
  exact wbIncl.monotone (p.entry_le_eval_impl (L.sub (L.fmt.rect_singleton i))
    (fun j => a j) ⟨i,rfl⟩)

theorem price_eq_bot_impl : p.price L a = ⊥ ↔ a = 0 := by
  constructor
  · intro h
    ext i
    have := p.entry_le_price_impl L a i
    rw [← wbIncl_coe, ← wbIncl_add,h, ← wbIncl_bot, wbIncl.le_iff_le] at this
    simpa using this
  · rintro rfl
    apply le_bot_iff.mp
    apply price_le
    intro s _ hs
    change wbIncl (p.eval _ 0) ≤ _
    rw [(p.eval_eq_bot_impl _ _).mpr rfl, wbIncl_bot]

lemma ep_price_single [Subsingleton I] (i : I) :
    p.price L a = wbIncl (p.logVal (a i)) + L.score i := by
  refine le_antisymm ?_ (p.entry_le_price_impl ..)
  rw [price_eq_eval_impl, ← wbIncl_coe, ← wbIncl_add]
  apply wbIncl.monotone
  rw [p.ep_eval_on _ _ (c := L.score i)
    (fun j _ => congrArg _ (Subsingleton.elim j i)), ← p.scalar]
  apply add_le_add_left
  exact p.ep_on_read _ _ (Format.tiny P Unit) (fun _ => a i)
    (fun _ => ()) (Format.morph_const ()) (fun j => congrArg _ (Subsingleton.elim j i))

theorem price_tiny_impl [Subsingleton I] (c : ℝ) (i : I) :
    p.price (Layout.tiny P I c) a = wbIncl (p.logVal (a i)) + c :=
  p.ep_price_single (Layout.tiny P I c) a i

lemma add_price_bound (x y : EReal)
    (h : ∀ (s : Set I) [Finite s] (hs : L.fmt.Rect s),
      wbIncl (p.eval (L.sub hs) (fun i => a i)) + x ≤ y) :
    p.price L a + x ≤ y := by
  by_cases hx : x = ⊥
  · simp [hx]
  by_cases hy : y = ⊤
  · simp [hy]
  exact EReal.add_le_of_le_sub (price_le (fun _ _ hs =>
    (EReal.le_sub_iff_add_le (Or.inl hx) (Or.inr hy)).mpr (h _ hs)))

theorem price_prod_impl :
    p.price (L.prod M) (fun x => a x.1 * b x.2) = p.price L a + p.price M b := by
  apply le_antisymm
  · apply price_le
    intro s _ hs
    let hf := Format.morph_fst.comp (Format.morph_sub hs)
    let hg := Format.morph_snd.comp (Format.morph_sub hs)
    refine le_trans ?_ (add_le_add
      (p.ep_eval_select_price (M := L.pull hf) _ hf (fun _ => rfl) (fun _ _ => le_rfl))
      (p.ep_eval_select_price (M := M.pull hg) _ hg (fun _ => rfl) (fun _ _ => le_rfl)))
    rw [← wbIncl_add, ← eval_prod_impl]
    apply wbIncl.monotone
    exact p.eval_select_impl (fun i => (i,i)) (fun _ _ _ e => ⟨e,e⟩) (fun _ => rfl)
      (fun _ _ => le_rfl)
  · apply add_price_bound
    intro s _ hs
    rw [add_comm]
    apply add_price_bound
    intro t _ ht
    rw [add_comm, ← wbIncl_add, ← eval_prod_impl]
    exact p.ep_eval_select_price (fun x => (x.1,x.2)) (fun _ _ _ e => e)
      (fun _ => rfl) (fun _ _ => le_rfl)

lemma ep_price_equiv (e : I ≃ J)
    (he : ∀ x i j, L.fmt.agrees x i j ↔ M.fmt.agrees x (e i) (e j))
    (ha : ∀ i, a i = b (e i)) (hc : ∀ i, L.score i = M.score (e i)) :
    p.price L a = p.price M b := by
  apply le_antisymm
  · exact p.price_select_impl e (fun _ _ _ => (he ..).mp) ha (fun _ _ => (hc _).le)
  · refine p.price_select_impl e.symm ?_ (by simp [ha]) (by simp [hc])
    intro _ _ _ h
    rw [he]; simpa

lemma ep_price_scalar (x : K) (c : ℝ) :
    p.price (L.shift c) (x • a) = wbIncl (p.logVal x) + c + p.price L a := by
  rw [← p.price_tiny_impl (fun _ => x) c (), ← p.price_prod_impl]
  exact p.ep_price_equiv _ _ _ _ (Equiv.punitProd I).symm (by simp)
    (fun _ => rfl) (fun _ => add_comm ..)

theorem price_smul_impl (x : K) :
    p.price L (x • a) = wbIncl (p.logVal x) + p.price L a := by
  simpa [show L.shift 0 = L from Layout.ext rfl (by ext; simp)]
    using p.ep_price_scalar L a x 0

theorem price_shift_impl (c : ℝ) :
    p.price (L.shift c) a = p.price L a + c := by
  rw [add_comm]
  simpa using p.ep_price_scalar L a 1 c

theorem price_pi_impl {T : Type} [inst : Fintype T] {ι : T → Type}
    (L : ∀ t, Layout P (ι t)) (a : ∀ t, ι t → K) :
    p.price (Layout.pi L) (fun x => ∏ t, a t (x t)) = ∑ t, p.price (L t) (a t) := by
  revert T
  apply Fintype.induction_empty_option
  case h_empty =>
    intro ι L a
    rw [ep_price_single _ _ _ (fun t => t.elim)]
    simp
  case h_option =>
    intro T _ ih ι L a
    rw [Fintype.sum_option, ← ih (fun t => L (some t)) (fun t => a (some t)),
      ← price_prod_impl]
    refine p.ep_price_equiv _ _ _ _ Equiv.piOptionEquivProd ?_ ?_ ?_ <;>
      simp [Option.forall,Fintype.prod_option,Fintype.sum_option]
  case of_equiv =>
    intro T U _ e ih ι L a
    let := Fintype.ofEquiv U e.symm
    rw [← e.sum_comp (fun t => p.price (L t) (a t)),
      ← ih (fun t => L (e t)) (fun t => a (e t))]
    refine p.ep_price_equiv _ _ _ _ (Equiv.piCongrLeft' ι e.symm) ?_
      (fun x => (e.prod_comp (fun t => a t (x t))).symm)
      (fun x => (e.sum_comp (fun t => (L t).score (x t))).symm)
    intro _ _ _
    exact e.surjective.forall

lemma ep_wbIncl_sum {T : Type} (s : Finset T) (f : T → WithBot ℝ) :
    wbIncl (∑ t ∈ s, f t) = ∑ t ∈ s, wbIncl (f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => simp [h,ih]

theorem eval_pi_impl {T : Type} [Fintype T] {ι : T → Type} [∀ t, Finite (ι t)]
    (L : ∀ t, Layout P (ι t)) (a : ∀ t, ι t → K) :
    p.eval (Layout.pi L) (fun x => ∏ t, a t (x t)) = ∑ t, p.eval (L t) (a t) := by
  apply wbIncl.injective
  simp only [ep_wbIncl_sum, ← price_eq_eval_impl, price_pi_impl]

theorem price_pull_impl (g : Q → P) (L : Layout Q I) :
    (p.pull g).price L a = p.price (L.map g) a := by
  apply le_antisymm
  · apply price_le
    intro s _ hs
    rw [ep_eval_pull]
    exact p.ep_eval_select_price _ ((Format.morph_sub hs).map g)
      (fun _ => rfl) (fun _ _ => le_rfl)
  · apply price_le
    intro s _ hs
    have : Finite (L.fmt.hull s) := (L.fmt.finite_hull (Set.toFinite s)).to_subtype
    refine le_trans ?_ ((p.pull g).eval_sub_le_price L a (L.fmt.rect_hull s))
    rw [ep_eval_pull]
    apply wbIncl.monotone
    exact p.eval_select_impl (fun i => ⟨_,L.fmt.subset_hull _ i.2⟩)
      (fun _ _ _ e => e) (fun _ => rfl) (fun _ _ => le_rfl)

theorem price_pullCoeff_impl {k : Type} [Field k] (f : k →+* K) (a : I → k) :
    (p.pullCoeff f).price L a = p.price L (fun i => f (a i)) := by
  simp_rw [price, ep_eval_pullCoeff]

lemma ep_wbIncl_scale_le {u : ℝ} (x : WithBot ℝ) :
    wbIncl (wbScale u x) ≤ (u : EReal) * wbIncl x := by
  induction x <;> simp [-WithBot.coe_mul]

lemma ep_price_scale_le (u : ℝ) (hu : 0 < u) :
    (p.scale u hu).price (L.scale u) a ≤ u * p.price L a := by
  apply price_le
  intro s _ hs
  change wbIncl ((p.scale u hu).eval ((L.sub hs).scale u) _) ≤ _
  rw [ep_eval_scale]
  exact (ep_wbIncl_scale_le _).trans
    (mul_le_mul_of_nonneg_left (p.eval_sub_le_price L a hs) (by exact_mod_cast hu.le))

theorem price_scale_impl (u : ℝ) (hu : 0 < u) :
    (p.scale u hu).price (L.scale u) a = u * p.price L a := by
  refine le_antisymm (ep_price_scale_le ..) ?_
  have h := (p.scale u hu).ep_price_scale_le (L.scale u) a u⁻¹ (inv_pos.mpr hu)
  simp [scale_scale,hu.ne',
    show (L.scale u).scale u⁻¹ = L from Layout.ext rfl (by ext; simp [hu.ne'])] at h
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ (u:EReal) by exact_mod_cast hu.le)).trans ?_
  rw [← mul_assoc, ← EReal.coe_mul,mul_inv_cancel₀ hu.ne',EReal.coe_one,one_mul]

theorem sector_le_impl {N : Type} [Fintype N]
    {s : Set (N → I)} [Finite s] (hs : (Format.pi fun _ => L.fmt).Rect s)
    {c : ℝ} (hc : ∀ j ∈ s, c ≤ ∑ n, L.score (j n)) :
    wbIncl (p.on ((Format.pi fun _ => L.fmt).sub hs)
      (fun j => ∏ n, a (j.val n))) + c ≤
      Fintype.card N • p.price L a := by
  rw [← wbIncl_coe, ← wbIncl_add, ← eval_const_impl]
  have := p.price_pi_impl (fun _ : N => L) (fun _ => a)
  rw [Finset.sum_const, Finset.card_univ] at this
  rw [← this]
  exact p.ep_eval_select_price _ (Format.morph_sub hs)
    (fun _ => rfl) (fun i _ => hc _ i.2)

theorem exists_sector_impl {z : ℝ} (hz : (z:EReal) < p.price L a) :
    ∃ (N : Type) (_ : Fintype N) (_ : Nonempty N)
      (s : Set (N → I)) (_ : Finite s)
      (hs : (Format.pi fun _ => L.fmt).Rect s) (i : s),
    (∀ v : I → ℝ, L.fmt.ASep v → ∀ j ∈ s, ∑ n, v (j n) = ∑ n, v (i.val n)) ∧
    (∏ n, a (i.val n)) ≠ 0 ∧
    (↑(Fintype.card N * z : ℝ) : WithBot ℝ) <
      p.on ((Format.pi fun _ => L.fmt).sub hs) (fun j => ∏ n, a (j.val n)) +
      ↑(∑ n, L.score (i.val n)) := by
  by_contra hbad
  apply hz.not_ge
  apply price_le
  intro t _ ht
  apply wbIncl_le_coe.mpr
  apply eval_homog
  intro n _ J _ G f i hf h hi
  by_contra! hlo
  let g (j : J) (k) : I := (f j k).val
  let s := g '' Set.univ
  have hg : G.Morph (Format.pi fun _ => L.fmt) g := fun _ _ _ e => hf e
  have hs : (Format.pi fun _ => L.fmt).Rect s := G.rect_univ.image hg
  refine hbad ⟨Fin n,inferInstance,inferInstance,s,
    (Set.finite_univ.image g).to_subtype,hs,⟨g i,i,True.intro,rfl⟩,?_,?_,?_⟩
  · rintro v hv _ ⟨j,_,rfl⟩
    exact h j (hv.comp _ (Format.morph_sub ht))
  · exact Finset.prod_ne_zero_iff.mpr fun k _ => hi k
  · rw [Fintype.card_fin, ← nsmul_eq_mul, WithBot.coe_nsmul]
    refine hlo.trans_le (add_le_add_left ?_ _)
    exact p.ep_on_read _ _ _ _ (fun j => ⟨g j,j,True.intro,rfl⟩)
      (fun _ _ _ e => hg e) (fun _ => rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF
