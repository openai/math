module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Stack
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! On inputs homogeneous for a separable grading by a finite abelian group,
a separable map obeys a price rule charging only its worst operator norm
per grade. Application to weighted readings, width monotonicity,
and soft (LSE) bound for ordinary sums (`ordinary`, `finsum_le_lse`,
`add_le`). Ordinary API parallels TF. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.H BSD.Flat
open scoped ComplexConjugate _root_.Matrix

variable {E K G I : Type} {b c : Box E} {lam : ℝ}

namespace BSD.Flat.Ker
variable [CommSemiring K]

def preWeight (k : Ker b c K) {w : b.I → K} (h : b.fmt.Sep w) :
    Ker b c K where
  val i j := w i * k.val i j
  sep := h.fst.mul k.sep

@[simp]
theorem preWeight_act (k : Ker b c K) {w : b.I → K} (h : b.fmt.Sep w) (x) :
    (k.preWeight h).act x = k.act (w * x) := by
  funext
  exact finsum_congr fun _ => (mul_left_comm ..).trans (mul_assoc ..).symm

end BSD.Flat.Ker

variable [AddCommGroup G]

namespace BSD.Ad

theorem parseval [Fintype G] (v : G → ℂ) :
    ∑ χ : AddChar G ℂ, ‖∑ g, χ g * v g‖ ^ 2 = Fintype.card G * ∑ g, ‖v g‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj', map_sum, map_mul, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1; funext g
  rw [Finset.sum_comm]
  have eq (g' : G) (χ : AddChar G ℂ) :
      χ g * v g * (conj (χ g') * conj (v g')) =
      χ (g - g') * (v g * conj (v g')) := by
    rw [sub_eq_add_neg, χ.map_add_eq_mul, χ.map_neg_eq_conj]; ring
  simp_rw [eq, ← Finset.sum_mul, AddChar.sum_apply_eq_ite]
  simp [sub_eq_zero, ite_mul]

theorem parseval_l2 [Fintype G] [Finite I] (v : G → I → ℂ) :
    ∑ χ : AddChar G ℂ, l2 (∑ g, χ g • v g) ^ 2 = Fintype.card G * ∑ g, l2 (v g) ^ 2 := by
  let := Fintype.ofFinite I
  simp only [l2_sq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm, Finset.sum_comm (γ := G), Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => parseval (fun g => v g i))

namespace Price
variable [Finite G] [PseudoMetricSpace E] (P : Price E lam)

/-- Dephasing permits checking a Kraus norm bound grade by grade. -/
theorem graded {d : b.I → G} (hd : b.fmt.ASep d)
    [Fintype I] {c : I → Box E} (k : ∀ i, Ker b (c i) ℂ)
    {r : ℝ} (hr : 0 ≤ r)
    (bound : ∀ (g : G) (y : b.I → ℂ), (∀ j, y j ≠ 0 → d j = g) →
      ∑ i, l2 ((k i).act y) ^ 2 ≤ (r * l2 y) ^ 2)
    {x : b.I → ℂ} (hx : ∀ j, x j ≠ 0 → d j = 0) :
    lse (lam / 2) (fun i => P ((c i).tensor ((k i).act x))) ≤
      P (b.tensor x) + fee lam r := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite b.I
  have sep (χ : AddChar G ℂ) : b.fmt.Sep (fun j => χ (d j)) := by
    intro s i j; rw [← χ.map_add_eq_mul, ← χ.map_add_eq_mul, hd]
  let k' (p : AddChar G ℂ × I) := (k p.2).preWeight (sep p.1)
  have bound' (y) :
      ∑ p, l2 ((k' p).act y) ^ 2 ≤ (r * √(Fintype.card G) * l2 y) ^ 2 := by
    let v (g : G) j := if d j = g then y j else 0
    have e : ∑ g, l2 (v g) ^ 2 = l2 y ^ 2 := by
      simp only [l2_sq]
      rw [Finset.sum_comm]; simp [v, apply_ite]
    have B (i) : ∑ χ, l2 ((k' (χ,i)).act y) ^ 2 =
        Fintype.card G * ∑ g, l2 ((k i).act (v g)) ^ 2 := by
      rw [← parseval_l2]
      simp only [k', Ker.preWeight_act, ← Ker.act_smul, ← Ker.act_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      congr 3
      funext; simp [v, mul_ite]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [B]
    rw [← Finset.mul_sum, Finset.sum_comm, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      mul_comm (r^2), mul_assoc, ← e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [← mul_pow]; exact bound g _ (fun j => by by_cases h : d j = g <;> simp [v, h])
  have B := P.kraus_le k' (by positivity) bound' x
  rw [lse_prod, fee_mul _ hr] at B
  have e (χ : AddChar G ℂ) : (fun j => χ (d j)) * x = x := by
    funext j; by_cases h : x j = 0
    · simp [h]
    · simp [hx j h]
  simp only [k', Ker.preWeight_act, e] at B
  rw [lse_const _ P.halfPos.le, ← add_assoc, Nat.card_eq_fintype_card, AddChar.card_eq,
    ← fee_half_sq lam (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
    fee_of_pos (lam/2) (by positivity)] at B
  exact (WithBot.add_le_add_iff_right WithBot.coe_ne_bot).mp B

theorem graded_act {d : b.I → G} (hd : b.fmt.ASep d)
    (k : Ker b c ℂ) {r : ℝ} (hr : 0 ≤ r)
    (bound : ∀ (g : G) (y : b.I → ℂ), (∀ j, y j ≠ 0 → d j = g) →
      l2 (k.act y) ^ 2 ≤ (r * l2 y) ^ 2)
    {x : b.I → ℂ} (hx : ∀ j, x j ≠ 0 → d j = 0) :
    P (c.tensor (k.act x)) ≤ P (b.tensor x) + fee lam r := by
  have := P.graded hd (fun _ : Unit => k) hr (by simpa using bound) hx
  rwa [lse_singleton _ _ ()] at this

theorem graded_read_weight {d : b.I → G} (hd : b.fmt.ASep d)
    {f} (hf : b.fmt.Morph c.fmt f) {w : b.I → ℂ} (hw : b.fmt.Sep w)
    {r : ℝ} (hr : 0 ≤ r)
    (bound : ∀ (s : Finset b.I) (j g), (∀ i ∈ s, f i = j ∧ d i = g) →
      ∑ i ∈ s, ‖w i‖ ^ 2 ≤ r ^ 2)
    {x : b.I → ℂ} (hx : ∀ j, x j ≠ 0 → d j = 0) :
    P (c.tensor ((Ker.delta ℂ f hf).act (w * x))) ≤ P (b.tensor x) + fee lam r := by
  classical
  let := Fintype.ofFinite b.I
  let := Fintype.ofFinite c.I
  rw [← Ker.preWeight_act _ hw]
  refine P.graded_act hd _ hr ?_ hx
  intro g y hy
  let t := Finset.univ.filter (fun i => d i = g)
  have off (i) (hi : i ∉ t) : y i = 0 := by
    contrapose! hi; simp [t, hy _ hi]
  have e : l2 y ^ 2 = ∑ i ∈ t, ‖y i‖ ^ 2 := by
    rw [l2_sq]
    exact (Finset.sum_subset (Finset.subset_univ t) (fun i _ h => by simp [off i h])).symm
  rw [Ker.preWeight_act, l2_sq, mul_pow, e, ← Finset.sum_fiberwise t f, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Ker.act_apply, finsum_eq_sum_of_fintype, ← Finset.sum_subset (Finset.subset_univ t)
    (by intro i _ h; simp [off i h])]
  simp only [Ker.delta_val, Pi.mul_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans
  simp_rw [norm_mul]
  refine (Finset.sum_mul_sq_le_sq_mul_sq ..).trans ?_
  exact mul_le_mul_of_nonneg_right (bound _ j g (by simp [t, and_comm]))
    (by positivity)

theorem graded_read {d : b.I → G} (hd : b.fmt.ASep d)
    {f} (hf : b.fmt.Morph c.fmt f)
    {r : ℝ} (hr : 0 ≤ r)
    (bound : ∀ (s : Finset b.I) (j g), (∀ i ∈ s, f i = j ∧ d i = g) →
      s.card ≤ r ^ 2)
    {x : b.I → ℂ} (hx : ∀ j, x j ≠ 0 → d j = 0) :
    P (c.tensor ((Ker.delta ℂ f hf).act x)) ≤ P (b.tensor x) + fee lam r := by
  have := P.graded_read_weight hd hf (w := 1) (Format.Sep.const _) hr (by simpa using bound) hx
  rwa [one_mul] at this

theorem graded_read_injective {d : b.I → G} (hd : b.fmt.ASep d)
    {f} (hf : b.fmt.Morph c.fmt f)
    (hi : ∀ i j, d i = d j → f i = f j → i = j)
    {x : b.I → ℂ} (hx : ∀ j, x j ≠ 0 → d j = 0) :
    P (c.tensor ((Ker.delta ℂ f hf).act x)) ≤ P (b.tensor x) := by
  have := P.graded_read hd hf zero_le_one ?_ hx
  · simpa using this
  intro s j g h
  simpa [Finset.card_le_one] using (show s.card ≤ 1 from Finset.card_le_one.mpr
    fun i hi' k hk => hi i k ((h _ hi').2.trans (h _ hk).2.symm)
      ((h _ hi').1.trans (h _ hk).1.symm))

end Price
end BSD.Ad

variable {L : Type}

namespace BSD.Flat.Box

/-- Given local tags on an index, grade by differences from the distinguished
tag. We may encode any finite tag alphabet into a finite abelian group. -/
theorem tag_grade {p : I → E} (i₀ : I)
    (t : I → b.I → L) (ht : ∀ i, b.fmt.Local (p i) (t i)) :
    ∃ d : b.I → I → L → Fin 2, b.fmt.ASep d ∧
      (∀ x, (∀ i, t i x = t i₀ x) → d x = 0) ∧
      (∀ x y, d x = d y → t i₀ x = t i₀ y → ∀ i, t i x = t i y) := by
  classical
  let f : L → L → Fin 2 := fun i j => if i = j then 1 else 0
  have hinj : Function.Injective f := by
    intro i j h; simpa [f] using congrFun h j
  refine ⟨fun x i => f (t i x) + - f (t i₀ x), ?_, ?_, ?_⟩
  · intro s x y
    funext i
    have h : b.fmt.ASep (fun x => f (t i x) + - f (t i₀ x)) :=
      (Format.Local.asep (p := p i) (fun _ _ e => congrArg f (ht i e))).add
        (Format.Local.asep (p := p i₀) (fun _ _ e => congrArg (- f ·) (ht i₀ e)))
    exact h s x y
  · intro x h
    funext i; simp [h i]
  · intro x y h e i
    apply hinj
    simpa [e] using congrFun h i

end BSD.Flat.Box

namespace BSD.Ad.Price
variable [PseudoMetricSpace E] (P : Price E lam)

theorem diag_mono {s t : Finset E} (hs : s.Nonempty) (hst : s ⊆ t) (L : Type) [Finite L] :
    P (Ten.diag ℂ s L) ≤ P (Ten.diag ℂ t L) := by
  classical
  let u := Ten.diag ℂ t L
  let v := Ten.diag ℂ s L
  let inc : s → t := Set.inclusion hst
  let f (x : u.I) : v.I := fun p => x (inc p)
  have hf : u.fmt.Morph v.fmt f := fun _ _ _ h p e => h (inc p) e
  let i : s := hs.to_subtype.some
  obtain ⟨d,hd,h₀,hinj⟩ := Box.tag_grade (b := u.toBox) (p := (↑)) (inc i)
    (fun p x => x p) (fun p _ _ h => h p rfl)
  have e : v.val = (Ker.delta ℂ f hf).act u.val := by
    funext j
    rw [Ten.diag_val, Ker.act_apply]
    rw [finsum_eq_single _ (α := u.I) (fun _ => j i)]
    · rw [Ker.delta_val, Ten.diag_const, one_mul]
      exact if_congr ⟨by rintro ⟨l,rfl⟩; rfl, fun h => ⟨_, h.symm⟩⟩ rfl rfl
    · intro x hx
      contrapose! hx
      obtain ⟨hu,hf⟩ := mul_ne_zero_iff.mp hx
      simp [u, Ten.diag_val] at hu; simp [Ker.delta_val] at hf
      subst j
      obtain ⟨l,rfl⟩ := hu
      rfl
  refine (P.apply_mk_congr e).trans_le <| P.graded_read_injective hd hf
    (fun x y h g => funext (hinj _ _ h (congrFun g i))) ?_
  intro x hx
  simp [u, Ten.diag_val] at hx
  obtain ⟨l,rfl⟩ := hx
  exact h₀ _ (fun _ => rfl)

theorem width_mono : Monotone P.width := by
  intro s t h
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [P.width_empty]; exact P.width_nonneg t
  exact div_le_div_of_nonneg_right
    (P.real_le (Ten.diag_nz _ _) (P.diag_mono hs h Bool)) log_two_pos.le

/-- A weighted ordinary sum, via charging the erasure map from
the synchronized stack. -/
theorem weighted_le {s : Finset E} (hs : s.Nonempty) (hb : b.On s)
    [Finite L] (w : L → ℂ) (x : L → b.I → ℂ) :
    P (b.tensor (∑ᶠ l, w l • x l)) ≤
    lse (P.width s) (fun l => P (b.tensor (x l))) + fee lam (l2 w) := by
  let c := b.prod (Box.legs ((↑) : s → E) (fun _ => L))
  let B : Box.Blocks s (fun _ : L => b) c := {
    ne := hs
    on := hb.prod (Format.legs_on fun p => p.property)
    emb l := ⟨fun i => (i,fun _ => l), ⟨And.left,fun h => ⟨h, fun _ _ => rfl⟩⟩⟩
    disjoint h e := e.2 ⟨_,h⟩ rfl
  }
  rw [← P.stack (u := c.tensor (B.stack x)) ⟨B,rfl⟩]
  have hf : c.fmt.Morph b.fmt Prod.fst := Format.morph_fst
  let p : s := hs.to_subtype.some
  obtain ⟨d,hd,h₀,hinj⟩ := Box.tag_grade (b := c) (p := (↑)) p (fun q i => i.2 q)
    (fun q _ _ h => h.2 q rfl)
  have hw : c.fmt.Sep (fun i => w (i.2 p)) :=
    Format.Local.sep (p := (p:E)) (fun _ _ e => congrArg _ (e.2 p rfl))
  have e := B.act_stack ((Ker.delta ℂ Prod.fst hf).preWeight hw)
    (fun l => w l • Ker.id b ℂ) (fun _ _ _ => rfl) x
  simp only [Ker.preWeight_act, Ker.smul_act, Ker.act_id] at e
  rw [← e]
  refine P.graded_read_weight hd hf hw (l2_nonneg _) ?_ ?_
  · classical
    let := Fintype.ofFinite L
    intro t j g h
    rw [l2_sq, ← Finset.sum_image (f := fun l => ‖w l‖ ^ 2) (g := fun i : c.I => i.2 p)]
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    · intro i hi k hk he
      exact Prod.ext ((h _ hi).1.trans (h _ hk).1.symm)
        (funext (hinj _ _ ((h _ hi).2.trans (h _ hk).2.symm) he))
  · intro i hi
    obtain ⟨⟨l,j⟩,rfl⟩ : i ∈ Set.range B.index := by
      by_contra hr; exact hi (B.stack_of_not_mem _ hr)
    exact h₀ _ (fun _ => rfl)

end BSD.Ad.Price

namespace BSD.Ad

variable {u v : ℝ} {J : Type*} {x : WithBot ℝ} {f : J → WithBot ℝ}

theorem fee_nonpos (hu : 0 ≤ u) {a} (ha : a ≤ 1) :
    fee u a ≤ 0 :=
  (fee_mono hu ha).trans_eq (fee_one _)

theorem fee_antitone {a} (ha : a ≤ 1) (h : u ≤ v) :
    fee v a ≤ fee u a := by
  obtain ⟨b,hb,rfl⟩ := exists_nonneg_add_of_le h
  rw [fee_add_left]
  exact add_le_of_nonpos_right (fee_nonpos hb ha)

theorem lse_le_of_weights [Fintype J] (hu : 0 ≤ u) {p : J → ℝ}
    (hp : ∀ i, 0 ≤ p i) (h₁ : ∑ i, p i ≤ 1)
    (h : ∀ i, f i ≤ x + fee u (p i)) :
    lse u f ≤ x := by
  apply (lse_mono _ h).trans
  rw [add_lse]
  apply add_le_of_nonpos_right
  rcases hu.eq_or_lt with he|hu
  · subst u
    exact (lse_zero_le ..).mpr (fun i => fee_nonpos le_rfl
      ((Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)).trans h₁))
  rw [← fee_sum hu hp]; exact fee_nonpos hu.le h₁

theorem lse_le_iff_weights [Fintype J] (hu : 0 < u) :
    lse u f ≤ x ↔ ∃ p : J → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i ≤ 1 ∧
      (∀ i, f i ≤ x + fee u (p i)) := by
  refine ⟨fun h => ?_, fun ⟨_,hp,h₁,h⟩ => lse_le_of_weights hu.le hp h₁ h⟩
  induction x with
  | bot =>
    exact ⟨fun _ => 0, fun _ => le_rfl, by simp, fun i =>
      ((le_lse _ f i).trans h).trans bot_le⟩
  | coe a =>
    let p (i) : ℝ := wbExpScaled u hu (↑(-a) + f i)
    have hp i : 0 ≤ p i := by unfold p; positivity
    have e i : fee u (p i) = ↑(-a) + f i := fee_wbExpScaled ..
    refine ⟨p,hp,?_,fun i => ?_⟩
    · rw [← fee_le_iff hu zero_le_one, fee_one, fee_sum hu hp]
      simp_rw [e]
      rw [add_lse]
      exact (add_le_add le_rfl h).trans_eq (by rw [← WithBot.coe_add]; simp)
    · rw [e, ← add_assoc, ← WithBot.coe_add]
      simp

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.lse_mono_left [Finite J] (h : u ≤ v) (f : J → WithBot ℝ) :
    lse u f ≤ lse v f := by
  rcases le_or_gt u 0 with hu|hu
  · exact (lse_nonpos_le hu ..).mpr (le_lse _ _)
  let := Fintype.ofFinite J
  obtain ⟨p,hp,h₁,hf⟩ := (lse_le_iff_weights (f := f) (hu.trans_le h)).mp le_rfl
  exact lse_le_of_weights hu.le hp h₁ (fun i => (hf i).trans <| add_le_add le_rfl
    (fee_antitone ((Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)).trans h₁) h))

namespace Price
variable [PseudoMetricSpace E] (P : Price E lam) {s : Finset E}

@[simp]
theorem tensor_zero (b : Box E) : P (b.tensor 0) = ⊥ :=
  (P.eq_bot_iff _).mpr fun h => h rfl

theorem ordinary [Finite L] (hs : s.Nonempty) (hb : b.On s) (y : L → b.I → ℂ) :
    P (b.tensor (∑ᶠ l, y l)) ≤
      lse (P.width s + lam / 2) (fun l => P (b.tensor (y l))) := by
  let := Fintype.ofFinite L
  generalize he : lse (P.width s + lam / 2) (fun l => P (b.tensor (y l))) = a
  obtain ⟨p,hp,h₁,h⟩ := (lse_le_iff_weights (add_pos (P.width_pos hs) P.halfPos)).mp he.le
  let w (l) : ℂ := ↑(√(p l))
  have e l : ‖w l‖ ^ 2 = p l := by simp [w, Real.sq_sqrt (hp l)]
  have aux (l) : ∃ z : b.I → ℂ, y l = w l • z ∧ P (b.tensor z) ≤ a + fee (P.width s) (p l) := by
    specialize h l
    rw [fee_add_left, ← add_assoc, ← e l, fee_half_sq lam (norm_nonneg _), e l] at h
    by_cases hn : w l = 0
    · rw [hn, norm_zero, fee_zero, WithBot.add_bot, le_bot_iff, eq_bot_iff] at h
      exact ⟨0, by rw [smul_zero]; exact not_not.mp h, by simp⟩
    obtain ⟨z,hz⟩ : ∃ z, y l = w l • z := ⟨_,(smul_inv_smul₀ hn _).symm⟩
    rw [hz, P.apply_tensor_smul, add_comm, WithBot.add_le_add_iff_right (by simp [hn])] at h
    exact ⟨z,hz,h⟩
  choose z hz hprice using aux
  simp_rw [hz]
  refine (P.weighted_le hs hb w z).trans
    (by
      apply le_trans (add_le_of_nonpos_right ?_) (lse_le_of_weights (P.width_nonneg s) hp h₁ hprice)
      apply fee_nonpos P.pos.le
      rw [← sq_le_sq₀ (l2_nonneg _) zero_le_one, l2_sq]
      simpa only [e, one_pow] using h₁)

theorem of_empty (t : Ten E ℂ) (ht : t.On ∅) : P t = fee lam t.frob := by
  have : Subsingleton t.I := ⟨fun _ _ => t.fmt.sep (fun p => ht _ (by simp) ..)⟩
  exact P.sep_eq (fun _ _ _ => congrArg₂ _ (congrArg _ (Subsingleton.elim ..))
    (congrArg _ (Subsingleton.elim ..)))

/-- Width for ordinary sums. -/
def slope (s : Finset E) : ℝ := max lam (P.width s + lam / 2)

theorem slope_pos (s) : 0 < P.slope s := P.pos.trans_le (le_max_left ..)

theorem slope_of_nonempty (hs : s.Nonempty) : P.slope s = P.width s + lam / 2 :=
  max_eq_right (by linarith [P.half_le_width hs])

@[simp] theorem slope_empty : P.slope ∅ = lam := by
  simpa [slope] using (half_lt_self P.pos).le

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.l2_sum_le {N J : Type*} [Finite N] (s : Finset J) (f : J → N → ℂ) :
    l2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (l2_add_le ..).trans (add_le_add le_rfl ih)

variable [Finite L]

theorem finsum_le_lse (hb : b.On s) (y : L → b.I → ℂ) :
    P (b.tensor (∑ᶠ l, y l)) ≤ lse (P.slope s) (fun l => P (b.tensor (y l))) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · let := Fintype.ofFinite L
    have e (x) : P (b.tensor x) = fee lam (l2 x) := P.of_empty _ hb
    simp only [e, P.slope_empty, finsum_eq_sum_of_fintype]
    rw [← fee_sum P.pos (fun _ => l2_nonneg _)]
    exact fee_mono P.pos.le (l2_sum_le ..)
  rw [P.slope_of_nonempty hs]
  exact P.ordinary hs hb y

theorem finsum_le (hb : b.On s) (u : L → b.I → ℂ)
    {x} (h : ∀ l, P (b.tensor (u l)) ≤ x) :
    P (b.tensor (∑ᶠ l, u l)) ≤ x + ↑(P.slope s * Real.log (Nat.card L)) :=
  (P.finsum_le_lse hb u).trans <| lse_le (P.slope_pos s).le h

theorem exists_finsum_le [Nonempty L] (hb : b.On s) (u : L → b.I → ℂ) :
    ∃ i, P (b.tensor (∑ᶠ l, u l)) ≤ P (b.tensor (u i)) + ↑(P.slope s * Real.log (Nat.card L)) := by
  let := Fintype.ofFinite L
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ (fun i => P (b.tensor (u i))) Finset.univ_nonempty
  exact ⟨i,P.finsum_le hb u (fun l => h l (Finset.mem_univ _))⟩

theorem sum_le (hb : b.On s) {A : Type} (a : Finset A) (u : A → b.I → ℂ)
    {x} (h : ∀ i ∈ a, P (b.tensor (u i)) ≤ x) :
    P (b.tensor (∑ i ∈ a, u i)) ≤ x + ↑(P.slope s * Real.log a.card) := by
  simpa [finsum_eq_sum_of_fintype,Finset.sum_attach] using
    P.finsum_le hb (fun i : a => u i) (fun i => h i i.property)

theorem add_le_lse (hb : b.On s) (u v : b.I → ℂ) :
    P (b.tensor (u+v)) ≤ lse (P.slope s)
      (fun i : Bool => cond i (P (b.tensor u)) (P (b.tensor v))) := by
  have := P.finsum_le_lse hb (fun i : Bool => cond i u v)
  rw [finsum_eq_sum_of_fintype,Fintype.sum_bool] at this
  exact this.trans_eq (congrArg _ (funext (by rintro (_|_) <;> rfl)))

theorem add_le (hb : b.On s) (u v : b.I → ℂ) :
    P (b.tensor (u+v)) ≤ max (P (b.tensor u)) (P (b.tensor v)) + ↑(P.slope s * Real.log 2) := by
  let x := max (P (b.tensor u)) (P (b.tensor v))
  have := P.finsum_le hb (fun i : Bool => cond i u v) (x := x) (by
    rintro (_|_)
    · exact le_max_right ..
    · exact le_max_left ..)
  simpa [finsum_eq_sum_of_fintype,Fintype.sum_bool,Nat.card_eq_fintype_card] using this

end Price
end BSD.Ad

end OAI.NumberTheory.BirchSwinnertonDyer
