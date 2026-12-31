module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Frames
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Window

/-!
# From an ideal witness to padic digits; stripping a digit
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Lab SensorSample _root_.NumberField Real
variable {F : GField} {A C : Letter} {w : FinPlace F} {I J : Band}
  {y : A → 𝓞 F} {b : ℕ}

/-- Integral embedding at a witness. -/
def pin (h : w.Split) : 𝓞 F →+* ℤ_[w.p.val] where
  toFun x := ⟨emb h x, (norm_emb ..).trans_le (w.abv_int_le_one _)⟩
  map_zero' := Subtype.ext (by change emb _ _ = (0 : ℚ_[w.p.val]); simp)
  map_one' := Subtype.ext (by change emb _ _ = (1 : ℚ_[w.p.val]); simp)
  map_add' x y := Subtype.ext (by
    change emb _ _ = emb _ _ + emb _ _
    simp)
  map_mul' x y := Subtype.ext (by
    change emb _ _ = emb _ _ * emb _ _
    simp)

lemma norm_pin (h : w.Split) (x : 𝓞 F) : ‖pin h x‖ = w.toPlace.abv x :=
  norm_emb ..

private lemma value_scale (h : w.Split) (n : ℕ) :
    (WithZeroMulInt.toNNReal w.one_lt_scale.ne_zero
      (WithZero.exp (-(n : ℤ))) : ℝ) = 1 / (w.p.val : ℝ)^n := by
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
  change ((w.scale ^ (-(n:ℤ)) : NNReal) : ℝ) = _
  simp [FinPlace.scale, (FinPlace.split_iff.mp h).2]

lemma norm_emb_of_val (h : w.Split) {x : F} {n : ℕ}
    (hx : w.valuation F x = WithZero.exp (-(n : ℤ))) :
    ‖emb h x‖ = 1 / (w.p.val : ℝ)^n := by
  rw [norm_emb, w.abv_eq, hx]
  exact value_scale h n

/-- The b-digit reading of an algebraic integer at a split place. -/
def listenAt (h : w.Split) (b : ℕ) : 𝓞 F →+ Dig w.p.val b :=
  (tick _ b).comp (pin h).toAddMonoidHom

lemma listen_onto (h : w.Split) (b : ℕ) : Function.Surjective (listenAt h b) := by
  have hp := w.p.property.pos
  intro d
  obtain ⟨x, rfl⟩ := tick_onto _ _ d
  obtain ⟨n, hn⟩ := PadicInt.denseRange_natCast.exists_dist_lt x
    (show (0:ℝ) < 1 / (w.p.val : ℝ)^b from by positivity)
  refine ⟨n, (tick_eq ..).mpr ?_⟩
  change ‖pin h n - x‖ ≤ _
  rw [map_natCast, ← dist_eq_norm_sub, dist_comm]
  exact hn.le

lemma listen_eq (h : w.Split) (b : ℕ) (x z : 𝓞 F) :
    listenAt h b x = listenAt h b z ↔
    Ideal.Quotient.mk (w.asIdeal ^ b) x = Ideal.Quotient.mk (w.asIdeal ^ b) z := by
  change tick _ b (pin h x) = tick _ b (pin h z) ↔ _
  rw [tick_eq, ← map_sub, norm_pin, w.abv_eq, ← value_scale h, NNReal.coe_le_coe,
    (WithZeroMulInt.toNNReal_strictMono w.one_lt_scale).le_iff_le,
    RingOfIntegers.coe_eq_algebraMap, w.valuation_of_algebraMap,
    w.intValuation_le_pow_iff_mem, Ideal.Quotient.eq]

private lemma through {α β γ : Type} {f : α → β} {g : α → γ}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (e : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ t : β ≃ γ, ∀ x, t (f x) = g x := by
  choose i hi using hf
  choose j hj using hg
  refine ⟨⟨g ∘ i, f ∘ j, fun b => ?_, fun c => ?_⟩,
    fun x => (e ..).mp (hi _)⟩
  · exact ((e ..).mpr (hj _)).trans (hi b)
  · exact ((e ..).mp (hi _)).trans (hj c)

private lemma through_w (h : w.Split) (b) :
    ∃ t : Dig w.p.val b ≃ Digit w b, ∀ x, t (listenAt h b x) = digit w b x :=
  through (listen_onto h b) Ideal.Quotient.mk_surjective (listen_eq h b)

lemma card_dig (h : w.Split) (b) : Nat.card (Dig w.p.val b) = w.q ^ b := by
  rw [Nat.card_congr (through_w h b).choose, card_digit]

lemma listen_equip (h : w.Split) :
    Equip (listenAt h b ∘ y) ↔ UniformMod y w b := by
  obtain ⟨t, ht⟩ := through_w h b
  change _ ↔ Equip (digit w b ∘ y)
  rw [show digit w b ∘ y = t ∘ (listenAt h b ∘ y) from funext fun a => (ht _).symm]
  refine ⟨(Equip.equiv t).comp, fun he => ?_⟩
  simpa only [← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]
    using (Equip.equiv t.symm).comp he

lemma Witness.equip (h : Witness w y I b) :
    Equip (listenAt h.split b ∘ y) :=
  (listen_equip _).mpr h.even

lemma equip_piece {f : A → C} (h : Equip f) : ∃ p : Piece A C, ∀ a, p a = f a := by
  obtain ⟨S, e, he⟩ := h
  have : Nonempty S := ⟨(e (Classical.ofNonempty)).2⟩
  have : Finite S := Finite.of_surjective (Prod.snd ∘ e)
    (Equip.prod_snd.surjective.comp e.surjective)
  exact ⟨⟨.ofFinite S,⟨e,trivial⟩⟩, fun a => (he a).symm⟩

private lemma refine_equip {α β γ : Type} [Nonempty α] [Finite γ]
    {f : α → β} {g : α → γ} (hf : Equip f) (c : Nat.card β = Nat.card γ)
    (h : ∀ x y, g x = g y → f x = f y) : Equip g := by
  choose i hi using hf.surjective
  have hi' : Function.Injective (g ∘ i) := fun _ _ e =>
    (hi _).symm.trans ((h _ _ e).trans (hi _))
  have b : Function.Bijective (g ∘ i) :=
    hi'.bijective_of_nat_card_le c.ge
  have e : g = (g ∘ i) ∘ f := by
    funext x
    obtain ⟨y, hy⟩ := b.surjective (g x)
    rw [Function.comp_apply, ← h _ _ hy, hi]
    exact hy.symm
  rw [e]
  exact (Equip.of_bijective b).comp hf

private lemma cancel_equip {α β γ : Type} [Finite α] [Nonempty γ] {f : α → β}
    (h : Equip (fun x : α × γ => (f x.1, x.2))) : Equip f := by
  let c : γ := Classical.ofNonempty
  let e (b : β) : {x // f x = b} ≃ {x : α × γ // (f x.1, x.2) = (b,c)} :=
    ⟨fun x => ⟨(x.val,c), Prod.ext x.property rfl⟩,
     fun x => ⟨x.val.1, congrArg Prod.fst x.property⟩, fun _ => rfl,
     fun x => Subtype.ext (Prod.ext rfl (congrArg Prod.snd x.property).symm)⟩
  exact Equip.of_card_preimage fun b b' =>
    (Nat.card_congr (e b)).trans ((h.card_preimage _ _).trans (Nat.card_congr (e b').symm))

lemma listen_norm_iff (h : w.Split) (x z : 𝓞 F) :
    listenAt h b x = listenAt h b z ↔
      ‖emb h x - emb h z‖ ≤ 1 / (w.p.val : ℝ)^b :=
  tick_eq _ _ (pin h x) (pin h z)

lemma Witness.mul (h : Witness w y I b) {u : 𝓞 F}
    (hu : ‖emb h.split u‖ = 1) :
    Witness w (fun a => u * y a) I b := by
  refine ⟨h.split,h.len,h.cover,(listen_equip h.split).mp ?_⟩
  refine refine_equip h.equip rfl (fun x y => ?_)
  simp only [Function.comp_apply]
  rw [listen_norm_iff, listen_norm_iff]
  push_cast
  rw [map_mul, map_mul, ← mul_sub, norm_mul, hu, one_mul]
  exact id

lemma emb_unit_norm (h : w.Split) (u : (𝓞 F)ˣ) : ‖emb h u.val‖ = 1 := by
  rw [norm_emb]
  refine le_antisymm (w.abv_int_le_one _) (le_of_not_gt (fun e => ?_))
  have hu := (w.abv_int_lt_one_iff _).mp e
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
    (by simpa using w.asIdeal.mul_mem_left ↑u⁻¹ hu))

lemma Lit.unit (h : Lit y I) (u : (𝓞 F)ˣ) :
    Lit (fun a => (u : 𝓞 F) * y a) I := by
  obtain ⟨_, _, h⟩ := h
  exact (h.mul (emb_unit_norm ..)).lit

lemma Witness.down {z : A.prod C → 𝓞 F} {n : ℕ}
    (h : Witness w z J b)
    (d : ReadsDigit h.split y z n) (c : Nat.card C = w.q ^ n)
    (hl : 0 ≤ I.len) (e : J.len = I.len + n * log w.q) :
    Witness w y I (b-n) := by
  have pos : 0 < log w.q := by
    rw [h.split.q_eq_p]
    exact Digit.logP_pos _
  have nb : n ≤ b := by
    have g := h.cover; rw [e] at g
    exact_mod_cast show (n : ℝ) ≤ b from le_of_mul_le_mul_right (by linarith) pos
  refine ⟨h.split,hl, by rw [Nat.cast_sub nb]; linarith [h.cover],
    (listen_equip h.split).mp (cancel_equip (γ := C) ?_)⟩
  apply refine_equip h.equip
  · rw [card_dig h.split, Nat.card_prod, card_dig h.split, c, ← pow_add,
      Nat.sub_add_cancel nb]
  obtain ⟨u,v,hu,eq⟩ := d
  rintro ⟨i,j⟩ ⟨k,l⟩ eqv
  obtain rfl : j = l := congrArg Prod.snd eqv
  have e' := (listen_norm_iff ..).mp
    (show listenAt h.split (b-n) (y i) = listenAt h.split (b-n) (y k) from
      congrArg Prod.fst eqv)
  apply (listen_norm_iff ..).mpr
  rw [eq, eq, add_sub_add_right_eq_sub, ← mul_sub, norm_mul, norm_mul, hu, mul_one,
    norm_pow, Padic.norm_p, inv_pow]
  refine (mul_le_mul_of_nonneg_left e' (by positivity)).trans ?_
  rw [one_div, mul_comm, ← mul_inv, ← pow_add, Nat.sub_add_cancel nb, one_div]

set_option backward.isDefEq.respectTransparency.types false in
lemma ReadsDigit.decode {hs : w.Split} {z : A.prod C → 𝓞 F} {n : ℕ}
    (d : ReadsDigit hs y z n) (b : ℕ) :
    ∃ (u : ℤ_[w.p.val]) (v : C → Dig w.p.val b), ∀ i j,
      listenAt hs b (z (i,j)) =
      multiplier _ b ((w.p.val : ℤ_[w.p.val]) ^ n * u) (listenAt hs b (y i)) + v j := by
  obtain ⟨u,v,hu,e⟩ := d
  let a : ℤ_[w.p.val] := (w.p.val : ℤ_[w.p.val]) ^ n * ⟨u,hu.le⟩
  let i₀ : A := Classical.ofNonempty
  refine ⟨⟨u,hu.le⟩, fun j => tick _ b (pin hs (z (i₀,j)) - a * pin hs (y i₀)), fun i j => ?_⟩
  change tick _ b (pin hs _) = multiplier _ b a (tick _ b (pin hs _)) + _
  rw [← tick_mul, ← map_add]
  congr 1
  apply Subtype.ext
  change emb hs (z (i,j)) = (a : ℚ_[w.p.val]) * emb hs _ + (emb hs (z (i₀,j)) -
    (a : ℚ_[w.p.val]) * emb hs _)
  rw [e, e]
  unfold a
  push_cast
  simp

lemma listen_mul (h : w.Split) (b) (a x : 𝓞 F) :
    listenAt h b (a * x) = multiplier _ b (pin h a) (listenAt h b x) := by
  change tick _ b (pin h _) = _
  rw [map_mul,tick_mul]
  rfl

lemma listen_prime (h : w.Split) (x : 𝓞 F) :
    listenAt h 1 ((w.p.val : 𝓞 F) * x) = 0 := by
  rw [← (listenAt h 1).map_zero, listen_norm_iff]
  push_cast
  rw [map_zero, sub_zero, map_mul, map_natCast, norm_mul, Padic.norm_p,
    pow_one, one_div, norm_emb]
  exact mul_le_of_le_one_right (by positivity) (w.abv_int_le_one x)

lemma ReadsDigit.of_val (hs : w.Split) {z : A.prod C → 𝓞 F} {n : ℕ}
    {a : F} (ha : w.valuation F a = WithZero.exp (-(n:ℤ)))
    (v : C → 𝓞 F) (h : ∀ i j, (z (i,j) : F) = a * y i + v j) :
    ReadsDigit hs y z n := by
  have hp : ((w.p.val : ℚ_[w.p.val]) ^ n) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast w.p.property.ne_zero)
  refine ⟨emb hs a / w.p.val ^ n, fun j => emb hs (v j), ?_, fun i j => ?_⟩
  · rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hp), norm_pow,
      Padic.norm_p, inv_pow, norm_emb_of_val hs ha]
    rw [one_div]
  · rw [h,map_add,map_mul, mul_div_cancel₀ _ hp]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
