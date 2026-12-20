module
public import OAI.NumberTheory.HeckeWeil.EN.Value

/-!
# Tiny values and quasi-additive maps

Calculus on labels. This file uses no state geometry.

A tiny value factors through a rate-zero register (make the range
such a register). Quasi maps are additive modulo tiny, so post-composition
by such respects equality modulo tiny. This also yields closure under
composition.

For mono maps under composition, the decoders need not be quasi,
so use an alternate criterion (`monoMap_of`, `unTiny`).
Onto maps are easier.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open Filter Topology

variable {s : Scale} {A B C D : Reg s} {f : Value A B}

lemma Scale.cost_mono {x y : s.idx → Type} {i} (h : Nat.card (x i) ≤ Nat.card (y i)) :
    s.cost x i ≤ s.cost y i := by
  rcases Nat.eq_zero_or_pos (Nat.card (x i)) with h0 | hp
  · apply le_trans _ (s.cost_nonneg y i)
    simp [Scale.cost, h0]
  · exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast h)) (s.nonneg i)

namespace Tiny

lemma of_card {n : s.idx → ℕ}
    (hn : Tendsto (fun i => s.weight i * Real.log (n i)) s.l (𝓝 0))
    (h : ∀ᶠ i in s.l, Nat.card (Set.range (f i)) ≤ n i) :
    Tiny f := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hn
    (.of_forall (s.cost_nonneg _)) (h.mono ?_)
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (s.nonneg _)
  exact Real.log_le_log (by exact_mod_cast (Nat.card_pos (α := Set.range (f i))))
    (by exact_mod_cast hi)

lemma of_factor {C : Reg s} (hc : C.rate = 0) (a : Value A C) (b : Value C B)
    (h : ∀ᶠ i in s.l, ∀ x, b i (a i x) = f i x) : Tiny f := by
  apply of_card (n := fun i => Nat.card (C i)) (hc ▸ C.tendsto_rate)
  filter_upwards [h] with i hi
  choose u hu using fun y : Set.range (f i) => y.2
  apply Nat.card_le_card_of_injective (fun y => a i (u y))
  intro x y e
  apply Subtype.ext
  rw [← hu, ← hu, ← hi, ← hi]
  exact congrArg (b i) e

lemma factor (h : Tiny f) :
    ∃ (C : Reg s) (_ : C.rate = 0) (a : Value A C) (b : Value C B), b ∘ₑ a = f := by
  let C : Reg s := {
    carrier i := Set.range (f i)
    group i := Reg.anyGroup _
    bd := ⟨1, Tendsto.eventually h (ge_mem_nhds zero_lt_one)⟩ }
  refine ⟨C, tendsto_nhds_unique C.tendsto_rate h, fun i => Set.rangeFactorization (f i),
    fun _ => Subtype.val, rfl⟩

lemma pre (h : Tiny f) (g : Value C A) : Tiny (f ∘ₑ g) := by
  obtain ⟨_, hc, a, b, rfl⟩ := h.factor
  exact of_factor hc (a ∘ₑ g) b (.of_forall fun _ _ => rfl)

lemma post (h : Tiny f) (g : Value B C) : Tiny (g ∘ₑ f) := by
  obtain ⟨_, hc, a, b, rfl⟩ := h.factor
  exact of_factor hc a (g ∘ₑ b) (.of_forall fun _ _ => rfl)

lemma pair (h : Tiny f) {g : Value A C} (hg : Tiny g) : Tiny (f.pair g) := by
  obtain ⟨D, hd, a, b, rfl⟩ := h.factor
  obtain ⟨E, he, c, d, rfl⟩ := hg.factor
  exact of_factor (C := D ×ₑ E) (by simp [hd, he])
    (a.pair c) (b.prod d) (.of_forall fun _ _ => rfl)

lemma const (b : ∀ i, B i) : Tiny (A := A) (B := B) (fun i _ => b i) :=
  of_factor (C := Reg.unit s) (by simp) 0 (fun i _ => b i) (.of_forall fun _ _ => rfl)

@[simp] lemma zero : Tiny (0 : Value A B) := const 0

lemma congr_ae (h : Tiny f) {g : Value A B} (k : ∀ᶠ i in s.l, f i = g i) : Tiny g := by
  apply Tendsto.congr' _ h
  filter_upwards [k] with i hi
  simp [Scale.cost, hi]

lemma of_ae_zero (h : ∀ᶠ i in s.l, f i = 0) : Tiny f := zero.congr_ae (h.mono fun _ => Eq.symm)

lemma neg (h : Tiny f) : Tiny (-f) :=
  h.post (C := B) (fun _ => Neg.neg)

lemma add (h : Tiny f) {g : Value A B} (hg : Tiny g) : Tiny (f + g) :=
  (h.pair hg).post (C := B) (fun _ x => x.1 + x.2)

lemma sub (h : Tiny f) {g : Value A B} (hg : Tiny g) : Tiny (f - g) :=
  (h.pair hg).post (C := B) (fun _ x => x.1 - x.2)

end Tiny

lemma Tiny.quasi (h : Tiny f) : Quasi f :=
  ((h.pre (C := A ×ₑ A) (fun _ x => x.1 + x.2)).sub (h.pre (Value.fst _ _))).sub
    (h.pre (Value.snd _ _))

lemma Tiny.trans {g h : Value A B} (k : Tiny (f - g)) (l : Tiny (g - h)) : Tiny (f - h) := by
  convert k.add l using 1
  abel

lemma Tiny.symm {g : Value A B} (k : Tiny (f - g)) : Tiny (g - f) := by simpa using k.neg

namespace Quasi

lemma tiny_err (hf : Quasi f) : Tiny f.err := hf

lemma of_add' (h : ∀ᶠ i in s.l, ∀ x y, f i (x + y) = f i x + f i y) : Quasi f := by
  apply Tiny.of_ae_zero
  filter_upwards [h] with i hi
  funext x
  simp [hi]

lemma of_add (h : ∀ i x y, f i (x + y) = f i x + f i y) : Quasi f := of_add' (.of_forall h)

lemma neg (hf : Quasi f) : Quasi (-f) := by
  unfold Quasi
  convert hf.tiny_err.neg using 1
  ext
  simp
  abel

lemma add (hf : Quasi f) {g : Value A B} (hg : Quasi g) : Quasi (f + g) := by
  unfold Quasi
  convert hf.tiny_err.add hg.tiny_err using 1
  ext
  simp
  abel

lemma sub (hf : Quasi f) {g : Value A B} (hg : Quasi g) : Quasi (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma pair (hf : Quasi f) {g : Value A C} (hg : Quasi g) : Quasi (f.pair g) :=
  hf.tiny_err.pair hg.tiny_err

lemma of_tiny (hf : Quasi f) {g : Value A B} (h : Tiny (f - g)) : Quasi g := by
  simpa using hf.sub h.quasi

lemma add_mod (hf : Quasi f) (g h : Value C A) :
    Tiny (f ∘ₑ (g + h) - (f ∘ₑ g + f ∘ₑ h)) := by
  convert hf.tiny_err.pre (g.pair h) using 1
  ext
  simp
  abel

lemma sub_mod (hf : Quasi f) (g h : Value C A) :
    Tiny (f ∘ₑ (g - h) - (f ∘ₑ g - f ∘ₑ h)) := by
  have t := (hf.add_mod (g - h) h).symm
  rw [sub_add_cancel] at t
  convert t using 1
  abel

lemma post_tiny (hf : Quasi f) {g h : Value C A} (k : Tiny (g - h)) :
    Tiny (f ∘ₑ g - f ∘ₑ h) := by
  simpa using (k.post f).sub (hf.sub_mod g h)

lemma comp (hf : Quasi f) {g : Value C A} (hg : Quasi g) : Quasi (f ∘ₑ g) := by
  let r := Value.fst C C
  let s := Value.snd C C
  have k := hf.post_tiny (hg.add_mod r s)
  unfold Quasi
  convert k.trans (hf.add_mod _ _) using 1
  ext
  simp [r, s]
  abel

@[simp] lemma id : Quasi (Value.id A) := of_add fun _ _ _ => rfl

@[simp] lemma zero : Quasi (0 : Value A B) := Tiny.zero.quasi

@[simp] lemma fst : Quasi (Value.fst A B) := of_add fun _ _ _ => rfl

@[simp] lemma snd : Quasi (Value.snd A B) := of_add fun _ _ _ => rfl

@[simp] lemma inl : Quasi (Value.inl A B) := id.pair zero

@[simp] lemma inr : Quasi (Value.inr A B) := zero.pair id

lemma row (hf : Quasi f) {g : Value C B} (hg : Quasi g) : Quasi (f.row g) :=
  (hf.comp fst).add (hg.comp snd)

lemma prod (hf : Quasi f) {g : Value C D} (hg : Quasi g) : Quasi (f.prod g) :=
  (hf.comp fst).pair (hg.comp snd)

lemma onto' (hf : Quasi f) (h : ∀ᶠ i in s.l, Function.Surjective (f i)) : Onto f := by
  refine ⟨hf, fun i => Function.invFun (f i), Tiny.of_ae_zero ?_⟩
  filter_upwards [h] with i hi
  funext a
  simp [Function.rightInverse_invFun hi _]

lemma onto (hf : Quasi f) (h : ∀ i, Function.Surjective (f i)) : Onto f :=
  hf.onto' (.of_forall h)

lemma monoMap' (hf : Quasi f) (h : ∀ᶠ i in s.l, Function.Injective (f i)) : MonoMap f := by
  refine ⟨hf, fun i => Function.invFun (f i), Tiny.of_ae_zero ?_⟩
  filter_upwards [h] with i hi
  funext a
  simp [Function.leftInverse_invFun hi _]

lemma monoMap (hf : Quasi f) (h : ∀ i, Function.Injective (f i)) : MonoMap f :=
  hf.monoMap' (.of_forall h)

end Quasi

@[simp] lemma RHom.quasi (f : RHom A B) : Quasi f.val :=
  Quasi.of_add fun i => map_add (f i)

lemma Tiny.pre_sub {g : Value A B} (k : Tiny (f - g)) (h : Value C A) :
    Tiny (f ∘ₑ h - g ∘ₑ h) := k.pre h

lemma Onto.comp (hf : Onto f) {g : Value C A} (hg : Onto g) : Onto (f ∘ₑ g) := by
  obtain ⟨r, k⟩ := hf.section_exists
  obtain ⟨t, l⟩ := hg.section_exists
  exact ⟨hf.quasi.comp hg.quasi, t ∘ₑ r, (hf.quasi.post_tiny (l.pre_sub r)).trans k⟩

lemma MonoMap.unTiny (hf : MonoMap f) {g : Value C A} (k : Tiny (f ∘ₑ g)) : Tiny g := by
  obtain ⟨t, l⟩ := hf.decoder_exists
  have h := (k.post t).sub (l.pre_sub g)
  rw [Value.comp_assoc, Value.id_comp, sub_sub_cancel] at h
  exact h

lemma Quasi.monoMap_of (hf : Quasi f) (h : ∀ g : Value A A, Tiny (f ∘ₑ g) → Tiny g) :
    MonoMap f := by
  let t : Value B A := fun i => Function.invFun (f i)
  refine ⟨hf, t, h _ ?_⟩
  have k := hf.sub_mod (t ∘ₑ f) (Value.id _)
  have ht : f ∘ₑ t ∘ₑ f = f := by
    ext i x
    exact Function.invFun_eq ⟨x, rfl⟩
  simpa [ht] using k

lemma MonoMap.comp (hf : MonoMap f) {g : Value C A} (hg : MonoMap g) :
    MonoMap (f ∘ₑ g) :=
  (hf.quasi.comp hg.quasi).monoMap_of (fun _ h => hg.unTiny (hf.unTiny h))

lemma Balanced.via_gate (hf : Balanced f) :
    ∃ (K : Reg s) (g : Gate A (B ×ₑ K)), Value.fst _ _ ∘ₑ g.val = f := by
  let k := fun i => {x : A i // f i x = f i 0}
  have : ∀ i, Nonempty (k i) := fun _ => ⟨0, rfl⟩
  let K : Reg s := {
    carrier := k
    group i := Reg.anyGroup _
    bd := by
      obtain ⟨M, h⟩ := A.bd
      exact ⟨M, h.mono fun _ hi => (Scale.cost_mono
        (Nat.card_le_card_of_injective _ Subtype.val_injective)).trans hi⟩ }
  let e (i) (b) : {x : A i // f i x = b} ≃ K i :=
    (Finite.card_eq.mp ((mul_left_inj' (Nat.card_pos.ne' : Nat.card (B i) ≠ 0)).mp
      ((hf i b).trans (hf i _).symm))).some
  use K, fun i => (Equiv.sigmaFiberEquiv (f i)).symm.trans (Equiv.sigmaEquivProdOfEquiv (e i))
  rfl

@[simp] lemma Onto.id : Onto (Value.id A) := Quasi.id.onto fun _ => Function.surjective_id

@[simp] lemma MonoMap.id : MonoMap (Value.id A) := Quasi.id.monoMap fun _ => Function.injective_id

@[simp] lemma Onto.fst : Onto (Value.fst A B) := Quasi.fst.onto fun _ _ => ⟨(_, 0), rfl⟩
@[simp] lemma Onto.snd : Onto (Value.snd A B) := Quasi.snd.onto fun _ _ => ⟨(0, _), rfl⟩

@[simp] lemma MonoMap.inl : MonoMap (Value.inl A B) :=
  Quasi.inl.monoMap fun _ _ _ h => congrArg Prod.fst h

@[simp] lemma MonoMap.inr : MonoMap (Value.inr A B) :=
  Quasi.inr.monoMap fun _ _ _ h => congrArg Prod.snd h

end OAI.NumberTheory.HeckeWeil.Ent
