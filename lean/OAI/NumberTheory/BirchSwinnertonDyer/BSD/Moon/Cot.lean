module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.TensorPrimary

/-!
# Cotensor of abelian groups (primary version)

For fixed prime p, define Cot(A,B) (classically Tor¹ over ℤ on the
primary parts). Rather than resolutions we use an explicit model:
additive functions on characters of A with values in B, depending
only on restrictions to a finite set of p-primary torsion elements of A.

If x ∈ A, y ∈ B are killed by pⁿ we have a symbol x⊙ₙy:
on a character taking x to k/pⁿ, its value is k•y.
Every element z is a sum of symbols. The finite-restriction
description + characters separating primary elements lets us prove,
among other things, symmetry and associativity.

All groups here in Type (0).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open Function Modular.Auto

variable {p : Nat.Primes} {n m : ℕ} {A B A' B' : Type}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup A'] [AddCommGroup B']

section Def
variable (p A B) in
private def finiteReads : AddSubgroup ((A →+ PMod p) →+ B) where
  carrier := {z | ∃ s : Finset A, (∀ x ∈ s, Tors p x) ∧
    ∀ χ, (∀ x ∈ s, χ x = 0) → z χ = 0}
  zero_mem' := ⟨∅, by simp, fun _ _ => rfl⟩
  neg_mem' := by
    rintro _ ⟨s, hs, h⟩
    exact ⟨s, hs, fun χ e => by simp [h χ e]⟩
  add_mem' := by
    classical
    rintro _ _ ⟨s, hs, h⟩ ⟨t, ht, k⟩
    refine ⟨s ∪ t, ?_, ?_⟩
    · exact fun x hx => (Finset.mem_union.mp hx).elim (hs x) (ht x)
    · intro χ e
      simp [h χ (fun _ hx => e _ (Finset.mem_union_left _ hx)),
        k χ (fun _ hx => e _ (Finset.mem_union_right _ hx))]

variable (p A B) in
/-- The cotensor. -/
def Cot : Type := finiteReads p A B

@[no_expose] instance : AddCommGroup (Cot p A B) := (inferInstance : AddCommGroup (finiteReads ..))

@[no_expose] instance : FunLike (Cot p A B) (A →+ PMod p) B where
  coe z := z.val
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

instance : AddMonoidHomClass (Cot p A B) (A →+ PMod p) B where
  map_zero z := z.val.map_zero
  map_add z := z.val.map_add

end Def

namespace Cot

variable {x x' : A} {y y' : B} {z : Cot p A B}

@[ext] theorem ext {z z' : Cot p A B} (h : ∀ χ, z χ = z' χ) : z = z' :=
  DFunLike.ext _ _ h

@[simp] theorem zero_apply (χ) : (0 : Cot p A B) χ = 0 := by rfl

@[simp] theorem add_apply (z z' : Cot p A B) (χ) : (z + z') χ = z χ + z' χ := by rfl

@[simp] theorem neg_apply (z : Cot p A B) (χ) : (-z) χ = -z χ := by rfl

@[simp] theorem sub_apply (z z' : Cot p A B) (χ) : (z - z') χ = z χ - z' χ := by rfl

@[simp] theorem nsmul_apply (z : Cot p A B) (n : ℕ) (χ) : (n • z) χ = n • z χ := by rfl

def eval (χ : A →+ PMod p) : Cot p A B →+ B :=
  .mk' (fun z => z χ) (fun _ _ => rfl)

@[simp] theorem eval_apply (z : Cot p A B) χ : eval χ z = z χ := by rfl

theorem reads (z : Cot p A B) :
    ∃ s : Finset A, (∀ x ∈ s, Tors p x) ∧ ∀ χ, (∀ x ∈ s, χ x = 0) → z χ = 0 :=
  z.property

theorem of_reads (f : (A →+ PMod p) →+ B) (s : Finset A) (hs : ∀ x ∈ s, Tors p x)
    (h : ∀ χ, (∀ x ∈ s, χ x = 0) → f χ = 0) :
    ∃ z : Cot p A B, ∀ χ, z χ = f χ :=
  ⟨⟨f, s, hs, h⟩, fun _ => rfl⟩

section Map
variable (p) (f : A →+ A') (g : B →+ B')

private theorem mapExists (z : Cot p A B) :
    ∃ z' : Cot p A' B', ∀ χ, z' χ = g (z (χ.comp f)) := by
  classical
  obtain ⟨s, hs, h⟩ := reads z
  let v : (A' →+ PMod p) →+ B' :=
    .mk' (fun χ => g (z (χ.comp f))) (fun χ ψ => by
      change g (z (χ.comp f + ψ.comp f)) = _
      simp)
  refine of_reads v (s.image f) ?_ ?_
  · intro x hx; obtain ⟨_, ha, rfl⟩ := Finset.mem_image.mp hx
    exact (hs _ ha).map f
  · intro χ e
    change g (z (χ.comp f)) = 0
    rw [h _ (fun a ha => e _ (Finset.mem_image_of_mem _ ha)), map_zero]

def map : Cot p A B →+ Cot p A' B' := by
  refine .mk' (fun z => (mapExists p f g z).choose) ?_
  intro z z'
  ext χ
  rw [add_apply, (mapExists p f g (z+z')).choose_spec χ, (mapExists p f g z).choose_spec χ,
    (mapExists p f g z').choose_spec χ, add_apply, map_add]

@[simp] theorem map_apply (z) χ : map p f g z χ = g (z (χ.comp f)) :=
  (mapExists p f g z).choose_spec _

@[simp] theorem map_id (z : Cot p A B) : map p (.id A) (.id B) z = z := by ext; simp

theorem map_map {A'' B'' : Type} [AddCommGroup A''] [AddCommGroup B'']
    (f' : A' →+ A'') (g' : B' →+ B'') (z) :
    map p f' g' (map p f g z) = map p (f'.comp f) (g'.comp g) z := by
  ext χ
  rw [map_apply, map_apply, map_apply]
  rfl

@[simp] theorem map_zero_left (z) : map p (0 : A →+ A') g z = 0 := by ext; simp
@[simp] theorem map_zero_right (z) : map p f (0 : B →+ B') z = 0 := by ext; simp

theorem map_add_left (f' : A →+ A') (z) :
    map p (f + f') g z = map p f g z + map p f' g z := by
  ext χ
  simp [AddMonoidHom.comp_add]

theorem map_add_right (g' : B →+ B') (z) :
    map p f (g + g') z = map p f g z + map p f g' z := by ext; simp

theorem map_injective (hf : Injective f) (hg : Injective g) : Injective (map p f g) := by
  intro z z' h
  ext χ
  obtain ⟨ψ, hψ⟩ := PMod.extend f hf χ
  have : ψ.comp f = χ := DFunLike.ext _ _ hψ
  exact hg <| by simpa [this] using DFunLike.congr_fun h ψ

end Map

section Symbol

private theorem symExists (hx : Killed p n x) (hy : Killed p n y) :
    ∃ z : Cot p A B, ∀ χ (k : ℕ), χ x = k • PMod.gen n → z χ = k • y := by
  choose a ha using (fun χ : A →+ PMod p => (hx.map χ).multiple)
  have spec (χ) (k : ℕ) (h : χ x = k • PMod.gen n) : a χ • y = k • y :=
    hy.transfer ((ha χ).symm.trans h)
  let f : (A →+ PMod p) →+ B := .mk' (fun χ => a χ • y) (fun χ ψ => by
    rw [← add_smul]
    exact spec _ _ (by rw [AddMonoidHom.add_apply, ha χ, ha ψ, add_smul]))
  obtain ⟨z, hz⟩ := of_reads f {x} (by simpa using hx.tors) fun χ e =>
    (spec χ 0 (by rw [e _ (by simp), zero_smul])).trans (zero_smul ..)
  exact ⟨z, fun χ k h => (hz χ).trans (spec _ _ h)⟩

open Classical in
/-- Symbol x⊙ₙy if both inputs killed by pⁿ; zero otherwise. -/
def sym (p : Nat.Primes) (n : ℕ) (x : A) (y : B) : Cot p A B :=
  if h : Killed p n x ∧ Killed p n y then (symExists h.1 h.2).choose else 0

theorem sym_apply (hx : Killed p n x) (hy : Killed p n y)
    {χ : A →+ PMod p} {k : ℕ} (h : χ x = k • PMod.gen n) :
    sym p n x y χ = k • y := by
  rw [sym, _root_.dite_eq_left ⟨hx, hy⟩]
  exact (symExists hx hy).choose_spec _ _ h

theorem sym_junk (h : ¬ (Killed p n x ∧ Killed p n y)) : sym p n x y = 0 := _root_.dite_eq_right h

@[simp] theorem sym_vanish {χ : A →+ PMod p} (h : χ x = 0) :
    sym p n x y χ = 0 := by
  by_cases h' : Killed p n x ∧ Killed p n y
  · rw [sym_apply h'.1 h'.2 (k := 0) (by rw [h, zero_smul]), zero_smul]
  · rw [sym_junk h', zero_apply]

@[simp] theorem sym_zero_left : sym p n (0:A) y = 0 := by ext χ; simp

@[simp] theorem sym_zero_right : sym p n x (0:B) = 0 := by
  by_cases hx : Killed p n x
  · ext χ; obtain ⟨k, h⟩ := (hx.map χ).multiple
    rw [sym_apply hx killed_zero h, smul_zero, zero_apply]
  exact sym_junk (by simp [hx])

theorem killed_iff_eval : Killed p n z ↔ ∀ χ, Killed p n (z χ) :=
  ⟨fun h χ => h.map (eval χ), fun h => ext fun χ => h χ⟩

@[simp] theorem killed_sym : Killed p n (sym p n x y) := by
  by_cases h : Killed p n x ∧ Killed p n y
  · refine killed_iff_eval.mpr fun χ => ?_
    obtain ⟨_, e⟩ := (h.1.map χ).multiple
    rw [sym_apply h.1 h.2 e]
    exact h.2.nsmul _
  rw [sym_junk h]
  exact killed_zero

theorem map_sym (f : A →+ A') (g : B →+ B') (hx : Killed p n x) (hy : Killed p n y) :
    map p f g (sym p n x y) = sym p n (f x) (g y) := by
  ext χ
  obtain ⟨k, h⟩ := ((hx.map f).map χ).multiple
  rw [map_apply, sym_apply hx hy (χ := χ.comp f) h, map_nsmul,
    sym_apply (hx.map f) (hy.map g) h]

theorem sym_add_left (hx : Killed p n x) (hx' : Killed p n x') :
    sym p n (x+x') y = sym p n x y + sym p n x' y := by
  by_cases hy : Killed p n y
  · ext χ
    obtain ⟨k, h⟩ := (hx.map χ).multiple
    obtain ⟨k', h'⟩ := (hx'.map χ).multiple
    rw [sym_apply (hx.add hx') hy (k := k+k') (by rw [map_add, h, h', add_smul]),
      add_apply, sym_apply hx hy h, sym_apply hx' hy h', add_smul]
  simp [sym, hy]

theorem sym_add_right (hy : Killed p n y) (hy' : Killed p n y') :
    sym p n x (y+y') = sym p n x y + sym p n x y' := by
  by_cases hx : Killed p n x
  · ext χ
    obtain ⟨k, h⟩ := (hx.map χ).multiple
    rw [sym_apply hx (hy.add hy') h, add_apply, sym_apply hx hy h, sym_apply hx hy' h, smul_add]
  simp [sym, hx]

@[simp] theorem sym_neg_left : sym p n (-x) y = - sym p n x y := by
  by_cases hx : Killed p n x
  · rw [eq_neg_iff_add_eq_zero, ← sym_add_left hx.neg hx, neg_add_cancel, sym_zero_left]
  simp [sym, hx]

@[simp] theorem sym_neg_right : sym p n x (-y) = - sym p n x y := by
  by_cases hy : Killed p n y
  · rw [eq_neg_iff_add_eq_zero, ← sym_add_right hy.neg hy, neg_add_cancel, sym_zero_right]
  simp [sym, hy]

theorem sym_sub_left (hx : Killed p n x) (hx' : Killed p n x') :
    sym p n (x-x') y = sym p n x y - sym p n x' y := by
  rw [sub_eq_add_neg, sym_add_left hx hx'.neg, sym_neg_left, sub_eq_add_neg]

theorem sym_sub_right (hy : Killed p n y) (hy' : Killed p n y') :
    sym p n x (y-y') = sym p n x y - sym p n x y' := by
  rw [sub_eq_add_neg, sym_add_right hy hy'.neg, sym_neg_right, sub_eq_add_neg]

theorem sym_nsmul_left (hx : Killed p n x) (k : ℕ) :
    sym p n (k • x) y = k • sym p n x y := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, sym_add_left (hx.nsmul _) hx, ih, succ_nsmul]

theorem sym_nsmul_right (hy : Killed p n y) (k : ℕ) :
    sym p n x (k • y) = k • sym p n x y := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, sym_add_right (hy.nsmul _) hy, ih, succ_nsmul]

theorem transfer_left (hx : Killed p (n + m) x) (hy : Killed p n y) :
    sym p (n + m) x y = sym p n (p.val ^ m • x) y := by
  ext χ
  obtain ⟨k, h⟩ := (hx.map χ).multiple
  rw [sym_apply hx (hy.mono (by omega)) h,
    sym_apply (killed_shift.mpr hx) hy (k := k) (by rw [map_nsmul, h, smul_comm, gen_nsmul])]

theorem transfer_right (hx : Killed p n x) (hy : Killed p (n + m) y) :
    sym p (n + m) x y = sym p n x (p.val ^ m • y) := by
  ext χ
  obtain ⟨k, h⟩ := (hx.map χ).multiple
  rw [sym_apply hx (killed_shift.mpr hy) h,
    sym_apply (hx.mono (by omega)) hy (k := k * p.val ^ m)
      (by rw [h, mul_smul, gen_nsmul]), mul_smul]

end Symbol

section Generation

/-- z is generated by symbols whose second input belongs to the range of z. -/
theorem generate (P : Cot p A B → Prop) (z : Cot p A B)
    (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (step : ∀ n x y, Killed p n x → Killed p n y → y ∈ Set.range z →
      P (sym p n x y)) : P z := by
  classical
  obtain ⟨s, hs, hr⟩ := z.reads
  induction hl : s.card using Nat.strong_induction_on generalizing s z with
  | h l ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [show z = 0 from ext fun χ => hr χ (by simp)]
      exact zero
    obtain ⟨x, n, χ, hx, hχ, kill⟩ := max_order s hne hs
    have kx := kill x hx
    have ky : Killed p n (z χ) := by
      rw [killed_iff, ← map_nsmul]
      exact hr _ fun x hx => ((kill x hx).map χ).eq
    let z' := z - sym p n x (z χ)
    have e (ψ) (k : ℕ) (h : ψ x = k • PMod.gen n) :
        z' ψ = z (ψ - k • χ) := by
      rw [sub_apply, sym_apply kx ky h, map_sub, map_nsmul]
    choose! a ha using fun u hu => ((kill u hu).map χ).multiple
    let sub := fun u => u - a u • x
    let s' := (s.erase x).image sub
    have lt : s'.card < l := by
      rw [← hl]
      exact Finset.card_image_le.trans_lt (Finset.card_erase_lt_of_mem hx)
    rw [show z = z' + sym p n x (z χ) from (sub_add_cancel _ _).symm]
    refine add _ _ (ih _ lt z' ?_ s' ?_ ?_ rfl) (step _ _ _ kx ky ⟨_, rfl⟩)
    · rintro m u y ku ky ⟨ψ, rfl⟩
      obtain ⟨_, h⟩ := (kx.map ψ).multiple
      exact step _ _ _ ku ky ⟨_, (e _ _ h).symm⟩
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      exact (hs u (Finset.mem_of_mem_erase hu)).sub ((hs _ hx).nsmul _)
    · intro ψ hψ
      obtain ⟨k, h⟩ := (kx.map ψ).multiple
      rw [e _ _ h]
      apply hr
      intro u hu
      change ψ u - k • χ u = 0
      by_cases he : u = x
      · rw [he, h, hχ, sub_self]
      rw [ha u hu, smul_comm, ← h, ← map_nsmul, ← map_sub]
      exact hψ _ (Finset.mem_image_of_mem sub (Finset.mem_erase.mpr ⟨he, hu⟩))

@[elab_as_elim]
theorem induction {motive : Cot p A B → Prop} (z : Cot p A B)
    (sym : ∀ n x y, Killed p n x → Killed p n y → motive (Cot.sym p n x y))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive z :=
  generate motive z (by simpa using sym 0 _ _ killed_zero killed_zero) add
    (fun _ _ _ kx ky _ => sym _ _ _ kx ky)

/-- For a pⁿ-killed z, only depths ≤ n needed. -/
theorem generate_killed (P : Cot p A B → Prop) (hz : Killed p n z)
    (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (step : ∀ m ≤ n, ∀ x y, Killed p m x → Killed p m y → y ∈ Set.range z →
      P (sym p m x y)) : P z := by
  refine generate P z zero add ?_
  intro m x y hx hy hr
  rcases le_total m n with hm | hm
  · exact step _ hm _ _ hx hy hr
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le hm
  have ky : Killed p n y := by obtain ⟨_, rfl⟩ := hr; exact killed_iff_eval.mp hz _
  rw [transfer_left hx ky]
  exact step _ le_rfl _ _ (killed_shift.mpr hx) ky hr

@[simp] theorem primary_cot : primary p (Cot p A B) := by
  intro z
  induction z using induction with
  | sym => exact killed_sym.tors
  | add _ _ h k => exact h.add k

theorem tors_apply (z : Cot p A B) (χ) : Tors p (z χ) :=
  (primary_cot z).map (eval χ)

theorem finite_range (z : Cot p A B) : (Set.range z).Finite := by
  induction z using induction with
  | sym n x y hx hy =>
    refine ((Set.finite_lt_nat (p.val ^ n)).image (fun k => k • y)).subset ?_
    rintro _ ⟨χ, rfl⟩
    obtain ⟨k, h⟩ := (hx.map χ).multiple
    refine ⟨k % p.val ^ n, Nat.mod_lt _ (pow_pos p.prop.pos _), ?_⟩
    rw [sym_apply hx hy h, nsmul_eq_nsmul_iff_modEq]
    exact (Nat.mod_modEq _ _).of_dvd (killed_iff_dvd.mp hy)
  | add _ _ h k =>
    refine (h.image2 (·+·) k).subset ?_
    rintro _ ⟨χ, rfl⟩
    exact ⟨_, ⟨χ, rfl⟩, _, ⟨χ, rfl⟩, rfl⟩

theorem divisible (ha : Divisible A) (hb : Divisible B) : Divisible (Cot p A B) := by
  refine primary_cot.divisible ?_
  intro z
  induction z using induction with
  | sym n x y hx hy =>
    obtain ⟨x', rfl⟩ := ha.div p 1 x
    obtain ⟨y', rfl⟩ := hb.div p 1 y
    refine ⟨sym p (n+1) x' y', ?_⟩
    rw [← transfer_left (killed_shift.mp hx) hy, sym_nsmul_right (killed_shift.mp hy),
      pow_one]
  | add _ _ h k =>
    obtain ⟨x, rfl⟩ := h
    obtain ⟨y, rfl⟩ := k
    exact ⟨_, smul_add _ _ _⟩

end Generation

section Symmetry

private theorem sym_pair (hx : Killed p n x) (hy : Killed p n y)
    (χ : A →+ PMod p) (ψ : B →+ PMod p) :
    χ (sym p n y x ψ) = ψ (sym p n x y χ) := by
  obtain ⟨k, h⟩ := (hx.map χ).multiple
  obtain ⟨l, h'⟩ := (hy.map ψ).multiple
  rw [sym_apply hx hy h, sym_apply hy hx h', map_nsmul, map_nsmul, h, h', smul_comm]

private theorem flipExists (z : Cot p A B) :
    ∃ t : Cot p B A, ∀ (χ : A →+ PMod p) (ψ : B →+ PMod p), χ (t ψ) = ψ (z χ) := by
  induction z using induction with
  | sym _ _ _ hx hy => exact ⟨_, sym_pair hx hy⟩
  | add _ _ h k =>
    obtain ⟨t, ht⟩ := h
    obtain ⟨u, hu⟩ := k
    exact ⟨t+u, fun χ ψ => by simp [ht χ, hu χ]⟩

theorem ext2 {z z' : Cot p A B}
    (h : ∀ (χ : A →+ PMod p) (ψ : B →+ PMod p), ψ (z χ) = ψ (z' χ)) : z = z' :=
  ext fun χ => (tors_apply _ _).sep (tors_apply _ _) (h χ)

variable (p A B) in
def flip : Cot p A B →+ Cot p B A := by
  refine .mk' (fun z => (flipExists z).choose) ?_
  intro z z'
  exact ext2 fun ψ χ => by
    rw [add_apply, map_add, (flipExists z).choose_spec, (flipExists z').choose_spec,
      (flipExists (z+z')).choose_spec, add_apply, map_add]

theorem flip_pair (z : Cot p A B) (χ : A →+ PMod p) (ψ : B →+ PMod p) :
    χ (flip p A B z ψ) = ψ (z χ) := (flipExists z).choose_spec ..

@[simp] theorem flip_flip (z : Cot p A B) : flip p B A (flip p A B z) = z :=
  ext2 fun χ ψ => by rw [flip_pair, flip_pair]

@[simp] theorem flip_sym : flip p A B (sym p n x y) = sym p n y x := by
  by_cases h : Killed p n x ∧ Killed p n y
  · exact ext2 fun χ ψ => by rw [flip_pair, sym_pair h.1 h.2]
  rw [sym_junk h, sym_junk (fun h' => h h'.symm), map_zero]

theorem flip_map (f : A →+ A') (g : B →+ B') (z : Cot p A B) :
    flip p A' B' (map p f g z) = map p g f (flip p A B z) :=
  ext2 fun χ ψ => by
    rw [flip_pair, map_apply, map_apply]
    exact (flip_pair z (ψ.comp f) (χ.comp g)).symm

end Symmetry

section Unit

variable (p A) in
/-- Left unit map. -/
def unit : Cot p (PMod p) A →+ A := eval (.id _)

theorem unit_apply (z : Cot p (PMod p) A) : unit p A z = z (.id _) := by rfl

theorem unit_gen (hx : Killed p n x) : unit p A (sym p n (PMod.gen n) x) = x := by
  rw [unit_apply, sym_apply killed_gen hx (k := 1) (by simp), one_smul]

theorem mem_range_unit : x ∈ Set.range (unit p A) ↔ Tors p x :=
  ⟨fun ⟨_, h⟩ => h ▸ (primary_cot _).map _, fun ⟨_, hx⟩ => ⟨_, unit_gen hx⟩⟩

theorem unit_injective : Injective (unit p A) := by
  intro z z' h
  rw [unit_apply, unit_apply] at h
  have h' : flip p _ _ z = flip p _ _ z' := ext fun ψ => by
    apply (show Injective (AddMonoidHom.id (PMod p)) from injective_id)
    rw [flip_pair, flip_pair, h]
  simpa using congrArg (flip p _ _) h'

theorem unit_map (f : A →+ A') (z : Cot p (PMod p) A) :
    unit p A' (map p (.id _) f z) = f (unit p A z) := by
  rw [unit_apply, map_apply, unit_apply]
  rfl

end Unit

section Associativity

variable {C : Type} [AddCommGroup C] {t : C}

@[elab_as_elim]
theorem induction3 {motive : Cot p (Cot p A B) C → Prop} (z : Cot p (Cot p A B) C)
    (sym : ∀ n x y t, Killed p n x → Killed p n y → Killed p n t →
      motive (Cot.sym p n (Cot.sym p n x y) t))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive z := by
  induction z using induction with
  | sym n s t ks kt =>
    suffices Killed p n s ∧ motive (Cot.sym p n s t) from this.2
    refine generate_killed (fun s => Killed p n s ∧ motive (Cot.sym p n s t)) ks ?_ ?_ ?_
    · refine ⟨killed_zero, ?_⟩
      simpa using sym n _ _ _ killed_zero killed_zero kt
    · rintro x y ⟨hx, h⟩ ⟨hy, k⟩
      exact ⟨hx.add hy, by rw [sym_add_left hx hy]; exact add _ _ h k⟩
    · intro m hm x y hx hy _
      refine ⟨killed_sym.mono hm, ?_⟩
      obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [transfer_right killed_sym kt]
      exact sym _ _ _ _ hx hy (killed_shift.mpr kt)
  | add _ _ h k => exact add _ _ h k

private theorem sym_assoc_pair (hx : Killed p n x) (hy : Killed p n y) (ht : Killed p n t)
    (χ : A →+ PMod p) :
    sym p n x (sym p n y t) χ = map p (eval χ) (.id _) (sym p n (sym p n x y) t) := by
  obtain ⟨k, h⟩ := (hx.map χ).multiple
  rw [map_sym _ _ killed_sym ht, eval_apply, sym_apply hx hy h, sym_nsmul_left hy,
    sym_apply hx killed_sym h]
  rfl

private theorem assocExists (z : Cot p (Cot p A B) C) :
    ∃ z' : Cot p A (Cot p B C), ∀ χ, z' χ = map p (eval χ) (.id _) z := by
  induction z using induction3 with
  | sym _ _ _ _ hx hy ht => exact ⟨_, sym_assoc_pair hx hy ht⟩
  | add _ _ h k =>
    obtain ⟨z, hz⟩ := h
    obtain ⟨z', hz'⟩ := k
    exact ⟨z+z', fun χ => by simp [hz, hz']⟩

variable (p A B C) in
def assoc : Cot p (Cot p A B) C →+ Cot p A (Cot p B C) := by
  refine .mk' (fun z => (assocExists z).choose) ?_
  intro z z'
  ext χ ψ
  rw [add_apply, (assocExists z).choose_spec, (assocExists z').choose_spec,
    (assocExists (z+z')).choose_spec, map_add]

theorem assoc_apply (z : Cot p (Cot p A B) C) (χ) :
    assoc p A B C z χ = map p (eval χ) (.id _) z := (assocExists z).choose_spec χ

@[simp] theorem assoc_sym :
    assoc p A B C (sym p n (sym p n x y) t) = sym p n x (sym p n y t) := by
  by_cases hx : Killed p n x
  · by_cases hy : Killed p n y
    · by_cases ht : Killed p n t
      · exact ext fun χ => by rw [assoc_apply, sym_assoc_pair hx hy ht]
      rw [sym_junk (fun h => ht h.2), sym_junk (x := y) (fun h => ht h.2), sym_zero_right, map_zero]
    rw [sym_junk (x := x) (fun h => hy h.2), sym_junk (x := y) (fun h => hy h.1),
      sym_zero_left, sym_zero_right, map_zero]
  rw [sym_junk (x := x) (fun h => hx h.1), sym_zero_left, map_zero, sym_junk (fun h => hx h.1)]

@[elab_as_elim]
theorem induction3' {motive : Cot p A (Cot p B C) → Prop} (z : Cot p A (Cot p B C))
    (sym : ∀ n x y t, Killed p n x → Killed p n y → Killed p n t →
      motive (Cot.sym p n x (Cot.sym p n y t)))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive z := by
  rw [← flip_flip z]
  induction flip p _ _ z using induction3 with
  | sym _ _ _ _ hy ht hx => rw [flip_sym]; exact sym _ _ _ _ hx hy ht
  | add _ _ h k => rw [map_add]; exact add _ _ h k

theorem assoc_bijective : Bijective (assoc p A B C) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    rw [← flip_flip z]
    suffices flip p _ _ z = 0 by rw [this, map_zero]
    ext ψ χ
    have h : assoc p A B C z χ = 0 := by rw [hz, zero_apply]
    rw [assoc_apply] at h
    replace h := congrArg (flip p _ _) h
    rw [map_zero, flip_map] at h
    replace h := DFunLike.congr_fun h ψ
    simpa using h
  · intro z
    induction z using induction3' with
    | sym => exact ⟨_, assoc_sym⟩
    | add _ _ h k =>
      obtain ⟨_, rfl⟩ := h
      obtain ⟨_, rfl⟩ := k
      exact ⟨_, map_add _ _ _⟩

end Associativity

end Cot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
