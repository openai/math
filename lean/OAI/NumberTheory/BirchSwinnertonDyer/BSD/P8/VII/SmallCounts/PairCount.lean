module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Reduced

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open BSDSpec.P8.VII Polynomial

/-! Fixed-point count on the special fiber of the Jacobian, via pairs on the curve.
The count treats the zero fiber separately, representing unordered pairs by canonical multisets. -/

namespace SmallCounts

open Function ENat

variable {α β γ : Type}

abbrev Fixed (f : α → α) := {a // f a = a}

def N (f : α → α) : ℕ∞ := card (Fixed f)

private theorem card_split (f : α → β) (b : β) (γ : Type)
    (h : ∀ c ≠ b, Nonempty ({a // f a = c} ≃ γ)) :
    card α + card γ = card {a // f a = b} + card β * card γ := by
  classical
  have hy : card {c // c = b} = 1 := card_eq_one_iff_unique.mpr ⟨inferInstance⟩
  have hx : card {a // ¬ f a = b} = card {c // ¬ c = b} * card γ := by
    rw [← card_prod]
    exact card_congr ((Equiv.sigmaSubtypeFiberEquivSubtype f (q := (¬ · = b))
      fun _ => Iff.rfl).symm.trans (Equiv.sigmaEquivProdOfEquiv
        fun c => (h c c.property).some))
  rw [← card_congr (Equiv.sumCompl fun a => f a = b), card_sum,
    ← card_congr (Equiv.sumCompl (· = b)), card_sum, hy, hx]
  ring

private theorem two {x y : α} (hne : x ≠ y) (h : ∀ z, z = x ∨ z = y) :
    Nonempty (α ≃ Bool) := by
  refine ⟨(Equiv.ofBijective (fun b => bif b then x else y) ⟨?_, ?_⟩).symm⟩
  · rintro (_|_) (_|_) <;> simp [hne, Ne.symm hne]
  · intro z
    rcases h z with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩

section Pairs

/-- Pairs fixed up to swap, tagged by the permutation. -/
@[ext]
structure Tag (f : α → α) where
  x : α
  y : α
  swap : Bool
  hx : f x = bif swap then y else x
  hy : f y = bif swap then x else y

private theorem card_tag (f : α → α) :
    card (Tag f) = N f ^ 2 + N (f ∘ f) := by
  unfold N
  rw [sq, ← card_prod, ← card_sum]
  let g : Fixed f × Fixed f ⊕ Fixed (f ∘ f) → Tag f :=
    Sum.elim (fun z => ⟨z.1, z.2, false, z.1.property, z.2.property⟩)
      (fun x => ⟨x, f x, true, rfl, x.property⟩)
  refine card_congr (Equiv.ofBijective g ⟨?_, ?_⟩).symm
  · rintro (a|a) (b|b) <;> simp [g, Subtype.ext_iff, Prod.ext_iff]
    aesop
  · rintro ⟨x, y, _|_, hx, hy⟩ <;> simp at hx hy
    · exact ⟨.inl (⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
    · subst y
      exact ⟨.inr ⟨x, hy⟩, rfl⟩

variable [AddCommGroup β] {i : α → β} {f v : α → α} {π : β →+ β}

structure Pairing (i : α → β) (v : α → α) : Prop where
  exists_pair (b : β) : ∃ x y, i x + i y = b
  vertical (x y) : i x + i y = 0 ↔ y = v x
  unique {x y x' y'} (hne : i x + i y ≠ 0) (he : i x' + i y' = i x + i y) :
    x' = x ∧ y' = y ∨ x' = y ∧ y' = x

variable (P : Pairing i v) (h : ∀ x, π (i x) = i (f x))


private def proj (h : ∀ x, π (i x) = i (f x)) (t : Tag f) : Fixed π :=
  ⟨i t.x + i t.y, by rw [map_add, h, h, t.hx, t.hy]; cases t.swap <;> simp [add_comm]⟩

include P

private theorem vertical_fiber :
    card {t // proj h t = ⟨0, π.map_zero⟩} = N f + N (v ∘ f) := by
  have hv (x) := (P.vertical x _).mpr rfl
  have vv (x) : v (v x) = x := ((P.vertical _ _).mp ((add_comm ..).trans (hv x))).symm
  have fv (x) : f (v x) = v (f x) :=
    (P.vertical _ _).mp (by rw [← h, ← h, ← map_add, hv, map_zero])
  let g : Fixed f ⊕ Fixed (v ∘ f) → {t // proj h t = ⟨0, π.map_zero⟩} :=
    Sum.elim (fun ⟨x, hx⟩ => ⟨⟨x, v x, false, hx, by simp [fv, hx]⟩, Subtype.ext (hv x)⟩)
      (fun ⟨x, hx⟩ => ⟨⟨x, v x, true, (vv _).symm.trans (congrArg v hx), (fv x).trans hx⟩,
        Subtype.ext (hv x)⟩)
  unfold N
  rw [← card_sum]
  refine card_congr (Equiv.ofBijective g ⟨?_, ?_⟩).symm
  · rintro (x|x) (y|y) <;> simp [g, Subtype.ext_iff] <;> aesop
  · rintro ⟨⟨x, y, b, hx, hy⟩, h0⟩
    obtain rfl : y = v x := (P.vertical _ _).mp (congrArg Subtype.val h0)
    cases b
    · exact ⟨.inl ⟨x, hx⟩, rfl⟩
    · exact ⟨.inr ⟨x, (fv x).symm.trans hy⟩, rfl⟩

private theorem regular_fiber (b : Fixed π) (hb : b ≠ ⟨0, π.map_zero⟩) :
    Nonempty ({t // proj h t = b} ≃ Bool) := by
  obtain ⟨x, y, he⟩ := P.exists_pair b
  have ne : i x + i y ≠ 0 := fun hh => hb (Subtype.ext (he.symm.trans hh))
  have fixed := P.unique (x' := f x) (y' := f y) ne (by rw [← h, ← h, ← map_add, he, b.property])
  have unique (t : Tag f) (ht : proj h t = b) :=
    P.unique ne (x' := t.x) (y' := t.y) ((congrArg Subtype.val ht).trans he.symm)
  by_cases xy : x = y
  · subst y
    have hx : f x = x := fixed.elim And.left And.left
    refine two (x := ⟨⟨x, x, false, hx, hx⟩, Subtype.ext he⟩)
      (y := ⟨⟨x, x, true, hx, hx⟩, Subtype.ext he⟩) (by simp) ?_
    rintro ⟨t, ht⟩
    obtain ⟨h1, h2⟩ := or_self_iff.mp (unique t ht)
    cases h : t.swap <;> simp [Tag.ext_iff, h1, h2, h]
  obtain ⟨s, hx, hy⟩ : ∃ s : Bool, f x = (bif s then y else x) ∧ f y = (bif s then x else y) :=
    fixed.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  refine two (x := ⟨⟨x, y, s, hx, hy⟩, Subtype.ext he⟩)
    (y := ⟨⟨y, x, s, hy, hx⟩, Subtype.ext ((add_comm ..).trans he)⟩) (by simp [xy]) ?_
  rintro ⟨t, ht⟩
  have hs : (bif t.swap then y else x) = (bif s then y else x) := by
    rcases unique t ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← hx, ← h1, ← h2, t.hx]
    · rw [← hx, ← h1, ← h2, t.hy]
  have hs' : t.swap = s := by
    revert hs
    cases s <;> cases t.swap <;> simp [xy, Ne.symm xy]
  simpa [Tag.ext_iff, hs'] using unique t ht

include h in
theorem Pairing.count :
    N f ^ 2 + N (f ∘ f) + 2 = N f + N (v ∘ f) + N π * 2 := by
  have htwo : card Bool = 2 := by simp
  have c := card_split (proj h) _ _ (regular_fiber P h)
  rw [card_tag, htwo, vertical_fiber P] at c
  exact c

end Pairs

/-! ### Mumford -/

private def half : Option α → Multiset α
  | none => 0
  | some x => {x}

private theorem half_inj : Injective (half (α := α)) := by
  rintro (_|_) (_|_) <;> simp [half]

private theorem half_pair {x y z w : Option α} (h : half x + half y = half z + half w) :
    x = z ∧ y = w ∨ x = w ∧ y = z := by
  have e : x = z ∨ x = w := by
    cases x with
    | some a =>
      have : a ∈ half z + half w := by rw [← h]; simp [half]
      cases z <;> cases w <;> simp [half] at this ⊢ <;> exact this
    | none =>
      have hy := congrArg Multiset.card h
      cases z <;> cases w <;> try simp
      cases y <;> simp [half] at hy
  rcases e with rfl | rfl
  · exact .inl ⟨rfl, half_inj (add_left_cancel h)⟩
  · exact .inr ⟨rfl, half_inj (add_left_cancel (h.trans (add_comm ..)))⟩

private theorem halves (s : Multiset α) (h : s.card ≤ 2) :
    ∃ x y, s = half x + half y := by
  rcases show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega with h|h|h
  · exact ⟨none, none, by simp [half, Multiset.card_eq_zero.mp h]⟩
  · obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp h
    exact ⟨some x, none, by simp [half]⟩
  · obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.mp h
    exact ⟨some x, some y, by simp [half]⟩

abbrev Projective (K : Type) [Field K] := Option (Cpt K)

variable {R : Type} [CommRing R] {A : BSDSpec.Abelian.Points R}
  {K : Type} [Field K]

abbrev vert : Projective K → Projective K := Option.map Cpt.flip

def emb (e : Abel A) (f : R →+* K) : Projective K → A.pt f
  | none => 0
  | some x => e.app f x

private theorem emb_eq (e : Abel A) (f : R →+* K) (x : Projective K) :
    emb e f x = ((half x).map (e.app f)).sum := by cases x <;> simp [emb, half]

private theorem reduced {x y : Projective K} (h : y ≠ vert x) :
    Canonical (half x + half y) := by
  cases x <;> cases y
  · exact (h rfl).elim
  · simpa [half] using Canonical.single _
  · simpa [half] using Canonical.single _
  · exact .pair (fun he => h (congrArg some he))

variable [IsAlgClosed K] {e : Abel A} (J : e.IsJac) (f : R →+* K)

include J

theorem emb_vert (x : Projective K) :
    emb e f (vert x) = -emb e f x := by
  cases x
  · simp [vert, emb]
  · exact J.vertical _ _

variable [Healthy K]

private theorem canonical_inj {D D' : Multiset (Cpt K)}
    (hd : Canonical D) (hd' : Canonical D')
    (h : (D.map (e.app f)).sum = (D'.map (e.app f)).sum) : D = D' := by
  obtain ⟨d, rfl⟩ := hd.as_mum
  obtain ⟨d', rfl⟩ := hd'.as_mum
  rw [← mum_packet d.dvd, ← mum_packet d'.dvd] at h
  obtain rfl : d = d' := (J.canonical f).1 h
  rfl

theorem jacPairing : Pairing (emb e f) vert := by
  have vertical (x y) (h : y = vert x) : emb e f x + emb e f y = 0 := by
    rw [h, emb_vert J, add_neg_cancel]
  constructor
  · intro b
    obtain ⟨d, hd⟩ := (J.canonical f).2 b
    obtain ⟨x, y, h⟩ := halves _ (packet_canonical d).size
    dsimp only at hd
    exact ⟨x, y, by rw [← hd, mum_packet d.dvd, h]; simp [emb_eq]⟩
  · intro x y
    refine ⟨fun h => ?_, vertical x y⟩
    by_contra he
    have z := canonical_inj J f (reduced he) Canonical.zero (by simpa [emb_eq] using h)
    cases x <;> cases y <;> simp [half, vert] at he z
  · intro x y x' y' hn he
    apply half_pair
    refine canonical_inj J f (reduced ?_) (reduced ?_) ?_
    · exact fun h => hn (he.symm.trans (vertical _ _ h))
    · exact fun h => hn (vertical _ _ h)
    · simpa [emb_eq] using he

omit J

/-! ### Frobenius squared -/

variable [AddCommGroup β] (π : β →+ β)

theorem square_fixed (lang : Surjective (fun x => π x - x)) :
    N (π ∘ π) = N π * N (-π) := by
  choose s hs using lang
  have s2 (y : Fixed (-π)) : π (π (s y)) = s y := by
    have := y.property
    change -π _ = _ at this
    rw [← hs y, map_sub, neg_sub, sub_right_inj] at this
    exact this
  let r : Fixed (π ∘ π) → Fixed (-π) := fun x => ⟨π x - x, by
    have hx : π (π x) = x := x.property
    simp [hx]⟩
  unfold N
  rw [mul_comm, ← card_prod, ← card_congr (Equiv.sigmaFiberEquiv r)]
  refine card_congr (Equiv.sigmaEquivProdOfEquiv fun y => ?_)
  let g : Fixed π → {x // r x = y} :=
    fun x => ⟨⟨s y + x, by simp [s2, x.property]⟩, Subtype.ext (by simp [r, x.property, hs])⟩
  refine (Equiv.ofBijective g ⟨?_, ?_⟩).symm
  · intro x x' h
    exact Subtype.ext (add_left_cancel (congrArg Subtype.val (congrArg Subtype.val h)))
  · rintro ⟨x, hx⟩
    have he : π x - x = π (s y) - s y :=
      (congrArg Subtype.val hx).trans (hs y).symm
    refine ⟨⟨x - s y, ?_⟩, by simp [g]⟩
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub]
    exact he

abbrev phi (σ : K →+* K) : Projective K → Projective K := Option.map (Cpt.map σ)

structure Row (σ : K →+* K) (n m k : ℕ) : Prop where
  plus : N (phi σ) = n
  minus : N (vert ∘ phi σ) = m
  square : N (phi σ ∘ phi σ) = k

def order (n m k : ℕ) : ℕ := (n ^ 2 + k + 2 - (n + m)) / 2

private theorem solve {n m k : ℕ} {z : ℕ∞}
    (h : (n : ℕ∞) ^ 2 + k + 2 = n + m + z * 2) :
    z = order n m k := by
  cases z with
  | top => simp at h
  | coe z =>
    have : n ^ 2 + k + 2 = n + m + z * 2 := by exact_mod_cast h
    rw [order, this, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by decide : 0 < 2)]

include J in
theorem Row.count {σ : K →+* K} {n m k : ℕ} (D : Row σ n m k) (h : σ.comp f = f)
    (lang : Surjective (fun x => A.map σ h x - x)) :
    N (A.map σ h ∘ A.map σ h) = order n m k * order m n k := by
  have h₁ (x) : A.map σ h (emb e f x) = emb e f (phi σ x) := by
    cases x
    · exact map_zero _
    · exact (e.naturality σ h _).symm
  have h₂ (x) : (-A.map σ h) (emb e f x) = emb e f ((vert ∘ phi σ) x) := by
    rw [AddMonoidHom.neg_apply, h₁, Function.comp_apply, emb_vert J]
  have hinv : vert ∘ (vert ∘ phi σ) = phi σ := by
    funext x; cases x <;> simp [vert, phi]
  have hsq : (vert ∘ phi σ) ∘ (vert ∘ phi σ) = phi σ ∘ phi σ := by
    funext x; cases x <;> simp [vert, phi]
  have c₁ := (jacPairing J f).count h₁
  have c₂ := (jacPairing J f).count h₂
  rw [hinv, hsq] at c₂
  rw [D.plus, D.minus, D.square] at c₁ c₂
  rw [square_fixed _ lang, solve c₁, solve c₂]

end SmallCounts

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
