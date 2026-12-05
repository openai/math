module
public import OAI.Analysis.Fredholm.IndexAlgebra

/-!
# Quasi-isomorphisms of operators

Constructors and consequences. No completeness assumptions. See `IsQuasiIso.of_cone` for direct
construction by lifting elements.
-/

noncomputable section
public section

namespace OAI.Analysis.Fredholm

open _root_.ContinuousLinearMap

open Module Function

variable {E F G E' F' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {L : E →L[ℝ] F} {M : F →L[ℝ] G} {L' : E' →L[ℝ] F'}
  {p : E →L[ℝ] E'} {q : F →L[ℝ] F'}

theorem IsQuasiIso.reflect (h : L.IsQuasiIso L' p q) (x : E)
    (hL : L x = 0) (hp : p x = 0) : x = 0 := by
  let z : L.ker := ⟨x, hL⟩
  have e : z = 0 := by
    apply h.ker_bijective.injective
    rw [map_zero]
    apply Subtype.ext
    rw [kerMap_apply h.comm]
    exact hp
  exact congrArg Subtype.val e

theorem IsQuasiIso.rescue (h : L.IsQuasiIso L' p q) (x' : E') (y : F) (he : L' x' = q y) :
    ∃ x, L x = y ∧ p x = x' := by
  have : L.range.mkQ y = 0 := by
    apply h.cok_bijective.injective
    rw [cokMap_apply h.comm, map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x', he⟩
  obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero L.range).mp this
  change L x = y at hx
  have hker : L' (x' - p x) = 0 := by rw [map_sub, h.comm, he, hx, sub_self]
  obtain ⟨w, hw⟩ := h.ker_bijective.surjective ⟨_, hker⟩
  refine ⟨w.val + x, ?_, ?_⟩
  · rw [map_add, show L w = 0 from w.property, zero_add, hx]
  · rw [map_add, ← kerMap_apply h.comm, hw]
    exact sub_add_cancel ..

theorem IsQuasiIso.span (h : L.IsQuasiIso L' p q) (y' : F') :
    ∃ y x', q y + L' x' = y' := by
  obtain ⟨w, hw⟩ := h.cok_bijective.surjective (L'.range.mkQ y')
  obtain ⟨y, rfl⟩ := L.range.mkQ_surjective w
  rw [cokMap_apply h.comm] at hw
  have e : L'.range.mkQ (y' - q y) = 0 := by rw [map_sub, hw, sub_self]
  obtain ⟨x', hx'⟩ := (Submodule.Quotient.mk_eq_zero L'.range).mp e
  change L' x' = y' - q y at hx'
  exact ⟨y, x', by rw [hx', add_sub_cancel]⟩

/-- Exact mapping cone criterion. See also `IsQuasiIso.reflect`, `rescue`, `span`. -/
theorem IsQuasiIso.of_cone
    (comm : ∀ x, L' (p x) = q (L x))
    (reflect : ∀ x, L x = 0 → p x = 0 → x = 0)
    (rescue : ∀ x' y, L' x' = q y → ∃ x, L x = y ∧ p x = x')
    (span : ∀ y', ∃ y x', q y + L' x' = y') :
    L.IsQuasiIso L' p q := by
  refine ⟨comm, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    apply Subtype.ext
    apply reflect x x.property
    rw [← kerMap_apply comm, hx, ZeroMemClass.coe_zero]
  · intro x'
    obtain ⟨x, hx, hp⟩ := rescue x' 0 (by rw [map_zero]; exact x'.property)
    exact ⟨⟨x, hx⟩, Subtype.ext ((kerMap_apply comm _).trans hp)⟩
  · refine (injective_iff_map_eq_zero _).mpr ?_
    intro y hy
    obtain ⟨y, rfl⟩ := L.range.mkQ_surjective y
    rw [cokMap_apply comm] at hy
    obtain ⟨x', hx'⟩ := (Submodule.Quotient.mk_eq_zero L'.range).mp hy
    obtain ⟨x, hx, _⟩ := rescue x' y hx'
    exact (Submodule.Quotient.mk_eq_zero L.range).mpr ⟨x, hx⟩
  · intro y'
    obtain ⟨y', rfl⟩ := L'.range.mkQ_surjective y'
    obtain ⟨y, x', rfl⟩ := span y'
    refine ⟨L.range.mkQ y, ?_⟩
    rw [cokMap_apply comm, map_add]
    have : L'.range.mkQ (L' x') = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨x', rfl⟩
    rw [this, add_zero]

theorem IsQuasiIso.surjective_iff (h : L.IsQuasiIso L' p q) :
    Surjective L ↔ Surjective L' := by
  constructor
  · intro hL y'
    obtain ⟨y, x', rfl⟩ := h.span y'
    obtain ⟨x, rfl⟩ := hL y
    exact ⟨p x + x', by rw [map_add, h.comm]⟩
  · intro hL y
    obtain ⟨x', hx'⟩ := hL (q y)
    obtain ⟨x, hx, _⟩ := h.rescue x' y hx'
    exact ⟨x, hx⟩

theorem IsQuasiIso.injective_iff (h : L.IsQuasiIso L' p q) :
    Injective L ↔ Injective L' := by
  rw [injective_iff_map_eq_zero, injective_iff_map_eq_zero]
  constructor
  · intro hL x' hx'
    obtain ⟨x, hx, rfl⟩ := h.rescue x' 0 (by rw [hx', map_zero])
    rw [hL _ hx, map_zero]
  · intro hL x hx
    exact h.reflect x hx (hL _ (by rw [h.comm, hx, map_zero]))

theorem IsQuasiIso.bijective_iff (h : L.IsQuasiIso L' p q) :
    Bijective L ↔ Bijective L' :=
  and_congr h.injective_iff h.surjective_iff

theorem IsQuasiIso.of_bijective
    (hp : Bijective p) (hq : Bijective q)
    (comm : ∀ x, L' (p x) = q (L x)) : L.IsQuasiIso L' p q := by
  apply of_cone comm
  · intro x _ hx
    exact hp.injective (hx.trans (map_zero p).symm)
  · intro x' y he
    obtain ⟨x, rfl⟩ := hp.surjective x'
    exact ⟨x, hq.injective ((comm x).symm.trans he), rfl⟩
  · intro y'
    obtain ⟨y, rfl⟩ := hq.surjective y'
    exact ⟨y, 0, by rw [map_zero, add_zero]⟩

theorem IsQuasiIso.of_equiv (p : E ≃L[ℝ] E') (q : F ≃L[ℝ] F')
    (comm : ∀ x, L' (p x) = q (L x)) : L.IsQuasiIso L' p q :=
  of_bijective p.bijective q.bijective comm

theorem IsQuasiIso.of_both_bijective
    (h : Bijective L) (h' : Bijective L')
    (comm : ∀ x, L' (p x) = q (L x)) : L.IsQuasiIso L' p q := by
  apply of_cone comm
  · intro x hx _
    exact h.injective (hx.trans (map_zero L).symm)
  · intro x' y he
    obtain ⟨x, rfl⟩ := h.surjective y
    exact ⟨x, rfl, h'.injective ((comm x).trans he.symm)⟩
  · intro y'
    obtain ⟨x', rfl⟩ := h'.surjective y'
    exact ⟨0, x', by rw [map_zero, zero_add]⟩

theorem IsQuasiIso.refl (L : E →L[ℝ] F) : L.IsQuasiIso L (.id ..) (.id ..) :=
  of_bijective bijective_id bijective_id (fun _ => rfl)

theorem kerMap_id (L : E →L[ℝ] F) : L.kerMap L (.id ..) = .id .. :=
  ContinuousLinearMap.ext fun x => Subtype.ext (kerMap_apply (IsQuasiIso.refl L).comm x)

theorem cokMap_id (L : E →L[ℝ] F) : L.cokMap L (.id ..) = .id .. := by
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨y, rfl⟩ := L.range.mkQ_surjective y
  exact cokMap_apply (IsQuasiIso.refl L).comm y

section
variable {E'' F'' : Type*}
  [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {L'' : E'' →L[ℝ] F''} {p' : E' →L[ℝ] E''} {q' : F' →L[ℝ] F''}

private theorem comm_comp'
    (h : ∀ x, L' (p x) = q (L x)) (h' : ∀ x, L'' (p' x) = q' (L' x)) (x : E) :
    L'' (p'.comp p x) = (q'.comp q) (L x) :=
  (h' _).trans (congrArg _ (h _))

theorem kerMap_comp
    (h : ∀ x, L' (p x) = q (L x)) (h' : ∀ x, L'' (p' x) = q' (L' x)) :
    L.kerMap L'' (p'.comp p) = (L'.kerMap L'' p').comp (L.kerMap L' p) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  rw [kerMap_apply (comm_comp' h h'), ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    kerMap_apply h', kerMap_apply h]

theorem cokMap_comp
    (h : ∀ x, L' (p x) = q (L x)) (h' : ∀ x, L'' (p' x) = q' (L' x)) :
    L.cokMap L'' (q'.comp q) = (L'.cokMap L'' q').comp (L.cokMap L' q) := by
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨y, rfl⟩ := L.range.mkQ_surjective y
  rw [cokMap_apply (comm_comp' h h'), ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    cokMap_apply h, cokMap_apply h']

theorem IsQuasiIso.trans (h : L.IsQuasiIso L' p q) (h' : L'.IsQuasiIso L'' p' q') :
    L.IsQuasiIso L'' (p'.comp p) (q'.comp q) where
  comm := comm_comp' h.comm h'.comm
  ker_bijective := by rw [kerMap_comp h.comm h'.comm]; exact h'.ker_bijective.comp h.ker_bijective
  cok_bijective := by rw [cokMap_comp h.comm h'.comm]; exact h'.cok_bijective.comp h.cok_bijective

theorem IsQuasiIso.of_comp_left (h' : L'.IsQuasiIso L'' p' q')
    (comm : ∀ x, L' (p x) = q (L x)) (h : L.IsQuasiIso L'' (p'.comp p) (q'.comp q)) :
    L.IsQuasiIso L' p q where
  comm := comm
  ker_bijective := Bijective.of_comp_left (by
    have := h.ker_bijective
    rw [kerMap_comp comm h'.comm] at this
    exact this) h'.ker_bijective.injective
  cok_bijective := Bijective.of_comp_left (by
    have := h.cok_bijective
    rw [cokMap_comp comm h'.comm] at this
    exact this) h'.cok_bijective.injective

theorem IsQuasiIso.of_comp_right (h : L.IsQuasiIso L' p q)
    (comm : ∀ x, L'' (p' x) = q' (L' x)) (h' : L.IsQuasiIso L'' (p'.comp p) (q'.comp q)) :
    L'.IsQuasiIso L'' p' q' where
  comm := comm
  ker_bijective := (h.ker_bijective.of_comp_iff _).mp (by
    have := h'.ker_bijective
    rw [kerMap_comp h.comm comm] at this
    exact this)
  cok_bijective := (h.cok_bijective.of_comp_iff _).mp (by
    have := h'.cok_bijective
    rw [cokMap_comp h.comm comm] at this
    exact this)

end

section
variable {A B A' B' : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup A'] [NormedSpace ℝ A']
  [NormedAddCommGroup B'] [NormedSpace ℝ B']
  {K : A →L[ℝ] B} {K' : A' →L[ℝ] B'}
  {r : A →L[ℝ] A'} {s : B →L[ℝ] B'}

theorem kerMap_prodMap
    (h : ∀ x, L' (p x) = q (L x)) (k : ∀ x, K' (r x) = s (K x))
    (x : L.ker × K.ker) :
    (L.prodMap K).kerMap (L'.prodMap K') (p.prodMap r) (L.kerProdEquiv K x) =
      L'.kerProdEquiv K' (L.kerMap L' p x.1, K.kerMap K' r x.2) := by
  have c (z) : L'.prodMap K' (p.prodMap r z) = q.prodMap s (L.prodMap K z) :=
    Prod.ext (h _) (k _)
  apply Subtype.ext
  rw [kerMap_apply c]
  exact Prod.ext (kerMap_apply h x.1).symm (kerMap_apply k x.2).symm

theorem cokMap_prodMap
    (h : ∀ x, L' (p x) = q (L x)) (k : ∀ x, K' (r x) = s (K x))
    (y : (F ⧸ L.range) × (B ⧸ K.range)) :
    (L.prodMap K).cokMap (L'.prodMap K') (q.prodMap s) (L.cokProdEquiv K y) =
      L'.cokProdEquiv K' (L.cokMap L' q y.1, K.cokMap K' s y.2) := by
  have c (z) : L'.prodMap K' (p.prodMap r z) = q.prodMap s (L.prodMap K z) :=
    Prod.ext (h _) (k _)
  rcases y with ⟨u, v⟩
  induction u using Submodule.Quotient.induction_on
  induction v using Submodule.Quotient.induction_on
  dsimp only
  rw [cokProdEquiv_mk, cokMap_mk c, cokMap_mk h, cokMap_mk k, cokProdEquiv_mk]
  rfl

theorem IsQuasiIso.prodMap (h : L.IsQuasiIso L' p q) (k : K.IsQuasiIso K' r s) :
    (L.prodMap K).IsQuasiIso (L'.prodMap K') (p.prodMap r) (q.prodMap s) where
  comm _ := Prod.ext (h.comm _) (k.comm _)
  ker_bijective := by
    apply ((L.kerProdEquiv K).bijective.of_comp_iff _).mp
    rw [Function.comp_def, funext (kerMap_prodMap h.comm k.comm)]
    exact (L'.kerProdEquiv K').bijective.comp (h.ker_bijective.prodMap k.ker_bijective)
  cok_bijective := by
    apply ((L.cokProdEquiv K).bijective.of_comp_iff _).mp
    rw [Function.comp_def, funext (cokMap_prodMap h.comm k.comm)]
    exact (L'.cokProdEquiv K').bijective.comp (h.cok_bijective.prodMap k.cok_bijective)

end

section
variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Adding corresponding columns preserves quasi-isomorphism. -/
theorem IsQuasiIso.coprodColumn (h : L.IsQuasiIso L' p q)
    {C : V →L[ℝ] F} {D : W →L[ℝ] F'}
    {P : (E × V) →L[ℝ] (E' × W)} {r : V →L[ℝ] W}
    (hr : Bijective r)
    (first : ∀ x, P (x, 0) = (p x, 0))
    (second : ∀ z, (P z).2 = r z.2)
    (comm : ∀ z, L'.coprod D (P z) = q (L.coprod C z)) :
    (L.coprod C).IsQuasiIso (L'.coprod D) P q := by
  have l (x) : L.coprod C (x, 0) = L x := by simp
  have l' (x) : L'.coprod D (x, 0) = L' x := by simp
  apply of_cone comm
  · rintro ⟨x, v⟩ a b
    have : v = 0 := by
      apply hr.injective
      rw [map_zero]
      change r (x, v).2 = 0
      rw [← second, b]
      rfl
    subst v
    rw [first] at b
    rw [l] at a
    exact Prod.ext (h.reflect _ a (congrArg Prod.fst b)) rfl
  · intro z' y e
    obtain ⟨v, hv⟩ := hr.surjective z'.2
    let w := ((0 : E), v)
    obtain ⟨x', hx'⟩ : ∃ x', z' - P w = (x', 0) := by
      refine ⟨(z' - P w).1, Prod.ext rfl ?_⟩
      change z'.2 - (P w).2 = 0
      rw [second, ← hv]
      exact sub_self _
    have he : L' x' = q (y - L.coprod C w) := by
      rw [← l', ← hx', map_sub, e, comm, map_sub]
    obtain ⟨x, hx, hp⟩ := h.rescue _ _ he
    exact ⟨(x, 0) + w, by rw [map_add, l, hx, sub_add_cancel],
           by rw [map_add, first, hp, ← hx', sub_add_cancel]⟩
  · intro y'
    obtain ⟨y, x', rfl⟩ := h.span y'
    exact ⟨y, (x', 0), by rw [l']⟩

theorem IsQuasiIso.coprod (h : L.IsQuasiIso L' p q)
    {C : V →L[ℝ] F} {D : W →L[ℝ] F'} {r : V →L[ℝ] W}
    (hr : Bijective r)
    (comm : ∀ v, D (r v) = q (C v)) :
    (L.coprod C).IsQuasiIso (L'.coprod D) (p.prodMap r) q := by
  apply h.coprodColumn hr
  · intro x; simp
  · intro z; rfl
  · rintro ⟨x, v⟩
    change L' (p x) + D (r v) = q (L x + C v)
    rw [h.comm, comm, map_add]

/-- Adding corresponding rows preserves quasi-isomorphism. -/
theorem IsQuasiIso.prodRow (h : L.IsQuasiIso L' p q)
    {C : E →L[ℝ] V} {D : E' →L[ℝ] W}
    {Q : (F × V) →L[ℝ] (F' × W)} {r : V →L[ℝ] W}
    (hr : Bijective r)
    (first : ∀ z, (Q z).1 = q z.1)
    (second : ∀ v, Q (0, v) = (0, r v))
    (comm : ∀ x, L'.prod D (p x) = Q (L.prod C x)) :
    (L.prod C).IsQuasiIso (L'.prod D) p Q := by
  apply of_cone comm
  · intro x hx hp
    exact h.reflect _ (congrArg Prod.fst hx) hp
  · intro x' z e
    obtain ⟨x, hx, hp⟩ := h.rescue _ _ ((congrArg Prod.fst e).trans (first z))
    refine ⟨x, Prod.ext hx ?_, hp⟩
    let d := (L.prod C x).2 - z.2
    have hd : L.prod C x - z = (0, d) := Prod.ext (sub_eq_zero.mpr hx) rfl
    have hr0 : Q (0, d) = 0 := by rw [← hd, map_sub, ← comm, hp, e, sub_self]
    rw [second] at hr0
    have : d = 0 := hr.injective ((congrArg Prod.snd hr0).trans (map_zero r).symm)
    exact sub_eq_zero.mp this
  · rintro ⟨y', w⟩
    obtain ⟨y, x', rfl⟩ := h.span y'
    obtain ⟨v, hv⟩ := hr.surjective (w - D x' - (Q (y, 0)).2)
    refine ⟨(y, 0) + (0, v), x', ?_⟩
    rw [map_add, second, hv]
    apply Prod.ext
    · change (Q (y, 0)).1 + 0 + L' x' = _
      rw [first, add_zero]
    · change _ + _ + D x' = w
      rw [add_sub_cancel, sub_add_cancel]

theorem IsQuasiIso.prod (h : L.IsQuasiIso L' p q)
    {C : E →L[ℝ] V} {D : E' →L[ℝ] W} {r : V →L[ℝ] W}
    (hr : Bijective r)
    (comm : ∀ x, D (p x) = r (C x)) :
    (L.prod C).IsQuasiIso (L'.prod D) p (q.prodMap r) := by
  apply h.prodRow hr
  · intro z; rfl
  · intro v; simp
  · exact fun x => Prod.ext (h.comm x) (comm x)

end

/-- Inclusion with acyclic quotient complex. -/
theorem IsQuasiIso.of_injective (hp : Injective p) (hq : Injective q)
    (comm : ∀ x, L' (p x) = q (L x))
    (inj : ∀ x', L' x' ∈ q.range → x' ∈ p.range)
    (surj : ∀ y', ∃ y x', q y + L' x' = y') :
    L.IsQuasiIso L' p q := by
  refine of_cone comm (fun _ _ h => hp (h.trans (map_zero p).symm)) ?_ surj
  intro x' y h
  obtain ⟨x, hx⟩ := inj _ ⟨_, h.symm⟩
  change p x = x' at hx
  exact ⟨x, hq (by rw [← comm, hx, h]), hx⟩

/-- Surjection with acyclic kernel complex. -/
theorem IsQuasiIso.of_surjective (hp : Surjective p) (hq : Surjective q)
    (comm : ∀ x, L' (p x) = q (L x))
    (inj : ∀ x, L x = 0 → p x = 0 → x = 0)
    (surj : ∀ y, q y = 0 → ∃ x, p x = 0 ∧ L x = y) :
    L.IsQuasiIso L' p q := by
  apply of_cone comm inj
  · intro x' y h
    obtain ⟨x, rfl⟩ := hp x'
    obtain ⟨w, hw, hl⟩ := surj (y - L x) (by rw [map_sub, ← comm, h, sub_self])
    exact ⟨w+x, by rw [map_add, hl, sub_add_cancel], by rw [map_add, hw, zero_add]⟩
  · intro y'
    obtain ⟨y, rfl⟩ := hq y'
    exact ⟨y, 0, by simp⟩

theorem IsQuasiIso.flip (h : L.IsQuasiIso L' p q) : p.IsQuasiIso q L L' := by
  apply of_cone (fun x => (h.comm x).symm) (fun x hp hl => h.reflect x hl hp)
  · intro y x' he
    obtain ⟨x, hl, hp⟩ := h.rescue _ _ he.symm
    exact ⟨x, hp, hl⟩
  · intro y'
    obtain ⟨y, x', he⟩ := h.span y'
    exact ⟨x', y, by rw [add_comm, he]⟩

theorem IsQuasiIso.homotopic (h : L.IsQuasiIso L' p q)
    {s : E →L[ℝ] E'} {t : F →L[ℝ] F'} (r : F → E') (r₀ : r 0 = 0)
    (hs : ∀ x, s x = p x + r (L x))
    (ht : ∀ y, t y = q y + L' (r y)) : L.IsQuasiIso L' s t := by
  apply of_cone
  · intro x; rw [hs, ht, map_add, h.comm]
  · intro x hx hsx
    rw [hs, hx, r₀, add_zero] at hsx
    exact h.reflect _ hx hsx
  · intro x' y he
    obtain ⟨x, hl, hp⟩ := h.rescue (x' - r y) y (by rw [map_sub, he, ht, add_sub_cancel_right])
    exact ⟨x, hl, by rw [hs, hp, hl, sub_add_cancel]⟩
  · intro y'
    obtain ⟨y, x', rfl⟩ := h.span y'
    exact ⟨y, x'-r y, by rw [map_sub, ht, add_assoc, add_sub_cancel]⟩

end OAI.Analysis.Fredholm

namespace ContinuousLinearMap.IsQuasiIso

export OAI.Analysis.Fredholm.IsQuasiIso
  (reflect rescue span of_cone surjective_iff injective_iff bijective_iff of_bijective of_equiv
    of_both_bijective refl trans of_comp_left of_comp_right prodMap coprodColumn coprod prodRow prod
    of_injective of_surjective flip homotopic)

end ContinuousLinearMap.IsQuasiIso

namespace ContinuousLinearMap

export OAI.Analysis.Fredholm
  (kerMap_id cokMap_id kerMap_comp cokMap_comp kerMap_prodMap cokMap_prodMap)

end ContinuousLinearMap
