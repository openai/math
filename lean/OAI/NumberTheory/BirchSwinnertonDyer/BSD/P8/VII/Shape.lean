module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Actions
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Finiteness.Nakayama

/-!
# From an invariant line to the regular representation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.VII

open BSDSpec.P8.VII

variable {G M S : Type} [Group G] [Fintype G] [AddCommGroup M] [AddCommGroup S]
  (u : G → M →+ M) (v : G → S →+ S) (k : M →+ S)

/-- The situation after the descent to invariant classes:
`M` is the point lattice, `S` the 2-Selmer group, in which
the invariants form a line. -/
structure LineBound : Prop where
  lattice : Acts u
  sel : Acts v
  two (x : S) : (2 : ℕ) • x = 0
  action : Intertwines u v k
  kernel (x) : k x = 0 ↔ ∃ y, (2 : ℕ) • y = x
  card_fixed : Nat.card (fixed v) = 2

structure Full : Prop extends LineBound u v k where
  rank : Module.finrank ℤ M = Nat.card G
  onto : Function.Surjective k
  card : Nat.card S = 2 ^ Nat.card G
  trace : ∃ x, sweep v 1 (k x) ≠ 0

/-- Integer span of conjugates. -/
abbrev spun (x : M) : AddSubgroup M :=
  AddSubgroup.closure (Set.range fun g => u g x)

section

variable {u} (R : Type) [CommRing R] [Module R M]

def spin (u : G → M →+ M) (x : M) : (G → R) →+ M where
  toFun c := ∑ g, c g • u g x
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_zero' := by simp

omit [Group G] in
lemma spin_apply (x : M) (c : G → R) :
    spin R u x c = ∑ g, c g • u g x := rfl

lemma Acts.spin (a : Acts u) (h : ∀ g (c : R) x, u g (c • x) = c • u g x) (x : M) :
    Intertwines (shift R) u (spin R u x) := by
  intro g d
  symm
  rw [spin_apply, spin_apply, map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun i => by simp [h, shift_apply, a.mul]

end

omit [Group G] [Fintype G] in
lemma mem_spun (x : M) (g) : u g x ∈ spun u x :=
  AddSubgroup.subset_closure ⟨g,rfl⟩

lemma sweep_mem_spun (x : M) (χ) : sweep u χ x ∈ spun u x := by
  rw [sweep_apply]
  exact AddSubgroup.sum_mem _ fun g _ => AddSubgroup.zsmul_mem _ (mem_spun u x g) _

omit [Group G] in
lemma spun_eq (x : M) : spun u x = (spin ℤ u x).range := by
  classical
  refine le_antisymm ((AddSubgroup.closure_le _).mpr ?_) ?_
  · rintro _ ⟨g,rfl⟩
    exact ⟨Pi.single g 1, by simp [spin_apply, Pi.single_apply, ite_smul]⟩
  · rintro _ ⟨c,rfl⟩
    exact AddSubgroup.sum_mem _ fun g _ => AddSubgroup.zsmul_mem _ (mem_spun u x g) _

lemma onto_of_card {X Y : Type} [Finite Y] {f : X → Y} (hi : Function.Injective f)
    (hc : Nat.card Y ≤ Nat.card X) : Function.Surjective f := by
  have := Finite.of_injective f hi
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  exact (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq
    ((Fintype.card_le_of_injective _ hi).antisymm hc))).mp hi

omit [Group G] in
private lemma card_binary : Nat.card (G → ZMod 2) = 2 ^ Nat.card G := by
  rw [Nat.card_fun]; simp

variable {u v k}

namespace LineBound

lemma embeds_of_fixed (h : LineBound u v k) (l : S →+ ZMod 2)
    {x} (hx : x ∈ fixed v) (hl : l x ≠ 0) :
    Function.Injective (orbitMap v l) := by
  apply h.sel.orbitMap_injective l h.two
  intro y hy hy'
  by_contra hy0
  have hx0 : x ≠ 0 := by rintro rfl; simp at hl
  have eq : y = x := congrArg Subtype.val <|
    ((Nat.card_eq_two_iff' 0).mp h.card_fixed).unique
      (y₁ := ⟨y,hy⟩) (y₂ := ⟨x,hx⟩) (fun e => hy0 (congrArg Subtype.val e))
      (fun e => hx0 (congrArg Subtype.val e))
  exact hl (eq ▸ hy')

lemma embeds (h : LineBound u v k) :
    ∃ l : S →+ ZMod 2, Function.Injective (orbitMap v l) := by
  let : Module (ZMod 2) S := AddCommGroup.zmodModule h.two
  obtain ⟨x,hx,-⟩ := (Nat.card_eq_two_iff' 0).mp h.card_fixed
  let b := Module.Free.chooseBasis (ZMod 2) S
  obtain ⟨i, hi⟩ : ∃ i, b.repr x.val i ≠ 0 := by
    by_contra! hs
    exact hx (Subtype.ext ((map_eq_zero_iff _ b.repr.injective).mp (Finsupp.ext hs)))
  exact ⟨(b.coord i).toAddMonoidHom, h.embeds_of_fixed _ x.prop hi⟩

lemma finite (h : LineBound u v k) : Finite S :=
  Finite.of_injective _ h.embeds.choose_spec

lemma card_le (h : LineBound u v k) : Nat.card S ≤ 2 ^ Nat.card G :=
  (Nat.card_le_card_of_injective _ h.embeds.choose_spec).trans card_binary.le

/-- If an element has nonzero trace then its conjugates form
a basis of S: linear independence because a kernel of relations
would have invariants. Thus our upper bound on the dimension
of S is attained. -/
private lemma spans (h : LineBound u v k) {r : M} (hr : sweep v 1 (k r) ≠ 0) :
    Nat.card S = 2 ^ Nat.card G ∧ ∀ s, ∃ x ∈ spun u r, k x = s := by
  have := h.finite
  let : Module (ZMod 2) S := AddCommGroup.zmodModule h.two
  have hi : Function.Injective (spin (ZMod 2) v (k r)) := by
    apply (acts_shift h.sel.binary).injective
      (h.sel.spin _ (fun _ _ _ => ZMod.map_smul ..) _)
    · intro x; ext; simp [nsmul_eq_mul, show (2:ZMod 2) = 0 from rfl]
    · intro x hx he
      have hc g : x g = x 1 := by simpa using ((eigen_shift h.sel.binary).mp hx g)
      have hc' : spin (ZMod 2) v (k r) x = x 1 • sweep v 1 (k r) := by
        rw [spin_apply, sweep_one, Finset.smul_sum]
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [hc g]
      ext g
      exact (hc g).trans ((smul_eq_zero.mp (hc'.symm.trans he)).resolve_right hr)
  refine ⟨h.card_le.antisymm (card_binary.ge.trans (Nat.card_le_card_of_injective _ hi)), ?_⟩
  intro s
  obtain ⟨c,rfl⟩ := onto_of_card hi (h.card_le.trans card_binary.ge) s
  choose d hd using fun g => ZMod.intCast_surjective (c g)
  rw [spun_eq]
  refine ⟨spin ℤ u r d, ⟨_,rfl⟩, ?_⟩
  rw [spin_apply, map_sum, spin_apply]
  exact Finset.sum_congr rfl fun g _ => by rw [map_zsmul, h.action, ← hd, Int.cast_smul_eq_zsmul]

variable [Module.Free ℤ M] [Module.Finite ℤ M]

omit [Fintype G] in
lemma count (h : LineBound u v k) : Nat.card k.range = 2 ^ Module.finrank ℤ M := by
  have ker : k.ker = (nsmulAddMonoidHom (α := M) 2).range :=
    AddSubgroup.ext h.kernel
  rw [← AddSubgroup.index_ker, ker, AddSubgroup.index_range_nsmul]


lemma full_of_trace (h : LineBound u v k) {r} (hr : sweep v 1 (k r) ≠ 0) : Full u v k := by
  obtain ⟨card,sp⟩ := h.spans hr
  have sur : Function.Surjective k := fun s => by
    obtain ⟨x,-,hx⟩ := sp s
    exact ⟨x,hx⟩
  refine ⟨h, ?_, sur, card, r, hr⟩
  apply (pow_right_strictMono₀ (show 1 < (2:ℕ) by decide)).injective
  dsimp only
  rw [← h.count, ← card]
  exact Nat.card_congr (Equiv.ofBijective _ ⟨Subtype.val_injective, fun s => ⟨⟨s,sur s⟩, rfl⟩⟩)

/-- With enough points, the embedding and Kummer are both onto. -/
lemma full_of_axes [IsAddTorsionFree M] (h : LineBound u v k) {Q} (hQ : Axes u Q) : Full u v k := by
  obtain ⟨l, hi⟩ := h.embeds
  have le : Nat.card G ≤ Module.finrank ℤ M := by
    rw [← h.sel.binary.card_char, Nat.card_eq_fintype_card]
    exact (axes_li hQ).fintype_card_le_finrank
  classical
  obtain ⟨⟨y, hy⟩, e⟩ := onto_of_card (hi.comp (Subtype.val_injective (p := (· ∈ k.range))))
    (by rw [card_binary, h.count]; exact Nat.pow_le_pow_right (by decide) le)
    (Pi.single 1 1)
  obtain ⟨r,rfl⟩ := hy
  change orbitMap v l (k r) = _ at e
  apply h.full_of_trace (r := r)
  intro h0
  have := (h.sel.orbitMap_intertwines l).sweep 1 (k r)
  rw [h0, map_zero, e, sweep_one] at this
  have := congrFun this 1
  simp [Finset.sum_apply, shift_apply, Pi.single_apply] at this

end LineBound

lemma Full.image_card (h : Full u v k) : Nat.card (G → ZMod 2) = Nat.card S :=
  card_binary.trans h.card.symm

/-- Spanning mod p, Nakayama form. -/
lemma nak {R : Type} [CommRing R] [Module R M] [Module.Finite R M]
    (p : R) (H : Submodule R M) (span : ∀ x, ∃ y, x - p • y ∈ H) :
    ∃ r : R, p ∣ r - 1 ∧ ∀ x, r • x ∈ H := by
  have h : (⊤ : Submodule R (M ⧸ H)) ≤ (Ideal.span {p}) • ⊤ := by
    rintro x -
    obtain ⟨x,rfl⟩ := H.mkQ_surjective x
    obtain ⟨y, hy⟩ := span x
    have e : H.mkQ (x - p • y) = 0 := (Submodule.Quotient.mk_eq_zero H).mpr hy
    rw [map_sub, map_smul, sub_eq_zero] at e
    rw [e]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton.mpr dvd_rfl) trivial
  obtain ⟨r,hp,hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    _ _ Module.Finite.fg_top h
  exact ⟨r, Ideal.mem_span_singleton.mp hp, fun x =>
    (Submodule.Quotient.mk_eq_zero H).mp ((map_smul H.mkQ r x).trans (hr _ trivial))⟩

namespace Full

variable [Module.Free ℤ M] [Module.Finite ℤ M]

private lemma normal_of_multiple (h : Full u v k)
    {p d : ℕ} (hp : p.Prime) (hd : ¬ p ∣ d)
    {x : M} (hm : ∀ y, d • y ∈ spun u x) :
    NormalAt u p x := by
  have div : (spun u x).index ∣ d ^ Module.finrank ℤ M := by
    rw [← AddSubgroup.index_range_nsmul]
    exact AddSubgroup.index_dvd_of_le (by rintro _ ⟨y,rfl⟩; exact hm y)
  have prime : ¬ p ∣ (spun u x).index :=
    fun he => hd (hp.dvd_of_dvd_pow (dvd_trans he div))
  have : (spun u x).FiniteIndex := ⟨fun he => prime (he.symm ▸ dvd_zero _)⟩
  refine ⟨?_, prime⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
    ← AddSubgroup.toIntSubmodule_closure]
  exact ((spun u x).finrank_eq_of_finiteIndex.trans (h.rank.trans Nat.card_eq_fintype_card)).symm

/-- Lift any trace generator; its orbit has odd index. -/
theorem normal_two (h : Full u v k) {x} (hx : sweep v 1 (k x) ≠ 0) : NormalAt u 2 x := by
  have span (y : M) : ∃ z, y - (2 : ℤ) • z ∈ (spun u x).toIntSubmodule := by
    obtain ⟨b,hb,he⟩ := (h.spans hx).2 (k y)
    obtain ⟨z,hz⟩ := (h.kernel (y-b)).mp (by rw [map_sub,he,sub_self])
    refine ⟨z, ?_⟩
    rw [show (2 : ℤ) • z = y - b by simpa [two_smul] using hz, sub_sub_cancel]
    exact hb
  obtain ⟨r,hr,he⟩ := nak _ _ span
  apply normal_of_multiple h (d := r.natAbs) Nat.prime_two (by omega)
  intro y
  change _ ∈ (spun u x).toIntSubmodule
  rw [← natCast_zsmul, Int.natCast_natAbs]
  rcases abs_choice r with e|e
  · rw [e]; exact he y
  · rw [e, neg_smul]; exact neg_mem (he y)

private lemma normal_odd (h : Full u v k) {Q} (hQ : Axes u Q)
    {p : ℕ} (hp : p.Prime) (hp' : p ≠ 2) : NormalAt u p (∑ χ, Q χ) := by
  refine h.normal_of_multiple (d := Nat.card G ^ 2) hp ?_ ?_
  · obtain ⟨m,e⟩ := h.lattice.binary.card
    rw [e, ← pow_mul]
    exact fun he => hp' ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow he))
  intro x
  rw [sq, mul_smul, ← h.lattice.sum_sweep x, Finset.smul_sum]
  refine AddSubgroup.sum_mem _ fun χ _ => ?_
  have hx := h.lattice.sweep_mem χ x
  rw [← (hQ χ).1] at hx
  obtain ⟨b,hb⟩ := hx
  rw [← hb, smul_comm _ b, ← sweep_sum (axes_mem hQ)]
  exact AddSubgroup.zsmul_mem _ (sweep_mem_spun _ _ _) _

theorem normal (h : Full u v k) {Q} (hQ : Axes u Q)
    (p : ℕ) (hp : p.Prime) : ∃ x, NormalAt u p x := by
  by_cases e : p = 2
  · subst p; exact ⟨_, h.normal_two h.trace.choose_spec⟩
  exact ⟨_, h.normal_odd hQ hp e⟩

end Full
end BSD.P8.VII

/-!
# Smith form and membership
-/


namespace BSD.P8.VII

open BSDSpec.P8.VII

variable {G M S : Type} [Group G] [Fintype G] [AddCommGroup M] [AddCommGroup S]
  {u : G → M →+ M} {v : G → S →+ S} {k : M →+ S}

/-! ## Comparing with the regular representation -/

/-- The index quotient is unaffected by passing to a sublattice
of odd index: it is killed by the group order. -/
lemma Intertwines.index_iso (a : Acts u) (b : Acts v)
    (hk : Intertwines u v k) (hi : Function.Injective k)
    (ho : Odd k.range.index) : Nonempty ((M ⧸ E u) ≃+ (S ⧸ E v)) := by
  have co : (Nat.card G).Coprime k.range.index := by
    obtain ⟨m,e⟩ := a.binary.card
    rw [e]
    exact ho.coprime_two_left.pow_left _
  obtain ⟨r,s,e⟩ := co.isCoprime
  choose g hg using fun x => k.range.nsmul_index_mem x
  let f : S →+ M := AddMonoidHom.mk' g fun x y => hi (by rw [map_add, hg, hg, hg, smul_add])
  have hfg x : k (f x) = k.range.index • x := hg x
  have hgf x : f (k x) = k.range.index • x := hi (by rw [hfg, map_nsmul])
  have hf : Intertwines v u f := fun t x => hi (by rw [hk, hfg, hfg, map_nsmul])
  let p := QuotientAddGroup.mk' (E v)
  have split {X : Type} [AddCommGroup X] (x : X) :
      r • Nat.card G • x + s • k.range.index • x = x := by
    simpa only [add_smul, mul_smul, natCast_zsmul, one_smul] using congr($e • x)
  have p0 x : p x = 0 ↔ x ∈ E v := QuotientAddGroup.eq_zero_iff _
  refine ⟨QuotientAddGroup.liftEquiv _ (φ := p.comp k) ?_ ?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (E v) y
    refine ⟨s • f x, ?_⟩
    change p (k _) = p x
    have he := congrArg p (split x)
    rw [map_add, (p0 _).mpr ((E v).zsmul_mem (b.card_mem_E _) _), zero_add] at he
    rw [map_zsmul k, hfg, he]
  · ext x
    change _ ↔ p (k x) = 0
    rw [p0]
    refine ⟨hk.mem_E, fun hx => ?_⟩
    rw [← split x, ← hgf]
    exact (E u).add_mem ((E u).zsmul_mem (a.card_mem_E _) _)
      ((E u).zsmul_mem (hf.mem_E hx) _)

lemma Acts.compare (a : Acts u) {x} (hx : NormalAt u 2 x) :
    Nonempty (((G → ℤ) ⧸ columns G) ≃+ (M ⧸ E u)) := by
  rw [← E_shift a.binary]
  apply Intertwines.index_iso (acts_shift a.binary) a
    (a.spin ℤ (map_zsmul <| u ·) x)
  · exact (injective_iff_map_eq_zero _).mpr fun d hd =>
      funext ((Fintype.linearIndependent_iff.mp hx.1) d hd)
  · rw [← spun_eq]
    exact Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hx.2)

/-! ## One-place test -/

open scoped TensorProduct

private abbrev mod2 : ℤ_[2] →+* ZMod 2 := PadicInt.toZMod

private lemma mod2_zero (x : ℤ_[2]) : mod2 x = 0 ↔ 2 ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  simp

private lemma mod2_unit (x : ℤ_[2]) : mod2 x ≠ 0 ↔ IsUnit x := by
  rw [Ne, ← RingHom.mem_ker, PadicInt.ker_toZMod]
  exact IsLocalRing.notMem_maximalIdeal

private structure Gate (T : M →+ (G → ℤ_[2])) : Prop where
  reflects (x : M) : (∀ g, 2 ∣ T x g) → ∃ y, (2:ℕ) • y = x
  covers (y : G → ℤ_[2]) : ∃ x, ∀ g, 2 ∣ y g - T x g

private lemma Full.gate (h : Full u v k) (l : M →+ ℤ_[2])
    {x} (hx : x ∈ fixed u) (hl : IsUnit (l x)) : Gate (orbitMap u l) := by
  obtain ⟨f,hf⟩ := h.onto.hasRightInverse
  have le : k.ker ≤ (mod2.toAddMonoidHom.comp l).ker := by
    intro y hy
    obtain ⟨z,rfl⟩ := (h.kernel _).mp hy
    exact (mod2_zero _).mpr (by simp [nsmul_eq_mul])
  let l' := k.liftOfRightInverse f hf ⟨_,le⟩
  have he y : l' (k y) = mod2 (l y) := k.liftOfRightInverse_comp_apply ..
  have he' y g : orbitMap v l' (k y) g = mod2 (orbitMap u l y g) := by
    rw [orbitMap_apply, ← h.action, he, orbitMap_apply]
  have hi := h.embeds_of_fixed l' (h.action.eigen hx)
    ((he x).trans_ne ((mod2_unit _).mpr hl))
  constructor
  · intro z hd
    refine (h.kernel z).mp (hi ?_)
    rw [map_zero]
    exact funext fun g => (he' z g).trans ((mod2_zero _).mpr (hd g))
  · intro z
    obtain ⟨s,hs⟩ := onto_of_card hi h.image_card.le (fun g => mod2 (z g))
    obtain ⟨y,rfl⟩ := h.onto s
    exact ⟨y, fun g => by rw [← mod2_zero, map_sub, sub_eq_zero, ← he']; exact congrFun hs.symm g⟩

omit [Group G] [Fintype G] in
private lemma Gate.criterion {T : M →+ (G → ℤ_[2])}
    (h : Gate T) (x : M) (n : ℕ) :
    (∃ y, (2:ℕ)^n • y = x) ↔ ∀ g, 2^n ∣ T x g := by
  constructor
  · rintro ⟨y,rfl⟩ g
    simp [map_nsmul, Pi.smul_apply, nsmul_eq_mul]
  intro hx
  induction n generalizing x with
  | zero => exact ⟨x,by simp⟩
  | succ n ih =>
    obtain ⟨y,rfl⟩ := h.reflects x fun g =>
      dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) (hx g)
    have hd g : 2^n ∣ T y g := by
      specialize hx g
      rw [pow_succ', map_nsmul, Pi.smul_apply, nsmul_eq_mul,
        Nat.cast_ofNat, mul_dvd_mul_iff_left (by norm_num : (2:ℤ_[2]) ≠ 0)] at hx
      exact hx
    obtain ⟨z,rfl⟩ := ih y hd
    exact ⟨z,by rw [pow_succ', mul_smul]⟩

variable [Module.Free ℤ M] [Module.Finite ℤ M]

omit [Group G] in
private lemma Gate.tensor {T : M →+ (G → ℤ_[2])}
    (h : Gate T) (rank : Module.finrank ℤ M = Nat.card G) :
    ∃ e : ℤ_[2] ⊗[ℤ] M ≃ₗ[ℤ_[2]] (G → ℤ_[2]),
      ∀ x, e (1 ⊗ₜ x) = T x := by
  let t := TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton ℤ_[2] _ T.toIntLinearMap)
  have ht x : t (1 ⊗ₜ x) = T x := by simp [t]
  have sur : Function.Surjective t := by
    have span z : ∃ y, z - (2:ℤ_[2]) • y ∈ t.range := by
      obtain ⟨x,hx⟩ := h.covers z
      choose y hy using hx
      refine ⟨y, 1 ⊗ₜ x, ?_⟩
      funext g
      rw [ht, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hy, sub_sub_cancel]
    obtain ⟨r,hr,hm⟩ := nak _ _ span
    have unit : IsUnit r := by
      rw [← mod2_zero, map_sub, sub_eq_zero, map_one] at hr
      exact (mod2_unit _).mp (hr.trans_ne one_ne_zero)
    obtain ⟨a,rfl⟩ := unit
    intro z
    have := hm ((a⁻¹ : ℤ_[2]ˣ).val • z)
    rwa [← mul_smul, a.mul_inv, one_smul] at this
  let b : Module.Basis G ℤ M := (Module.finBasis ℤ M).reindex
    (Fintype.equivOfCardEq (by simp [rank, Nat.card_eq_fintype_card]))
  let i := (b.baseChange ℤ_[2]).equivFun
  have bij := OrzechProperty.bijective_of_surjective_of_injective
    i.toLinearMap t i.injective sur
  exact ⟨.ofBijective _ bij, ht⟩

namespace Full

variable [IsAddTorsionFree M]

theorem test (h : Full u v k) (l : M →+ ℤ_[2])
    (x) (hx : ∀ g, u g x = x) (hl : IsUnit (l x)) : Test u l := by
  have g := h.gate l (mem_fixed.mpr hx) hl
  let T := orbitMap u l
  have ev {Q} (hQ : Axes u Q) χ t :
      T (Q χ) t = (χ t : ℤ) • l (Q χ) := by
    rw [orbitMap_apply, h.lattice.binary.inv,
      axes_mem hQ χ _, map_zsmul]
  constructor
  · obtain ⟨e,he⟩ := g.tensor h.rank
    exact ⟨e,fun x t => congrFun (he x) t⟩
  · intro Q hQ χ
    rw [← mod2_unit]
    intro he
    have hd t : 2 ∣ T (Q χ) t := by
      rw [ev hQ, ← mod2_zero, map_zsmul, he, smul_zero]
    obtain ⟨y,hy⟩ := g.reflects _ hd
    exact axes_primitive hQ χ y hy
  · intro Q hQ a
    obtain ⟨m,hm⟩ := h.lattice.binary.card
    rw [hm, g.criterion _ m, Nat.cast_pow, Nat.cast_ofNat]
    change (∀ t, 2^m ∣ T _ t) ↔ _
    rw [map_sum]
    simp only [Finset.sum_apply, map_zsmul, Pi.smul_apply, ev hQ]
    simp_rw [fun (χ : Char G) (t : G) => smul_comm (a χ) (χ t : ℤ) (l (Q χ))]

/-- Attainment and character lattice calculation. -/
theorem assertions (h : Full u v k) {Q} (hQ : Axes u Q) : Lattice u := by
  obtain ⟨r,hr⟩ := h.trace
  obtain ⟨i⟩ := h.lattice.compare (h.normal_two hr)
  obtain ⟨⟨m,hm,⟨e⟩⟩,hi⟩ := h.lattice.binary.smith
  exact
    { regular := h.normal hQ
      axes := ⟨Q,hQ⟩
      independent := independent_eigen
      multiple := h.lattice.card_mem_E
      smith := ⟨m,hm,⟨i.symm.trans e⟩⟩
      index := by rw [AddSubgroup.index, ← Nat.card_congr i.toEquiv]; exact hi
      test := h.test }

end Full

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
lemma LineBound.outside (h : LineBound u v k) {x} (hx : sweep v 1 (k x) ≠ 0)
    (even : Even (Nat.card G)) : x ∉ E u := by
  classical
  have le : E u ≤ (sweep v 1).ker.comap k := by
    refine iSup_le fun χ y hy => ?_
    change sweep v 1 (k y) = 0
    rw [sweep_eigen _ (h.action.eigen hy)]
    obtain ⟨d,hd⟩ := even_iff_two_dvd.mp even
    rw [hd, mul_comm, mul_smul, h.two, smul_zero, ite_self]
  exact fun he => hx (le he)

end BSD.P8.VII

end OAI.NumberTheory.BirchSwinnertonDyer
