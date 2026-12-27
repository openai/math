module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Crossing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Bass.Bass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Visit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fields
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FixedField

/-!
# A common list of symbols

For a given pair of units on a finite cover, produce an
actual list of symbols over FF that stands for the total
fibre symbol. We use one complex generic point and then
transport via automorphisms of ℂ. The identity can be
tested at **any** embedding k of FF in ℂ with a partial
symbol on ℂ; one needs the unit values and an auxiliary
finite stable set S in the symbol domain, and the size
of S is bounded uniformly in k.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Reef
open _root_.CategoryTheory CategoryTheory AlgebraicGeometry Plate Common Spray Sing Esis
open scoped Common.Analytic

variable {U X : QP ℚ} {E : EC ℚ}
variable {i : U ⟶ E.qp} {f : X ⟶ U} {a b : X ⟶ QP.gm ℚ}

abbrev Knob := Vista.qq.Turn

def lift (g : ℂ ≃+* ℂ) : Knob :=
  ⟨g, DFunLike.congr_fun (show (g : ℂ →+* ℂ).comp _ = Vista.qq.emb from Subsingleton.elim ..)⟩

abbrev Fib (f : X ⟶ U) (x : U.pt here) := {y // f.hom.app here y = x}

lemma val_on (g : Knob) (a : X ⟶ QP.gm ℚ) (x : X.pt here) :
    g.ring (pointVal a x) = pointVal a (g.on X x) := by
  exact congrArg (gmVal here) (g.on_map a x)

lemma fin (hf : f.IsEtCover) (x : U.pt here) : Finite (Fib f x) :=
  ((hf.top here).finite x).to_subtype

def turnFib {x y : U.pt here} (g : Knob) (h : g.on U x = y) :
    Fib f x ≃ Fib f y where
  toFun z := ⟨g.on X z.1, (g.on_map f _).symm.trans ((congrArg _ z.2).trans h)⟩
  invFun z := ⟨g⁻¹.on X z.1, (g⁻¹.on_map f _).symm.trans
    ((congrArg _ (z.2.trans h.symm)).trans (g.inv_on x))⟩
  left_inv _ := Subtype.ext (g.inv_on _)
  right_inv _ := Subtype.ext (g.on_inv _)

/-- Common symbols on one generic fibre. -/
structure Rig (i : U ⟶ E.qp) (f : X ⟶ U) (a b : X ⟶ QP.gm ℚ)
    (σ : Letters (FF E)) (k : FF E →+* ℂ)
    (x : U.pt here) (S : Set ℂ) : Prop where
  land : i.hom.app here x = E.map k (Subsingleton.elim ..) E.space.eta
  finite : S.Finite
  stable : ∀ g : Knob, (∀ t, g.ring (k t) = k t) → g.on U x = x ∧ Set.MapsTo g.ring S S
  formula {A : Type} [AddCommGroup A] {L : Subfield ℂ} {b' : ℂ → ℂ → A} :
    Bass.Sym L b' → S ⊆ L →
      (∀ t : Fib f x, (pointVal a t : ℂ) ∈ L) →
      (∀ t : Fib f x, (pointVal b t : ℂ) ∈ L) →
      (σ.map fun p ↦ b' (k p.1) (k p.2)).sum =
        ∑ᶠ t : Fib f x, b' (pointVal a t) (pointVal b t)

private lemma land (i : U ⟶ E.qp) [IsOpenImmersion i.hom.scheme.left]
    (hu : Nonempty (U.pt here)) (k : FF E →+* ℂ) :
    ∃ x : U.pt here, i.hom.app here x = E.map k (Subsingleton.elim ..) E.space.eta ∧
      ∀ g : Knob, (∀ t, g.ring (k t) = k t) → g.on U x = x := by
  let y : E.space.pt here := E.map k (Subsingleton.elim ..) E.space.eta
  have gen : E.space.Generic y := E.space.generic_eta.map k (Subsingleton.elim ..)
  obtain ⟨x, hx⟩ : y ∈ Set.range (i.hom.app here) := by
    apply (i.hom.range_app_of_open _).mpr
    rintro _ ⟨p, rfl⟩
    change E.space.probe y p ∈ _
    rw [gen]
    let z := U.space.support hu.some
    let w : E.scheme.left := i.hom.scheme.left z
    exact (genericPoint_specializes w).mem_open
      i.hom.scheme.left.isOpenEmbedding.isOpen_range ⟨z, rfl⟩
  refine ⟨x, hx, fun g hg ↦ i.hom.app_injective_of_mono here ?_⟩
  refine (g.on_map i x).symm.trans ((congrArg _ hx).trans (Eq.trans ?_ hx.symm))
  exact E.map_map_eq (show g.ring.comp k = k from RingHom.ext hg) _

private lemma split {α β : Type} (l : List β) (f : α → β)
    (h : ∀ x ∈ l, ∃ y, f y = x) : ∃ s, List.map f s = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x l ih =>
    obtain ⟨s, hs⟩ := ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb))
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    exact ⟨y :: s, by rw [List.map_cons, hs, hy]⟩

private lemma rig (i : U ⟶ E.qp) [IsOpenImmersion i.hom.scheme.left]
    (hu : Nonempty (U.pt here)) (hf : f.IsEtCover) (a b : X ⟶ QP.gm ℚ)
    (k : FF E →+* ℂ) : ∃ σ x S, Rig i f a b σ k x S := by
  obtain ⟨x, hx, stable⟩ := land i hu k
  have := fin hf x
  let := Fintype.ofFinite (Fib f x)
  let G : Set (ℂ ≃+* ℂ) := {g | ∀ t, g (k t) = k t}
  have input : Bass.Input G (fun t : Fib f x ↦ pointVal a t) (fun t ↦ pointVal b t) :=
    ⟨fun _ ↦ Units.ne_zero _, fun _ ↦ Units.ne_zero _, fun g hg ↦
      ⟨turnFib (lift g) (stable (lift g) hg), fun t ↦
        ⟨val_on (lift g) a _, val_on (lift g) b _⟩⟩⟩
  obtain ⟨S, fs, gv, τ, fixed, eq⟩ := Bass.descent input
  have val (z : ℂ) (nz : z ≠ 0) (h : ∀ g ∈ G, g z = z) :
      ∃ y : (FF E)ˣ, k y = z := by
    let := k.toAlgebra
    have := k.charZero
    obtain ⟨y, hy⟩ := fixed_aut (K := FF E) z h
    have ny : y ≠ 0 := by rintro rfl; exact nz (hy.symm.trans (map_zero _))
    exact ⟨Units.mk0 _ ny, hy⟩
  have lift : ∃ σ : Letters (FF E), (σ.map (fun x ↦ (k x.1, k x.2))) = τ := by
    refine split _ _ fun z hz ↦ ?_
    obtain ⟨n, m, g⟩ := fixed z hz
    obtain ⟨y, a⟩ := val _ n (fun j h ↦ (g j h).1)
    obtain ⟨w, b⟩ := val _ m (fun j h ↦ (g j h).2)
    exact ⟨(y,w), Prod.ext a b⟩
  obtain ⟨σ, rfl⟩ := lift
  refine ⟨σ, x, S, hx, fs, fun g h ↦ ⟨stable g h, gv g.1 h⟩,
    fun hb hS ha hc ↦ ?_⟩
  simpa only [List.map_map, Function.comp_def, finsum_eq_sum_of_fintype] using
    eq _ hb hS (fun t ↦ ⟨ha t, Units.ne_zero _⟩) (fun t ↦ ⟨hc t, Units.ne_zero _⟩)

lemma pull {F K : Type} [Field F] [Field K] (g : F →+* K)
    {A : Type} [AddCommGroup A] {b : K → K → A} {L : Subfield K} (h : Bass.Sym L b) :
    Bass.Sym (L.comap g) (fun x y ↦ b (g x) (g y)) := by
  have t {x} (hx : Bass.Has (L.comap g) x) : Bass.Has L (g x) :=
    ⟨hx.1, (map_ne_zero _).mpr hx.2⟩
  exact ⟨fun x y z ↦ by rw [map_mul, h.left (t x) (t y) (t z)],
    fun x y z ↦ by rw [map_mul, h.right (t x) (t y) (t z)],
    fun x ↦ h.diag (t x), fun x y e ↦ h.stein (t x) (t y) (by rw [← map_add, e, map_one])⟩

variable {k j : FF E →+* ℂ} {σ : Letters (FF E)} {x : U.pt here} {S : Set ℂ}

private lemma Rig.change (r : Rig i f a b σ k x S) (g : Knob) (hg : ∀ t, g.ring (k t) = j t) :
    Rig i f a b σ j (g.on U x) (g.ring '' S) where
  land := by
    refine (g.on_map i _).symm.trans ((congrArg _ r.land).trans ?_)
    exact E.map_map_eq (show g.ring.comp k = j from RingHom.ext hg) _
  finite := r.finite.image _
  stable h hh := by
    have t c : (g⁻¹ * h * g).ring (k c) = k c := by
      rw [Vista.Turn.mul_ring, Vista.Turn.mul_ring, hg, hh, ← hg, g.inv_ring_ring]
    obtain ⟨l, m⟩ := r.stable _ t
    constructor
    · simpa using congrArg (g.on U) l
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, m hz, g.ring_inv_ring _⟩
  formula {A} _ {L b'} hb hS ha hc := by
    let e : Fib f x ≃ _ := turnFib g rfl
    have mem {a : X ⟶ QP.gm ℚ}
        (h : ∀ t : Fib f (g.on U x), (pointVal a t : ℂ) ∈ L)
        (t : Fib f x) : g.ring (pointVal a t) ∈ L := by
      rw [val_on]; exact h (e t)
    have eq := r.formula (pull g.ring hb) (fun z hz ↦ hS ⟨_, hz, rfl⟩) (mem ha) (mem hc)
    simp only [hg, val_on] at eq
    exact eq.trans (finsum_eq_of_bijective _ e.bijective (fun _ ↦ rfl))

lemma emb (E : EC ℚ) : Nonempty (FF E →+* ℂ) := by
  have := ff_countable E
  obtain ⟨k, _⟩ := extend_emb (Cardinal.mk_le_aleph0.trans Cardinal.aleph0_lt_continuum.le)
    (algebraMap ℚ (FF E)) here (RingHom.injective _) (RingHom.injective _)
  exact ⟨k⟩

def Hoist (i : U ⟶ E.qp) (f : X ⟶ U) (a b : X ⟶ QP.gm ℚ)
    (σ : Letters (FF E)) (c : ℕ) : Prop :=
  ∀ k, ∃ x S, Rig i f a b σ k x S ∧ Nat.card (Fib f x ⊕ S) = c

theorem hoist (i : U ⟶ E.qp) [IsOpenImmersion i.hom.scheme.left]
    (hu : Nonempty (U.pt here)) (hf : f.IsEtCover) (a b : X ⟶ QP.gm ℚ) :
    ∃ σ c, Hoist i f a b σ c := by
  obtain ⟨k⟩ := emb E
  obtain ⟨σ, x, S, r⟩ := rig i hu hf a b k
  refine ⟨σ, Nat.card (Fib f x ⊕ S), fun j ↦ ?_⟩
  have := ff_countable E
  obtain ⟨g, hg⟩ := complex_conjugate_embeddings k j k.injective j.injective
  refine ⟨_, _, r.change (lift g) hg, (Nat.card_congr (Equiv.sumCongr
    (turnFib _ rfl) (Equiv.Set.image _ _ (lift g).ring.injective))).symm⟩

/-! Tropical test. -/

section
variable {F K : Type} [Field F] [Field K]

private lemma valuation (i : F →+* K) (V : ValuationSubring F) :
    ∃ W : ValuationSubring K, ∀ x, i x ∈ W ↔ x ∈ V := by
  let f := i.comp V.subtype
  obtain ⟨W, h, l⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨W, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ h ⟨_, hx⟩⟩⟩
  by_cases nz : x = 0
  · exact nz ▸ V.zero_mem
  rcases V.mem_or_inv_mem x with y | y
  · exact y
  have t : IsUnit (⟨_, y⟩ : V) := by
    rw [← isUnit_map_iff (f.codRestrict _ h)]
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hx⟩,
      Subtype.ext (show i x⁻¹ * i x = 1 by rw [← map_mul, inv_mul_cancel₀ nz, map_one])⟩
  obtain ⟨z, e⟩ := t.exists_right_inv
  have : (z : F) = x := mul_left_cancel₀ (inv_ne_zero nz)
    ((congrArg Subtype.val e).trans (inv_mul_cancel₀ nz).symm)
  exact this ▸ z.prop

private lemma through {D H : Type} [CommGroup D] [CommGroup H] (g : D →* H)
    (j : D →* Multiplicative ℝ) (h : g.ker ≤ j.ker) :
    ∃ r : H →* Multiplicative ℝ, ∀ x, r (g x) = j x := by
  have t : g.rangeRestrict.ker ≤ j.ker := fun _ e ↦ h (congrArg Subtype.val e)
  let u := g.rangeRestrict.liftOfSurjective g.rangeRestrict_surjective ⟨j, t⟩
  obtain ⟨r, e⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom
    g.range.subtype.toAdditive (fun _ _ e ↦ Subtype.ext e) u.toAdditive
  refine ⟨r.toMultiplicative, fun x ↦ ?_⟩
  have e' : r.toMultiplicative (g x) = u (g.rangeRestrict x) :=
    DFunLike.congr_fun e (Additive.ofMul (g.rangeRestrict x))
  refine e'.trans ?_
  simp [u]

private lemma prolong (i : F →+* K) {V : ValuationSubring F} {W : ValuationSubring K}
    (hw : ∀ x, i x ∈ W ↔ x ∈ V) {a : Eye F} (ha : Sees V a) :
    ∃ b, Sees W b ∧ (∀ x, b (Units.map i.toMonoidHom x) = a x) ∧
      ∀ x y : Kˣ, W.valuation x = W.valuation y → b x = b y := by
  let g := Units.map W.valuation.toMonoidHom
  let f := g.comp (Units.map i.toMonoidHom)
  have t : f.ker ≤ a.ker := by
    intro x hx
    have e : W.valuation (i x) = 1 := congrArg Units.val (show f x = 1 from hx)
    apply ha
    · rw [← hw, ← W.valuation_le_one_iff, e]
    · rw [← hw, ← W.valuation_le_one_iff, map_inv₀, map_inv₀, e, inv_one]
  obtain ⟨r, e⟩ := through f a t
  refine ⟨r.comp g, ?_, e, fun x y h ↦ congrArg r (Units.ext h)⟩
  intro x h k
  rw [← W.valuation_le_one_iff] at h k
  rw [map_inv₀, inv_le_one₀ ((map_ne_zero _).mpr x.ne_zero).bot_lt] at k
  rw [MonoidHom.comp_apply, show g x = 1 from Units.ext (le_antisymm h k), map_one]

private lemma wedge (W : ValuationSubring K) (a b : Eye K)
    (ha : ∀ x y : Kˣ, W.valuation x = W.valuation y → a x = a y)
    (hb : ∀ x y : Kˣ, W.valuation x = W.valuation y → b x = b y) :
    ∃ d : K → K → ℝ, Bass.Sym ⊤ d ∧ ∀ x y : Kˣ, d x y = det a b (x,y) := by
  let u : K → Kˣ := Function.extend Units.val id (fun _ ↦ 1)
  have ok (x : Kˣ) : u x = x := Units.val_injective.extend_apply ..
  have vu {x} (h : Bass.Has ⊤ x) : (u x : K) = x :=
    congrArg Units.val (ok (Units.mk0 _ h.2))
  have mul {x y} (hx : Bass.Has ⊤ x) (hy : Bass.Has ⊤ y) : u (x*y) = u x * u y :=
    Units.ext (by rw [vu (hx.mul hy), Units.val_mul, vu hx, vu hy])
  refine ⟨fun x y ↦ det a b (u x, u y), ⟨?_, ?_, ?_, ?_⟩, by simp [ok]⟩
  · intro x y z hx hy _
    simp only [mul hx hy, det, map_mul, toAdd_mul]
    ring
  · intro x y z _ hy hz
    simp only [mul hy hz, det, map_mul, toAdd_mul]
    ring
  · intro x _
    simp only [det]
    ring
  · intro x y hx hy h
    simp only [det]
    rcases lt_trichotomy (W.valuation x) (W.valuation y) with t|t|t
    · have e : W.valuation (u y) = W.valuation ((1 : Kˣ) : K) := by
        rw [vu hy, ← W.valuation.map_add_eq_of_lt_right t, h, Units.val_one]
      simp [ha _ _ e, hb _ _ e]
    · have e : W.valuation (u x) = W.valuation (u y) := by rw [vu hx, vu hy, t]
      rw [ha _ _ e, hb _ _ e]
      ring
    · have e : W.valuation (u x) = W.valuation ((1 : Kˣ) : K) := by
        rw [vu hx, ← W.valuation.map_add_eq_of_lt_left t, h, Units.val_one]
      simp [ha _ _ e, hb _ _ e]

end

theorem Hoist.dry {c : ℕ} {q : Nat.Primes} (h : Hoist i f a b σ c)
    (hb : Bare q f a b) : Dry q σ := by
  obtain ⟨k⟩ := emb E
  obtain ⟨x, S, r, -⟩ := h k
  intro V hv u v hu tv
  obtain ⟨W, hw⟩ := valuation k V
  obtain ⟨u', see, e, same⟩ := prolong k hw hu
  obtain ⟨v', see', e', same'⟩ := prolong k hw tv
  obtain ⟨d, hd, wd⟩ := wedge W u' v' same same'
  have hr (p : Nat.Primes) (hp : p ≠ q) : (p.val : ℂ)⁻¹ ∈ W := by
    rw [← map_natCast k, ← map_inv₀, hw]; exact hv p hp
  have val (z : (FF E)ˣ × (FF E)ˣ) : d (k z.1) (k z.2) = det u v z :=
    (wd (Units.map k.toMonoidHom z.1) (Units.map k.toMonoidHom z.2)).trans
      (by simp only [det, e, e'])
  have eq := r.formula hd (fun _ _ ↦ trivial) (fun _ ↦ trivial) (fun _ ↦ trivial)
  simp only [val, wd] at eq
  exact eq.trans (hb W hr u' v' see see' x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Reef
