module

public import OAI.NumberTheory.Langlands.Duality.EulerBasic
public import Mathlib.Algebra.Module.ZMod

/-!
Comparison invariant for reduction mod p under finite-index inclusions, via the snake lemma.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Duality
noncomputable section

open Function (Surjective Injective)

variable {G : Type} [Group G]

namespace IsAdditive

variable {k : Type} [Field k]
variable {δ : FRep k G → ℤ} {X Y Z : FRep k G}

theorem zero_of_subsingleton (h : IsAdditive δ) (X : FRep k G) [Subsingleton X] :
    δ X = 0 := by
  have e : X.SES X X := by
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · exact fun _ _ _ => Subsingleton.elim ..
    · exact fun _ => ⟨0, Subsingleton.elim ..⟩
    · exact fun _ => iff_of_true (Subsingleton.elim ..) ⟨0, Subsingleton.elim ..⟩
  have := h e
  omega

theorem of_bijective (h : IsAdditive δ) (f : X.Hom Y) (hf : Function.Bijective f) :
    δ X = δ Y := by
  let O : FRep k G := 0
  have : Subsingleton O := inferInstanceAs (Subsingleton Unit)
  have e : X.SES Y O := by
    refine ⟨f, 0, hf.1, ?_, ?_⟩
    · exact fun _ => ⟨0, Subsingleton.elim ..⟩
    · exact fun y => iff_of_true (Subsingleton.elim ..) (hf.2 y)
  rw [h e, h.zero_of_subsingleton O, add_zero]

theorem iso (h : IsAdditive δ) : X.Iso Y → δ X = δ Y
  | ⟨e⟩ => h.of_bijective e.toIntertwiningMap e.bijective

private def toRange (f : X.Hom Y) : X.Hom (Y.sub f.range) :=
  ⟨f.toLinearMap.rangeRestrict, by intro; ext; exact Subtype.ext (f.isIntertwining _ _ _ _)⟩

private def fromRange (f : X.Hom Y) : (Y.sub f.range).Hom Y :=
  ⟨f.range.toSubmodule.subtype, by intro; rfl⟩

theorem range_inj (h : IsAdditive δ) (f : X.Hom Y) (hf : Injective f) :
    δ (Y.sub f.range) = δ X := by
  symm
  exact h.of_bijective (toRange f) ⟨fun _ _ e => hf (congrArg Subtype.val e),
    LinearMap.surjective_rangeRestrict _⟩

theorem range_surj (h : IsAdditive δ) (f : X.Hom Y) (hf : Surjective f) :
    δ (Y.sub f.range) = δ Y :=
  h.of_bijective (fromRange f) ⟨Subtype.val_injective, fun y => ⟨⟨y, hf y⟩, rfl⟩⟩

theorem range_exact (h : IsAdditive δ) (i : X.Hom Y) (q : Y.Hom Z)
    (he : Function.Exact i q) :
    δ Y = δ (Y.sub i.range) + δ (Z.sub q.range) := by
  apply h
  refine ⟨fromRange i, toRange q, Subtype.val_injective, LinearMap.surjective_rangeRestrict _, ?_⟩
  intro y
  constructor
  · intro e
    exact ⟨⟨y, (he y).mp (congrArg Subtype.val e)⟩, rfl⟩
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact Subtype.ext ((he x).mpr hx)

end IsAdditive

variable {p : ℕ} [Fact p.Prime]

namespace ModSeq

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Difference δ(coker ×p) − δ(ker ×p). -/
def index {σ : G → A → A} (s : ModSeq p σ) (δ : FRep (ZMod p) G → ℤ) : ℤ :=
  δ s.red - δ s.tor

/-- Handy constructor for maps between mod p representations via an additive relation. -/
private theorem graphed {X Y : FRep (ZMod p) G} (R : X → Y → Prop)
    (h : ∀ x, ∃! y, R x y)
    (ha : ∀ x x' y y', R x y → R x' y' → R (x + x') (y + y'))
    (hg : ∀ g x y, R x y → R (X.ρ g x) (Y.ρ g y)) :
    ∃ f : X.Hom Y, ∀ x y, f x = y ↔ R x y := by
  choose f hf hu using h
  have hfa (x z) : f (x + z) = f x + f z := (hu _ _ (ha _ _ _ _ (hf _) (hf _))).symm
  let F : X →+ Y := ⟨⟨f, by simpa using hfa 0 0⟩, hfa⟩
  refine ⟨⟨F.toZModLinearMap p, ?_⟩, fun x y => ⟨?_, fun h' => (hu x y h').symm⟩⟩
  · intro g
    ext x
    exact (hu _ _ (hg g x _ (hf _))).symm
  · rintro rfl
    exact hf x

variable {σ : G → A → A} {τ : G → B → B} {ν : G → C → C}
variable (s : ModSeq p σ) (t : ModSeq p τ) (u : ModSeq p ν)

theorem p_ι (x : s.tor) : p • s.ι x = 0 := s.exactTor.apply_apply_eq_zero _
theorem π_p (x : A) : s.π (p • x) = 0 := s.exactRed.apply_apply_eq_zero _

private theorem torMap (f : A →+ B) (hf : ∀ g x, f (σ g x) = τ g (f x)) :
    ∃ ft : s.tor.Hom t.tor, ∀ x, t.ι (ft x) = f (s.ι x) := by
  refine Exists.imp ?_ (graphed (fun x y => t.ι y = f (s.ι x)) ?_ ?_ ?_)
  · exact fun _ h x => (h _ _).mp rfl
  · intro x
    obtain ⟨y, hy⟩ := (t.exactTor _).mp (show p • f (s.ι x) = 0 by rw [← map_nsmul, p_ι, map_zero])
    exact ⟨y, hy, fun _ h' => t.inj (h'.trans hy.symm)⟩
  · intros; simp [*]
  · intros; simp [tor_eqv, *]

private theorem redMap (f : A →+ B) (hf : ∀ g x, f (σ g x) = τ g (f x)) :
    ∃ fr : s.red.Hom t.red, ∀ x, fr (s.π x) = t.π (f x) := by
  refine Exists.imp ?_ (graphed
    (fun x y => ∃ a, s.π a = x ∧ t.π (f a) = y) ?_ ?_ ?_)
  · exact fun _ h x => (h _ _).mpr ⟨_, rfl, rfl⟩
  · intro x
    obtain ⟨a, rfl⟩ := s.surj x
    refine ⟨_, ⟨_, rfl, rfl⟩, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨c, hc⟩ := (s.exactRed (b - a)).mp (by rw [map_sub, hb, sub_self])
    change p • c = b - a at hc
    rw [← sub_eq_zero, ← map_sub, ← map_sub, ← hc, map_nsmul, π_p]
  · rintro _ _ _ _ ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩
    exact ⟨a + b, by simp⟩
  · rintro g _ _ ⟨a, rfl, rfl⟩
    exact ⟨σ g a, by simp [red_eqv, hf]⟩

private theorem snakeMap (i : A →+ B) (q : B →+ C)
    (hτ : ∀ g x, τ g (p • x) = p • τ g x)
    (ei : ∀ g x, i (σ g x) = τ g (i x)) (eqv : ∀ g x, q (τ g x) = ν g (q x))
    (hi : Injective i) (hq : Surjective q) (he : Function.Exact i q) :
    ∃ d : u.tor.Hom s.red, ∀ x y, d x = y ↔
      ∃ b a, q b = u.ι x ∧ i a = p • b ∧ s.π a = y := by
  apply graphed
  · intro x
    obtain ⟨b, hb⟩ := hq (u.ι x)
    obtain ⟨a, ha⟩ := (he (p • b)).mp (by rw [map_nsmul, hb, p_ι])
    refine ⟨_, ⟨_, _, hb, ha, rfl⟩, ?_⟩
    rintro _ ⟨b', a', hb', ha', rfl⟩
    obtain ⟨c, hc⟩ := (he (b' - b)).mp (by rw [map_sub, hb, hb', sub_self])
    have : p • c = a' - a := hi (by rw [map_nsmul, hc, smul_sub, map_sub, ha, ha'])
    rw [← sub_eq_zero, ← map_sub, ← this, π_p]
  · rintro x x' _ _ ⟨b, a, _, _, rfl⟩ ⟨b', a', _, _, rfl⟩
    exact ⟨b + b', a + a', by simp [*, smul_add]⟩
  · rintro g x _ ⟨b, a, _, _, rfl⟩
    exact ⟨τ g b, σ g a, by simp [*, tor_eqv, red_eqv]⟩

theorem index_exact {δ : FRep (ZMod p) G → ℤ} (hδ : IsAdditive δ)
    (i : A →+ B) (q : B →+ C) (hτ : ∀ g x, τ g (p • x) = p • τ g x)
    (ei : ∀ g x, i (σ g x) = τ g (i x)) (eqv : ∀ g x, q (τ g x) = ν g (q x))
    (hi : Injective i) (hq : Surjective q) (he : Function.Exact i q) :
    t.index δ = s.index δ + u.index δ := by
  obtain ⟨it, hit⟩ := s.torMap t i ei
  obtain ⟨qt, hqt⟩ := t.torMap u q eqv
  obtain ⟨ir, hir⟩ := s.redMap t i ei
  obtain ⟨qr, hqr⟩ := t.redMap u q eqv
  obtain ⟨d, hd⟩ := s.snakeMap u i q hτ ei eqv hi hq he
  have ex₁ : Injective it := by
    intro _ _ h'
    exact s.inj (hi (by rw [← hit, ← hit, h']))
  have ex₂ : Function.Exact it qt := by
    intro x
    rw [← u.inj.eq_iff, hqt, map_zero, he]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨y, hy⟩ := (s.exactTor a).mp
        (show p • a = 0 from hi (by rw [map_nsmul, map_zero, ha, p_ι]))
      exact ⟨y, t.inj (by rw [hit, hy, ha])⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, (hit y).symm⟩
  have ex₃ : Function.Exact qt d := by
    intro x
    rw [hd]
    constructor
    · rintro ⟨b, a, hb, ha, ha'⟩
      obtain ⟨a', ha''⟩ := (s.exactRed _).mp ha'
      change p • a' = a at ha''
      obtain ⟨y, hy⟩ := (t.exactTor (b - i a')).mp
        (by change p • _ = _; rw [smul_sub, ← map_nsmul, ha'', ha, sub_self])
      exact ⟨y, u.inj (by rw [hqt, hy, map_sub, hb, he.apply_apply_eq_zero, sub_zero])⟩
    · rintro ⟨y, rfl⟩
      exact ⟨t.ι y, 0, (hqt y).symm, by rw [map_zero, p_ι], map_zero _⟩
  have ex₄ : Function.Exact d ir := by
    intro x
    constructor
    · obtain ⟨a, rfl⟩ := s.surj x
      rw [hir, t.exactRed]
      rintro ⟨b, hb⟩
      change p • b = i a at hb
      obtain ⟨y, hy⟩ := (u.exactTor (q b)).mp
        (by change p • _ = _; rw [← map_nsmul, hb, he.apply_apply_eq_zero])
      exact ⟨y, (hd _ _).mpr ⟨_, _, hy.symm, hb.symm, rfl⟩⟩
    · rintro ⟨y, hy⟩
      obtain ⟨_, _, _, ha, rfl⟩ := (hd _ _).mp hy
      rw [hir, ha, π_p]
  have ex₅ : Function.Exact ir qr := by
    intro x
    constructor
    · obtain ⟨b, rfl⟩ := t.surj x
      rw [hqr, u.exactRed]
      rintro ⟨c, hc⟩
      obtain ⟨b', rfl⟩ := hq c
      change p • q b' = q b at hc
      obtain ⟨a, ha⟩ := (he (b - p • b')).mp (by rw [map_sub, map_nsmul, hc, sub_self])
      exact ⟨s.π a, by rw [hir, ha, map_sub, π_p, sub_zero]⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨_, rfl⟩ := s.surj y
      rw [hir, hqr, he.apply_apply_eq_zero, map_zero]
  have ex₆ : Surjective qr := by
    intro x
    obtain ⟨c, rfl⟩ := u.surj x
    obtain ⟨_, rfl⟩ := hq c
    exact ⟨_, hqr _⟩
  unfold index
  rw [hδ.range_exact _ _ ex₂, hδ.range_exact _ _ ex₃, hδ.range_exact _ _ ex₄,
      hδ.range_exact _ _ ex₅, hδ.range_inj _ ex₁, hδ.range_surj _ ex₆]
  omega

private theorem subAction (r : G →* AddMonoid.End A) (K : AddSubgroup A)
    (h : ∀ g x, x ∈ K → r g x ∈ K) :
    ∃ r' : G →* AddMonoid.End K, ∀ g x, ((r' g x : K) : A) = r g x := by
  refine ⟨⟨⟨fun g => ((r g).comp K.subtype).codRestrict K (fun x => h g _ x.2), ?_⟩, ?_⟩,
    fun _ _ => rfl⟩
  · ext x
    change r 1 _ = _
    rw [map_one]
    rfl
  · intro g g'
    ext x
    change r (g * g') _ = _
    rw [map_mul]
    rfl

private theorem quotAction (r : G →* AddMonoid.End A) (K : AddSubgroup A)
    (h : ∀ g x, x ∈ K → r g x ∈ K) :
    ∃ r' : G →* AddMonoid.End (A ⧸ K), ∀ g (x : A), r' g (x : A ⧸ K) = (r g x : A) := by
  refine ⟨⟨⟨fun g => QuotientAddGroup.map K K (r g) (fun _ hx => h _ _ hx), ?_⟩, ?_⟩,
    fun _ _ => rfl⟩
  · ext x
    induction x using QuotientAddGroup.induction_on with
    | _ x =>
      change ((r 1 x : A) : A ⧸ K) = _
      rw [map_one]
      rfl
  · intro g g'
    ext x
    induction x using QuotientAddGroup.induction_on with
    | _ x =>
      change ((r (g * g') x : A) : A ⧸ K) = _
      rw [map_mul]
      rfl

private def ofAction [Module (ZMod p) A] [Finite A] (r : G →* AddMonoid.End A) :
    FRep (ZMod p) G :=
  FRep.of (W := A) {
    toFun g := (r g).toZModLinearMap p
    map_one' := by ext x; change r 1 x = _; rw [map_one]; rfl
    map_mul' := by intro g g'; ext x; change r (g * g') x = _; rw [map_mul]; rfl
  }

/-- Construct a mod p sequence given finiteness. -/
theorem nonempty (r : G →* AddMonoid.End A)
    [Finite (nsmulAddMonoidHom (α := A) p).ker]
    [Finite (A ⧸ (nsmulAddMonoidHom p).range)] :
    Nonempty (ModSeq p (fun g => r g)) := by
  let K := (nsmulAddMonoidHom (α := A) p).ker
  let I := (nsmulAddMonoidHom (α := A) p).range
  have hk (g : G) x (hx : x ∈ K) : r g x ∈ K := by
    change p • x = 0 at hx
    change p • r g x = _
    rw [← map_nsmul, hx, map_zero]
  have hi (g : G) x (hx : x ∈ I) : r g x ∈ I := by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨_, (map_nsmul (r g) p y).symm⟩
  obtain ⟨k, hk⟩ := subAction r K hk
  obtain ⟨i, hi⟩ := quotAction r I hi
  have hex : Function.Exact (p • ·) (QuotientAddGroup.mk' I) :=
    fun x => QuotientAddGroup.eq_zero_iff x
  let : Module (ZMod p) K := AddCommGroup.zmodModule (fun x => Subtype.ext x.2)
  let : Module (ZMod p) (A ⧸ I) := AddCommGroup.zmodModule (by
    intro x
    obtain ⟨_, rfl⟩ := QuotientAddGroup.mk'_surjective I x
    rw [← map_nsmul]
    exact hex.apply_apply_eq_zero _)
  refine ⟨⟨ofAction k, ofAction i, K.subtype, QuotientAddGroup.mk' I,
    Subtype.val_injective, ?_, hex, QuotientAddGroup.mk'_surjective I, hk,
    fun g x => (hi g x).symm⟩⟩
  intro x
  refine ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, ?_⟩
  rintro ⟨⟨_, hx⟩, rfl⟩
  exact hx

private def killed (X : FRep (ZMod p) G) : ModSeq p (fun g => X.ρ g) := by
  have hp (x : X) : p • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  refine ⟨X, X, .id _, .id _, Function.injective_id, ?_, ?_,
    Function.surjective_id, fun _ _ => rfl, fun _ _ => rfl⟩
  · exact fun x => iff_of_true (hp _) ⟨_, rfl⟩
  · intro x
    refine ⟨fun hx => ⟨0, (hp 0).trans hx.symm⟩, ?_⟩
    rintro ⟨_, rfl⟩
    exact hp _

private theorem index_finite [Finite A] (r : G →* AddMonoid.End A)
    (s : ModSeq p (fun g => r g)) {δ} (hδ : IsAdditive δ) :
    s.index δ = 0 := by
  induction hn : Nat.card A using Nat.strong_induction_on generalizing A with
  | h n ih =>
  let f := nsmulAddMonoidHom (α := A) p
  by_cases hf : Surjective f
  · have : Subsingleton s.tor := ⟨fun x y => s.inj <|
      (Finite.injective_iff_surjective.mpr hf) ((s.p_ι x).trans (s.p_ι y).symm)⟩
    have h0 (x : s.red) : x = 0 := by
      obtain ⟨a, rfl⟩ := s.surj x
      exact (s.exactRed a).mpr (hf a)
    have : Subsingleton s.red := ⟨fun x y => (h0 x).trans (h0 y).symm⟩
    rw [index, hδ.zero_of_subsingleton, hδ.zero_of_subsingleton, sub_self]
  · have hsub : (f.range : Set A) ⊂ Set.univ :=
      ⟨Set.subset_univ _, fun h => hf (fun x => h (Set.mem_univ x))⟩
    have hcard : Nat.card f.range < n := by
      change Nat.card (f.range : Set A) < n
      simpa only [Nat.card_univ, hn] using Set.finite_univ.card_lt_card hsub
    have hstable (g : G) x (hx : x ∈ f.range) : r g x ∈ f.range := by
      obtain ⟨y, rfl⟩ := hx
      exact ⟨_, (map_nsmul (r g) p y).symm⟩
    obtain ⟨r', hr'⟩ := subAction r f.range hstable
    obtain ⟨u⟩ := nonempty (p := p) r'
    rw [index_exact (killed s.tor) s u hδ s.ι f.rangeRestrict, ih _ hcard r' u rfl]
    · change δ s.tor - δ s.tor + 0 = 0
      simp
    · exact fun _ _ => map_nsmul _ _ _
    · exact s.tor_eqv
    · intro g x
      apply Subtype.ext
      rw [hr']
      exact (map_nsmul (r g) p x).symm
    · exact s.inj
    · exact f.rangeRestrict_surjective
    · intro x
      rw [← s.exactTor x]
      exact Subtype.ext_iff

/-- Invariance of the mod p index under finite-index inclusion. -/
theorem index_incl {δ} (hδ : IsAdditive δ) (r : G →* AddMonoid.End B)
    (t : ModSeq p (fun g => r g)) (i : A →+ B) [Finite (B ⧸ i.range)]
    (ei : ∀ g x, i (σ g x) = r g (i x)) (hi : Injective i) :
    s.index δ = t.index δ := by
  have hstable (g : G) x (hx : x ∈ i.range) : r g x ∈ i.range := by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨_, ei g y⟩
  obtain ⟨r', hr'⟩ := quotAction r i.range hstable
  obtain ⟨u⟩ := nonempty (p := p) r'
  rw [index_exact s t u hδ i (QuotientAddGroup.mk' i.range) (fun _ _ => map_nsmul _ _ _) ei
      (fun g x => (hr' g x).symm) hi (QuotientAddGroup.mk'_surjective _)
      (fun x => QuotientAddGroup.eq_zero_iff x),
      index_finite r' u hδ, add_zero]
