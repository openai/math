module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Sub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Quotient

/-!
# Quotient sheaves

Quotients, layers; helpers for defining sheaves via stalkwise quotients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R S : Type} [CommRing R] [CommRing S] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {B : Sheaf Y} {C : Sheaf Z} {D : Sheaf X}
  {f : CMap Y X} {g : CMap Z Y}

theorem Map.Surjective.good_iff {u : A.Hom D i} (h : u.Surjective) {t} :
    D.Good x t ↔ ∃ w, A.Good x w ∧ ∀ᶠ z in 𝓝 x, u z (w z) = t z := by
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨a,e⟩ := h x (t x)
    obtain ⟨w,g,_,d⟩ := u.realize_lift k e
    exact ⟨w,g,d⟩
  · rintro ⟨_,g,d⟩
    exact (u.good g).congr d

theorem Linear.of_surjective [∀ x, Module R (A.stalk x)] [A.Linear R]
    [∀ x, Module R (D.stalk x)]
    (u : A.Hom D i) (h : u.Surjective) (l : u.Linear R) :
    D.Linear R where
  stalk x := .of_surjective (u x) (h x) (l x)
  smul {x t} k r := by
    obtain ⟨w,g,e⟩ := h.good_iff.mp k
    exact h.good_iff.mpr ⟨_,g.smul r, e.mono fun z hz => (l z r _).trans (congrArg (r • ·) hz)⟩

theorem Linear.of_injective [∀ x, Module R (A.stalk x)] [∀ x, Module R (D.stalk x)] [D.Linear R]
    (u : A.Hom D i) (h : u.Injective) (l : u.Linear R) :
    A.Linear R where
  stalk x := .of_injective (u x) (h x) (l x)
  smul k r := (u.good_iff h).mp (by simpa [l.map_smul] using! (u.good k).smul r)

section Induced
variable (A) (L : X → DG) (q : ∀ x, (A.stalk x).Hom (L x))
    (surj : ∀ x, Function.Surjective (q x))
    (ker : ∀ {x w}, A.Good x w → q x (w x) = 0 → ∀ᶠ z in 𝓝 x, q z (w z) = 0)

/-- Build a quotient sheaf with prescribed stalks. -/
@[instance_reducible] def ofSurjective : Sheaf X where
  stalk := L
  Good x t := ∃ w, A.Good x w ∧ ∀ᶠ z in 𝓝 x, q z (w z) = t z
  good_congr := by
    rintro _ _ _ ⟨_,g,d⟩ e
    exact ⟨_,g,(d.and e).mono fun _ h => h.1.trans h.2⟩
  good_eventually := by
    rintro _ _ ⟨_,g,e⟩
    exact (g.eventually.and e.eventually_nhds).mono fun _ h => ⟨_,h⟩
  good_zero x := ⟨0,A.good_zero x,.of_forall fun _ => map_zero _⟩
  good_add := by
    rintro _ _ _ ⟨_,g,d⟩ ⟨_,k,e⟩
    exact ⟨_,g.add k,(d.and e).mono fun _ h => (map_add ..).trans (congrArg₂ _ h.1 h.2)⟩
  good_neg := by
    rintro _ _ ⟨_,g,d⟩
    exact ⟨_,g.neg,d.mono fun _ h => (map_neg ..).trans (congrArg _ h)⟩
  good_part := by
    rintro _ _ ⟨_,g,d⟩ i
    exact ⟨_,g.part i,d.mono fun z h => by rw [(q z).map_part,h,add_zero]⟩
  good_d := by
    rintro _ _ ⟨_,g,d⟩
    exact ⟨_,g.d,d.mono fun z h => ((q z).d_apply₀ _).symm.trans (congrArg _ h)⟩
  separated := by
    rintro _ _ ⟨_,g,d⟩ e
    exact (d.and (ker g (d.self_of_nhds.trans e))).mono fun _ h => h.1.symm.trans h.2
  realize {x} b := by
    obtain ⟨a,rfl⟩ := surj x b
    obtain ⟨w,g,rfl⟩ := A.realize a
    exact ⟨_,⟨w,g,.of_forall fun _ => rfl⟩,rfl⟩
  bdd := A.bdd.imp fun _ h x => (h x).of_surjective (q x) (surj x)

def toOfSurjective : A.Hom (A.ofSurjective L q surj ker) :=
  ⟨q,fun h => ⟨_,h,.of_forall fun _ => rfl⟩⟩

end Induced

namespace Sub

variable (s : A.Sub)

/-- Quotient by a subsheaf. -/
@[instance_reducible] def Quot : Sheaf X :=
  A.ofSurjective (fun x => (s x).Quot) (fun x => (s x).mkQ)
    (fun x => (s x).surjective_mkQ)
    (fun h e => ((s.stable h ((s _).mkQ_eq_zero.mp e))).mono fun z => (s z).mkQ_eq_zero.mpr)

@[instance_reducible] def mkQ : A.Hom s.Quot :=
  ⟨fun x => (s x).mkQ, fun h => ⟨_,h,.of_forall fun _ => rfl⟩⟩

theorem mkQ_apply (z) : s.mkQ z = (s z).mkQ := rfl

theorem surjective_mkQ : s.mkQ.Surjective := fun x => (s x).surjective_mkQ

@[simp] theorem mkQ_eq_zero {a} : s.mkQ.here x a = 0 ↔ a ∈ s x :=
  (s x).mkQ_eq_zero

theorem mkQ_eq {a b} : s.mkQ x a = s.mkQ x b ↔ a-b ∈ s x :=
  (s x).mkQ_eq

@[simp] theorem ker_mkQ : s.mkQ.ker = s := ext fun x => (s x).ker_mkQ

theorem ge_quot (h : A.GE i) : s.Quot.GE i := fun x => (s x).ge_quot (h x)
theorem le_quot (h : A.LE i) : s.Quot.LE i := fun x => (s x).le_quot (h x)

section
variable (R) [∀ x, Module R (A.stalk x)] [s.Linear R]

instance : Module R (s.Quot.stalk x) := (inferInstance : Module R ((s x).Quot))

theorem mkQ_linear : s.mkQ.Linear R := fun x => (s x).mkQ_linear R

instance [A.Linear R] : s.Quot.Linear R := .of_surjective s.mkQ s.surjective_mkQ (s.mkQ_linear R)

instance (t : A.Sub) [t.Linear R] : (t.map s.mkQ).Linear R :=
  linear_map (s.mkQ_linear R)

instance (t : s.Quot.Sub) [t.Linear R] : (t.comap s.mkQ).Linear R :=
  linear_comap (s.mkQ_linear R)

end

@[simp] theorem mkQ_Γ_eq_zero {w} : s.mkQ.Γ w = 0 ↔ w ∈ s.Γ :=
  DFunLike.ext_iff.trans (forall_congr' fun _ => s.mkQ_eq_zero)

@[simp] theorem mkQ_on_eq_zero {U w} : s.mkQ.on U w = 0 ↔ w ∈ s.ΓOn U :=
  DFunLike.ext_iff.trans (forall_congr' fun _ => s.mkQ_eq_zero)

section
variable (u : A.Map f B i) (h : ∀ y, ∀ a ∈ s (f y), u y a = 0)

def liftQ : s.Quot.Map f B i :=
  s.mkQ.desc u s.surjective_mkQ (fun y a e => h y a (s.mkQ_eq_zero.mp e))

theorem liftQ_apply (y) : s.liftQ u h y = (s (f y)).liftQ (u y) (h y) := rfl

@[simp] theorem liftQ_mkQ (y a) :
    (s.liftQ u h).getHere y (s.mkQ.here (no_index (f y)) a) = u y a :=
  (s (f y)).liftQ_mkQ (u y) (h y) a

theorem liftQ_injective :
    (s.liftQ u h).Injective ↔ ∀ y, (u y).ker ≤ s (f y) :=
  forall_congr' fun y => (s (f y)).liftQ_injective (u y) (h:=h y)

theorem liftQ_surjective : (s.liftQ u h).Surjective ↔ u.Surjective :=
  forall_congr' fun y => (s (f y)).liftQ_surjective (u y) (h:=h y)
end

variable {s} {t : A.Sub}

def factor (h : s ≤ t) : s.Quot.Hom t.Quot :=
  s.liftQ t.mkQ (fun x _ m => t.mkQ_eq_zero.mpr (h x m))

theorem factor_apply (h : s ≤ t) (z) : factor h z = DG.Sub.factor (h z) := rfl

@[simp] theorem factor_mkQ (h : s ≤ t) (z a) : (factor h).here z (s.mkQ.here z a) = t.mkQ z a :=
  DG.Sub.factor_mkQ (h z) a

theorem surjective_factor (h : s ≤ t) : (factor h).Surjective :=
  fun x => DG.Sub.surjective_factor (h x)

theorem factor_linear [∀ x, Module R (A.stalk x)] [s.Linear R] [t.Linear R] (h : s ≤ t) :
    (factor h).Linear R := fun x => DG.Sub.factor_linear R (h x)

end Sub

namespace Map

section
variable (u : A.Map f B i) (s : A.Sub) (t : B.Sub) (h : u.Maps s t)

def mapQ : s.Quot.Map f t.Quot i :=
  s.liftQ (t.mkQ.composeLeft u) (fun y a m => t.mkQ_eq_zero.mpr (h y a m))

theorem mapQ_apply (y) : u.mapQ s t h y = (u y).mapQ _ _ (h y) := rfl

@[simp] theorem mapQ_mkQ (y a) :
    (u.mapQ s t h).getHere y (s.mkQ.here (no_index (f y)) a) = t.mkQ y (u y a) :=
  (u y).mapQ_mkQ _ _ (h y) a

theorem mapQ_injective :
    (u.mapQ s t h).Injective ↔ ∀ y, (t y).comap (u y) ≤ s (f y) :=
  forall_congr' fun y => (u y).mapQ_injective _ _ (h y)

theorem mapQ_surjective :
    (u.mapQ s t h).Surjective ↔ u.range ⊔ t = ⊤ := by
  rw [DFunLike.ext_iff]
  exact forall_congr' fun y => (u y).mapQ_surjective _ _ (h y)
end

variable [∀ x, Module R (A.stalk x)] [∀ y, Module S (B.stalk y)]
    {σ : R →+* S} {u : A.Map f B i}

theorem Semilinear.liftQ (hu : u.Semilinear σ) (s : A.Sub) [s.Linear R] (h) :
    (s.liftQ u h).Semilinear σ :=
  fun y => (hu y).liftQ (s (f y)) (h y)

theorem Semilinear.mapQ (hu : u.Semilinear σ) (s : A.Sub) (t : B.Sub)
    [s.Linear R] [t.Linear S] (h) : (u.mapQ s t h).Semilinear σ :=
  fun y => (hu y).mapQ _ _ (h y)

end Map

namespace Pair

variable {E : Sheaf X} (p : A.Pair D E) (s : A.Sub) (t : D.Sub) (v : E.Sub)

section
variable (l : ∀ x, ∀ a ∈ s x, ∀ b, p x a b = 0) (r : ∀ x a b, b ∈ t x → p x a b = 0)

def liftQ : s.Quot.Pair t.Quot E :=
  p.desc s.mkQ t.mkQ s.surjective_mkQ t.surjective_mkQ
    (fun x a b h => l x a (s.mkQ_eq_zero.mp h) b)
    (fun x a b h => r x a b (t.mkQ_eq_zero.mp h))

theorem liftQ_apply (z) : p.liftQ s t l r z = (p z).liftQ _ _ (l z) (r z) := rfl

@[simp] theorem liftQ_mkQ (z a b) :
    p.liftQ s t l r z (s.mkQ.here z a) (t.mkQ.here z b) = p z a b :=
  (p z).liftQ_mkQ _ _ (l z) (r z) a b

end

section
variable (l : ∀ x, ∀ a ∈ s x, ∀ b, p x a b ∈ v x) (r : ∀ x a b, b ∈ t x → p x a b ∈ v x)

def mapQ : s.Quot.Pair t.Quot v.Quot :=
  (p.post v.mkQ).liftQ s t
    (fun x a h b => v.mkQ_eq_zero.mpr (l x a h b))
    (fun x a b h => v.mkQ_eq_zero.mpr (r x a b h))

theorem mapQ_apply (z) : p.mapQ s t v l r z = (p z).mapQ _ _ _ (l z) (r z) := rfl

@[simp] theorem mapQ_mkQ (z a b) :
    p.mapQ s t v l r z (s.mkQ.here z a) (t.mkQ.here z b) = v.mkQ z (p z a b) :=
  (p z).mapQ_mkQ _ _ _ (l z) (r z) a b

end

variable {p} [∀ x, Module R (A.stalk x)] [∀ x, Module R (D.stalk x)] [∀ x, Module R (E.stalk x)]
    [s.Linear R] [t.Linear R] [v.Linear R]

theorem Bilinear.liftQ (hp : p.Bilinear R) (l r) :
    (p.liftQ s t l r).Bilinear R :=
  fun x => (hp x).liftQ _ _ (l x) (r x)

theorem Bilinear.mapQ (hp : p.Bilinear R) (l r) :
    (p.mapQ s t v l r).Bilinear R :=
  fun x => (hp x).mapQ _ _ _ (l x) (r x)

end Pair

namespace Sub
variable (s t : A.Sub)

/-- The subquotient `s / (s ⊓ t)`. -/
abbrev layer : Sheaf X := (t.comap s.ι).Quot

def π : s.sheaf.Hom (s.layer t) := (t.comap s.ι).mkQ

theorem surjective_π : (s.π t).Surjective := surjective_mkQ _

theorem π_apply (z) : s.π t z = (s z).π (t z) := rfl

@[simp] theorem π_eq_zero {a} : (s.π t).here x a = 0 ↔ (a : A.stalk x) ∈ t x :=
  (s x).π_eq_zero (t x)

theorem π_eq {a b} : s.π t x a = s.π t x b ↔ (a : A.stalk x) - (b : A.stalk x) ∈ t x :=
  (s x).π_eq (t x)

@[simp] theorem ker_π : (s.π t).ker = t.comap s.ι := ker_mkQ _

def layerι : (s.layer t).Hom t.Quot :=
  s.ι.mapQ (t.comap s.ι) t (fun _ _ h => h)

theorem layerι_apply (z) : s.layerι t z = (s z).layerι (t z) := rfl

@[simp] theorem layerι_π (z a) :
    (s.layerι t).here z ((s.π t).here z a) = t.mkQ z a :=
  (s z).layerι_π (t z) a

theorem injective_layerι : (s.layerι t).Injective :=
  fun x => (s x).injective_layerι (t x)

@[simp] theorem range_layerι : (s.layerι t).range = s.map t.mkQ :=
  ext fun x => (s x).range_layerι (t x)

variable (R) [∀ x, Module R (A.stalk x)] [s.Linear R] [t.Linear R]

theorem π_linear : (s.π t).Linear R := (t.comap s.ι).mkQ_linear R

theorem layerι_linear : (s.layerι t).Linear R :=
  (s.ι_linear R).mapQ _ _ _

end Sub

namespace Map

variable (u : A.Map f B i) (s s₀ : A.Sub) (t t₀ : B.Sub)
    (h : u.Maps s t) (h₀ : u.Maps (s ⊓ s₀) t₀)

def layer : (s.layer s₀).Map f (t.layer t₀) i :=
  (u.subMap s t h).mapQ _ _ (fun y a m => h₀ y a ⟨a.prop,m⟩)

theorem layer_apply (y) :
    u.layer s s₀ t t₀ h h₀ y =
      (u y).layer _ (s₀ (f y)) _ (t₀ y) (h y) (fun a m k => h₀ y a ⟨m,k⟩) := rfl

@[simp] theorem layer_π (y a) :
    (u.layer s s₀ t t₀ h h₀).getHere y ((s.π s₀).here (no_index (f y)) a) =
      t.π t₀ y (u.subMap s t h y a) :=
  (u y).layer_π _ _ _ _ (h y) (fun a m k => h₀ y a ⟨m,k⟩) a

theorem layer_injective :
    (u.layer s s₀ t t₀ h h₀).Injective ↔
      ∀ y, ∀ a ∈ s (f y), u y a ∈ t₀ y → a ∈ s₀ (f y) :=
  forall_congr' fun y => (u y).layer_injective _ _ _ _ (h y) (fun a m k => h₀ y a ⟨m,k⟩)

theorem layer_surjective :
    (u.layer s s₀ t t₀ h h₀).Surjective ↔ t ≤ s.map u ⊔ t₀ :=
  forall_congr' fun y => (u y).layer_surjective _ _ _ _ (h y) (fun a m k => h₀ y a ⟨m,k⟩)

variable {u} [∀ x, Module R (A.stalk x)] [∀ y, Module S (B.stalk y)]
    [s.Linear R] [s₀.Linear R] [t.Linear S] [t₀.Linear S] {σ : R →+* S}

theorem Semilinear.layer (hu : u.Semilinear σ) :
    (u.layer s s₀ t t₀ h h₀).Semilinear σ :=
  (hu.subMap s t h).mapQ _ _ _

end Map

namespace Pair

variable {E : Sheaf X} (p : A.Pair D E) (s s₀ : A.Sub) (t t₀ : D.Sub) (v v₀ : E.Sub)
    (h : p.Maps s t v) (l : p.Maps (s ⊓ s₀) t v₀) (r : p.Maps s (t ⊓ t₀) v₀)

def layer : (s.layer s₀).Pair (t.layer t₀) (v.layer v₀) :=
  (p.subPair s t v h).mapQ _ _ _
    (fun x a m b => l x a ⟨a.prop,m⟩ b b.prop)
    (fun x a b m => r x a a.prop b ⟨b.prop,m⟩)

theorem layer_apply (z) :
    p.layer s s₀ t t₀ v v₀ h l r z =
      (p z).layer _ (s₀ z) _ (t₀ z) _ (v₀ z) (h z)
        (fun a m b n k => l z a ⟨m,k⟩ b n)
        (fun a m b n k => r z a m b ⟨n,k⟩) := rfl

@[simp] theorem layer_π (z a b) :
    p.layer s s₀ t t₀ v v₀ h l r z ((s.π s₀).here z a) ((t.π t₀).here z b) =
      v.π v₀ z (p.subPair s t v h z a b) :=
  (p z).layer_π _ _ _ _ _ _ (h z)
    (fun a m b n k => l z a ⟨m,k⟩ b n)
    (fun a m b n k => r z a m b ⟨n,k⟩) a b

variable {p} [∀ x, Module R (A.stalk x)] [∀ x, Module R (D.stalk x)] [∀ x, Module R (E.stalk x)]
    [s.Linear R] [s₀.Linear R] [t.Linear R] [t₀.Linear R] [v.Linear R] [v₀.Linear R]

theorem Bilinear.layer (hp : p.Bilinear R) :
    (p.layer s s₀ t t₀ v v₀ h l r).Bilinear R :=
  (hp.subPair s t v h).mapQ _ _ _ _ _

end Pair

namespace Sub

def pullQuotComparison (s : A.Sub) (f : CMap Y X) :
    (s.Quot.pull f).Hom (s.pull f).Quot where
  at_ _ := DG.id _
  good' {y w} hw := by
    have surj : (s.mkQ.pull f).Surjective := fun y => s.surjective_mkQ (f y)
    obtain ⟨_,h,e⟩ := surj.good_iff.mp hw
    exact ((s.pull f).mkQ.good h).congr e

@[simp] theorem pullQuotComparison_apply (s : A.Sub) (f : CMap Y X) (y a) :
    (s.pullQuotComparison f).here y a = a := rfl

theorem pullQuotComparison_bijective {s : A.Sub} : (s.pullQuotComparison f).Bijective :=
  fun _ => Function.bijective_id

theorem pull_quot_good {s : A.Sub} {y w} :
    (s.pull f).Quot.Good y w ↔ (s.Quot.pull f).Good y w :=
  (s.pullQuotComparison f).good_iff pullQuotComparison_bijective.injective

end Sub

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
