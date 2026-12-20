module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.FiberSky
public import Mathlib.Algebra.Group.Pi.Units

/-!
# Some properties passing to Godement products

For an integral radicial map `f`, lifting a root of unity, detecting
triviality, surjectivity and finite nilpotence of the kernel can all be
propagated through the operation `gOver`. This follows from
`bijective_gFiber`. The enumeration `Pass` groups those properties.
-/

@[expose] public section
noncomputable section
open CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.Site.G

variable {S : Site} {A : S.pt → Type*} [∀ q, CommRing (A q)] {p : S.pt}

lemma pred_unit (a : G A p) : Pred (fun _ => IsUnit) a ↔ IsUnit a := by
  constructor
  · intro h
    induction a, h using Pred.inductionOn with
    | of_germ U s x hs =>
      exact IsUnit.map (germMulHom x) (Pi.isUnit_iff.mpr fun q => Pi.isUnit_iff.mpr (hs q))
  · intro h
    obtain ⟨b,e⟩ := isUnit_iff_exists_inv.mp h
    clear h
    induction a,b using inductionOn₂ with
    | of_germ U s t x =>
      rw [← germ_mul, ← germ_one x] at e
      obtain ⟨V,y,i,_,hi,_,k⟩ := (germ_eq_iff ..).mp e
      exact (pred_germ_iff ..).mpr ⟨V,y,i,hi,
        fun q z => isUnit_iff_exists_inv.mpr ⟨_, k q z⟩⟩

lemma pred_pow_one (n : ℕ) (a : G A p) :
    Pred (fun _ x => x ^ n = 1) a ↔ a ^ n = 1 := by
  rw [pred_eq_iff (fun _ x => x ^ n) (fun _ _ => 1)]
  induction a using inductionOn with
  | of_germ U s x => rw [map_germ, map_germ, germ_npow, germ_one]

lemma pred_eq_one (a : G A p) :
    Pred (fun _ x => x = 1) a ↔ a = 1 := by simpa only [pow_one] using pred_pow_one 1 a

lemma pred_eq_zero (a : G A p) :
    Pred (fun _ x => x = 0) a ↔ a = 0 := by
  rw [pred_eq_iff (fun _ x => x) (fun _ _ => 0)]
  induction a using inductionOn with
  | of_germ U s x => rw [map_germ, map_germ, germ_zero]

@[elab_as_elim] lemma predPi {ι : Type*} [Finite ι] {B : ι → S.pt → Type*}
    {Q : ∀ i q, B i q → Prop} {F : ((i : ι) → G (B i) p) → Prop}
    (a : ∀ i, G (B i) p) (h : ∀ i, Pred (Q i) (a i))
    (of_germ : ∀ (U : S.Obj) (s : ∀ i, S.Fam (B i) U) (x : S.ptOver U p),
      (∀ i q y, Q i q (s i q y)) → F (fun i => germ (s i) x)) :
    F a := by
  obtain ⟨a,rfl⟩ := splitEquiv.surjective a
  have d : Pred (fun q v => ∀ i, Q i q (v i)) a :=
    (pred_forall_iff a).mpr fun i => (pred_map_iff (fun q v => v i) a).mp (h i)
  clear h
  induction a,d using Pred.inductionOn with
  | of_germ U s x hs =>
    have e : splitEquiv (germ s x) = fun i => germ (fun q y => s q y i) x := by
      funext i
      exact map_germ (A := fun q => ∀ i, B i q) (fun q v => v i) s x
    rw [e]
    exact of_germ U _ _ (fun i q y => hs q y i)

end OAI.NumberTheory.Transcendence.Site.G

namespace OAI.NumberTheory.Transcendence.EtSite

open Site (G)

/-- Some properties of ring homomorphisms. `lift n` means lifting n-torsion of units;
`lift 0` is surjectivity on units. -/
inductive Pass where
  | surj
  | lift (n : ℕ)
  | detect (n : ℕ)
  | nil (d : ℕ)

namespace Pass

def holds {A B : Type*} [CommRing A] [CommRing B] :
    Pass → (A →+* B) → Prop
  | surj, f => Surjective f
  | lift n, f => ∀ b, IsUnit b → b ^ n = 1 → ∃ a, IsUnit a ∧ a ^ n = 1 ∧ f a = b
  | detect n, f => ∀ a, IsUnit a → a ^ n = 1 → f a = 1 → a = 1
  | nil d, f => ∀ a : Fin d → A, (∀ i, f (a i) = 0) → ∏ i, a i = 0

variable (P : Pass)

theorem g {S : Site} {A B : S.pt → Type*} [∀ q, CommRing (A q)] [∀ q, CommRing (B q)]
    (f : ∀ q, A q →+* B q) (h : ∀ q, P.holds (f q)) (p : S.pt) :
    P.holds (G.mapRingHom (p := p) f) := by
  cases P with
  | surj => exact G.map_surjective (f := fun q => f q) h
  | lift n =>
    intro b u e
    rw [← G.pred_unit] at u
    rw [← G.pred_pow_one] at e
    have k := u.and e
    clear u e
    induction b,k using G.Pred.inductionOn with
    | of_germ U s x hs =>
      choose t u e ht using fun q y => h q _ (hs q y).1 (hs q y).2
      exact ⟨G.germ t x, (G.pred_unit _).mp (G.pred_germ _ u),
        (G.pred_pow_one n _).mp (G.pred_germ _ e),
        by rw [G.mapRingHom_germ, funext (fun q => funext (ht q))]⟩
  | detect n =>
    intro a u e k
    rw [← G.pred_unit] at u
    rw [← G.pred_pow_one] at e
    rw [← G.pred_eq_one, G.mapRingHom_apply, G.pred_map_iff] at k
    exact (G.pred_eq_one _).mp ((u.and (e.and k)).mono fun q a l =>
      h q a l.1 l.2.1 l.2.2)
  | nil d =>
    intro a ha
    simp only [← G.pred_eq_zero, G.mapRingHom_apply, G.pred_map_iff] at ha
    refine G.predPi a ha ?_
    intro U s x hs
    have z : ∏ i, s i = 0 := by
      funext q y
      change (∏ i, s i) q y = 0
      rw [Finset.prod_apply, Finset.prod_apply]
      exact h q _ (fun i => hs i q y)
    change ∏ i, G.germMulHom x (s i) = 0
    rw [← map_prod, z]; exact G.germ_zero _

theorem product {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {ι : Type*} {C D : ι → Type*} [∀ i, CommRing (C i)] [∀ i, CommRing (D i)]
    (u : ∀ i, A →+* C i) (v : ∀ i, B →+* D i) (k : ∀ i, C i →+* D i)
    (hu : Bijective fun a i => u i a)
    (hv : Injective fun b i => v i b)
    (sq : ∀ i a, v i (f a) = k i (u i a))
    (hk : ∀ i, P.holds (k i)) : P.holds f := by
  cases P with
  | surj =>
    intro b
    choose c e using fun i => hk i (v i b)
    obtain ⟨a,rfl⟩ := hu.surjective c
    exact ⟨a,hv (funext fun i => (sq i a).trans (e i))⟩
  | lift n =>
    intro b h e
    choose c t g m using fun i => hk i (v i b) (h.map _) (by rw [← map_pow, e, map_one])
    obtain ⟨a,rfl⟩ := hu.surjective c
    exact ⟨a, IsUnit.of_map (RingEquiv.ofBijective (RingHom.pi u) hu) _ (Pi.isUnit_iff.mpr t),
      hu.injective (funext fun i => by rw [map_pow, g, map_one]),
      hv (funext fun i => (sq i a).trans (m i))⟩
  | detect n =>
    intro a h e m
    refine hu.injective (funext fun i => ?_)
    rw [map_one]
    exact hk i _ (h.map _) (by rw [← map_pow, e, map_one]) (by rw [← sq, m, map_one])
  | nil d =>
    intro a ha
    refine hu.injective (funext fun i => ?_)
    rw [map_prod, map_zero]
    exact hk i _ (fun j => by rw [← sq, ha, map_zero])

theorem of_comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (k : A →+* C) (v : B →+* C)
    (hv : Injective v) (sq : ∀ a, v (f a) = k a) (h : P.holds k) : P.holds f :=
  P.product f (fun _ : Unit => RingHom.id A) (fun _ => v) (fun _ => k)
    ⟨fun _ _ e => congrFun e (), fun a => ⟨a (),rfl⟩⟩ (fun _ _ e => hv (congrFun e ()))
    (fun _ => sq) (fun _ => h)

theorem comp_bijective {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (v : B →+* C) (hv : Bijective v) (h : P.holds f) :
    P.holds (v.comp f) :=
  let e := RingEquiv.ofBijective v hv
  P.of_comp _ f e.symm.toRingHom e.symm.injective (fun a => e.symm_apply_apply (f a)) h

end Pass

open _root_.AlgebraicGeometry

universe u

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [UniversallyInjective f]

lemma lift_subsingleton (y : Y.GeomPt) : Subsingleton (y.Lift f) :=
  ⟨fun t s => OverPoint.Lift.ext <| (((tfae_universallyInjective f).out 1 2 rfl rfl).mp inferInstance)
    y.Ω (t.fac.trans s.fac.symm)⟩

lemma lift_nonempty [AlgebraicGeometry.Surjective f] (y : Y.GeomPt) : Nonempty (y.Lift f) := by
  obtain ⟨⟨z,h⟩,e⟩ := (Scheme.SpecToEquivOfField y.Ω Y).symm.surjective y.hom
  obtain ⟨x,rfl⟩ := f.surjective z
  let := h.hom.toAlgebra
  let := (f.residueFieldMap x).hom.toAlgebra
  have : IsPurelyInseparable (Y.residueField (f x)) (X.residueField x) :=
    (((tfae_universallyInjective f).out 1 3 rfl rfl).mp inferInstance).2 x
  let k : X.residueField x →ₐ[Y.residueField (f x)] y.Ω := IsAlgClosed.lift
  let g : X.residueField x ⟶ CommRingCat.of y.Ω := CommRingCat.ofHom k.toRingHom
  have hk : f.residueFieldMap x ≫ g = h := by ext r; exact k.commutes r
  refine ⟨⟨Spec.map g ≫ X.fromSpecResidueField x, ?_⟩⟩
  rw [Category.assoc, ← f.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc,
    ← Spec.map_comp, hk]
  exact e

namespace Pass

variable (P : Pass)

/-- For the detecting properties the radicial map must be surjective too. -/
def allowed (P : Pass) (f : X ⟶ Y) : Prop :=
  match P with
  | surj | lift _ => True
  | _ => AlgebraicGeometry.Surjective f

variable {A : (EtSite Y).pt → Type*} [∀ y, CommRing (A y)]
  {B : (EtSite X).pt → Type u} [∀ x, CommRing (B x)]

lemma fiber (k : ∀ x, A (map f x) →+* B x)
    (w : P.allowed f) (h : ∀ x, P.holds (k x)) (y : Y.GeomPt) :
    P.holds (fiberLiftRingHom f k y) := by
  cases isEmpty_or_nonempty (y.Lift f) with
  | inr ht =>
    obtain ⟨t⟩ := ht
    induction y,t using OverPoint.Lift.induction with
    | taut x =>
      have := lift_subsingleton f (x.push f)
      exact P.of_comp _ (k x) (Pi.evalRingHom _ (x.taut f))
        (fun _ _ e => funext fun t => (Subsingleton.elim (x.taut f) t) ▸ e)
        (fun _ => rfl) (h x)
  | inl he =>
    have nw : ¬ AlgebraicGeometry.Surjective f :=
      fun _ => he.false (lift_nonempty f y).some
    cases P with
    | surj => exact fun _ => ⟨0,Subsingleton.elim ..⟩
    | lift n => exact fun _ _ _ => ⟨1,isUnit_one,one_pow _,Subsingleton.elim ..⟩
    | _ => exact (nw w).elim

lemma gOver [EtIntegralBC.{max u 1}] [IsIntegralHom f] (k : ∀ x, A (map f x) →+* B x)
    (w : P.allowed f) (h : ∀ x, P.holds (k x)) (x : X.GeomPt) :
    P.holds ((map f).gOverRingHom (p := x) k) := by
  rw [gOverRingHom_eq]
  exact P.comp_bijective _ _ (bijective_gFiber f B x)
    (P.g _ (P.fiber f k w h) _)

lemma joint {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (l : R ≃+* ∀ y, A y) (m : S ≃+* ∀ x, B x)
    (k : ∀ x, A (map f x) →+* B x)
    (sq : ∀ x a, m (g a) x = k x (l a (map f x)))
    (w : P.allowed f) (h : ∀ x, P.holds (k x)) :
    P.holds g := by
  refine P.product g
    (fun y => (Pi.evalRingHom _ y).comp l.toRingHom)
    (fun _ => RingHom.pi fun t => (Pi.evalRingHom _ t.up).comp m.toRingHom)
    (fiberLiftRingHom f k)
    l.bijective ((fiberEquiv f B).symm.injective.comp m.injective) ?_
    (P.fiber f k w h)
  intro y a
  funext t
  induction y,t using OverPoint.Lift.induction with
  | taut x => exact sq x a

end Pass
end OAI.NumberTheory.Transcendence.EtSite
