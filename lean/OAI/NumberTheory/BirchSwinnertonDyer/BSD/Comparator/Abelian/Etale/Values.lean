module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Abelian.Etale.Resolution
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Gluing and constant coefficients
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Abelian.Etale

open CategoryTheory Limits AlgebraicGeometry
open BSDSpec.Abelian.Etale

variable {A B : Sh} {X Y Z : Scheme.{0}} {m n : ℕ}

open Scheme

lemma cover_iff (S : Sieve X) :
    S ∈ J X ↔ ∀ x : X, ∃ (Y : Scheme.{0}) (f : Y ⟶ X), S f ∧ Etale f ∧ x ∈ Set.range f := by
  refine (mem_grothendieckTopology_iff (P := @Etale)).trans ⟨?_,?_⟩
  · rintro ⟨u,hu⟩ x; obtain ⟨i,h⟩ := u.exists_eq x
    exact ⟨_,u.f i,hu _ _ (.mk i), inferInstance, h⟩
  · intro h; choose Y f hf ef cf using h
    exact ⟨.mkOfCovers X Y f (fun x => ⟨x,cf x⟩) ef, by rintro _ _ ⟨i⟩; exact hf i⟩

lemma sheaf_sieve (A : Sh) (S : Sieve X) (h : S ∈ J X) :
    Presieve.IsSheafFor (A.obj ⋙ forget _) S.arrows :=
  ((Presheaf.isSheaf_iff_isSheaf_forget ..).mp A.property).isSheafFor S h

lemma local_ext {s t : Sec A X}
    (h : ∀ x : X, ∃ (Y : Scheme.{0}) (f : Y ⟶ X),
      res f s = res f t ∧ Etale f ∧ x ∈ Set.range f) : s = t :=
  (sheaf_sieve A (Presheaf.equalizerSieve s t) ((cover_iff _).mpr h)).isSeparatedFor.ext
    (fun _ _ hf => hf)

/-- Glue solutions given uniqueness over each arrow (not requiring the condition
itself to be local). -/
lemma assemble (P : ∀ {Y : Scheme.{0}}, (Y ⟶ X) → Sec A Y → Prop)
    (stable : ∀ {Y Z} (f : Y ⟶ X) s, P f s → ∀ g : Z ⟶ Y, P (g ≫ f) (res g s))
    (uniq : ∀ {Y} {f : Y ⟶ X} {s t}, P f s → P f t → s = t)
    (cover : ∀ x : X, ∃ (Y : Scheme.{0}) (f : Y ⟶ X), (∃ s, P f s) ∧ Etale f ∧ x ∈ Set.range f) :
    ∃ s, ∀ {Y} (f : Y ⟶ X) t, P f t → res f s = t := by
  let S : Sieve X := {
    arrows := fun _ f => ∃ s, P f s
    downward_closed := by
      rintro _ _ f ⟨s,h⟩ g
      exact ⟨_,stable f _ h g⟩
  }
  have h {Y} (f : Y ⟶ X) : S f → ∃ s, P f s := id
  choose a ha using @h
  obtain ⟨s,hs,-⟩ := sheaf_sieve A S ((cover_iff _).mpr cover) (@a) (by
    intro _ _ _ g₁ g₂ f₁ f₂ h₁ h₂ e
    refine uniq (stable f₁ _ (ha _ h₁) g₁) ?_
    rw [e]
    exact stable f₂ _ (ha _ h₂) g₂)
  exact ⟨s,fun f t ht => (hs f ⟨t,ht⟩).trans (uniq (ha _ _) ht)⟩

lemma descend (f : Y ⟶ X) [Etale f] [Surjective f] (s : Sec A Y)
    (h : ∀ (T) (g g' : T ⟶ Y), g ≫ f = g' ≫ f → res g s = res g' s) :
    ∃ t, res f t = s := by
  obtain ⟨t,ht⟩ := assemble (fun {T} (i : T ⟶ X) a =>
    ∃ g, g ≫ f = i ∧ res g s = a) (by
      rintro _ _ _ _ ⟨g,rfl,rfl⟩ u
      exact ⟨_,Category.assoc u g f,res_comp ..⟩) (by
      rintro T _ _ _ ⟨g,rfl,rfl⟩ ⟨g',e,rfl⟩; exact h T g g' e.symm) (fun x =>
      ⟨Y,f,⟨s,𝟙 _,Category.id_comp _,res_id s⟩,inferInstance,f.surjective x⟩)
  exact ⟨t,ht f s ⟨𝟙 _,Category.id_comp _,res_id s⟩⟩

lemma res_inj (f : Y ⟶ X) [Etale f] [Surjective f] :
    Function.Injective (res (A := A) f) :=
  fun _ _ e => local_ext fun x => ⟨Y,f,e,inferInstance,f.surjective x⟩

/-! ### Constant coefficients -/

abbrev raw (m : ℕ) : (Scheme.{0})ᵒᵖ ⥤ Ab.{1} :=
  (Functor.const _).obj (AddCommGrpCat.uliftFunctor.obj (.of (ZMod m)))

def basic : ZMod m →+ Sec (coeff m) X :=
  ((toSheafify J (raw m)).app (.op X)).hom.comp (AddMonoidHom.mk' ULift.up (fun _ _ => rfl))

lemma res_basic (f : X ⟶ Y) (a : ZMod m) : res f (basic a) = basic a :=
  (ConcreteCategory.congr_hom ((toSheafify J (raw m)).naturality f.op) (ULift.up a)).symm

lemma basic_inj (x : X) : Function.Injective (basic (X := X) (m := m)) := by
  intro a b h
  obtain ⟨_,_,e,-⟩ := (cover_iff _).mp (Presheaf.equalizerSieve_mem J (toSheafify J (raw m))
    (X := .op X) (ULift.up a) (ULift.up b) h) x
  exact congrArg ULift.down e

lemma local_basic (s : Sec (coeff m) X) (x : X) :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X) (a : ZMod m), res f s = basic a ∧ Etale f ∧ x ∈ Set.range f := by
  obtain ⟨Y,f,⟨a,h⟩,ef,c⟩ := (cover_iff _).mp
    (Presheaf.imageSieve_mem J (toSheafify J (raw m)) (U := .op X) s) x
  exact ⟨_,f,a.down,h.symm,ef,c⟩
lemma red_basic (h : m ∣ n) (a : ZMod n) :
    send (X := X) (red h) (basic a) = basic (ZMod.castHom h _ a) := by
  let f : raw n ⟶ raw m := (Functor.const _).map (AddCommGrpCat.uliftFunctor.map
    (AddCommGrpCat.ofHom (ZMod.castHom h (ZMod m)).toAddMonoidHom))
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app (toSheafify_naturality J f) (.op X)) (ULift.up a)).symm

lemma value_exists (x : X) (s : Sec (coeff m) X) :
    ∃ a, ∀ {Y} (f : Y ⟶ X) b, res f s = basic b → x ∈ Set.range f → a = b := by
  obtain ⟨Z,g,a,e,_,z,rfl⟩ := local_basic s x
  refine ⟨a,fun f b d ⟨y,h⟩ => ?_⟩
  obtain ⟨w,-⟩ := Pullback.exists_preimage_pullback _ _ h
  apply basic_inj w
  rw [← res_basic (pullback.snd f g) a, ← e, ← res_comp, ← pullback.condition, res_comp,
    d,res_basic]

def valFn (x : X) (s : Sec (coeff m) X) : ZMod m := (value_exists x s).choose

lemma valFn_spec (s : Sec (coeff m) X) (f : Y ⟶ X) (y : Y)
    (a) (e : res f s = basic a) : valFn (f y) s = a :=
  (value_exists _ _).choose_spec f a e ⟨_,rfl⟩

def value (x : X) : Sec (coeff m) X →+ ZMod m :=
  .mk' (valFn x) (by
    intro s t
    obtain ⟨Y,f,a,e,_,y,rfl⟩ := local_basic s x
    obtain ⟨Z,g,b,d,_,z,rfl⟩ := local_basic (res f t) y
    rw [valFn_spec s f _ _ e]
    have d' : res (g ≫ f) t = basic b := by rw [res_comp,d]
    rw [← Hom.comp_apply,valFn_spec t _ _ _ d']
    apply valFn_spec
    rw [map_add,d',res_comp,e,res_basic,map_add])

lemma value_basic (x : X) (a : ZMod m) : value x (basic a) = a :=
  valFn_spec _ (𝟙 X) x a (res_id _)

lemma value_res (s : Sec (coeff m) X) (f : Y ⟶ X) (y : Y) :
    value y (res f s) = value (f y) s := by
  obtain ⟨Z,g,a,d,_,z,rfl⟩ := local_basic (res f s) y
  exact (valFn_spec _ _ _ _ d).trans (valFn_spec s (g ≫ f) z a (by rw [res_comp,d])).symm

lemma value_ext {s t : Sec (coeff m) X} (h : ∀ x, value x s = value x t) : s = t := by
  rw [← sub_eq_zero]
  refine local_ext fun x => ?_
  obtain ⟨Y,f,a,e,ef,y,rfl⟩ := local_basic (s - t) x
  have ha : value (f y) (s - t) = a := valFn_spec _ _ _ _ e
  rw [map_sub,h,sub_self] at ha
  exact ⟨_,f,by rw [e,← ha,map_zero,map_zero],ef,_,rfl⟩

lemma value_lc (s : Sec (coeff m) X) : IsLocallyConstant (fun x => value x s) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  obtain ⟨Y,f,a,e,_,y,rfl⟩ := local_basic s x
  refine ⟨_, f.isOpenMap.isOpen_range, ⟨_,rfl⟩, ?_⟩
  rintro _ ⟨z,rfl⟩
  rw [← value_res, ← value_res,e,value_basic,value_basic]

lemma value_surj (a : X → ZMod m) (h : IsLocallyConstant a) :
    ∃ s, ∀ x, value x s = a x := by
  let P {Y} (f : Y ⟶ X) s := ∀ y, value y s = a (f y)
  have cover (x : X) : ∃ (Y : Scheme.{0}) (f : Y ⟶ X),
      (∃ s, P f s) ∧ Etale f ∧ x ∈ Set.range f := by
    obtain ⟨U,o,mem,e⟩ := (IsLocallyConstant.iff_exists_open _).mp h x
    let V : X.Opens := ⟨U,o⟩
    refine ⟨_,V.ι,⟨basic (a x),fun y => (value_basic ..).trans (e _ y.property).symm⟩,
      inferInstance,⟨x,mem⟩,rfl⟩
  obtain ⟨s,hs⟩ := assemble P (fun _ _ k g z => (value_res ..).trans (k (g z)))
    (fun u v => value_ext fun y => (u y).trans (v y).symm) cover
  refine ⟨s,fun x => ?_⟩
  obtain ⟨Y,f,⟨t,d⟩,_,y,rfl⟩ := cover x
  rw [← value_res,hs f t d,d]

lemma basic_bij [ConnectedSpace X] : Function.Bijective (basic (X := X) (m := m)) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact ⟨basic_inj x, fun s => ⟨_,value_ext fun y =>
    (value_basic y _).trans ((value_lc s).apply_eq_of_preconnectedSpace x y)⟩⟩

/-! ### Reading coefficients as roots of unity on affine schemes -/

namespace Signal

variable {Ω R S : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [NeZero m]
  [CommRing R] [CommRing S]

variable (Ω m) in
def ζ : Ω := (HasEnoughRootsOfUnity.exists_primitiveRoot Ω m).choose

variable (Ω m) in
lemma primitive : IsPrimitiveRoot (ζ m Ω) m :=
  (HasEnoughRootsOfUnity.exists_primitiveRoot Ω m).choose_spec

variable (Ω) in
def tone (a : ZMod m) : Ω := (ζ m Ω)^a.val

lemma tone_pow (a : ZMod m) : tone Ω a ^ m = 1 := by
  rw [tone, pow_right_comm, (primitive m Ω).pow_eq_one, one_pow]

lemma tone_add (a b : ZMod m) : tone Ω (a+b) = tone Ω a * tone Ω b := by
  rw [tone,tone,tone,← pow_add,ZMod.val_add]
  exact pow_eq_pow_mod _ (primitive m Ω).pow_eq_one |>.symm

lemma tone_inj : Function.Injective (tone (m := m) Ω) :=
  fun _ _ h => ZMod.val_injective _ ((primitive m Ω).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)

abbrev Base (R : Type) [CommRing R] := Spec (.of R)
abbrev rho (p : PrimeSpectrum R) := Ideal.Quotient.mk p.asIdeal

variable (i : Ω →+* R)

def Reads (s : Sec (coeff m) (Base R)) (u : Rˣ) : Prop :=
  u ^ m = 1 ∧ ∀ p, rho p (u:R) = rho p (i (tone Ω (value p s)))

lemma exists_read (s : Sec (coeff m) (Base R)) : ∃ u, Reads i s u := by
  let b (a : ZMod m) := i (tone Ω a)
  choose e he E using fun a => PrimeSpectrum.isClopen_iff.mp
    ((show IsLocallyConstant (fun p : PrimeSpectrum R => value p s) from value_lc s).isClopen_fiber a)
  let v (a : ZMod m) := 1 + e a * (b a - 1)
  let w := ∏ a, v a
  have hw : w^m = 1 := by
    dsimp [w]
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun a _ => ?_
    have g (n : ℕ) : v a ^ n = 1 + e a * (b a ^ n - 1) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ,ih,pow_succ]
        dsimp [v]
        have h : e a * e a = e a := he a
        linear_combination (b a ^ n - 1) * (b a - 1) * h
    rw [g, show b a ^ m = 1 by dsimp [b]; rw [← map_pow,tone_pow,map_one]]
    simp
  obtain ⟨u,hu⟩ := (isUnit_pow_iff (NeZero.ne m)).mp (show IsUnit (w^m) from hw.symm ▸ isUnit_one)
  refine ⟨u,Units.ext (by rw [Units.val_pow_eq_pow_val,hu,hw]; rfl),fun p => ?_⟩
  have test (a) : value p s = a ↔ rho p (e a) ≠ 0 := by
    rw [rho,Ne,Ideal.Quotient.eq_zero_iff_mem]
    exact Set.ext_iff.mp (E a) p
  rw [hu]
  dsimp [w]
  rw [map_prod,Finset.prod_eq_single (value p s)]
  · have h : rho p (e (value p s)) = 1 :=
      mul_left_cancel₀ ((test _).mp rfl) (by rw [mul_one]; exact (he _).map _)
    dsimp [v]
    rw [map_add,map_one,map_mul,h,one_mul,map_sub,map_one,add_sub_cancel]
  · intro a _ ha
    dsimp [v]
    rw [map_add,map_one,map_mul,not_not.mp (mt (test a).mpr (Ne.symm ha)),zero_mul,add_zero]
  · simp

omit [IsAlgClosed Ω] in
include i in
lemma root_one (u : Rˣ) (h : u ^ m = 1) (r : ∀ p, rho p (u:R) = 1) : u = 1 := by
  have g : IsUnit (∑ j ∈ Finset.range m, (u:R)^j) := by
    by_contra hn
    obtain ⟨P,hm,hp⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp hn)
    rw [Ideal.span_singleton_le_iff_mem] at hp
    let p : PrimeSpectrum R := ⟨P, inferInstance⟩
    have e := (show rho p _ = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp)
    simp [r] at e
    apply Nat.cast_ne_zero (R := Ω) |>.mpr (NeZero.ne m)
    apply ((rho p).comp i).injective
    rw [map_natCast,map_zero,e]
  apply Units.ext
  rw [Units.val_one,← sub_eq_zero]
  apply g.mul_left_cancel
  rw [geom_sum_mul, mul_zero, ← Units.val_pow_eq_pow_val, h, Units.val_one, sub_self]

def flash (s : Sec (coeff m) (Base R)) : Rˣ := (exists_read i s).choose

lemma reads (s : Sec (coeff m) (Base R)) : Reads i s (flash i s) :=
  (exists_read i s).choose_spec

lemma flash_of {s : Sec (coeff m) (Base R)} {u : Rˣ} (h : Reads i s u) : flash i s = u := by
  rw [← div_eq_one]
  refine root_one i _ (by rw [div_pow,h.1,(reads ..).1,div_self']) (fun p => ?_)
  rw [div_eq_mul_inv,Units.val_mul,map_mul,(reads ..).2,← h.2,← map_mul]
  simp

lemma flash_pow (s : Sec (coeff m) (Base R)) : flash i s ^ m = 1 :=
  (reads i s).1

lemma flash_add (s t : Sec (coeff m) (Base R)) : flash i (s + t) = flash i s * flash i t := by
  refine flash_of _ ⟨by rw [mul_pow,flash_pow,flash_pow,mul_one],fun p => ?_⟩
  rw [Units.val_mul,map_mul,(reads ..).2,(reads ..).2,map_add,tone_add,map_mul,map_mul]

lemma flash_inj : Function.Injective (flash (m := m) i) := by
  intro s t e
  refine value_ext fun p => tone_inj (Ω := Ω) (((rho p).comp i).injective ?_)
  exact (reads i s).2 p |>.symm.trans (by rw [e]; exact (reads i t).2 p)

lemma flash_map (j : Ω →+* S) (f : R →+* S) (h : f.comp i = j)
    (s : Sec (coeff m) (Base R)) :
    flash j (res (Spec.map (CommRingCat.ofHom f)) s) =
      Units.map f.toMonoidHom (flash i s) := by
  subst j
  refine flash_of _ ⟨by rw [← map_pow,flash_pow,map_one],fun p => ?_⟩
  rw [value_res]
  have e := (reads i s).2 (Spec.map (CommRingCat.ofHom f) p)
  rw [rho, Ideal.Quotient.eq] at e ⊢
  exact (map_sub f _ _) ▸ e

lemma flash_surj (u : Rˣ) (h : u ^ m = 1) : ∃ s, flash (m := m) i s = u := by
  have step (p) : ∃ a : ZMod m, rho p (u:R) = rho p (i (tone Ω a)) := by
    obtain ⟨n,hn,e⟩ := ((primitive m Ω).map_of_injective ((rho p).comp i).injective).eq_pow_of_pow_eq_one
      (ξ := rho p (u:R)) (by rw [← map_pow,← Units.val_pow_eq_pow_val,h,Units.val_one,map_one])
    refine ⟨n,?_⟩
    rw [tone,ZMod.val_natCast_of_lt hn,map_pow,map_pow]
    exact e.symm
  choose a ha using step
  have c (b) : IsClosed {p | a p = b} := by
    convert PrimeSpectrum.isClosed_zeroLocus {(u:R) - i (tone Ω b)} using 1
    ext p
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    change a p = b ↔ _ ∈ p.asIdeal
    rw [← Ideal.Quotient.eq]
    rw [← rho,ha]
    exact ((tone_inj (Ω := Ω)).eq_iff.symm.trans (((rho p).comp i).injective.eq_iff).symm)
  have lc : IsLocallyConstant a := by
    intro s
    rw [← isClosed_compl_iff,← Set.preimage_compl, show a ⁻¹' sᶜ = ⋃ b ∈ sᶜ, {p | a p = b} by ext; simp]
    exact isClosed_iUnion_of_finite (fun b => isClosed_iUnion_of_finite (fun _ => c b))
  obtain ⟨s,hs⟩ := value_surj (X := Base R) a lc
  exact ⟨s,flash_of _ ⟨h,fun p => by rw [hs,ha]⟩⟩

end Signal
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Abelian.Etale
