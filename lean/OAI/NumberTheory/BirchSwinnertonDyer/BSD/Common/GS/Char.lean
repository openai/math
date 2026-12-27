module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteHeightDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.FormalGm

/-!
# Formal characters

We evaluate a finite-coordinate character on points over a complete ring
which are p-primary modulo any fixed power. The key observation for
logarithms is that this natural operation respects the finite-order contact
conditions characterizing a formal exponential. Thus it takes the formal
exponential to the formal exponential given by its tangent map.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

/-- Natural character on p-power torsion over test rings. -/
structure TestChar (p : Nat.Primes) (G : GS R) where
  app {S : Type} [CommRing S] (a : R →+* S) (hp : IsNilpotent (p : S)) :
    Tate.primary p (G.pt a) →+ (Gm R).pt a
  naturality {S T : Type} [CommRing S] [CommRing T] {a : R →+* S} {b : R →+* T}
    (f : S →+* T) (e : f.comp a = b) (hp : IsNilpotent (p : S)) (hp' : IsNilpotent (p : T))
    (x : Tate.primary p (G.pt a)) :
    app b hp' (Tate.primaryMap p (G.map f e) x) = (Gm R).map f e (app a hp x)

variable {p : Nat.Primes} {G : GS R} {a : R →+* S} {b : R →+* T}

variable (p S) in
lemma nil_trunc (n : ℕ) : (p : TruncRing p n S)^n = 0 := by
  rw [← map_natCast (algebraMap S (TruncRing p n S)), ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

private lemma trunc_factor (f : S →+* T) (n : ℕ) (hn : (p : T)^n = 0) :
    ∃ g : TruncRing p n S →+* T, g.comp (algebraMap _ _) = f := by
  have h : Ideal.span {(p : S)^n} ≤ RingHom.ker f := by
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,map_pow,map_natCast,hn]
  exact ⟨Ideal.Quotient.lift _ f h,rfl⟩

private lemma smod_trunc (x y : S) (n : ℕ) :
    (x ≡ y [SMOD Ideal.span {(p : S)} ^ n • (⊤ : Ideal S)]) ↔
      algebraMap S (TruncRing p n S) x = algebraMap S (TruncRing p n S) y := by
  rw [smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,SModEq.sub_mem]
  exact Ideal.Quotient.eq.symm

private lemma scalar_ext [IsHausdorff (Ideal.span {(p : S)}) S] (x y : S)
    (h : ∀ {T : Type} [CommRing T] (f : S →+* T), IsNilpotent (p : T) → f x = f y) :
    x = y := by
  rw [← sub_eq_zero]
  refine IsHausdorff.haus (I := Ideal.span {(p : S)}) inferInstance _ (fun n => ?_)
  rw [smod_trunc,map_sub,map_zero,sub_eq_zero]
  exact h _ ⟨_,nil_trunc ..⟩

private lemma scalar_lift [IsPrecomplete (Ideal.span {(p : S)}) S]
    (v : ∀ {T : Type} [CommRing T], (S →+* T) → IsNilpotent (p : T) → T)
    (hn : ∀ {T U : Type} [CommRing T] [CommRing U]
      (g : T →+* U) (f : S →+* T) (f' : S →+* U), g.comp f = f' →
        ∀ h h', g (v f h) = v f' h') :
    ∃ x, ∀ {T : Type} [CommRing T] (f : S →+* T) h, f x = v f h := by
  choose w hw using fun n => Ideal.Quotient.mk_surjective
    (v (algebraMap S (TruncRing p n S)) ⟨_,nil_trunc ..⟩)
  replace hw (n) : algebraMap _ _ (w n) = _ := hw n
  have ht {T : Type} [CommRing T] (f : S →+* T) (n) (hp : (p : T)^n=0) :
      f (w n) = v f ⟨_,hp⟩ := by
    obtain ⟨g,rfl⟩ := trunc_factor f n hp
    rw [RingHom.comp_apply,hw,hn g _ _ rfl _ ⟨_,hp⟩]
  obtain ⟨x,hx⟩ := IsPrecomplete.prec' (I := Ideal.span {(p : S)}) w (by
    intro m n e
    rw [smod_trunc,hw,ht _ _ (pow_eq_zero_of_le e (nil_trunc ..))])
  refine ⟨x,?_⟩
  rintro T _ f ⟨n,hp⟩
  obtain ⟨g,rfl⟩ := trunc_factor f n hp
  rw [← ht _ n hp,RingHom.comp_apply,RingHom.comp_apply,(smod_trunc ..).mp (hx n)]

variable (p) in
def TopPrimary (x : G.pt a) : Prop :=
  ∀ ⦃T : Type⦄ [CommRing T] {b : R →+* T} (f : S →+* T) (e : f.comp a = b),
    IsNilpotent (p : T) → G.map f e x ∈ Tate.primary p (G.pt b)

lemma TopPrimary.root {x : G.pt a} (n : ℕ) (h : TopPrimary p (p.val^n • x)) :
    TopPrimary p x := by
  intro T _ b f e hp
  obtain ⟨m,hm⟩ := h f e hp
  exact ⟨m+n, by rwa [pow_add,mul_smul, ← map_nsmul]⟩

lemma topPrimary_exp [FormalBase p R] [G.IsSmooth] {n : ℕ} (hn : 2 ≤ n) (x : G.Lie) :
    TopPrimary p (G.formalExp p hn x) := by
  rintro T _ b f e ⟨k,hk⟩
  refine ⟨k,?_⟩
  rw [← map_nsmul,pow_nsmul_formalExp]
  obtain ⟨g,hg⟩ := trunc_factor f (n+k) (pow_eq_zero_of_le (Nat.le_add_left ..) hk)
  have eg : g.comp (algebraMap R _) = b := hg.trans e
  rw [← G.map_map_eq (hi := rfl) (hj := eg) hg]
  change G.map _ _ (G.reducePow p _ _) = 0
  rw [reducePow_formalExp,map_zero]

variable (p) in
lemma topPrimary_lie (x : G.Lie) : TopPrimary p x.val := by
  rintro T _ b f e ⟨k,hk⟩
  have ef : f.comp (DualNum.scale ((p : R)^k)) = f.comp (DualNum.scale 0) := by
    apply RingHom.ext
    intro z
    let y : DualNumber R := ⟨0,z.snd⟩
    have hz : DualNum.scale ((p : R)^k) z - DualNum.scale 0 z = (p : DualNumber R)^k * y := by
      rw [← map_natCast (algebraMap R (DualNumber R)), ← map_pow]
      ext <;> simp [DualNum.scale, y]
    rw [RingHom.comp_apply,RingHom.comp_apply, ← sub_eq_zero, ← map_sub,hz,map_mul,map_pow,
      map_natCast,hk,zero_mul]
  refine ⟨k, ?_⟩
  have ez : p.val^k • x.val = (((p : R)^k) • x).val := by
    rw [← Nat.cast_pow,Nat.cast_smul_eq_nsmul]
    exact (map_nsmul (Lie.valHom G) _ _).symm
  rw [← map_nsmul,ez]
  suffices G.map f e (((p : R)^k) • x).val = G.map f e ((0 : R) • x).val by
    rw [this,zero_smul]
    exact map_zero _
  rw [Lie.smul_val,Lie.smul_val,map_map,map_map]
  exact G.map_congr ef _

namespace TestChar
variable (χ : TestChar p G)

/-- Evaluation tested on all nilpotent bases. -/
def Evaluates (x : G.pt a) (y : (Gm R).pt a) : Prop :=
  ∀ ⦃T : Type⦄ [CommRing T] {b : R →+* T}
    (f : S →+* T) (e : f.comp a = b) (hp : IsNilpotent (p : T)),
    ∃ z, z.val = G.map f e x ∧ χ.app b hp z = (Gm R).map f e y

lemma eval_zero : χ.Evaluates (0 : G.pt a) 0 :=
  by intro _ _ _ _ _ _; exact ⟨0,(map_zero _).symm,(map_zero _).trans (map_zero _).symm⟩

namespace Evaluates

variable {χ} {x x' : G.pt a} {y y' : (Gm R).pt a}

lemma add (h : χ.Evaluates x y) (h' : χ.Evaluates x' y') :
    χ.Evaluates (x+x') (y+y') := by
  intro T _ b f e hp
  obtain ⟨z,hz,he⟩ := h f e hp
  obtain ⟨z',hz',he'⟩ := h' f e hp
  exact ⟨z+z',by rw [map_add,← hz,← hz']; rfl,by rw [map_add,map_add,he,he']⟩

lemma nsmul (h : χ.Evaluates x y) (n : ℕ) :
    χ.Evaluates (n • x) (n • y) := by
  induction n with
  | zero => rw [zero_smul,zero_smul]; exact χ.eval_zero
  | succ n ih => rw [succ_nsmul,succ_nsmul]; exact ih.add h

lemma map (h : χ.Evaluates x y) (f : S →+* T) (e : f.comp a = b) :
    χ.Evaluates (G.map f e x) ((Gm R).map f e y) := by
  intro U _ c g he hp
  simp only [map_map]
  exact h _ _ hp

lemma equal_image (h : χ.Evaluates x y) (h' : χ.Evaluates x y')
    (f : S →+* T) (e : f.comp a = b) (hp : IsNilpotent (p : T)) :
    (Gm R).map f e y = (Gm R).map f e y' := by
  obtain ⟨z,hz,he⟩ := h f e hp
  obtain ⟨z',hz',he'⟩ := h' f e hp
  rw [← he,← he',Subtype.ext (hz.trans hz'.symm)]

lemma unique_nil (h : χ.Evaluates x y) (h' : χ.Evaluates x y') (hp : IsNilpotent (p : S)) :
    y = y' := by
  have := h.equal_image h' (RingHom.id S) (RingHom.id_comp _) hp
  rwa [map_id,map_id] at this

lemma unique [IsHausdorff (Ideal.span {(p : S)}) S]
    (h : χ.Evaluates x y) (h' : χ.Evaluates x y') : y = y' :=
  Additive.toMul.injective (Units.ext (scalar_ext (p := p) _ _ (fun f hp =>
    congrArg (fun z => z.toMul.val) (h.equal_image h' f rfl hp))))

end Evaluates

lemma exists_eval [IsAdicComplete (Ideal.span {(p : S)}) S]
    {x : G.pt a} (hx : TopPrimary p x) :
    ∃ y, χ.Evaluates x y := by
  let v {T : Type} [CommRing T] (f : S →+* T) (hp : IsNilpotent (p : T)) : Tˣ :=
    (χ.app (f.comp a) hp ⟨G.map f rfl x, hx f rfl hp⟩).toMul
  have hv {T U : Type} [CommRing T] [CommRing U] (g : T →+* U)
      (f : S →+* T) (f' : S →+* U) (e : g.comp f = f') (h h') :
      Units.map g.toMonoidHom (v f h) = v f' h' := by
    subst f'
    let xe : Tate.primary p (G.pt (f.comp a)) := ⟨_,hx f rfl h⟩
    refine congrArg Additive.toMul
      ((χ.naturality g (RingHom.comp_assoc a f g).symm h h' xe).symm.trans
        (congrArg _ (Subtype.ext ?_)))
    exact G.map_map f rfl g (RingHom.comp_assoc a f g).symm x
  obtain ⟨y,hy⟩ := scalar_lift (fun f h => (v f h).val)
    (fun g f f' e h h' => congrArg Units.val (hv g f f' e h h'))
  obtain ⟨z,hz⟩ := scalar_lift (fun f h => ((v f h)⁻¹).val)
    (fun g f f' e h h' =>
      congrArg Units.val ((map_inv _ _).trans (congrArg Inv.inv (hv g f f' e h h'))))
  have hyz : y*z = 1 := by
    refine scalar_ext (p := p) _ _ (fun f h => ?_)
    rw [map_mul,hy f h,hz f h,map_one,Units.mul_inv]
  refine ⟨Additive.ofMul (Units.mkOfMulEqOne y z hyz), ?_⟩
  rintro T _ _ f rfl h
  exact ⟨⟨_,hx f rfl h⟩, rfl, Additive.toMul.injective (Units.ext (hy f h).symm)⟩

private lemma smod_map {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) {I : Ideal R} {x y : M}
    (h : x ≡ y [SMOD I • (⊤ : Submodule R M)]) :
    f x ≡ f y [SMOD I • (⊤ : Submodule R N)] :=
  (h.map f).mono (by rw [Submodule.map_smul'']; exact Submodule.smul_mono le_rfl le_top)

private lemma complete_prod (I : Ideal R) [IsAdicComplete I R] :
    IsAdicComplete I (R × R) where
  haus' x h := Prod.ext
    (IsHausdorff.haus (I := I) inferInstance _ (fun n => smod_map (LinearMap.fst R R R) (h n)))
    (IsHausdorff.haus (I := I) inferInstance _ (fun n => smod_map (LinearMap.snd R R R) (h n)))
  prec' f hf := by
    obtain ⟨a,ha⟩ := IsPrecomplete.prec' (I := I) (fun n => (f n).1)
      (fun h => smod_map (LinearMap.fst R R R) (hf h))
    obtain ⟨b,hb⟩ := IsPrecomplete.prec' (I := I) (fun n => (f n).2)
      (fun h => smod_map (LinearMap.snd R R R) (hf h))
    refine ⟨(a,b), fun n => ?_⟩
    simpa using (smod_map (LinearMap.inl R R R) (ha n)).add
      (smod_map (LinearMap.inr R R R) (hb n))

variable [IsAdicComplete (Ideal.span {(p : R)}) R]

private lemma dual_complete :
    IsAdicComplete (Ideal.span {(p : DualNumber R)}) (DualNumber R) := by
  rw [← map_natCast (algebraMap R (DualNumber R)), ← Set.image_singleton, ← Ideal.map_span,
    IsAdicComplete.map_algebraMap_iff]
  exact complete_prod _

attribute [local instance] dual_complete

theorem exists_diff : ∃ d : G.Lie →ₗ[R] (Gm R).Lie, ∀ x,
    χ.Evaluates x.val (d x).val := by
  have h (x : G.Lie) : ∃ y : (Gm R).Lie, χ.Evaluates x.val y.val := by
    obtain ⟨y,hy⟩ := χ.exists_eval (topPrimary_lie p x)
    refine ⟨⟨y,?_⟩,hy⟩
    have hh := hy.map (DualNum.proj R) (b := RingHom.id R) (by ext; rfl)
    rw [x.reduce_eq_zero] at hh
    exact hh.unique χ.eval_zero
  choose d hd using h
  refine ⟨⟨⟨d,?_⟩,?_⟩,hd⟩
  · intro x z
    exact Lie.ext ((hd (x+z)).unique ((hd x).add (hd z)))
  · intro a x
    refine Lie.ext ((hd (a • x)).unique ?_)
    change χ.Evaluates (a • x).val (a • d x).val
    rw [Lie.smul_val,Lie.smul_val]
    exact (hd x).map _ _

@[no_expose]
def diff : G.Lie →ₗ[R] (Gm R).Lie := χ.exists_diff.choose

lemma eval_diff (x : G.Lie) : χ.Evaluates x.val (χ.diff x).val :=
  χ.exists_diff.choose_spec x

lemma Evaluates.formal {χ : TestChar p G}
    {x : G.pts R} {y} (h : χ.Evaluates x y) {n z} (hx : G.IsFormalLog p n x z) :
    (Gm R).IsFormalLog p n y (χ.diff z) := by
  intro k
  refine Evaluates.unique_nil (χ := χ) (x := G.reducePow p _ (p.val^k • x))
    ((h.nsmul _).map _ rfl) ?_ ⟨_,nil_trunc ..⟩
  rw [hx k]
  exact (χ.eval_diff z).map _ _

end TestChar

attribute [local instance] FormalBase.complete

lemma TestChar.eval_exp (χ : TestChar p G) [FormalBase p R] [G.IsSmooth] {n : ℕ}
    (hn : 2 ≤ n) (x : G.Lie) :
    χ.Evaluates (G.formalExp p hn x) ((Gm R).formalExp p hn (χ.diff x)) := by
  obtain ⟨y,h⟩ := χ.exists_eval (topPrimary_exp hn x)
  rwa [((Gm R).formalExp_eq_iff p hn _ _).mpr (h.formal (G.isFormalLog_formalExp p hn _))]

open Hodge
open scoped BSD.LocalIntAlgebra

namespace CharPairing

variable {K : Base p} {M : GS (LocalInt K)} (e : M.CharPairing K)

local notation "X" => M.bc (algebraMap _ (CpInt p))

def test (l : M.TateChar K) : TestChar p X where
  app a hp := (e.packet l).app a rfl hp
  naturality := by
    rintro S T _ _ a _ f rfl hp hp' x
    exact (e.packet l).naturality rfl rfl hp hp' f rfl rfl x

abbrev Paired (l) (x : M.pts (CpInt p)) (y : Additive (CpInt p)ˣ) :=
  (e.test l).Evaluates (a := RingHom.id _) x y

private lemma paired_iff (l) (x y) :
    e.Paired l x y ↔
    ∀ {T : Type} [CommRing T] (f : CpInt p →+* T)
      {b} (h : f.comp (algebraMap _ _) = b) (hp : IsNilpotent (p : T)),
      ∃ z, z.val = M.map f h x ∧ (e.packet l).app f h hp z =
        (Units.map f.toMonoidHom).toAdditive y := by
  constructor
  · rintro h T _ f _ rfl hp
    exact h f rfl hp
  · rintro h T _ _ f rfl hp
    exact h f rfl hp

lemma paired_tate (l) (u : M.intTate K) (n : ℕ) :
    e.Paired l (u n) (l u n) := by
  rw [paired_iff]
  intro _ _ f b h hp
  exact ⟨_,rfl,(e.packet l).pairing f h hp u n⟩

lemma paired_add {x l y l' y'} (h : e.Paired l x y) (h' : e.Paired l' x y') :
    e.Paired (l+l') x (y+y') := by
  rw [paired_iff] at *
  intro T _ f b he hp
  obtain ⟨z,hz,hy⟩ := h f he hp
  obtain ⟨z',hz',hy'⟩ := h' f he hp
  obtain rfl := Subtype.ext (hz.trans hz'.symm)
  exact ⟨z,hz,by rw [e.add,hy,hy',map_add]⟩

lemma paired_galois {x l y} (h : e.Paired l x y) (g : GalAbs K) (l' : M.TateChar K)
    (hl : ∀ t n, l' (M.intTateAction K g t) n =
      (Units.map (K.actCpInt g).toMonoidHom).toAdditive (l t n)) :
    e.Paired l' (M.mapPts (K.actCpInt g) x)
      ((Units.map (K.actCpInt g).toMonoidHom).toAdditive y) := by
  rw [paired_iff] at *
  intro T _ f b he hp
  have hh : (f.comp (K.actCpInt g).toRingHom).comp (algebraMap _ _) = b := by
    rw [RingHom.comp_assoc]
    exact (congrArg f.comp (K.actCpInt g).comp_algebraMap).trans he
  obtain ⟨z,hz,hy⟩ := h _ hh hp
  refine ⟨z,hz.trans (M.map_map _ _ _ _ _).symm,?_⟩
  rw [e.galois g l l' hl _ f rfl hh he]
  exact hy

end CharPairing

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
