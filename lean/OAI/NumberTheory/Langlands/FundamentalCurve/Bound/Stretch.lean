module

public import Mathlib.Order.Filter.Germ.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.AffSquare

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

/-!
A useful kind of enlargement of an affine. Not necessarily flat: its ring
embeds into a reduced power of the smaller one, reflecting nonzero elements
as eventual nonzeros. This witnesses a weak form of elementarity. Use
countably complete filters so the witness transports along principal opens.
-/

open Filter Function

variable {k : Type} [CommRing k]
variable {A B C D : Aff k}

/-- Preserves regular elements. -/
def Stable (p : A ⟶ B) : Prop :=
  ∀ x, IsRegular x → IsRegular (coeff p x)

/-- A reduced-power stretch. -/
def Stretch (p : A ⟶ B) : Prop :=
  ∃ (ι : Type) (l : Filter ι), CountableInterFilter l ∧ l.NeBot ∧
    ∃ e : A.unop →+* Germ l B.unop,
      (∀ x, e (coeff p x) = (x : Germ l B.unop)) ∧
      (∀ x, x ≠ 0 → Germ.LiftPred (· ≠ 0) (e x))

namespace Stretch

variable {ι : Type} (l : Filter ι) {R S : Type} [CommRing R] [CommRing S]

def diag (R : Type) [CommRing R] : R →+* Germ l R where
  toFun x := (x : Germ l R)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def mk (R : Type) [CommRing R] : (ι → R) →+* Germ l R where
  toFun f := (f : Germ l R)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def map (f : R →+* S) : Germ l R →+* Germ l S where
  toFun := Germ.map f
  map_one' := congrArg (diag l S) (map_one f)
  map_zero' := congrArg (diag l S) (map_zero f)
  map_add' a b := Germ.inductionOn₂ a b fun x y =>
    congrArg (mk l S) (show (fun i => f (x i + y i)) = fun i => f (x i) + f (y i)
      from funext fun _ => map_add ..)
  map_mul' a b := Germ.inductionOn₂ a b fun x y =>
    congrArg (mk l S) (show (fun i => f (x i * y i)) = fun i => f (x i) * f (y i)
      from funext fun _ => map_mul ..)

lemma reflect [l.NeBot] (e : S →+* Germ l R)
    (h : ∀ x, x ≠ 0 → Germ.LiftPred (· ≠ 0) (e x)) : Injective e := by
  apply (injective_iff_map_eq_zero e).mpr
  intro x hx
  by_contra hn
  have g := h x hn
  rw [hx] at g
  exact (Germ.liftPred_const_iff.mp g) rfl

lemma fst_reg (i : S →+* Germ l R) (hi : Injective i)
    {x : R} (h : IsRegular x) {y : S} (hy : i y = diag l R x) :
    IsRegular y := by
  have u : IsLeftRegular (diag l R x) := by
    intro a b
    induction a,b using Germ.inductionOn₂ with
    | _ a b =>
      change mk l R (fun j => x * a j) = mk l R (fun j => x * b j) → _
      intro e
      exact Germ.coe_eq.mpr ((Germ.coe_eq.mp e).mono fun _ w => h.left w)
  suffices r : IsLeftRegular y from ⟨r, fun a b h => r (by dsimp only at h ⊢; rw [mul_comm, h, mul_comm])⟩
  intro a b w
  exact hi (u (by dsimp only at w ⊢; rw [← hy,← map_mul,← map_mul,w]))

lemma stable {p : A ⟶ B} (h : Stretch p) : Stable p := by
  obtain ⟨_,l,_,_,e,f,g⟩ := h
  exact fun x hx => fst_reg l e (reflect l e g) hx (f x)

lemma injective {p : A ⟶ B} (h : Stretch p) : Injective (coeff p) := by
  obtain ⟨_,l,_,_,e,f,g⟩ := h
  intro x y w
  exact Germ.const_inj.mp (by rw [← f,← f,w])

/-- A split pair over the smaller base lifts to a split pair over the
larger base with stable comparison. Use the reduced power of the
larger object in the split pair, keeping the map back at actual
(non-reduced-power) elements of the base enlargement. -/
lemma interpolate {p : A ⟶ B} (h : Stretch p)
    (s : B ⟶ C) (t : C ⟶ B) (w : s ≫ t = 𝟙 _) :
    ∃ (D : Aff k) (a : A ⟶ D) (b : D ⟶ A) (q : D ⟶ C),
      Stable q ∧ a ≫ b = 𝟙 _ ∧ a ≫ q = p ≫ s ∧ q ≫ t = b ≫ p := by
  obtain ⟨_,l,_,_,e,f,g⟩ := h
  let u := map l (coeff s).toRingHom
  let v := map l (coeff t).toRingHom
  have uv (x) : u (v x) = x := Germ.inductionOn x fun z => congrArg (mk l _)
    (show (fun i => coeff s (coeff t (z i))) = z from
      funext fun i => DFunLike.congr_fun (congrArg coeff w) _)
  let D := (u.comp (.fst _ A.unop)).eqLocus (e.comp (.snd _ _))
  let i := (RingHom.fst _ _).comp D.subtype
  have ii : Injective i := by
    rintro ⟨⟨x,y⟩,hy⟩ ⟨⟨x',y'⟩,hy'⟩ w
    obtain rfl : x = x' := w
    obtain rfl : y = y' := reflect l e g ((show u x = e y from hy).symm.trans hy')
    rfl
  let a := (RingHom.snd _ _).comp D.subtype
  let b := ((v.comp e).prod (.id _)).codRestrict D (fun x => uv (e x))
  let q := ((diag l _).prod (coeff (p ≫ s)).toRingHom).codRestrict D
    (fun x => (f (coeff s x)).symm)
  have z (x) : q (coeff t x) = b (coeff p x) := by
    apply ii
    change _ = v (e _)
    rw [f]; rfl
  let : Algebra k D := (b.comp (algebraMap k _)).toAlgebra
  have z' (x) : q (algebraMap k _ x) = algebraMap k _ x := by
    rw [← (coeff t).commutes, z, (coeff p).commutes]; rfl
  refine ⟨_, (CommAlgCat.ofHom { a with commutes' := fun _ => rfl }).op,
    (CommAlgCat.ofHom { b with commutes' := fun _ => rfl }).op,
    (CommAlgCat.ofHom { q with commutes' := z' }).op,
    fun x hx => fst_reg l i ii hx rfl, rfl, rfl, ?_⟩
  apply Quiver.Hom.unop_inj
  ext x : 2
  exact z _

abbrev Sharp (x : Germ l R) := Germ.LiftPred (· ≠ 0) x

lemma sharp_mul (x y : Germ l R) : Sharp l (x*y) → Sharp l x := by
  induction x,y using Germ.inductionOn₂ with
  | _ x y => exact fun h =>
      (show ∀ᶠ i in l, x i * y i ≠ 0 from h).mono fun _ hn => left_ne_zero_of_mul hn

lemma loc [CountableInterFilter l] [Algebra R S] (a : R)
    [IsLocalization (Submonoid.powers a) S] (x : Germ l R)
    (h : ∀ n : ℕ, Sharp l (diag l R a ^ n * x)) :
    Sharp l (map l (algebraMap R S) x) := by
  induction x using Germ.inductionOn with
  | _ x =>
    have e : ∀ᶠ i in l, ∀ n : ℕ, a ^ n * x i ≠ 0 :=
      eventually_countable_forall.mpr h
    exact e.mono fun i w hw => by
      obtain ⟨⟨_,n,rfl⟩,hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers a) S _).mp hw
      exact w n hn

lemma lin {I : Type} [Fintype I] [Algebra R S]
    (b : Module.Basis I R S) (x : I → Germ l R) (i : I) (h : Sharp l (x i)) :
    Sharp l (∑ j, map l (algebraMap R S) (x j) * diag l S (b j)) := by
  obtain ⟨y,rfl⟩ : ∃ y : I → ι → R, x = fun j => mk l _ (y j) :=
    ⟨fun j => (x j).out, funext fun _ => (Quotient.out_eq _).symm⟩
  change ∀ᶠ u in l, y i u ≠ 0 at h
  change Sharp l (∑ j, mk l S (fun u => algebraMap R S (y j u) * b j))
  rw [← map_sum]
  refine h.mono fun u hu e => hu
    (Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => y j u) ?_ i)
  simpa [Algebra.smul_def] using e

lemma changeBase {p : A ⟶ B} (h : Stretch p)
    {q : D ⟶ C} {f : D ⟶ A} {g : C ⟶ B} (sq : IsPullback f q p g)
    (hg : (∃ a, IsPrincipal g a) ∨ PositiveFree g) :
    Stretch q := by
  obtain ⟨_,l,_,_,e,he,nt⟩ := h
  let m := map l (coeff g).toRingHom
  obtain ⟨u,r,s⟩ := (isPullback_iff_ring.mp sq).exists_desc
    (CommRingCat.ofHom (m.comp e)) (CommRingCat.ofHom (diag l _))
    (by ext x; exact congrArg m (he x))
  have ru (a) : u.hom (coeff f a) = m (e a) := congr($(r) a)
  have su (a) : u.hom (coeff q a) = diag l _ a := congr($(s) a)
  refine ⟨_, l, inferInstance, inferInstance, u.hom,su, fun x hx => ?_⟩
  affine_pushout f q p g sq
  rcases hg with ⟨a,hg⟩|⟨n,⟨b⟩⟩
  · let M := Submonoid.powers (coeff p a)
    have : IsLocalization M D.unop := hg.baseChange sq
    have : IsLocalization (Submonoid.powers a) C.unop := hg
    obtain ⟨⟨y,t⟩,r⟩ := IsLocalization.surj M x
    have ny : algebraMap _ D.unop y ≠ 0 := by
      rw [← show x * _ = algebraMap _ D.unop y from r]
      exact mt (IsLocalization.map_units D.unop t).mul_left_eq_zero.mp hx
    apply sharp_mul l _ (u.hom (algebraMap _ D.unop t.val))
    rw [← map_mul,r]
    change Sharp l (u.hom (coeff f y))
    rw [ru]
    refine loc l a _ (fun n => ?_)
    rw [show diag l _ a = e (coeff p a) from (he a).symm,← map_pow,← map_mul]
    exact nt _ (fun w => ny ((IsLocalization.map_eq_zero_iff M D.unop _).mpr
      ⟨⟨_,_,rfl⟩,w⟩))
  · let b' := (b.baseChange A.unop).map
      (Algebra.IsPushout.equiv B.unop A.unop C.unop D.unop).toLinearEquiv
    let y (j) := b'.repr x j
    have r' : ∑ j, coeff f (y j) * coeff q (b j) = x := by
      have eq (j) : b' j = algebraMap _ D.unop (b j) := by simp [b', Algebra.IsPushout.equiv_tmul]
      simpa only [eq,Algebra.smul_def] using! b'.sum_repr x
    obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := by
      contrapose! hx
      simpa [hx] using r'.symm
    rw [← r']
    simp only [map_sum,map_mul,ru,su]
    exact lin l b _ i (nt _ hi)

end Stretch
end OAI.NumberTheory.Langlands.FundamentalCurve.Bound
