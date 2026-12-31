module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Probe
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Grow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Widen
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Reader.ReadProbe
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.See

/-!
The affine recognition argument (Ambient.See) for bounded sites.
View bounded topos C inside large E with ordinary affine embedding
(Glass). Sufficient conditions (Shrine) for the Recognized objects
in C to be exactly the bounded affine objects of E.

One ingredient needed for this is a bounded Probe. Here we show
one can always shrink an ordinary Probe down.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

open Ambient Filter Module

section
variable {R S ι J : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype J]

lemma retract {l : Filter ι} [l.NeBot] (b : Basis J R S) (e : S →+* Germ l R)
    (h : ∀ x : R, e (algebraMap _ _ x) = (x : Germ l R)) : Nonempty (S →ₐ[R] R) := by
  let f := b.constr R (fun j => (e (b j)).out)
  let mk := Stretch.mk l R
  have bas j : mk (f (b j)) = e (b j) := by
    unfold f
    rw [Basis.constr_basis]
    exact Quotient.out_eq _
  have im x : mk (f x) = e x := by
    rw [← b.sum_repr x,map_sum,map_sum,map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul, Algebra.smul_def, Algebra.smul_def,map_mul,bas,map_mul,h]
    rfl
  have mul x y : ∀ᶠ i in l, f (x*y) i = f x i * f y i := by
    have : mk (f (x*y)) = mk (f x * f y) := by rw [map_mul mk,im,im,im,map_mul]
    exact Germ.coe_eq.mp this
  have m : ∀ᶠ i in l, ∀ j k, f (b j * b k) i = f (b j) i * f (b k) i :=
    eventually_all.mpr fun j => eventually_all.mpr fun k => mul _ _
  have u : ∀ᶠ i in l, f 1 i = 1 :=
    Germ.coe_eq.mp (show mk (f 1) = mk 1 by rw [im,map_one,map_one])
  obtain ⟨i,r,t⟩ := (m.and u).exists
  let g : S →ₗ[R] R := LinearMap.proj i ∘ₗ f
  have all (x : S) (hx : ∀ j, g (x * b j) = g x * g (b j)) (y) :
      g (x*y) = g x * g y := by
    have : g ∘ₗ LinearMap.mulLeft R x = LinearMap.mulLeft R (g x) ∘ₗ g := b.ext hx
    exact DFunLike.congr_fun this y
  exact ⟨.ofLinearMap g t (fun x y => all x (fun j =>
    by rw [mul_comm,all _ (r j),mul_comm]) y)⟩

end

variable {k : Type} [Field k] {A B : Aff k} {p : A ⟶ B}

lemma Stretch.minimal (h : Stretch p) : Minimal A → Minimal B := by
  rintro ⟨a,w⟩
  obtain ⟨_,l,_,_,e,g,_⟩ := h
  refine ⟨a.comp (coeff p),fun x hx => ?_⟩
  obtain ⟨y,t⟩ := isUnit_iff_exists_inv.mp (w _ hx)
  let f := (e y).out
  have m : ∀ᶠ i in l, x * f i = 1 := by
    have eq : (f : Germ l B.unop) = e y := Quotient.out_eq _
    change coeff p x * y = 1 at t
    have v : (x : Germ l B.unop) * f = 1 := by rw [eq, ← g, ← map_mul,t,map_one]
    exact Germ.coe_eq.mp v
  obtain ⟨_,w⟩ := m.exists
  exact isUnit_iff_exists_inv.mpr ⟨_,w⟩

open Limits

lemma Stretch.retracts (h : Stretch p) (r : Retracts A) : Retracts B := by
  intro T t pt
  obtain ⟨a,u⟩ := r _ _ (pt.baseChange (IsPullback.of_hasPullback p t))
  let b := a ≫ pullback.snd p t
  have z : b ≫ t = p := by
    unfold b
    rw [Category.assoc,← pullback.condition,← Category.assoc,u,Category.id_comp]
  obtain ⟨_,l,_,_,e,g,_⟩ := h
  let := (coeff t).toRingHom.toAlgebra
  obtain ⟨n,⟨basis⟩⟩ := pt
  let c := e.comp (coeff b).toRingHom
  have w (x : B.unop) : c (algebraMap _ _ x) = (x : Germ l B.unop) :=
    show e (coeff (b ≫ t) x) = _ by rw [z,g]
  obtain ⟨f⟩ := retract basis c w
  let f' : T.unop →ₐ[k] B.unop := {
    __ := f.toRingHom
    commutes' x := by
      rw [← (coeff t).commutes x]
      exact f.commutes _
  }
  refine ⟨(CommAlgCat.ofHom f').op,Quiver.Hom.unop_inj ?_⟩
  exact ConcreteCategory.hom_ext _ _ (fun x => f.commutes x)

/-- The same infinitesimal-line probe as in the full case, with both
algebras bounded. -/
def Tiny (s : Size) (k : Type) [Field k] : Prop :=
  ∃ Q P : Aff k, Minimal Q ∧ Retracts Q ∧ Minimal P ∧ s.ok Q ∧ s.ok P ∧
    ∃ f g : Q.unop →ₐ[k] P.unop, f ≠ g ∧
      ∀ x y, (g x - f x) * (g y - f y) = 0

theorem tiny {s : Size} (hk : s.fits k) (hp : Probe k) : Tiny s k := by
  obtain ⟨Q,P,mq,r,mp,f,g,e,w⟩ := hp
  obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp e
  obtain ⟨B,q,sub,st⟩ := Grow.grow hk (fun _ : ℕ => x) s.nat
  obtain ⟨C,p,pin,sp⟩ := Grow.grow hk
    (Sum.elim (f.comp B.val) (g.comp B.val)) (s.sum q q)
  exact ⟨_,_,st.minimal mq,st.retracts r,sp.minimal mp,q,p,
    (f.comp B.val).codRestrict C (fun y => pin (.inl y)),
    (g.comp B.val).codRestrict C (fun y => pin (.inr y)),
    fun h => hx (congrArg Subtype.val (DFunLike.congr_fun h (⟨x, sub 0⟩ : B))),
    fun a b => Subtype.ext (w (B.val a) (B.val b))⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

open Ambient Limits Function Opposite

variable {k : Type} [Field k] {s : Size}
variable {E : Type 2} [Category.{1} E] [HasFiniteLimits E]
variable {F : Aff k ⥤ E}

/-- Single test of silence at bounded parameters (and bounded button). -/
def Hush (s : Size) (F : Aff k ⥤ E) {X Y : E} (f : X ⟶ Y) : Prop :=
  Tight X ∧ Tight Y ∧ ∀ P, s.ok P → ∃ r : Roof (F.obj P), ∀ i,
    Point (r.obj i) → ∀ Q, s.ok Q → Button (F.obj Q) →
      Orth (prod.map f (𝟙 (r.obj i))) (F.obj Q)

/- The end of Ambient.See, generalized to just the tests we need.
(Adapted the two short proofs here rather than modify that dependency.) -/
section
open scoped TensorProduct
open Classical

variable {X Y : E} (h : Glass F)
variable {S T : Aff k} {a : X ⟶ F.obj S} {b : Y ⟶ F.obj T}
include h
private lemma bijective (hp : Tiny s k) {f : X ⟶ Y} (hf : Hush s F f)
    (ha : Envelope F a) (hb : Envelope F b) {i : S ⟶ T}
    (he : f ≫ b = a ≫ F.map i) :
    Bijective (coeff i) := by
  obtain ⟨Q,P,hQ,hr,hP,mQ,mP,_,_,hne,hm⟩ := hp
  obtain ⟨r,hg⟩ := hf.2.2 P mP
  obtain ⟨l,hl,U,j,hj,v,hv⟩ := h.refineRoof P hP r
  have ho := hg l hl Q mQ (h.button Q hQ hr)

  -- lift the map along f after changing parameter from P to the roof test
  choose g hg' using fun (m : Q.unop →ₐ[k] (S.unop ⊗[k] P.unop)) =>
    ho.2 (Limits.prod.map (𝟙 X) (r.p l) ≫ h.send a m)
  dsimp only at hg'

  -- further change parameter to U; this gives the reader's return diagonal
  choose t ht using fun m =>
    (h.send_bijective hb U Q).surjective (Limits.prod.map (𝟙 Y) v ≫ g m)

  refine Reader.bijective hm hne _ _ hj t (fun m => ?_) (fun m => ?_)
  · let m' := (Algebra.TensorProduct.map (coeff i) (.id k P.unop)).comp m
    have hz : g m' = Limits.prod.map (𝟙 Y) (r.p l) ≫ h.send b m := by
      apply ho.1
      dsimp only [m']
      rw [hg',h.nat_left he]
      simp
    apply (h.send_bijective hb U Q).injective
    rw [ht,hz,h.nat_right]
    simp [hv]
  · apply (h.send_bijective ha U Q).injective
    rw [h.nat_left he,h.nat_right,ht]
    calc
      _ = Limits.prod.map (𝟙 _) v ≫ Limits.prod.map f (𝟙 _) ≫ g m := by simp
      _ = _ := by rw [hg']; simp [hv]

lemma hears (hp : Tiny s k) (P) (f : X ⟶ Y) (hf : Hush s F f) :
    Orth f (F.obj P) := by
  obtain ⟨S,a,ha⟩ := h.envelope X hf.1
  obtain ⟨T,b,hb⟩ := h.envelope Y hf.2.1
  obtain ⟨u,hu⟩ := (ha.plain T).2 (f ≫ b)
  obtain ⟨i,rfl⟩ := h.ff.2 u
  have : IsIso i.unop := (CommAlgCat.isoMk (AlgEquiv.ofBijective (coeff i)
    (bijective h hp hf ha hb hu.symm))).isIso_hom
  have : IsIso i := inferInstanceAs (IsIso i.unop.op)
  apply (hb.plain P).comp_iff.mp
  change a ≫ F.map i = _ at hu
  rw [← hu]
  exact (ha.plain P).comp (.iso ..)

end

variable {C : Type 2} [Category.{1} C] [HasFiniteLimits C]

structure Shrine (s : Size) (I : C ⥤ E) (F : Aff k ⥤ E) : Prop where
  glass : Glass F
  tiny : Tiny s k
  tight (X) : Tight (I.obj X) ↔ Tight X
  reach (P) : s.ok P → I.essImage (F.obj P)
  peel (X : C) : ∃ r : Roof X, ∀ i, Point (r.obj i) → F.essImage (I.obj (r.obj i))
  fits {X} {P} : Tight X → ∀ a : I.obj X ⟶ F.obj P, Envelope F a → s.ok P

namespace Shrine

variable {I : C ⥤ E} [I.Full] [I.Faithful]
variable [I.IsLeftAdjoint] [PreservesFiniteLimits I]
variable {X Y : C} (S : Shrine s I F)
include S

lemma hush (f : X ⟶ Y) (h : Silent f) : Hush s F (I.map f) := by
  refine ⟨(S.tight X).mpr h.1,(S.tight Y).mpr h.2.1,fun P hp => ?_⟩
  obtain ⟨A,⟨e⟩⟩ := S.reach P hp
  obtain ⟨r,u⟩ := h.2.2 A
  refine ⟨roofAlong (roofMap I r) e, fun i hi Q hq w => ?_⟩
  obtain ⟨B,⟨d⟩⟩ := S.reach Q hq
  exact (orth_prod I f (r.obj i) d).mpr (u i (point_small I hi) B (button_small I d w))

lemma known {P} (e : I.obj X ≅ F.obj P) : Recognized X :=
  ⟨(S.tight X).mp ((S.glass.tight P).iso e.symm),
    fun f h => (orth_iff I f X).mp
      ((hears S.glass S.tiny P _ (S.hush f h)).retract _ _ e.hom_inv_id)⟩

omit [I.IsLeftAdjoint] in
lemma silent (f : X ⟶ Y) (tx : Tight X) {P} (e : I.obj Y ≅ F.obj P)
    (h : Envelope F (I.map f ≫ e.hom)) : Silent f := by
  refine ⟨tx,(S.tight Y).mp ((S.glass.tight P).iso e.symm), fun Z => ?_⟩
  obtain ⟨r,m⟩ := S.peel Z
  refine ⟨r,fun i hi B b => ?_⟩
  obtain ⟨T,⟨w⟩⟩ := m i hi
  obtain ⟨l,u⟩ := S.peel B
  obtain ⟨j,v,g⟩ := b.2 l (𝟙 B)
  obtain ⟨Q,⟨d⟩⟩ := u j (fun A => (b.1 A).map (· ≫ v))
  refine Orth.retract ((orth_prod I f (r.obj i) d.symm).mp ?_) _ _ g
  let x := prod.map (𝟙 (I.obj X)) w.inv
  let y := prod.map e.inv w.hom
  have h' := ((Orth.iso x _).comp (h.prod T Q)).comp (Orth.iso y _)
  simpa [x,y] using h'

lemma image (x : Recognized X) :
    ∃ P, s.ok P ∧ Nonempty (I.obj X ≅ F.obj P) := by
  obtain ⟨P,a,h⟩ := S.glass.envelope _ ((S.tight X).mpr x.1)
  have p := S.fits x.1 _ h
  obtain ⟨Y,⟨e⟩⟩ := S.reach P p
  obtain ⟨f,hf⟩ := I.map_surjective (a ≫ e.inv)
  have v := S.silent f x.1 e (by rw [hf]; simpa)
  obtain ⟨g,w⟩ := (x.2 f v).2 (𝟙 X)
  have : IsIso f := ⟨g,w, ((S.known e).2 f v).1 (by
    change f ≫ g = _ at w
    change f ≫ g ≫ f = f ≫ 𝟙 _
    rw [← Category.assoc,w,Category.id_comp,Category.comp_id])⟩
  exact ⟨P,p,⟨I.mapIso (asIso f) ≪≫ e⟩⟩

end Shrine
end OAI.NumberTheory.Langlands.FundamentalCurve.Bound
