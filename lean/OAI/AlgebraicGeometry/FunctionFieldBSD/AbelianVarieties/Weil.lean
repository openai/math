module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DescChar
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Slice
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
import OAI.NumberTheory.Transcendence.MixedTate.AV.Lift

/-!
# The pairing morphism

Suppose f : A → B, kernel K, P a line class on B × H killed
by pull along f. The descent character of each P-row gives a morphism
from H to the Cartier dual of K.

`Records` expresses that this morphism detects equality of rows.
-/

@[expose] public noncomputable section

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

variable {S : Scheme.{0}} {A B H K : AGp S}

structure Records (P : Bi B H) {Y : Scheme} (π : Y ⟶ S) (w : H.alg.X ⟶ Y) : Prop where
  over : w ≫ π = H.alg.π
  test {T : Scheme} [IsAffine T] [IsLocallyNoetherian T] {u : T ⟶ S} (y z : Sec H u) :
    y.hom ≫ w = z.hom ≫ w ↔ P.SameRow y z

def Perfect (i : K ⟶ A) (f : A ⟶ B) (P : Bi B H) : Prop :=
  ∀ c : Γ(K.alg.X, ⊤)ˣ, IsChar K c → ∃! y, DescChar i f (P.row y) c

namespace Classifier

variable (C : Classifier K)

/-- W has a witness character on each base change. -/
private def Pairs (i : K ⟶ A) (f : A ⟶ B) (P : Bi B H) (w : H.alg.X ⟶ C.X) : Prop :=
  ∀ {T : Scheme} [IsAffine T] {u : T ⟶ S}
    {K' A' B' : AGp T} {i' : K' ⟶ A'} {f' : A' ⟶ B'}
    {k : Cart u K' K} {a : Cart u A' A} {b : Cart u B' B},
    k.Comm a i' i → a.Comm b f' f → ∀ y : Sec H u,
    ∃ c, ∃ h : DescChar i' f' (P.slice b y) c,
      y.hom ≫ w = C.morph k c h.isChar

variable {i : K ⟶ A} {f : A ⟶ B} {P : Bi B H} {w : H.alg.X ⟶ C.X}

private lemma pairs_of_desc [IsAffine H.alg.X]
    {K' A' B' : AGp H.alg.X} {i' : K' ⟶ A'} {f' : A' ⟶ B'}
    {k : Cart H.alg.π K' K} {a : Cart H.alg.π A' A} {b : Cart H.alg.π B' B}
    (e : k.Comm a i' i) (j : a.Comm b f' f)
    {c} (h : DescChar i' f' (P.slice b (Sec.identity H)) c) :
    C.Pairs i f P (C.morph k c h.isChar) := by
  intro T _ u K'' A'' B'' _ _ l m n E J y
  obtain ⟨α,rfl⟩ := l.exists_factor k y.over
  obtain ⟨β,rfl⟩ := m.exists_factor a y.over
  obtain ⟨γ,rfl⟩ := n.exists_factor b y.over
  rw [Cart.comm_cast_iff, Cart.comm_comp_iff _ _ e] at E
  rw [Cart.comm_cast_iff, Cart.comm_comp_iff _ _ j] at J
  have h' := h.base E J
  rw [P.slice_pullback b ((γ.comp b).cast y.over) _ y.hom y.over γ rfl, Sec.pull_identity] at h'
  exact ⟨_,h',C.natural _ _ _ y.over α rfl rfl⟩

private lemma slice_zero {T : Scheme} {u : T ⟶ S} {A' B' : AGp T}
    {a : Cart u A' A} {b : Cart u B' B} {f' : A' ⟶ B'} (j : a.Comm b f' f)
    (killed : P.pull f (𝟙 _) = 0)
    (y : Sec H u) :
    f'.alg.hom.picMap (P.slice b y) = 0 := by
  have e := P.picMap_slice b y rfl (Sec.map f' (Sec.identity A'))
  rw [Sec.map_hom, Sec.identity_hom, Category.id_comp, Sec.cart_natural _ _ _ _ _ j] at e
  rw [e, ← Sec.map_id (Sec.pull A'.alg.π rfl y), ← Bi.eval_pull,killed,Bi.eval_zero]

variable [RigidTheory]

private lemma Pairs.records (hi : IsKernel i f) (hf : Isogeny f) (hA : A.AbVar)
    (h : C.Pairs i f P w) (hw : w ≫ C.π = H.alg.π) :
    Records P C.π w where
  over := hw
  test {T} _ _ {u} y z := by
    have e := (K.cart u).comm_liftMap (A.cart u) i
    have j := (A.cart u).comm_liftMap (B.cart u) f
    obtain ⟨c,hc,wc⟩ := h e j y
    obtain ⟨d,hd,wd⟩ := h e j z
    rw [wc,wd,P.sameRow_slice (B.cart u)]
    constructor
    · intro we
      have eq : c = d := Units.ext (C.inj _ we)
      subst d
      obtain ⟨_,_,_⟩ := hf.of_cart j
      exact hc.injective (hi.of_cart e j) hd
    · intro r
      rw [r] at hc
      have eq := hc.unique (hA.baseChange _) (hi.of_cart e j).comp hd
      subst d; rfl

variable [IsAffine S] [IsLocallyNoetherian S]

private lemma Pairs.global (hi : IsKernel i f) (hA : A.AbVar) (h : C.Pairs i f P w)
    (c : Γ(K.alg.X, ⊤)ˣ) (hc : IsChar K c) (y : Sec H (𝟙 S)) :
    DescChar i f (P.row y) c ↔ y.hom ≫ w = C.morph (.id K) c hc := by
  obtain ⟨d,hd,e⟩ := h (Cart.comm_refl i) (Cart.comm_refl f) y
  rw [e]
  rw [Bi.slice_id] at hd
  constructor
  · intro r
    have eq := r.unique hA hi.comp hd
    subst d; rfl
  · intro r
    have eq : d = c := Units.ext (C.inj _ r)
    exact eq ▸ hd

private lemma Pairs.perfect (hi : IsKernel i f) (hA : A.AbVar) (h : C.Pairs i f P w)
    (hw : w ≫ C.π = H.alg.π) [IsIso w] :
    Perfect i f P := by
  intro c hc
  let y : Sec H (𝟙 S) :=
    ⟨C.morph (.id K) c hc ≫ inv w, by
      rw [← hw, Category.assoc, IsIso.inv_hom_id_assoc,C.over]⟩
  have e : y.hom ≫ w = C.morph (.id K) c hc := by simp [y]
  exact ⟨y,(h.global C hi hA c hc y).mpr e, fun z hz =>
    Sec.ext ((cancel_mono w).mp (((h.global C hi hA c hc z).mp hz).trans e.symm))⟩

lemma weil (hi : IsKernel i f) (hf : Isogeny f) (hA : A.AbVar) [IsAffine H.alg.X]
    (killed : P.pull f (𝟙 _) = 0) :
    ∃ w, Records P C.π w ∧ (IsIso w → Perfect i f P) := by
  have := LocallyOfFiniteType.isLocallyNoetherian H.alg.π
  have e := (K.cart H.alg.π).comm_liftMap (A.cart _) i
  have j := (A.cart H.alg.π).comm_liftMap (B.cart _) f
  obtain ⟨c,hc⟩ := DescChar.exists_of_pic (hA.baseChange _) (hi.of_cart e j).comp
    (slice_zero j killed (Sec.identity H))
  have h : C.Pairs i f P _ := C.pairs_of_desc e j hc
  exact ⟨_,h.records C hi hf hA (C.over ..), fun _ => h.perfect C hi hA (C.over ..)⟩

end Classifier

end OAI.NumberTheory.Transcendence.AGp
