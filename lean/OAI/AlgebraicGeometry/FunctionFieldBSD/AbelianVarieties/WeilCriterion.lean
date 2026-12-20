module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Weil
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DetectEtale
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.ClassifierEtale
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Cartier

/-!
# Perfectness criterion and openness
-/

@[expose] public noncomputable section

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

variable {S T : Scheme.{0}} {A B H K : AGp S}

namespace Bi

def FaithfulAt (P : Bi B H) (u : T ⟶ S) : Prop :=
  ∀ {R : Type} [CommRing R] [IsNoetherianRing R] (v : Sp R ⟶ T)
    (x y : Sec H (v ≫ u)), P.SameRow x y → x = y

variable {P : Bi B H} {u : T ⟶ S}

lemma Faithful.faithfulAt (h : P.Faithful) (u : T ⟶ S) : P.FaithfulAt u :=
  fun _ _ x => h _ x

lemma Faithful.faithfulAt_base {B' H' : AGp T} {b : Cart u B' B} {a : Cart u H' H}
    (h : (P.base b a).Faithful) : P.FaithfulAt u := by
  intro R _ _ v x y
  obtain ⟨x,rfl⟩ := (Sec.cart a rfl).surjective x
  obtain ⟨y,rfl⟩ := (Sec.cart a rfl).surjective y
  intro w
  exact congrArg _ (h _ _ ((P.sameRow_base ..).mpr w))

lemma FaithfulAt.pull_right (h : P.FaithfulAt u) (i : K ⟶ H) [Mono i.alg.hom] :
    (P.pull (𝟙 _) i).FaithfulAt u := by
  intro R _ _ v x y w
  exact Sec.ext ((cancel_mono i.alg.hom).mp (congrArg Sec.hom
    (h v _ _ ((P.sameRow_pull_right ..).mp w))))

lemma FaithfulAt.test_base (h : P.FaithfulAt u)
    {B' H' : AGp T} (b : Cart u B' B) (a : Cart u H' H)
    {R : Type} [CommRing R] [IsNoetherianRing R] {v : Sp R ⟶ T} (x y : Sec H' v)
    (w : (P.base b a).SameRow x y) : x = y :=
  (Sec.cart a rfl).injective (h v _ _ ((P.sameRow_base ..).mp w))

private lemma sep {Y : Scheme} {π : Y ⟶ S} {w : H.alg.X ⟶ Y}
    (hw : Records P π w) : P.FaithfulAt u ↔ Sep H.alg.π w u := by
  constructor
  · intro h R _ _ v x y hx wxy
    have hy : H.alg.π.pt y = u.pt v := by rw [← hx, ← hw.over]; exact congrArg π.pt wxy.symm
    exact Scheme.pt.ext (congrArg Sec.hom (h v.hom
      ⟨_,congrArg Scheme.pt.hom hx⟩ ⟨_,congrArg Scheme.pt.hom hy⟩
      ((hw.test ..).mp (congrArg Scheme.pt.hom wxy))))
  · intro h R _ _ v x y e
    exact Sec.ext (congrArg Scheme.pt.hom (h ⟨v⟩ ⟨x.hom⟩ ⟨y.hom⟩ (Scheme.pt.ext x.over)
      (Scheme.pt.ext ((hw.test ..).mpr e))))

variable [RigidTheory] [IsAffine S] [IsLocallyNoetherian S]
  [IsFinite H.alg.π] {i : K ⟶ A} {f : A ⟶ B}
  (hi : IsKernel i f) (hf : Isogeny f) (hA : A.AbVar) (killed : P.pull f (𝟙 _) = 0)

include hi hf hA killed

lemma weil_criterion [Flat H.alg.π]
    (faith : ∀ {k : Type} [Field k] (u : S.pt k), P.FaithfulAt u.hom) :
    H.alg.π.finrank ≤ K.alg.π.finrank ∧
      (H.alg.π.finrank = K.alg.π.finrank → Perfect i f P) := by
  have := isAffine_of_isAffineHom H.alg.π
  have : IsFinite K.alg.π := MorphismProperty.of_isPullback hi.pb hf.finite
  have : Flat K.alg.π := MorphismProperty.of_isPullback hi.pb hf.flat
  obtain ⟨C,_,_,_,rk⟩ := exists_classifier K
  obtain ⟨w,hw,perf⟩ := C.weil hi hf hA killed
  obtain ⟨le,iso⟩ := Sep.finite hw.over fun u => (sep hw).mp (faith u)
  rw [← rk]
  exact ⟨le,fun h => perf (iso h)⟩

lemma faithful_open (et : Prop)
    (he : et → Etale H.alg.π ∧
      ∃ n : ℕ, n • 𝟙 K = 0 ∧ n ≠ 0 ∧ IsUnit (n : Γ(S, ⊤))) :
    ∃ U : Set S, IsOpen U ∧ (et → IsClosed U) ∧
      ∀ {k : Type} [Field k] (u : S.pt k), P.FaithfulAt u.hom ↔ u.support ∈ U := by
  have := isAffine_of_isAffineHom H.alg.π
  have : IsFinite K.alg.π := MorphismProperty.of_isPullback hi.pb hf.finite
  have : Flat K.alg.π := MorphismProperty.of_isPullback hi.pb hf.flat
  obtain ⟨C,_,_,_,-⟩ := exists_classifier K
  obtain ⟨w,hw,-⟩ := C.weil hi hf hA killed
  by_cases e : et
  · obtain ⟨_,n,k,hn,u⟩ := he e
    have := C.unram k hn u
    obtain ⟨U,h,g⟩ := Sep.exists_clopen hw.over
    exact ⟨_,h.2,fun _ => h.1,fun u => (sep hw).trans (g u)⟩
  · obtain ⟨U,h,g⟩ := Sep.exists_open hw.over
    exact ⟨_,h,fun x => (e x).elim,fun u => (sep hw).trans (g u)⟩

end Bi

end OAI.NumberTheory.Transcendence.AGp
