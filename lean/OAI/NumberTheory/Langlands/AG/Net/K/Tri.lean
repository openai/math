module

public import OAI.NumberTheory.Langlands.AG.KBase
import OAI.NumberTheory.Langlands.AG.BComplex.Cone

/-!
# Triangle language
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid BComplex

namespace Net.K
variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}
  {P Q R : BComplex A} {P' Q' R' : BComplex B}
  {φ : A ⟶ B}

/-- Arrow of a linear map. -/
abbrev vhit (f : Hom P Q) := hit (𝟙 A) f

lemma exists_vhit (a : ArrK P Q) (e : ⌊a⌋ₐ = 𝟙 A) : ∃ f, a = vhit f :=
  exists_hit a e

lemma vhit_comp (f : Hom P Q) (g : Hom Q R) :
    vhit f ≫ₐ vhit g = vhit (g.comp f) := hit_comp ..

lemma vhit_eq {f g : Hom P Q} : vhit f = vhit g ↔ f ≈ₕ g := hit_eq _

lemma vhit_cart (f : Hom P Q) : Cart (vhit f) ↔ f.IsEqv :=
  (hit_cart ..).trans ⟨Map.IsCart.eqv, Map.IsEqv.cart⟩

lemma hit_square (φ : A ⟶ B) {a : Map (ring φ) P P'} {b : Map (ring φ) Q Q'}
    {f : Hom P Q} {f' : Hom P' Q'} :
    vhit f ≫ₐ hit φ b = hit φ a ≫ₐ vhit f' ↔ b.comp f ≈ₕ f'.comp a := by
  erw [hit_comp, hit_comp]
  exact hit_eq φ

def sh (a : ArrK P P') : ArrK P.shift P'.shift := hit _ (rep a.el).shift

@[simp] lemma base_sh (a : ArrK P P') : ⌊sh a⌋ₐ = ⌊a⌋ₐ := rfl

lemma sh_hit (φ : A ⟶ B) (f : Map (ring φ) P P') :
    sh (hit φ f) = hit φ f.shift := (hit_eq φ).mpr (rep_send φ f).shift

lemma sh_cart {a : ArrK P P'} (h : Cart a) : Cart (sh a) := by
  obtain ⟨_, _, rfl⟩ := hit_repr a
  rw [sh_hit, hit_cart]
  exact ((hit_cart ..).mp h).shift

lemma sh_comp {Y : BComplex C} (a : ArrK P P') (b : ArrK P' Y) :
    sh (a ≫ₐ b) = sh a ≫ₐ sh b := by
  obtain ⟨_, _, rfl⟩ := hit_repr a
  obtain ⟨_, _, rfl⟩ := hit_repr b
  erw [hit_comp, sh_hit, sh_hit, sh_hit, hit_comp]; rfl

abbrev cin (f : Hom P Q) := vhit (inCone f)
abbrev cout (f : Hom P Q) := vhit (outCone f)

structure Tri (x : ArrK P Q) (y : ArrK Q R) (z : ArrK R P.shift) : Prop where
  bx : ⌊x⌋ₐ = 𝟙 _
  by_ : ⌊y⌋ₐ = 𝟙 _
  bz : ⌊z⌋ₐ = 𝟙 _
  witness {f g h} : x = vhit f → y = vhit g → z = vhit h → Triangle f g h


variable {x : ArrK P Q} {y : ArrK Q R} {z : ArrK R P.shift}
  {f : Hom P Q} {g : Hom Q R} {h : Hom R P.shift}
  {x' : ArrK P' Q'} {y' : ArrK Q' R'} {z' : ArrK R' P'.shift}
  {a : ArrK P P'} {b : ArrK Q Q'} {c : ArrK R R'}

lemma tri_hit (p : P.IsPerf) (q : Q.IsPerf) (t : Triangle f g h) :
    Tri (vhit f) (vhit g) (vhit h) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro f' g' h' u v w
  have l : Ladder f g h f' g' h' P.id Q.id R.id :=
    ⟨vhit_eq.mp u, vhit_eq.mp v, vhit_eq.mp w⟩
  exact l.transfer t (isEqv_id _).cart (isEqv_id _).cart (isEqv_id _).cart p q p q

lemma Tri.ascend (t : Tri x y z)
    (p : P.IsPerf) (q : Q.IsPerf) (p' : P'.IsPerf) (q' : Q'.IsPerf)
    (ea : ⌊a⌋ₐ = φ) (eb : ⌊b⌋ₐ = φ) (ec : ⌊c⌋ₐ = φ)
    (ca : Cart a) (cb : Cart b) (cc : Cart c)
    (xx : x ≫ₐ b = a ≫ₐ x') (yy : y ≫ₐ c = b ≫ₐ y') (zz : z ≫ₐ sh a = c ≫ₐ z')
    (u : ⌊x'⌋ₐ = 𝟙 _) (v : ⌊y'⌋ₐ = 𝟙 _) (w : ⌊z'⌋ₐ = 𝟙 _) :
    Tri x' y' z' := by
  refine ⟨u, v, w, ?_⟩
  rintro f' g' h' rfl rfl rfl
  obtain ⟨f, rfl⟩ := exists_vhit x t.bx
  obtain ⟨g, rfl⟩ := exists_vhit y t.by_
  obtain ⟨h, rfl⟩ := exists_vhit z t.bz
  obtain ⟨a, rfl⟩ := exists_hit a ea
  obtain ⟨b, rfl⟩ := exists_hit b eb
  obtain ⟨c, rfl⟩ := exists_hit c ec
  rw [sh_hit] at zz
  rw [hit_cart] at ca cb cc
  have l : Ladder f g h f' g' h' a b c :=
    ⟨(hit_square φ).mp xx, (hit_square φ).mp yy, (hit_square φ).mp zz⟩
  exact l.transfer (t.witness rfl rfl rfl) ca cb cc p q p' q'

lemma Tri.compare (t : Tri (vhit f) y z) :
    ∃ e, ⌊e⌋ₐ = 𝟙 _ ∧ Cart e ∧ cin f ≫ₐ e = y ∧ e ≫ₐ z = cout f := by
  obtain ⟨_, rfl⟩ := exists_vhit y t.by_
  obtain ⟨_, rfl⟩ := exists_vhit z t.bz
  obtain ⟨e, c, m, n⟩ := t.witness rfl rfl rfl
  exact ⟨vhit e, rfl, (vhit_cart _).mpr c,
    (vhit_comp ..).trans (vhit_eq.mpr m), (vhit_comp ..).trans (vhit_eq.mpr n)⟩

lemma tri_compare (p : P.IsPerf) (q : Q.IsPerf)
    (v : ⌊y⌋ₐ = 𝟙 _) (w : ⌊z⌋ₐ = 𝟙 _)
    {e : ArrK (cone f) R} (m : ⌊e⌋ₐ = 𝟙 _) (c : Cart e)
    (i : cin f ≫ₐ e = y) (j : e ≫ₐ z = cout f) :
    Tri (vhit f) y z := by
  obtain ⟨_, rfl⟩ := exists_vhit y v
  obtain ⟨_, rfl⟩ := exists_vhit z w
  obtain ⟨e, rfl⟩ := exists_vhit e m
  rw [cin, vhit_comp] at i
  rw [vhit_comp] at j
  exact tri_hit p q ⟨e, (vhit_cart _).mp c, vhit_eq.mp i, vhit_eq.mp j⟩

lemma Tri.auto_cart (t : Tri (vhit f) y z)
    (p : P.IsPerf) (q : Q.IsPerf) (r : R.IsPerf)
    {e : ArrK (cone f) R} (m : ⌊e⌋ₐ = 𝟙 _)
    (i : cin f ≫ₐ e = y) (j : e ≫ₐ z = cout f) :
    Cart e := by
  obtain ⟨g, rfl⟩ := exists_vhit y t.by_
  obtain ⟨h, rfl⟩ := exists_vhit z t.bz
  obtain ⟨e, rfl⟩ := exists_vhit e m
  rw [cin, vhit_comp] at i
  rw [vhit_comp] at j
  have l : Ladder f (inCone f) (outCone f) f g h P.id Q.id e :=
    ⟨Rel.refl _, vhit_eq.mp i, vhit_eq.mp j.symm⟩
  have qi := l.qi_c (les_cone _) (t.witness rfl rfl rfl).les (isEqv_id _).qi (isEqv_id _).qi
  exact (vhit_cart _).mpr (qi.eqv (perf_cone _ p q).projective r.projective)

lemma carry_cone (p : P.IsPerf) (q : Q.IsPerf) (p' : P'.IsPerf) (q' : Q'.IsPerf)
    (ea : ⌊a⌋ₐ = φ) (eb : ⌊b⌋ₐ = φ) (ca : Cart a) (cb : Cart b)
    {f' : Hom P' Q'} (h : vhit f ≫ₐ b = a ≫ₐ vhit f') :
    ∃ e, ⌊e⌋ₐ = φ ∧ Cart e ∧ cin f ≫ₐ e = b ≫ₐ cin f' ∧
      cout f ≫ₐ sh a = e ≫ₐ cout f' := by
  obtain ⟨_, rfl⟩ := exists_hit a ea
  obtain ⟨_, rfl⟩ := exists_hit b eb
  obtain ⟨e, l, c⟩ := ladder_cone_cart ((hit_square φ).mp h)
    ((hit_cart ..).mp ca) ((hit_cart ..).mp cb) p q p' q'
  rw [sh_hit]
  exact ⟨hit φ e, rfl, (hit_cart ..).mpr c, (hit_square φ).mpr l.mid, (hit_square φ).mpr l.last⟩

end Net.K
end OAI.NumberTheory.Langlands.AG
