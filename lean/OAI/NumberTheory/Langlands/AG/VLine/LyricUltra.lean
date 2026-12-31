module

public import OAI.NumberTheory.Langlands.AG.Eval
public import OAI.NumberTheory.Langlands.NSAVClosed
import OAI.NumberTheory.Langlands.AG.VLine.LyricRatio

/-! # Heights across an ultrapower -/

@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.VLine

variable {k : Type} [CommRing k] {X : Space k} {G : GD X} {t : Parameter G}

open Filter

variable {I : Type} (U : UFrame I) (V : ValEnv k)

abbrev boxU (A : CommAlgCat.{0} k) : CommAlgCat.{0} k :=
  letI := U.externalAlg k A
  CommAlgCat.of k (U.H A)

def lyricGeneric : boxU U V.R ⟶ boxU U V.K :=
  letI := U.externalAlg k V.R
  letI := U.externalAlg k V.K
  CommAlgCat.ofHom { U.mapHom V.ι.hom.toRingHom with
    commutes' x := congrArg U.std (V.ι.hom.commutes x) }

def LyricRep (x : I → X V.R) (y : X (boxU U V.R)) : Prop :=
  ∃ (A : CommAlgCat.{0} k) (p : X A)
    (f : I → (A ⟶ V.R)) (g : A ⟶ boxU U V.R),
    (∀ a, g a = U.cls fun i => f i a) ∧
    X.map g p = y ∧ ∀ᶠ i in U.f, X.map (f i) p = x i

private theorem un (a : I → V.R) (h : IsUnit (U.cls a)) :
    ∀ᶠ i in U.f, IsUnit (a i) := by
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨b,rfl⟩ := U.cls_surjective b
  have : ∀ᶠ i in U.f, a i * b i = 1 := by rw [← U.cls_eq]; exact hb
  exact this.mono fun _ h => isUnit_iff_exists_inv.mpr ⟨_,h⟩

theorem lyric_val {a b c : V.K} {u} (hb : IsUnit b) (hc : IsUnit c)
    (hu : IsUnit u) (h : a * b = V.ι u * c) : V.val a = V.val c - V.val b := by
  have h' : V.ι u ≠ 0 := (hu.map V.ι.hom).ne_zero
  have ha := left_ne_zero_of_mul (h ▸ mul_ne_zero h' hc.ne_zero : a * b ≠ 0)
  rw [eq_sub_iff_add_eq, ← V.val_mul ha hb.ne_zero, h, V.val_mul h' hc.ne_zero,
    V.val_isUnit hu, zero_add]

theorem lyric_height (L : VLine t) {x : I → X V.R} {y} (h : LyricRep U V x y)
    {z} (hz : X.map (lyricGeneric U V) y = z) (e : L.line.val.Frame y) (ht)
    {a : I → V.K}
    (ha : U.cls a = (e.map (lyricGeneric U V) hz).coeff (L.frame z ht).vec) :
    ∀ᶠ i in U.f, ∀ hx, V.val (a i) = height V (x i) hx L := by
  obtain ⟨A,p,f,g,hg,hy,hx⟩ := h
  let J := Ideal.comap g.hom (IsLocalRing.maximalIdeal _)
  obtain ⟨d,hd,b,c,ratio⟩ := L.lyric_ratio p J (Ideal.IsPrime.ne_top inferInstance)
  have ud : IsUnit (g d) := IsLocalRing.notMem_maximalIdeal.mp hd
  obtain ⟨-, -, v, uv, eq⟩ := ratio g ud hy _ hz e ht
  rw [hg] at ud
  obtain ⟨v,rfl⟩ := U.cls_surjective v
  have ev : ∀ᶠ i in U.f, a i * V.ι (f i b) = V.ι (v i) * V.ι (f i c) := by
    rw [← U.cls_eq]
    rw [← ha,hg,hg] at eq
    exact eq
  filter_upwards [hx, un U V _ ud, un U V _ uv, ev] with i hx ud uv eq
  intro tval
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L.line.val (x i)
  obtain ⟨uc,ub,w,uw,h⟩ := ratio (f i) ud hx V.ι rfl e (t.unit V rfl tval)
  rw [L.height_eq V _ e rfl, lyric_val V ub uc uw h, lyric_val V ub uc uv eq]

end OAI.NumberTheory.Langlands.AG.VLine
