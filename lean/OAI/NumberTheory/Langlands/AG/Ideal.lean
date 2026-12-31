module

public import OAI.NumberTheory.Langlands.AG.RowsAPI
public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.StampOps
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Ideal valuation heights
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

section

variable {k : Type} [CommRing k]

namespace ValEnv

variable (A : ValEnv k)

/-- Order of an ideal; intended for nonzero ideals. -/
def vIdeal (I : Ideal A.R) : ℝ :=
  sInf {z | ∃ x ∈ I, x ≠ 0 ∧ A.val (A.ι x) = z}

lemma val_le_of_dvd {x y : A.R} (e : x ∣ y) (hy : y ≠ 0) :
    A.val (A.ι x) ≤ A.val (A.ι y) := by
  obtain ⟨a, rfl⟩ := e
  replace hy := A.ι_eq_zero.not.mpr hy
  rw [A.ι_mul] at *
  obtain ⟨hx, ha⟩ := mul_ne_zero_iff.mp hy
  rw [A.val_mul hx ha]
  exact le_add_of_nonneg_right (A.val_nonneg ha)

lemma vIdeal_span {x : A.R} (hx : x ≠ 0) :
    A.vIdeal (Ideal.span {x}) = A.val (A.ι x) := by
  refine IsLeast.csInf_eq ⟨⟨x, Ideal.subset_span rfl, hx, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, hn, rfl⟩
  exact A.val_le_of_dvd (Ideal.mem_span_singleton.mp hy) hn

lemma vIdeal_top : A.vIdeal ⊤ = 0 := by
  have e := A.vIdeal_span one_ne_zero
  rw [Ideal.span_singleton_one, A.val_isUnit isUnit_one] at e
  exact e

lemma vIdeal_le {I : Ideal A.R} {x} (h : x ∈ I) (hx : x ≠ 0) :
    A.vIdeal I ≤ A.val (A.ι x) := by
  refine csInf_le ⟨0, ?_⟩ ⟨x, h, hx, rfl⟩
  rintro _ ⟨y, -, hy, rfl⟩
  exact A.val_nonneg (A.ι_eq_zero.not.mpr hy)

lemma exists_gen {I : Ideal A.R} (fg : I.FG) (hn : I ≠ ⊥) :
    ∃ x, x ≠ 0 ∧ I = Ideal.span {x} := by
  obtain ⟨x, rfl : I = Ideal.span {x}⟩ := (IsBezout.isPrincipal_of_FG I fg).1
  exact ⟨x, Ideal.span_singleton_eq_bot.not.mp hn, rfl⟩

lemma vIdeal_eq_zero {I : Ideal A.R} (fg : I.FG) (hn : I ≠ ⊥) :
    A.vIdeal I = 0 ↔ I = ⊤ := by
  obtain ⟨x, hx, rfl⟩ := A.exists_gen fg hn
  rw [A.vIdeal_span hx, Ideal.span_singleton_eq_top]
  exact A.val_eq_zero_iff (A.ι_eq_zero.not.mpr hx)

lemma vIdeal_nonneg (I : Ideal A.R) : 0 ≤ A.vIdeal I := by
  by_cases hn : I = ⊥
  · subst I
    simp [vIdeal]
  obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine le_csInf ⟨_, x, hx, hx', rfl⟩ ?_
  rintro _ ⟨y, -, hy, rfl⟩
  exact A.val_nonneg (A.ι_eq_zero.not.mpr hy)

lemma Ext.vIdeal {A B : ValEnv k} (e : A.Ext B)
    {I : Ideal A.R} (fg : I.FG) (hn : I ≠ ⊥) :
    A.vIdeal I = B.vIdeal (I.map e.r.hom) := by
  obtain ⟨x, hx, rfl⟩ := A.exists_gen fg hn
  rw [A.vIdeal_span hx, Ideal.map_span, Set.image_singleton]
  have hx' := A.ι_eq_zero.not.mpr hx
  have he : e.r x ≠ 0 := by
    rw [Ne, ← B.ι_eq_zero, e.comm]
    exact (map_ne_zero e.j.hom).mpr hx'
  rw [B.vIdeal_span (x := e.r.hom x) he]
  change _ = B.val (B.ι (e.r x))
  rw [e.comm, e.val hx']

end ValEnv

variable {X Y : Space k} {G : GD X} {H : GD Y} {t : Parameter G} {u : Parameter H}

lemma Parameter.point_zeroSet (t : Parameter G) {R} (x : X R) (p) :
    point x p ∈ t.sec.zeroSet ↔ t.val x ∈ p.asIdeal := by
  rw [← point_toResidue]
  refine (t.sec.zeroSet_field _).trans ?_
  change (t.val _ : residueAlg p) = 0 ↔ _
  rw [← t.map]
  exact show t.val x ∈ (primeMap (toResidue p) ⊥).asIdeal ↔ _ from
    by rw [primeMap_toResidue]

namespace VHeight

def ofIdeal (t : Parameter G) (I : QIdeal X) : VHeight t :=
  fun A x => A.vIdeal (I.val x.1)

variable {I : QIdeal X}

lemma ofIdeal_ne (h : I.vanishing ⊆ t.sec.zeroSet)
    (A : ValEnv k) (x : X A.R) (hx : t.val x ≠ 0) : I.val x ≠ ⊥ :=
  fun e => hx ((t.point_zeroSet x ⊥).mp (h ((I.mem_vanishing x ⊥).mpr (by rw [e]; exact bot_le))))

lemma ofIdeal_regular (fg : I.FG) (h : I.vanishing ⊆ t.sec.zeroSet) :
    (ofIdeal t I).Regular where
  ext {A B} e x hx _ := by
    show _ = B.vIdeal (I.val (X.map e.r x))
    rw [I.naturality]
    exact e.vIdeal (fg x) (ofIdeal_ne h A x hx)
  unit {A} x _ hx := by
    show A.vIdeal (I.val x) = 0
    have : I.val x = ⊤ := by
      rw [I.val_eq_top]
      intro p hm
      have hv := (t.point_zeroSet x p).mp (h hm)
      exact p.isPrime.1 (p.asIdeal.eq_top_of_isUnit_mem hv hx)
    rw [this, A.vIdeal_top]

lemma ofIdeal_nonneg : 0 ≤ ofIdeal t I :=
  fun A _ => A.vIdeal_nonneg _

lemma ofIdeal_pull {f : Y ⟶ X} (a : u.Away t f) (I : QIdeal X) :
    ofIdeal u (I.pull f) = pull a (ofIdeal t I) := rfl

lemma ofIdeal_zero_iff (fg : I.FG) (h : I.vanishing ⊆ t.sec.zeroSet)
    (A : ValEnv k) (x : X A.R) (hx) :
    ofIdeal t I A ⟨x, hx⟩ = 0 ↔ point x (IsLocalRing.closedPoint A.R) ∈ I.good := by
  rw [I.mem_good]
  refine (A.vIdeal_eq_zero (fg x) (ofIdeal_ne h A x hx)).trans ?_
  constructor
  · intro e
    rw [e, top_le_iff]
    exact Ideal.IsPrime.ne_top inferInstance
  · contrapose!
    exact fun e => IsLocalRing.le_maximalIdeal e

lemma ofIdeal_stamp {L : VLine t} {s : L.Sec} (hs : L.Extends s) :
    ofIdeal t (QIdeal.Stamp.ofSec L.line.val s).ideal = ofDiv t L.div := by
  funext A ⟨x, hx⟩
  obtain ⟨b⟩ := QC.Line.Frame.nonempty L.line.val x
  show A.vIdeal (QIdeal.Stamp.ofSec L.line.val s |>.ideal |>.val x) = VLine.height A x hx L
  rw [QIdeal.Stamp.val_ofSec _ _ b]
  exact (A.vIdeal_span (A.ι_eq_zero.not.mp (hs.coeff_ne A hx b))).trans (hs.height A hx b).symm

lemma ofIdeal_ofSec_sec (D : QIdeal.Stamp X) :
    ofIdeal t (QIdeal.Stamp.ofSec D.L.dual D.sec).ideal = ofIdeal t D.ideal := by
  funext A ⟨x, hx⟩
  apply congrArg A.vIdeal
  obtain ⟨b⟩ := QC.Line.Frame.nonempty D.L x
  rw [QIdeal.Stamp.val_ofSec _ _ b.dual, D.val_frame b, D.coeff_sec]

end VHeight
end

variable (k : Type) [Field k]

/-- At a root point a generically nonzero section has a rational order
of vanishing relative to the parameter, independent of choice of
valuation there. -/
class RootSecAPI : Prop where
  sec_unique {X : Space k} {G : GD X} {t : Parameter G} {x : X.Pt} (hr : t.RootPoint x)
    (hx : Charted X) (hn : NormalP X) (hd : Dense t.sec.zeroSetᶜ)
    (L : QC.Line X) (s : L.sheaf.Sec) (hs : Dense s.zeroSetᶜ) :
    ∃ r : ℚ, ∀ (a : t.Touch), a.center = x → ∀ e : L.Frame a.x,
      e.coeff (s.eval a.x) ≠ 0 ∧ a.A.val (a.A.ι (e.coeff (s.eval a.x))) = r

alias Parameter.RootPoint.sec_unique := RootSecAPI.sec_unique

/-- Rank-one witnesses through the special fibre. -/
class TouchAPI : Prop where
  touch_at {X : Space k} {G : GD X} {t : Parameter G}
    (hx : Charted X) (hd : Dense t.sec.zeroSetᶜ)
    {x : X.Pt} (h : x ∈ t.sec.zeroSet) :
    ∃ a : t.Touch, a.center = x

alias Parameter.touch_at := TouchAPI.touch_at

open VHeight in
class HeightIdealAPI : Prop where
  ofIdeal_verdant {X : Space k} {G : GD X} {t : Parameter G} {I : QIdeal X}
    (hx : Charted X) (fg : I.FG) (h : I.vanishing ⊆ t.sec.zeroSet) :
    (ofIdeal t I).Verdant
  ofIdeal_represented_iff {X : Space k} {G : GD X} {t : Parameter G} {I : QIdeal X}
    (hx : Charted X) (hn : NormalP X) (hd : Dense t.sec.zeroSetᶜ)
    (fg : I.FG) (h : I.vanishing ⊆ t.sec.zeroSet) :
    (ofIdeal t I).Represented ↔ ∃ D : QIdeal.Stamp X, D.ideal = I

alias VHeight.ofIdeal_verdant := HeightIdealAPI.ofIdeal_verdant
alias VHeight.ofIdeal_represented_iff := HeightIdealAPI.ofIdeal_represented_iff

end OAI.NumberTheory.Langlands.AG
