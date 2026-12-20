module
public import OAI.NumberTheory.BSD.C12.Amp.Witness
public import OAI.NumberTheory.BSD.AG.Grade.API
public import OAI.NumberTheory.BSD.AG.Pos.Setup
import OAI.NumberTheory.BSD.AG.Pos.Generated
import OAI.NumberTheory.BSD.AG.Stage.SubBasic

/-!
# Diagonal twists

Suppose maps p q to a divided stage are diagonally paired for a
line degree: their coordinate differences have theta degree zero.
Then the difference between pullbacks of a width line has budget
zero (so translation by it preserves residual).

Indeed coordinate-null implies nullity for every marked row:
the difference map induces a degree vanishing on the ample system,
hence everywhere. We conclude by divisibility and the scaled
secant argument.

See also `Witness` for the quantitative (and nondivided) setting.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG

open Amp
open RankCircuits.EC (Geo)

namespace Line.IsDegree

variable {X Y : Space} {d : Line X → ℝ} (h : IsDegree d)
include h

theorem pull (f : Hom X Y) : IsDegree (fun L => d (L.pull f)) where
  add L M := by rw [add_pull, h.add]
  iso e := h.iso (e.pull f)
  nonneg hg := h.nonneg (hg.pull f)

/-- If zero on a good system, then identically zero. -/
theorem vanishes {P : Type} {S : Setup X P}
    (hS : S.Good) (h0 : ∀ p, d (S.d p) = 0) (M : Line X) :
    d M = 0 := by
  let L : List P → Line X := fun l => (l.map S.d).sum
  have hs : S.Stable L := {
    nonempty := ⟨[]⟩
    add l p := ⟨p::l, by change Nonempty (Iso _ (S.d p + L l)); rw [add_comm]; exact ⟨.refl _⟩⟩ }
  have hL (l) : d (L l) = 0 := by
    induction l with
    | nil => exact h.zero
    | cons p l ih =>
      change d (S.d p + L l) = 0
      rw [h.add, h0, ih, add_zero]
  have hle (N : Line X) : d N ≤ 0 := by
    obtain ⟨l,n,f,hf⟩ := (hS L hs).embed N.vb
    have := h.nonneg (Generated.sub_of_inj hf)
    rw [h.sub, hL] at this
    exact sub_nonneg.mp this
  exact le_antisymm (hle M) (neg_nonpos.mp (h.neg M ▸ hle (-M)))

end Line.IsDegree

variable {E : Geo} {A : Type} [CommRing A] {J : Scope} {X : Space}

theorem DT.divisible (f : Hom X (DT E)) (m : ℤ) (hm : m ≠ 0) :
    ∃ g : Hom X (DT E), m • g = f := by
  let e : ℚ →+ ℚ :=
    ⟨⟨fun q => q / m, zero_div _⟩, fun _ _ => add_div ..⟩
  let g : Hom X (DT E) := {
    app x := (show ℚ →+ _ from f x).comp e
    plot hx q := f.plot hx (e q) }
  refine ⟨g, Hom.ext _ _ fun x => AddMonoidHom.ext fun q => ?_⟩
  let t : ℚ →+ _ := f x
  change ((m • t.comp e) : ℚ →+ _) q = t q
  rw [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, ← map_zsmul]
  congr 1
  exact mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hm)

theorem power.divisible (hJ : AllDiv J) (f : Hom X (power E true J))
    (m : ℤ) (hm : m ≠ 0) :
    ∃ g : Hom X (power E true J), m • g = f := by
  have h (E : Geo) (d : Bool) (hd : d = true) (f : Hom X (cell E d)) :
      ∃ g, m • g = f := by
    subst d; exact DT.divisible f m hm
  choose g hg using fun i : ↥J =>
    h (i.val.color.geo E) (mode true i.val) (hJ i.property)
      ((Hom.proj _ i).comp f)
  refine ⟨Hom.pi g, Hom.ext _ _ fun x => ?_⟩
  rw [Hom.zsmul_apply]
  funext i
  change m • g i x = _
  rw [← Hom.zsmul_apply, hg]; rfl

namespace Line.IsDegree

open stage Curve

variable (u : A)

private theorem row_div (hJ : AllDiv J) (f : Hom X (stage E A true J))
    (c : Color) (v : MarkRow) (m : ℤ) (hm : 0 < m) :
    ∃ z, m • z = (stage.row E u true J c v).comp f := by
  obtain ⟨g,hg⟩ := power.divisible hJ ((stage.snd E A true J).comp f) m hm.ne'
  refine ⟨(stage.row E u true J c v).comp (((stage.base E A true J).comp f).pair g),
    Hom.ext _ _ fun x => ?_⟩
  rw [Hom.zsmul_apply]
  change m • rowAt E u true J c v (f x).1 (g x) = _
  rw [← map_zsmul, ← Hom.zsmul_apply, hg]; rfl

variable {d r : Line X → ℝ} (h : IsDegree d)
  (hb : ∀ L : Line X, L.Generated → Budget r L (d L))
  [Smooth E A] [SetupAPI] [CubeAPI] [GradeAPI]
  {p q : Hom X (stage E A true J)}

include h hb in
theorem diagonal_budget (hJ : AllDiv J)
    (hbase : (stage.base E A true J).comp p = (stage.base E A true J).comp q)
    (hnull : ∀ i ∈ J, d ((θ (i.color.geo E)).pull
      ((stage.coord E A true J i).comp p - (stage.coord E A true J i).comp q)) = 0)
    (W : Width) :
    Budget r ((line E u true J W).pull p - (line E u true J W).pull q) 0 := by
  let f : Hom X (stage E A true J) :=
    ((stage.base E A true J).comp p).pair
      ((stage.snd E A true J).comp p - (stage.snd E A true J).comp q)
  have van (L) : d (Line.pull L f) = 0 := by
    apply (h.pull f).vanishes (setup_good E A true J)
    rintro ⟨i,hi⟩
    have e : (stage.coord E A true J i).comp f =
        (stage.coord E A true J i).comp p - (stage.coord E A true J i).comp q :=
      Hom.ext _ _ fun x => map_sub (power.coordQAddHom E true J i 1) (p x).2 (q x).2
    rw [setup_d, nsmul_pull, ← Line.pull_comp, e, h.nsmul, hnull i hi, smul_zero]
  refine line_induction E u true J W (fun L => Budget r (L.pull p - L.pull q) 0)
      ?_ ?_ ?_ ?_
  · rw [zero_pull, zero_pull, sub_zero]; exact .zero
  · intro L M hL hM
    rw [add_pull, add_pull, add_sub_add_comm]
    simpa only [add_zero] using hL.add hM
  · intro L hL
    rw [neg_pull, neg_pull, neg_sub_neg, ← neg_sub]
    exact hL.neg
  · intro c v _
    have e : (stage.row E u true J c v).comp f =
        (stage.row E u true J c v).comp p - (stage.row E u true J c v).comp q := by
      refine Hom.ext _ _ fun {R} x => ?_
      have hp : (p x).1 = (q x).1 :=
        congrArg (fun g => Hom.app g x) hbase
      let t := rowAt (R := R) E u true J c v
      change t (p x).1 ((p x).2 - (q x).2) =
        t (p x).1 (p x).2 - t (q x).1 (q x).2
      rw [hp, map_sub]
    rw [← Line.pull_comp, ← Line.pull_comp]
    refine h.zero_budget hb _ _ ?_ (row_div u hJ q c v)
    rw [← e, Line.pull_comp, van]

end BSD.AG.Line.IsDegree

/-! ### Diagonal semistability via partnering -/

namespace BSD.BLex.Exact

open AG Amp stage Curve AC
open RankCircuits.EC (Geo)

variable {S : LexChart} {A : AC} {F : BLex S A}
  {E : Geo} {K : Type} [CommRing K] {J : Scope}
  [Smooth E K] [SetupAPI] [CubeAPI] [GradeAPI]
  {p q : AG.Hom S.X (stage E K true J)}
  (h : F.Exact) (hX : S.X.HasLines)
  (hJ : AllDiv J)
  (hbase : (stage.base E K true J).comp p = (stage.base E K true J).comp q)
  (hnull : ∀ i ∈ J, F.delta ((θ (i.color.geo E)).pull
    ((stage.coord E K true J i).comp p - (stage.coord E K true J i).comp q)) = 0)

include h hX hJ hbase hnull

theorem diagonal_residual (u : K) (W : Width) :
    (F.sec ((line E u true J W).pull p - (line E u true J W).pull q)).residual =
      F.base.residual := by
  simpa only [zero_add] using ((h.isDegree hX).diagonal_budget u
    (h.residual_budget hX) hJ hbase hnull W).vanishes 0

/-- The left factor is semistable if base of the paired family is
semistable and the two pullbacks are diagonal. Semistability here is
expressed by vanishing of the slope-call residual; convert using
`Bundle.residual_eq_zero_iff`. -/
theorem diagonal_partner [A.Tensor]
    (h0 : F.base.residual = 0)
    {u : K} {W : Width} {B C : A.Bundle}
    (e : F.sec ((line E u true J W).pull p - (line E u true J W).pull q) ≅ᵦ B ⊗ᵦ C)
    (hc : 0 < C.rank) :
    B.residual = 0 := by
  have hle := B.rank_mul_residual_le_tens C
  rw [← e.residual_eq, h.diagonal_residual hX hJ hbase hnull, h0] at hle
  exact le_antisymm (nonpos_of_mul_nonpos_right hle hc) B.residual_nonneg

end BSD.BLex.Exact
