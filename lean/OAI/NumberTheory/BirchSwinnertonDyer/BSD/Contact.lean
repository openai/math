module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.StrokeInk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.StrokeCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Fog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Bulb
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ESESBand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Vertical


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD

open P4 P4.Shore Log Depth

namespace Log.Proj.Hom

variable {R : P2.Realization} {U V W : Raw R.A}

/-- Fog reading of a rational arrow, defeq raw extension followed
by `cabin`. Explicit signatures for integral objects. -/
@[expose, instance_reducible] def mist (f : U.rational ⟶ V.rational) :
    (fog R).obj ((heart R).obj U) ⟶ (fog R).obj ((heart R).obj V) :=
  (cabin R).map f.viaΛ

lemma potent_mist (f : U.rational ⟶ V.rational) : (mist f).Potent :=
  f.potent_viaΛ .H

lemma mist_comp (f : U.rational ⟶ V.rational) (g : V.rational ⟶ W.rational) :
    mist (f ≫ g) = mist f ≫ mist g :=
  (Raw.baseChange R.W.aqΛ ⋙ cabin R).map_comp _ _

lemma mist_rational (f : U ⟶ V) :
    mist f.rational = (fog R).map ((heart R).map f) :=
  rfl

end Log.Proj.Hom

namespace P4

open P3.Raw

/-- Standard source of horizontal markings in fog. -/
abbrev Context.taper (C : Context) : Fog C.R :=
  (fog C.R).obj (Sheet.base C).candle

namespace Marking

open Log.Proj.Hom

variable {C : Context} {X : Ribbon} {Y : Primary}
variable (B : Marking Y) (D : Sheet C) (hx : X.Valid C)

/-- A choice of contact at one ribbon. -/
structure Contact where
  y : (fog C.R).obj D.candle ⟶ (fog C.R).obj ((hx.shore B.E).Γ 0 0)
  b : (fog C.R).obj D.candle ⟶ (fog C.R).obj (hx.shore Y).B
  y_pi :
    y ≫ (fog C.R).map ((hx.fits_coeff B.π).pays_zero 0 0).sectionMap =
      (fog C.R).map (D.whiteΓ hx 0)
  b_i :
    b ≫ (fog C.R).map (hx.coeff B.ι).carry.betti =
      (y ≫ (fog C.R).map ((hx.shore B.E).β 0 0)) - (fog C.R).map (B.inkB D hx)
  y_potent : y.Potent
  b_potent : b.Potent

variable {B D hx} in
/-- Matches the marking through a specified depth. -/
@[expose] def Contact.Matches (t : B.Contact D hx) (p : Nat.Primes) (l : ℝ) : Prop :=
  ∀ k ≤ l,
    t.y ≫ (fog C.R).map ((hx.shore B.E).residue 0 0 p (k := 0) k (by simp)) =
      mist (U := D.lamp) (V := ((hx.shore B.E).floorBand 0 p).B 0 k)
        ((B.stroke D X 0 (.finite p)).app (B.stroke_depth D hx 0 _) k)

open Wide

private def glassSplitting : Splitting (glassCoeff B.ι) (glassCoeff B.π) where
  r := ⟨⟨B.r, B.E.obj.kTrivial_template.isEquivariant Y.obj.kTrivial_template B.conj_r⟩⟩
  s := ⟨⟨B.s, Primary.unit.obj.kTrivial_template.isEquivariant B.E.obj.kTrivial_template
    (B.conj_s.trans (Matrix.mul_one _).symm)⟩⟩
  zero := InducedCategory.hom_ext (Coeff.hom_ext B.splitting.zero)
  i_r := InducedCategory.hom_ext (Coeff.hom_ext B.splitting.ri)
  s_p := InducedCategory.hom_ext (Coeff.hom_ext B.splitting.ps)
  total := InducedCategory.hom_ext (Coeff.hom_ext B.splitting.id)

/-- The Betti splitting, from the conjugation-equivariant splitting. -/
def bettiSplitting : Splitting (hx.coeff B.ι).carry.betti (hx.coeff B.π).carry.betti := by
  rw [hx.carry_coeff_betti, hx.carry_coeff_betti]
  exact B.glassSplitting.map
    (hx.anchorage ⋙ Calm.atSea C.R 0 ⋙ Atlantic.localFunctor Shore.arch)

private lemma potent {R : P2.Realization} {U V : L R} (f : U ⟶ V) :
    ((fog R).map f).Potent :=
  potent_forget
    ((RCat.up R.W.tameA (Regime.L_le _) ⋙ R.W.extendRCat .H ⋙ ICat.strong _ _).map f)

private lemma exists_deep (S : Finset Nat.Primes) (l : Nat.Primes → ℝ) (d : ℝ) :
    ∃ a b : Caps, d ≤ deg a ∧ a ≤ b ∧ 0 ≤ b ∧ Below b 0 ∧
      ∀ p ∈ S, l p ≤ -a (.finite p) := by
  classical
  let f : Place ℚ → ℝ
    | .infinite _ => 0
    | .finite p => if (p : Nat.Primes) ∈ S then min 0 (-l p) else 0
  let c : Caps := Finsupp.onFinset (S.image Place.finite) f (by
    rintro (_|_) h
    · rename_i p
      apply Finset.mem_image_of_mem
      by_contra hp
      exact h (ite_eq_right hp)
    · exact (h rfl).elim)
  have hc (p : Nat.Primes) :
      c (.finite p) = if p ∈ S then min 0 (-l p) else 0 := by simp [c,f]
  have hc' : c ≤ 0 := by
    rintro (p|_)
    · rw [hc]
      split
      · exact min_le_left _ _
      · exact le_rfl
    · simp [c,f]
  let m := max (d - deg c + c arch) 0
  refine ⟨c.update arch m, (0 : Caps).update arch m, ?_, update_le_update hc' _ le_rfl,
    (Bump.update (le_max_right _ _)).le, ?_, ?_⟩
  · rw [deg_update, ← sub_le_iff_le_add', le_sub_iff_add_le]
    exact le_max_left _ _
  · intro p; rw [update_of_ne _ _ (finite_ne_arch p)]
  · intro p hp
    rw [update_of_ne _ _ (finite_ne_arch p), hc, ite_eq_left hp]
    simpa only [neg_neg] using neg_le_neg (min_le_right 0 (-l p))

section
open Limits

variable {A : Type*} [Category* A] [Preadditive A]
  {K M N : Wide (Place ℚ) A} {f : K ⟶ M} {g : M ⟶ N}
variable {A' : Type*} [Category* A'] [Preadditive A']
  (F : A ⥤ A') [F.Additive]

private lemma band_lift [HasFiniteBiproducts A]
    (m : K.Frame) (S : Finset Nat.Primes)
    {a b : Caps} (ha : K.High a) (hab : a ≤ b) (lo : 0 ≤ b) (hi : Below b 0) :
    ∃ h : (⨁ fun p : S => (K.band (.finite p)).B 0 (-a (.finite p))) ⟶ K.E b,
      ∀ p : S, h ≫ K.read (.finite p) (-a (.finite p)) (ha.mono hab)
          (neg_nonneg.mpr (hi p)) =
        biproduct.π _ p := by
  classical
  let c (p : S) := a.update (.finite p) 0
  have bump (p : S) : Bump (.finite p) a (c p) :=
    .update ((hab _).trans (hi p))
  have here (p : S) : 0 = -c p (.finite p) := by simp [c]
  have le (p : S) : c p ≤ b := by
    intro v
    by_cases hv : v = .finite p
    · subst v; simpa [c] using lo (.finite p)
    rw [← (bump p).away hv]; exact hab _
  refine ⟨biproduct.desc (fun p => (m.bump' ha (bump p) (here p) rfl).s ≫
    K.inc (ha.mono (bump p).le) (le p)), fun p => ?_⟩
  refine biproduct.hom_ext' _ _ (fun q => ?_)
  rw [biproduct.ι_desc_assoc, Category.assoc, K.inc_read]
  by_cases e : q = p
  · subst q
    rw [Splitting.s_p, biproduct.ι_π_self]
  · rw [biproduct.ι_π_ne _ e, K.short_read (v := .finite p), Limits.comp_zero]
    rw [← (bump q).away]
    exact fun he => e (Subtype.ext (Place.finite.inj he.symm))

private lemma exists_column {I : Type} [Fintype I] {U : I → A} [HasBiproduct U] {W : A'}
    (u : ∀ i, W ⟶ F.obj (U i)) :
    ∃ u' : W ⟶ F.obj (⨁ U), ∀ i, u' ≫ F.map (biproduct.π _ i) = u i := by
  classical
  refine ⟨∑ i, u i ≫ F.map (biproduct.ι _ i), fun i => ?_⟩
  rw [Preadditive.sum_comp, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Category.assoc, ← F.map_comp, biproduct.ι_π_self, F.map_id, Category.comp_id]
  · intro j _ h
    rw [Category.assoc, ← F.map_comp, biproduct.ι_π_ne _ h, F.map_zero, comp_zero]

-- the extension. x integral over the white column z. In bands through
-- the requested depths, solve for (x − stroke) = image of u'. Then h
-- lifts bands integrally, so x − (u' ≫ h) matches.
private lemma exists_raw [HasFiniteBiproducts A] {W : A} (e : ESES f g)
    (s : K.Frame) (m : M.Frame) (n : N.Frame)
    (hM : CanPush F M) (hN : CanPush F N)
    (z : N.Global W) (hz : z.Bound 0)
    (w : ∀ v, ((push F M hM).band v).Local (F.obj W))
    (hw : ∀ v, (w v).Depth 0)
    (proj : ∀ v, (w v).map ((g.push F hM hN).localMap v) = (z.push F hN).view v)
    (S : Finset Nat.Primes) (l : Nat.Primes → ℝ) :
    ∃ (b : Caps) (lo : 0 ≤ b) (hi : Below b 0)
      (h₁ : K.High b) (h₂ : M.High b) (h₃ : N.High b)
      (x : W ⟶ M.E b) (U : A) (u' : F.obj W ⟶ F.obj U)
      (h : U ⟶ K.E b),
    x ≫ g.onE h₂ h₃ (e.second.refl b) = z.app h₃ (hz.mono lo) ∧
    f.onE h₁ h₂ (e.first.refl b) ≫ g.onE h₂ h₃ (e.second.refl b) = 0 ∧
    ∀ p ∈ S, ∀ k ≤ l p,
      (F.map x - u' ≫ F.map (h ≫ f.onE h₁ h₂ (e.first.refl b))) ≫
        F.map (M.read (.finite p) (k := 0) k h₂ (neg_nonneg.mpr (hi p))) =
      (w (.finite p)).app (hw _) k := by
  obtain ⟨a,b,ha,hab,lo,hi,hl⟩ := exists_deep S l e.ceil
  have hb := ha.trans (deg_mono hab)
  have h₁ := e.x.trans hb
  have h₂ := e.y.trans hb
  have h₃ := e.z.trans hb
  let x := z.app h₃ (hz.mono lo) ≫ (e.split hb).s
  have hx : x ≫ g.onE h₂ h₃ (e.second.refl b) = z.app h₃ (hz.mono lo) := by
    rw [Category.assoc, Splitting.s_p, Category.comp_id]
  have band (v : Place ℚ) (k : ℝ) (hv : 0 ≤ -b v) :
      ∃ u : F.obj W ⟶ F.obj ((K.band v).B 0 k),
        u ≫ F.map ((f.localMap v).app ((e.first v).refl 0) ((e.first v).refl k)) =
        F.map x ≫ F.map (M.read v k h₂ hv) - (w v).app (hw v) k := by
    apply ((e.band s m n v 0 k).map F).ses.kernel
    rw [Preadditive.sub_comp, sub_eq_zero, Category.assoc, ← F.map_comp]
    rw [g.read_app' h₂ h₃ (e.second.refl b) v hv hv, ← F.map_comp, ← Category.assoc,
      hx, F.map_comp, ← Global.push_app F hN,
      ← Band.Hom.push_app F (hM.band v) (hN.band v), ← Band.Local.map_app]
    exact (Global.app_read' (x := z.push F hN) h₃ ((hz.mono lo).push F hN) v hv k).trans
      (Band.Local.congr_app (proj v).symm _ _)
  have hv (p : Nat.Primes) : 0 ≤ -b (.finite p) := neg_nonneg.mpr (hi p)
  choose u hu using fun p : S => band (.finite p) (-a (.finite p)) (hv p)
  obtain ⟨u',hu'⟩ := exists_column F u
  obtain ⟨h,hh⟩ := band_lift s S (e.x.trans ha) hab lo hi
  refine ⟨b, lo, hi, h₁, h₂, h₃, x, _, u', h, hx, (e.split hb).zero, ?_⟩
  suffices main : ∀ p : S, ∀ k ≤ -a (.finite p),
      (F.map x - u' ≫ F.map (h ≫ f.onE h₁ h₂ (e.first.refl b))) ≫
         F.map (M.read (.finite p) k h₂ (hv p)) =
      (w (.finite p)).app (hw _) k from
    fun p hp k hk => main ⟨p,hp⟩ k (hk.trans (hl p hp))
  intro p k hk
  rw [← M.read_tr _ h₂ (hv p) le_rfl hk, F.map_comp (M.read ..), ← Category.assoc,
    ← Band.Local.app_tr _ (hw _) le_rfl hk]
  refine (?_ =≫ _)
  rw [Preadditive.sub_comp, Category.assoc u', ← F.map_comp (h ≫ _),
    Category.assoc h, ← f.read_app' h₁ h₂ (e.first.refl b) _ (hv p) (hv p)
      ((e.first _).refl _) ((e.first _).refl _),
    ← Category.assoc h, hh, F.map_comp (biproduct.π _ _), ← Category.assoc u',
    hu', hu, sub_sub_cancel]

end

-- Integral Betti row at fixed contact. Both columns x, -h and both
-- Betti witnesses are over L; only the multiplexer u' can need a
-- denominator.
private lemma of_row
    {U : L C.R}
    (x : D.candle ⟶ (hx.shore B.E).Γ 0 0)
    (h : U ⟶ (hx.shore B.E).Γ 0 0)
    (u' : (fog C.R).obj D.candle ⟶ (fog C.R).obj U)
    (hu : u'.Potent)
    (first : x ≫ ((hx.fits_coeff B.π).pays_zero 0 0).sectionMap = D.whiteΓ hx 0)
    (second : h ≫ ((hx.fits_coeff B.π).pays_zero 0 0).sectionMap = 0) :
    ∃ t : B.Contact D hx, t.y = (fog C.R).map x - u' ≫ (fog C.R).map h := by
  let pay := (hx.fits_coeff B.π).pays_zero 0 0
  let β := (hx.shore B.E).β 0 0
  let exact := (B.bettiSplitting hx).ses
  obtain ⟨p₁, hp₁⟩ := exact.kernel (x ≫ β - B.inkB D hx) (by
    rw [Preadditive.sub_comp, sub_eq_zero, Category.assoc, ← pay.sectionMap_β,
      ← Category.assoc, first, B.inkB_pi D hx 0])
  obtain ⟨p₂, hp₂⟩ := exact.kernel (h ≫ β) (by
    rw [Category.assoc, ← pay.sectionMap_β, ← Category.assoc, second, Limits.zero_comp])
  refine ⟨⟨_, (fog C.R).map p₁ - u' ≫ (fog C.R).map p₂, ?_, ?_, ?_, ?_⟩, rfl⟩
  · rw [Preadditive.sub_comp, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, first,
      second, Functor.map_zero, Limits.comp_zero, sub_zero]
  · rw [Preadditive.sub_comp, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hp₁,
      hp₂, Functor.map_sub, Functor.map_comp, Functor.map_comp, Preadditive.sub_comp,
      Category.assoc]
    exact sub_right_comm ..
  · exact (potent _).sub (hu.comp (potent _))
  · exact (potent _).sub (hu.comp (potent _))

private lemma mist_sub {R : P2.Realization} {U V : Raw R.A} (f g : U.rational ⟶ V.rational) :
    mist (f - g) = mist f - mist g :=
  (Raw.baseChange R.W.aqΛ ⋙ cabin R).map_sub

private lemma mist_read {R : P2.Realization} {U V W Z : Raw R.A}
    (x : W ⟶ V) (u : W.rational ⟶ U.rational) (h : U ⟶ V) (r : V ⟶ Z)
    (z : W.rational ⟶ Z.rational) (e : (x.rational - u ≫ h.rational) ≫ r.rational = z) :
    ((fog R).map ((heart R).map x) - mist u ≫ (fog R).map ((heart R).map h)) ≫
      (fog R).map ((heart R).map r) = mist z := by
  rw [← e, mist_comp, mist_sub, mist_comp, mist_rational, mist_rational, mist_rational]

theorem exists_contact (base : X.base = D)
    (S : Finset Nat.Primes) (l : Nat.Primes → ℝ) :
    ∃ t : B.Contact D hx, ∀ p ∈ S, t.Matches p (l p) := by
  let e : ESES ((hx.coeff B.ι).app 0) ((hx.coeff B.π).app 0) :=
    Ribbon.primary_eses hx B.designated 0
  obtain ⟨b, lo, hi, h₁, h₂, h₃, x, U, u', h, first, zero, read⟩ := exists_raw C.Q e
    ((X.prim Y 0).frame C) ((X.prim B.E 0).frame C) ((X.prim .unit 0).frame C)
    ((X.prim B.E 0).canQ C) ((X.prim .unit 0).canQ C)
    (D.white X 0) (D.white_bound hx 0) (B.stroke D X 0)
    (B.stroke_depth D hx 0) (B.stroke_pi D hx base 0) S l
  let hE := h ≫ ((hx.coeff B.ι).app 0).onE h₁ h₂ (e.first.refl b)
  let emb := (hx.shore B.E).embed 0 0 h₂ hi
  let pay := (hx.fits_coeff B.π).pays_zero 0 0
  have comm := pay.embed_sectionMap ((hx.coeff B.π).rep 0) h₂ h₃ hi hi (e.second.refl b)
  obtain ⟨t, ht⟩ := B.of_row D hx ((heart C.R).map x ≫ emb) ((heart C.R).map hE ≫ emb)
    (mist u') (potent_mist u')
    (by rw [Category.assoc, comm, ← Category.assoc, ← Functor.map_comp, first,
      D.whiteΓ_eq hx 0 h₃ lo hi])
    (by rw [Category.assoc, comm, ← Category.assoc, ← Functor.map_comp, Category.assoc, zero,
      Limits.comp_zero, Functor.map_zero, Limits.zero_comp])
  refine ⟨t, fun p hp k hk => ?_⟩
  rw [ht, Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Preadditive.sub_comp,
    Category.assoc, ← Functor.map_comp, embed_residue]
  exact mist_read x u' hE _ _ (read p hp k hk)

end Marking
end P4
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
