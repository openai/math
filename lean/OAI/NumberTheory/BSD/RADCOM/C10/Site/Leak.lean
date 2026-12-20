module

public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Gate
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Critical
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Transit
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Cost
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.StarBasic

/-!
# Leakage and the finite-penalty bound

Leakage of a term: rank seen after permanent pin exit. The bound on
a finite-penalty cost increment uses leakage of a cut inside a star
section. It is estimated by a kernel rank before installation.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Sheet.Arr Sheet.Ob

variable {s : Kit} {I : Type} [Fintype I] {P : Pins I} {X : HMat I}
  {Y Z : s.N.Ob} {η : ℝ}

namespace Term

/-- Subterm killed by an external arrow. -/
def short (U : Term s P Y) (f : s.N.Arr) : Term s P Y :=
  U ⊓ (⊥ : Term s P f.tgt).comap Y f

theorem le_short {f : s.N.Arr} (ht : f.tgt = Z) {U V : Term s P Y} (h : V ≤ U)
    (hz : V.map Z f ≤ ⊥) : V ≤ U.short f := by
  subst Z
  exact le_inf h (map_le_iff_le_comap.mp hz)

theorem eval_short (U : Term s P Y) {f : s.N.Arr} (hs : f.src = Y) (c : Ctx P) :
    (U.short f).eval c = U.eval c ⊓ ((c.board s).id * f).ker := by
  rwₒ [short, eval_inf, eval_comap, eval_bot, Arr.comap_bot, ← inf_assoc,
    inf_eq_left.mpr (U.eval_le c)]

theorem rk_short [s.PPRank] (hx : P.Legal X)
    (U : Term s P Y) {f : s.N.Arr} (ht : f.tgt = Z) :
    (U.short f).rk X = U.rk X - (U.map Z f).rk X := by
  subst Z
  rw [eq_sub_iff_add_eq', short, rk_map_add hx]

variable [s.Law]

theorem rk_short_lamp (hx : P.Legal X)
    (U : Term s P Y) {f : s.N.Arr} (hs : f.src = Y) (W : s.N.Ob) :
    ((U.lamp W).short (W.id * f)).rk X = W.rk * (U.short f).rk X := by
  have ht : (W.id * f).tgt = W * f.tgt := by wt
  rw [rk_short hx _ ht, ← lamp_map U ⟨hs,rfl⟩, rk_lamp hx, rk_lamp hx,
    ← mul_sub, rk_short hx U rfl]

def leak (U : Term s P Y) (η : ℝ) (X : HMat I) : ℝ :=
  U.rk X - (U.erode η).rk X

end Term

def Pins.toll (P : Pins I) (s : Kit) (η : ℝ) (X : HMat I) : ℝ :=
  (η ^ s.a) ^ Fintype.card P.J / (P.res (P.before X)).det ^ s.a

namespace Term
variable [s.Law]

section
local notation "t" => PinSplit.all P
local notation "p" => s.pinProject P (pinTint P.key) (fun _ => η)
local notation "W" => s.pinWindows P (pinTint P.key) (fun _ => η)

private theorem exit_erode (U : Term s P Y) :
    (U.erode η).exit t P.key W p ≤ ⊥ := by
  have ht := s.tgt_pinProject P (pinTint P.key) (fun _ => η)
  rw [← ht, exit, map_le_iff_le_comap, erode, demote_ker]
  exact inf_le_right

private theorem leak_le (hx : P.Legal X) (hp : 0 < η) (hl : η ≤ 1)
    {U : Term s P Y} {b : ℝ}
    (h : (U.exit t P.key W p).rk (P.before X) ≤ (W).rk * b) :
    U.leak η X ≤ P.toll s η X * b := by
  have hr := P.res_before_pos hx.pos
  rw [Pins.toll, div_mul_eq_mul_div]
  apply (le_div_iff₀' (pow_pos hr.det_pos _)).mpr
  rw [rk_exit _ _ _ ((t).legal_before hx) hr (s.tgt_pinProject ..),
    P.after_before hx.pos,
    Kit.rk_pinWindows _ _ _ _ (fun _ => hp) (fun _ => hl),
    Finset.prod_const, Finset.card_univ] at h
  exact h

theorem leak_lift (hx : P.Legal X) (hp : 0 < η) (hl : η ≤ 1)
    (V : Term s (.empty I) Y) :
    (V.lift (t).left).leak η X ≤ P.toll s η X * V.rk (P.before X) := by
  apply leak_le hx hp hl
  have hb := (t).legal_before hx
  rw [← rk_lamp hb]
  exact rk_mono hb (V.exit_lift_le _ _ (s.pinProject_on ..))

theorem leak_le_short (hx : P.Legal X) (hp : 0 < η) (hl : η ≤ 1)
    {U : Term s P Y} {V : Term s (.empty I) Y} (h : U ≤ V.lift (t).left)
    {f : s.N.Arr} (hf : f :ₒ Y ⟶ Z)
    {T : Term s P Z} (hm : U.map Z f ≤ T.erode η) :
    U.leak η X ≤ P.toll s η X * (V.short f).rk (P.before X) := by
  apply leak_le hx hp hl
  have hb := (t).legal_before hx
  have hw := s.pinProject_on P (pinTint P.key) (fun _ => η)
  rw [← rk_short_lamp hb _ hf.src]
  apply rk_mono hb
  apply le_short (Z := W * Z) (by wt)
  · exact (exit_mono _ _ h W p).trans (V.exit_lift_le _ _ hw)
  · rw [← exit_map _ _ _ hf hw]
    exact (exit_mono _ _ hm W p).trans (exit_erode T)
end

/-! ### Star leakage -/

variable (v : Ind I) (k : ℕ)

private def starAt (U : Term s P Y) (l : ℝ) :=
  s.session P v k Y ⊓ s.constraint v k 0 l U

/-- Star at full length. -/
def audition (U : Term s P Y) : Term s P (Y * s.full v k) :=
  s.session P v k Y ⊓ U.amp _

private theorem audition_le (U : Term s P Y) {l : ℝ} (h : l ≤ v.h) :
    U.audition v k ≤ U.starAt v k l := by
  refine inf_le_inf le_rfl (map_le_iff_le_comap.mp ?_)
  exact (map_id_mul_amp_of_epi U (s.project_on ..)
    (s.project_epi v k (Set.Ico_subset_Ico le_rfl h))).le

private theorem erode_audition (U : Term s P Y) :
    (U.audition v k).erode η ≤ (U.erode η).audition v k := by
  rw [erode_eq_inf_top, audition, audition, ← erode_amp U, erode_eq_inf_top (U.amp _),
    inf_assoc]

private theorem starAt_full (U : Term s P Y) : U.starAt v k v.h = U.audition v k := by
  rw [starAt, Kit.constraint, Kit.project_self]
  change _ ⊓ (U.amp (s.full v k)).comap _ _ = _
  rw [← id_mul, comap_id, audition]

omit [s.Law] in
private theorem starAt_mono (l) {U U' : Term s P Y} (h : U ≤ U') :
    U.starAt v k l ≤ U'.starAt v k l :=
  inf_le_inf le_rfl (comap_mono (amp_mono h _) _ _)

private theorem star_leak (hx : P.Legal X) (hp : 0 < η) (hl : η ≤ 1)
    {b c : ℝ} (hb : b ≤ v.h) (hc : c ≤ v.h)
    {U : Term s P Y} {W : Term s P (Y * s.full v k)}
    {V : Term s (.empty I) (Y * s.full v k)}
    (hw : W ≤ U.audition v k) (hv : W ≤ V.lift (PinSplit.all P).left)
    (hr : (U.starAt v k b).rk X ≤ W.rk X) :
    ((U.erode η).starAt v k b).rk X - ((U.erode η).starAt v k c).rk X ≤
    P.toll s η X * (V.short (Y.id * s.project v k 0 b)).rk (P.before X) := by
  let K := U.erode η
  let A := K.starAt v k b
  have h₁ : A.rk X ≤ (A ⊓ W).rk X := by
    have : A ⊔ W ≤ U.starAt v k b :=
      sup_le (starAt_mono _ _ _ (erode_le U η)) (hw.trans (audition_le _ _ _ hb))
    linarith only [rk_val hx A W, (rk_mono hx this).trans hr]
  have h₂ : (A ⊓ W).erode η ≤ K.starAt v k c := by
    refine le_trans ?_ ((erode_audition v k U).trans (audition_le _ _ _ hc))
    rw [erode_eq_inf_top, erode_eq_inf_top (U.audition ..)]
    exact inf_le_inf (inf_le_right.trans hw) le_rfl
  refine (sub_le_sub h₁ (rk_mono hx h₂)).trans ?_
  apply leak_le_short hx hp hl (inf_le_right.trans hv) _
    (T := U.amp (s.window v k 0 b))
  · rw [erode_amp U, map_le_iff_le_comap]
    exact inf_le_left.trans (show A ≤ s.constraint v k 0 b K from inf_le_right)
  · wt

end Term

/-! ### Applying with a fresh query -/

variable {J : Type} [Fintype J] {Q : Pins J}

def PinEmb.link (e : PinEmb Q P) (X : HMat I) (v : Ind I) : QCol J :=
  QMat.select e.anc * (X.mat * v.col)

namespace Term
variable [s.Law] {e : PinEmb Q P} {v : Ind I}
  (hx : P.Legal X) (hf : e.Fresh v.ask) {t : ℝ}
  (hb : v.b = s.M X v.col + t) (ht : 0 ≤ t)
include hx hf hb ht

private theorem rk_starAt (U : Term s Q Y) (k) {r : ℝ} (hr : 0 ≤ r) (h : t+r ≤ v.h) :
    ((U.lift e).starAt v k (t+r)).rk X =
      t * U.rk (X.select e.anc) - U.F (X.select e.anc) (e.link X v) t r := by
  have hf' : Fits 0 (Pens.single (t+r) U).w v.h :=
    ⟨fun _ => le_rfl, fun _ => add_nonneg ht hr, fun _ => by
      change 0 + (t+r) ≤ _
      rwa [zero_add], fun {_ _} ne => (ne rfl).elim⟩
  rw [F, sub_sub_cancel, PinEmb.link, ← Kit.rk_star hx hf _ hb hf' k]
  change _ = (s.star v k (.single (t+r) (U.lift e)) 0).rk X
  rw [Kit.star_single, Pi.zero_apply, zero_add]
  rfl

theorem rk_audition_of_F (U : Term s Q Y)
    (hF : ∀ r, 0 ≤ r → U.F (X.select e.anc) (e.link X v) t r = 0)
    (hv : t ≤ v.h) (k) :
    ((U.lift e).audition v k).rk X = t * U.rk (X.select e.anc) := by
  have hr := sub_nonneg.mpr hv
  have he : t + (v.h - t) = v.h := add_sub_cancel ..
  have := rk_starAt hx hf hb ht U k hr he.le
  rwa [he, hF _ hr, sub_zero, starAt_full] at this

/-- Leakage estimate for the finite-penalty increment on a permanent kernel `U.erode η`.

Fresh query `v`, wide enough. A subterm `W` witnesses full rank
at the strongest penalty for the parent `U`. Suppose `W` lies
in a lift of `V`. Then control the increment by a shortfall for
`V`, a calculation before permanent installation.
-/
theorem F_erode_bound {k : ℕ} {U : Term s Q Y}
    (hp : 0 < η) (hl : η ≤ 1) {r u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hr' : t+r ≤ v.h) (hu' : t+u ≤ v.h)
    {W : Term s P (Y * s.full v k)}
    {V : Term s (.empty I) (Y * s.full v k)}
    (hw : W ≤ (U.lift e).audition v k)
    (hv : W ≤ V.lift (PinSplit.all P).left)
    (hrk : W.rk X = t * U.rk (X.select e.anc)) :
    (U.erode η).F (X.select e.anc) (e.link X v) t u -
      (U.erode η).F (X.select e.anc) (e.link X v) t r ≤
      P.toll s η X * (V.short (Y.id * s.project v k 0 (t+r))).rk (P.before X) := by
  have h : ((U.lift e).starAt v k (t+r)).rk X ≤ W.rk X := by
    rw [hrk, rk_starAt hx hf hb ht U k hr hr']
    exact sub_le_self _ (F_nonneg (hx.select e) _ _ ht hr)
  have := star_leak v k hx hp hl hr' hu' hw hv h
  rwa [erode_lift _ _ _ hf.surj, rk_starAt hx hf hb ht _ _ hr hr',
    rk_starAt hx hf hb ht _ _ hu hu', sub_sub_sub_cancel_left] at this

end Term
end OAI.NumberTheory.BSD.RADCOM.C10
