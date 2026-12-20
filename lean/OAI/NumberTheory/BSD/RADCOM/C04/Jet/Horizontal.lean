module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Local
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Propagation
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Local.GalCongr
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Contact
import OAI.NumberTheory.RankCircuits.Place.Uniformizer

/-!
# Horizontal form of local propagation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Set OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR

variable {T : First} {E : Curve} {ι : Type} {v : T.Place}


lemma absOf_restr (T : First) (v : T.Place) :
    (absOf v).restr T.K = Emb.av (T.emb v) := by
  rw [← AV.down_restr _ T.le]
  rw [show (absOf v).restr T.big = _ from AV.restr_lift _]
  rfl

lemma absOf_frob (hu : Unram T.K v.1) :
    (absOf v).frob.restrictNormal T.K = T.frob v := by
  have h := (absOf v).isFrob_frob.restrict T.K
  have e : (absOf v).frob.restrictNormal T.K = ((absOf v).restr T.K).frob := h.unique hu
  rw [e, absOf_restr, AV.frob_av]
  rfl

lemma contact_lower {K : NF} [IsGalois ℚ K] {r : Nat.Primes} (hu : Unram K r)
    (σ : Abs (some r)) {P : E.Point KB} (hP : P ∈ E.rational K)
    (hl : 0 < E.contact σ P) : logPrime r ≤ E.contact σ P := by
  obtain ⟨x,hx,e⟩ := E.exists_contact_value σ hP
  rw [← neg_le_neg_iff, ← Real.exp_le_exp, Real.exp_neg (logPrime r), exp_logPrime, ← e]
  obtain ⟨τ,hτ⟩ := σ.isEmb
  rw [hτ]
  exact hu.le_inv_p (τ.restr K) (x := ⟨x,hx⟩)
    (show ‖τ x‖ < 1 by rw [← hτ, e]; exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hl))

lemma twist_contact (v : T.Place) {P : E.Point KB} (hP : P ∈ E.rational T.K)
    (g : T.Color) :
    ∃ σ : Emb KB (some v.1), T.Extends v g σ ∧
      E.contact σ.av (E.gal (NF.liftGal g)⁻¹ P) = E.contact (absOf v) P := by
  obtain ⟨τ,hτ⟩ := Emb.restr_surjective T.K (r := some v.1) (T.emb v)
  refine ⟨τ.comp (NF.liftGal g).toRingHom, fun x => ?_, ?_⟩
  · rw [RingHom.comp_apply]
    change τ (NF.liftGal g x) = _
    rw [NF.liftGal_coe]
    exact DFunLike.congr_fun hτ (g x)
  have h : τ.av.restr T.K = (absOf v).restr T.K := by
    rw [absOf_restr, ← hτ]; rfl
  rw [Curve.contact,Curve.contact,E.x_gal, Emb.abs_av,RingHom.comp_apply]

  rw [← AV.restr_eq_iff.mp h _ (E.mem_rational.mp hP).1, Emb.abs_av]
  simp

lemma horiz_shift {P Q : ι → E.Point KB} (hP : ∀ j, P j ∈ E.rational T.K)
    {σ : Gal(KB/ℚ)} {f : T.Color} (hσ : σ.restrictNormal T.K = f)
    (move : ∀ j, E.gal σ (P j) = Q j) (g : T.Color) :
    horiz T P g = horiz T Q (f * g) := by
  funext j
  rw [horiz,horiz,← move, ← E.gal_mul]
  apply E.gal_congr (hP j)
  have e (u : T.Color) :
      AlgEquiv.restrictNormalHom T.K (NF.liftGal u) = u := restrict_lift_self u
  change AlgEquiv.restrictNormalHom T.K σ = f at hσ
  change AlgEquiv.restrictNormalHom T.K _ = AlgEquiv.restrictNormalHom T.K _
  simp only [map_mul,map_inv,e,hσ]
  group

namespace Page.Germ

variable [T.Valid] [Fintype ι] [DecidableEq ι] [AngleAPI.{1,0}] [JetRowThm]
    {p : Page T E ι} (h : p.Germ v)
    {A B : Box} {w s t z : ℝ} {C D : Set T.Color} {P Q : ι → E.Point KB} {c : ι → ℝ}
include h

lemma cross_horiz (hwA : A.h * logPrime v.1 ≤ w) (hwB : B.h * logPrime v.1 ≤ w)
    (hP : ∀ j, P j ∈ E.rational T.K) (hQ : ∀ j, Q j ∈ E.rational T.K)
    (hc : 0 ≤ c) (hst : s ≤ t) (ht : t ≤ B.h)
    {k : ℤ} (e : A.band.translate (k * logPrime v.1) = B.band)
    {σ : Gal(KB/ℚ)} (hσ : σ.restrictNormal T.K = T.frob v ^ (-k))
    (move : ∀ j, E.gal σ (P j) = Q j)
    (maps : ∀ g ∈ C, T.frob v ^ (-k) * g ∈ D)
    (hz : 0 < s → z ≤ logPrime v.1 * min A.nuLo B.nuLo * (t - s)) :
    (p.A w).red v z (p.level w A C (horiz T P) c s) ≤
      (p.A w).red v z (p.level w B D (horiz T Q) c t) :=
  h.cross hwA hwB (named_horiz hP) (named_horiz hQ) hc hst ht e maps
    (fun g _ => horiz_shift hP hσ move g) hz

lemma contact_horiz [RowContact]
    (hwA : A.h * logPrime v.1 ≤ w) (hwB : B.h * logPrime v.1 ≤ w)
    (hP : ∀ j, P j ∈ E.rational T.K) (hQ : ∀ j, Q j ∈ E.rational T.K)
    (hc : 0 ≤ c) (hs : s ≤ B.h) (e : A.band = B.band)
    {i} (same : ∀ j ≠ i, P j = Q j) (hi : 0 < c i) (hi' : c i ≤ 1)
    {l} (hl : 0 < l) (ct : E.contact (absOf v) (P i - Q i) = l)
    (hz : 0 < s → z ≤ B.nuLo * ((l / c i) * (t - s))) :
    (p.A w).red v z (p.level w A C (horiz T P) c s) ≤
      (p.A w).red v z (p.level w B C (horiz T Q) c t) := by
  have hPQ := (E.rational T.K).sub_mem (hP i) (hQ i)
  refine h.contact hwA hwB e (named_horiz hP) (named_horiz hQ) hc hs ?_ ?_ hi ?_ hz
  · intro g _ j hj; rw [horiz,horiz,same j hj]
  · intro g _
    rw [horiz,horiz, ← map_sub, ← ct]
    exact twist_contact v hPQ g
  · apply le_trans _ (le_div_self hl.le hi hi')
    rw [← ct]
    exact contact_lower h.unram _ hPQ (ct.symm ▸ hl)


open C04.FA

omit h [T.Valid] [AngleAPI] [JetRowThm] in
private lemma shrink (hw : B.h * logPrime v.1 ≤ w) (I : Band)
    {f} (hf : 0 < f) (hz : 0 < z) :
    let a := (I.box (B.h - z/f)).h
    a * logPrime v.1 ≤ w ∧ a ≤ B.h ∧ (0 < a → z ≤ f * (B.h - a)) := by
  rw [Band.h_box]
  have ha : max (B.h - z/f) 0 ≤ B.h := max_le (sub_le_self _ (by positivity)) B.h_nonneg
  refine ⟨(mul_le_mul_of_nonneg_right ha (logPrime_pos _).le).trans hw,ha,fun hp => ?_⟩
  rw [max_eq_left ((lt_max_iff.mp hp).resolve_right (lt_irrefl _)).le, sub_sub_cancel,
    mul_div_cancel₀ _ hf.ne']

lemma cone_cross (i) {I : Band} {n : ℤ} {P Q β}
    (e : I.translate (n * logPrime v.1) = B.band)
    (hw : B.h * logPrime v.1 ≤ w)
    (hP : P ∈ E.rational T.K) (hQ : Q ∈ E.rational T.K)
    (move : E.gal ((absOf v).frob ^ (-n)) P = Q) (hβ : 0 < β) (hz : 0 < z) :
    (p.A w).red v z (p.cone w i univ P β (I.box (B.h - z / factor v.1 I B.band))) ≤
      (p.A w).red v z (p.cone w i univ Q β B) := by
  have hf : 0 < factor v.1 I B.band :=
    mul_pos (logPrime_pos _) (lt_min I.nuLo_pos B.nuLo_pos)
  obtain ⟨hw',hs,hz'⟩ := shrink hw I hf hz
  refine h.cross_horiz hw' hw (single_mem_rational hP i) (single_mem_rational hQ i)
    (Pi.single_nonneg.mpr hβ.le) hs le_rfl e (σ := (absOf v).frob ^ (-n)) ?_ ?_
    (fun _ _ => trivial) hz'
  · rw [← absOf_frob h.unram]
    exact map_zpow (AlgEquiv.restrictNormalHom T.K) _ _
  · intro j
    rw [Pi.single_apply, Pi.single_apply]
    split
    · exact move
    · exact map_zero _


lemma cone_contact [RowContact] (i) {P Q l}
    (hw : B.h * logPrime v.1 ≤ w)
    (hP : P ∈ E.rational T.K) (hQ : Q ∈ E.rational T.K)
    (hl : 0 < l) (ct : E.contact (absOf v) (P-Q) = l) (hz : 0 < z) :
    (p.A w).red v z (p.cone w i univ P 1 (B.band.box (B.h - z / (B.nuLo*l)))) ≤
      (p.A w).red v z (p.cone w i univ Q 1 B) := by
  obtain ⟨hw',hs,hz'⟩ := shrink hw B.band (mul_pos B.nuLo_pos hl) hz
  refine h.contact_horiz (i := i) hw' hw (single_mem_rational hP i) (single_mem_rational hQ i)
    (Pi.single_nonneg.mpr zero_le_one) hs rfl ?_ (by simp) (by simp) hl (by simpa) ?_
  · intro j hj; simp [hj]
  · simpa [← mul_assoc] using hz'

end Page.Germ

end OAI.NumberTheory.BSD.RADCOM.Jet
