module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Launch
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Geometry
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Rows
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowAPI
public import OAI.NumberTheory.RankCircuits.Place.API
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Horizontal
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.LaunchLoss
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.LaunchDigits
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.LaunchPrice
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.LaunchCharts
import OAI.NumberTheory.BSD.RADCOM.EC.Local.GalCongr

/-!
# Initial-page prices and charts for first search
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open OAI.NumberTheory.HeckeWeil.AR Find Set Filter

namespace Page.Initial

open OAI.NumberTheory.RankCircuits

variable {T : First} {E : Curve} {g : ℕ} {p : Page T E (Fin g)}
    {W R : ℝ} {k : ℕ} {s : Sim E g}

private lemma deg_act (c : Color E) (σ) :
    (c.act σ).degree = c.degree ∧ (c.act σ).depth = c.depth := by
  cases c <;> exact ⟨rfl,rfl⟩

private lemma move_valid (hs : s.Valid W k) (t) (σ) :
    (s.translate t σ).Valid W k where
  pos := hs.pos
  mass := by simpa [Sim.translate] using hs.mass
  depth := (deg_act _ _).2.trans_le hs.depth
  rational i := E.gal_rational_normal σ (hs.rational i)
  coeff := hs.coeff

private lemma replace_valid (hs : s.Valid W k) (i)
    {Q} (hQ : Q ∈ E.rational (E.packetField k)) :
    (s.changePoint i Q).Valid W k where
  pos := hs.pos
  mass := hs.mass
  depth := hs.depth
  rational j := by
    by_cases e : j = i
    · simpa [Sim.changePoint,e] using hQ
    · simpa [Sim.changePoint,e] using hs.rational j
  coeff := hs.coeff

private lemma frob_same {F : NF} [IsGalois ℚ F] (e : T.K = F) (sub : F ≤ T.big)
    (v : T.Place) (σ : Gal(KB/ℚ))
    (hσ : σ.restrictNormal F = frobeniusAt (v.2.comp (NF.incl sub).toRingHom)) :
    σ.restrictNormal T.K = T.frob v := by subst F; exact hσ

variable (h : p.Initial W R k) {v : T.Place}
include h

private lemma move_color {c : Color E} (hc : c.depth ≤ k) {σ : Gal(KB/ℚ)} {f τ : T.Color}
    (e : σ.restrictNormal T.K = f) (ht : τ ∈ colorsOf T c) :
    f * τ ∈ colorsOf T (c.act σ) := by
  cases c with
  | all => trivial
  | single m g =>
    have hu : E.packetField m ≤ T.K := h.field_le hc
    change τ ∈ colorsOver T g at ht
    change _ ∈ colorsOver T (σ.restrictNormal _ * g)
    rw [mem_colorsOver hu, map_mul, ← e, restrict_trans, (mem_colorsOver hu).mp ht]

private lemma rats (hs : s.Valid W k) (i) : s.P i ∈ E.rational T.K :=
  h.rational (hs.rational i)

private lemma germ (hv : E.PGood v.1) : p.Germ v := ⟨h.valid,hv.1,h.unram hv⟩

variable [T.Valid] [JetRowThm] [AngleAPI.{1,0}]

private lemma move (hv : E.PGood v.1) (hs : s.Valid W k)
    (σ : Gal(KB/ℚ)) (hσ : σ.restrictNormal T.K = T.frob v) :
    Coupling p W R k v s (s.translate (logPrime v.1) σ⁻¹)
      (s.box.h * s.box.nuLo * logPrime v.1) where
  valid := move_valid hs _ _
  deg := (deg_act _ _).1
  ell := Band.ell_translate ..
  thick := rfl
  slope := rfl
  grow := le_rfl
  push hw hrt ht hz := by
    have e : (σ⁻¹).restrictNormal T.K = T.frob v ^ (-(1:ℤ)) := by
      rw [zpow_neg,zpow_one, ← hσ]
      exact map_inv (AlgEquiv.restrictNormalHom T.K) σ
    have low : s.box.nuLo ≤ (s.translate (logPrime v.1) σ⁻¹).box.nuLo := by
      change _ ≤ (s.box.band.translate _).nuLo
      rw [Band.nuLo_translate]
      exact le_mul_of_one_le_right s.box.nuLo_pos.le
        (Real.one_le_exp (logPrime_pos _).le)
    refine (h.germ hv).cross_horiz hw hw (h.rats hs) (h.rats (move_valid hs _ _))
      (h.slopes_nonneg hs) hrt ht ?_ e (fun _ => rfl)
      (fun _ hg => h.move_color hs.depth e hg) ?_
    · rw [Int.cast_one,one_mul]; rfl
    · intro _
      rw [min_eq_left low]
      exact hz.trans_eq (by field_simp [hs.pos.ne'])

variable [RowContact]

private lemma replace_point (hv : E.PGood v.1) (hs : s.Valid W k)
    (i) (hi : 0 < s.c i) (hi' : s.box.h ≤ R / s.c i)
    {Q} (hQ : Q ∈ E.rational (E.packetField k))
    (hl : 0 < E.contact (absOf v) (s.P i - Q)) :
    Coupling p W R k v s (s.changePoint i Q)
      ((R / s.c i) * s.box.nuLo * E.contact (absOf v) (s.P i - Q)) where
  valid := replace_valid hs i hQ
  deg := rfl
  ell := rfl
  thick := rfl
  slope := rfl
  grow := mul_le_mul
    (mul_le_mul_of_nonneg_right hi' s.box.nuLo_pos.le)
    (contact_lower (h.unram hv) _ ((E.rational _).sub_mem (h.rats hs i) (h.rational hQ)) hl)
    (logPrime_pos _).le
    (mul_nonneg (hs.pos.le.trans hi') s.box.nuLo_pos.le)
  push hw hrt ht hz := by
    refine (h.germ hv).contact_horiz hw hw (h.rats hs) (h.rats (replace_valid hs i hQ))
      (h.slopes_nonneg hs) (hrt.trans ht) rfl (i := i) ?_
      (div_pos (mul_pos hi hs.pos) h.pos) ?_ hl ?_ ?_
    · intro j ne; simp [Sim.changePoint,ne]
    · exact (div_le_one h.pos).mpr ((le_div_iff₀' hi).mp hi')
    · simp [Sim.changePoint]
    · intro _
      refine hz.trans_eq ?_
      dsimp only [Sim.changePoint,slopes]
      rw [div_div_eq_mul_div]
      ring

private theorem prices [GeometryAPI] [Curve.PacketFields]
    {C D} (c : Ceiling E C D) (price : T.Price C) :
    Prices (p.A W) (p.tuner W R) R W D k h.sub where
  sim_cap s _ := p.tuner_sim_cap s
  sim_split _ := h.split_sim
  sim_height _ := h.sim_height c price
  translate _ hs _ hε := (h.eventually_close hs hε).mono fun _ ⟨hq,close⟩ v σ e =>
    close v (h.move hq hs σ (frob_same h.field h.sub _ σ e))
  contact _ hs i hi hi' _ hε := (h.eventually_close hs hε).mono fun _ ⟨hq,close⟩ v _ hQ _ hl =>
    close v (h.replace_point hq hs i hi hi' hQ hl)
  digit_cap q _ := h.digit_cap q
  digit_split q _ := h.digit_split q
  digit_height q _ := h.digit_height q
  digit_level q _ := h.digit_level q
  digit_close q := h.digit_close q

end Page.Initial

public theorem launchAPI [GeometryAPI] [AngleAPI.{1,0}] [Curve.PacketFields]
    [JetRowThm] [RowContact] [OAI.NumberTheory.RankCircuits.PlaceAPI] : LaunchAPI where
  charts h := ⟨_,h.charts⟩
  prices E C := by
    obtain ⟨D,c⟩ := exists_ceiling E C
    exact ⟨D,c.pos, fun price _ _ _ _ _ h => h.prices c price⟩

end OAI.NumberTheory.BSD.RADCOM.Jet
