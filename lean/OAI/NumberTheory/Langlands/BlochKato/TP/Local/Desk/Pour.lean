module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Dry
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Contact
import Mathlib.Tactic.Module

/-! # Transfer from a gap to a shaped test with a tariff -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk


variable {D : Desk} {G : Type} [AddCommGroup G] {v : Pulse D.B G}
variable {F : RShape D} {s t : ℝ} {p : Needle} {f : D.U}

/-- A tariff for the polynomial transfers the divisor-gap test
to that shaped test. -/
theorem pour (hf : Scene F)
    (h : Tariff F p.i p.f f s) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hv : v ∈ D.gap p t) {c} (hc : Dry c) (hx : v ∈ D.page c) :
    v ∈ F.pulse G (c + D.span p.x c • D.waste p + (t / p.n) • f) (t / p.n * s) := by
  obtain ⟨a,hp⟩ := D.exists_plate p.x
  refine (feed_div (hc.div hx hv) (hc _).le ht hp.lo).into hf a
    (mul_nonneg (div_nonneg ht p.np.le) hs) ?_
  intro J hj z hz
  rw [shot_fee,shot_fee,smul_eq_mul,← mul_assoc,← mul_div_assoc]
  have ht' := mul_nonneg J.lo_nonneg ht
  obtain ⟨u,hu,rfl⟩ := mem_divImage.mp (panel_div_bleed hj hp ht'
    (hp.shot_wid rfl J) hz)
  rw [← panel_zero hf.reg] at hu
  have h' := h.panel_mul hf.reg hj (div_nonneg ht' p.np.le) hu
  rw [smul_eq_mul,add_zero,add_comm] at h'
  exact panel_mono hf.reg (add_le_add (sub_le_self _
    (smul_nonneg ht' (D.rod_nonneg p))) le_rfl) le_rfl h'

theorem Room.pour {i d} (hr : Room i d v)
    (hf : Scene F) (h : Can F p.i p.f f s) (hm : Mist i f)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hv : v ∈ D.gap p t) :
    ∃ c, Pass i d c ∧ v ∈ F.pulse G c (t / p.n * s) := by
  obtain ⟨_,hc,hx⟩ := hr
  obtain ⟨_,_,h⟩ := h.get
  exact ⟨_, (hc.bump ((Mist.waste p).smul _)).bump
    ((hm.add ((Mist.haze _).smul _)).smul _), Desk.pour hf h hs ht hv hc.dry hx⟩

theorem pour_hall (hx : v ∈ D.hall)
    (hf : Scene F) (h : Can F p.i p.f f s) (hd : Dry f)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hv : v ∈ D.gap p t) :
    ∃ c, Dry c ∧ v ∈ F.pulse G c (t / p.n * s) := by
  obtain ⟨_,hc,hx⟩ := hx
  obtain ⟨_,_,h⟩ := h.get
  exact ⟨_, (hc.add ((Dry.waste p).smul _)).add
    ((hd.add ((Dry.arch _).smul _)).smul _), pour hf h hs ht hv hc hx⟩

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local

/-! ## Shifted exhaustion -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local
open Pad Binomial MPoly MvPolynomial
namespace Desk

variable {D : Desk} {F : TwinShape D} {s t : ℝ × ℝ} {x : Q} {f : D.U} {l w : ℝ}

/-- Exhaust width, with an additional gain from a specified initial shift. -/
theorem exhaust_shift (hf : F.Regular) (ht : s ≤ t)
    (one : Tariff F x.1 1 (D.top x + f) s)
    (xray : Tariff F x.1 (X x.2) (D.top x + f) t)
    {I : Band} {a c} (hi : I.Pos) (hp : D.Plate x a)
    (hc : D.wid x c = w) (hl : 0 ≤ l) (hlw : l ≤ w) :
    D.B.ribbon I a (c - l • D.bot x) ≤
      panel F I a (c + w • f) (l • t + (w-l) • s) := by
  obtain ⟨y,e,h⟩ := (D.T_X x.1 x.2 hl).2
  intro v hv
  have hu := h.ribbon hv
  rw [show -(l • D.sh x) + (c-l • D.bot x) = c - l • D.top x by rw [D.sh_eq]; module] at hu
  have hex := exhaust hf hi (hp.cuts hi) one (xray.weaken hf le_rfl ht)
    (sub_nonneg.mpr hlw) (d := c-l • D.top x) (by simp [hc]) hu
  have hcl := xray.panel_mul hf hi hl hex
  rw [← mul_assoc,e,one_mul] at hcl
  exact panel_mono hf (le_of_eq (by module)) le_rfl hcl

theorem can_shift (hf : Scene F) (hs : 0 ≤ s) (ht : s ≤ t)
    (one : Can F x.1 1 (D.top x + f) s)
    (xray : Can F x.1 (X x.2) (D.top x + f) t)
    {c} (hc : D.span x c = w) (hl : 0 ≤ l) (hlw : l ≤ w) :
    ∃ k : ℝ, D.Beam (c-l • D.bot x) F (c+w • (f+k • D.H x.1))
      (l • t + (w-l) • s) := by
  obtain ⟨k,h1,hx⟩ := (one.and xray).exists
  rw [add_assoc] at h1 hx
  obtain ⟨a,hp⟩ := D.exists_plate x
  refine ⟨k, beam hf (add_nonneg (smul_nonneg hl (hs.trans ht))
    (smul_nonneg (sub_nonneg.mpr hlw) hs)) a ?_⟩
  intro J hj
  rw [shot_sub,shot_fee,smul_smul,smul_add J.lo (l • t) ((w-l) • s),
    smul_smul,smul_smul,mul_sub]
  exact exhaust_shift hf.reg ht h1 hx hj hp (hp.shot_wid hc J)
    (mul_nonneg J.lo_nonneg hl) (mul_le_mul_of_nonneg_left hlw J.lo_nonneg)

/-- Extra prior for a homogeneous graph (or untranslated line). -/
abbrev crest (D : Desk) (g : Latch) :=
  braid g.x (D.div g.needle) ((D.uphill g).change Prod.fst)

theorem crest_beam {g : Latch} (hg : g.c = 0)
    (hu : (D.uphill g).Regular) (hf : Scene (D.crest g))
    {c} (hc : D.span g.x c = w) (hl : 0 ≤ l) (hlw : l ≤ w) :
    ∃ k : ℝ, D.Beam (c-l • D.bot g.x) (D.crest g)
      (c + w • ((g.n:ℝ)⁻¹ • D.top g.y + k • D.H g.i)) (l,w) := by
  have hx := Can.uphill_bridge (D.div_regular _) hu hf.reg hg (D.can_latch g)
  have he := hu.change (Shape.rate_fst (T := ℝ))
  have h1 : Can (D.crest g) g.i 1 (D.roll g) (0,1) := by
    refine Can.braid_low (D.div_regular _) he le_rfl zero_le_one integral_one ?_
      ((Can.one he g.i).mono he ((D.top_nonneg _).trans (D.top_le_roll g)))
    rw [← map_one (C (R := K) (σ := ℕ)), D.dress_C, one_smul]
    exact sub_nonneg.mpr (D.top_le_roll g)
  rw [show (l,w) = l • ((1:ℝ),(1:ℝ)) + (w-l) • ((0:ℝ),(1:ℝ)) by ext <;> simp]
  exact can_shift (s := (0,1)) (t := (1,1)) hf ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩
    h1 hx hc hl hlw

/-- Extra prior for crossing two line projections. -/
abbrev fork (D : Desk) (i) {x y} (hne : x ≠ y) (a b) :=
  braid (i,x) (D.div (Latch.line i hne a).needle)
    (mirror (D.downhill (i,x) (i,y)) (D.div (Latch.line i hne b).needle))

theorem fork_beam {i x y} {hne : x ≠ y} {a b}
    (hd : (D.downhill (i,x) (i,y)).Regular)
    (hm : (mirror (D.downhill (i,x) (i,y)) (D.div (Latch.line i hne b).needle)).Regular)
    (hf : Scene (D.fork i hne a b))
    {c} (hc : D.span (i,x) c = w) (hw : 0 ≤ w) :
    ∃ k : ℝ, D.Beam c (D.fork i hne a b)
      (c + w • (D.top (i,y)+k • D.H i)) (w,w) := by
  obtain ⟨h1,hx⟩ := Can.cross (D.div_regular _) (D.div_regular _) hd hm hf.reg
    (D.can_line i hne a) (D.can_line i hne b)
  simpa using can_shift hf ⟨zero_le_one,zero_le_one⟩ le_rfl h1 hx hc le_rfl hw

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
