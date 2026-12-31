module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.OnWash
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Impulse
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Pour

/-! # Contact transfer -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk
variable {D : Desk}
variable {G : Coef} {v : D.Folio G} {s t : ℝ}

theorem hasRoom (v : D.Folio G) (i) : ∃ d, Room i d v.val :=
  let ⟨_,hc,hv⟩ := get_sheet v
  ⟨_,_,hc.pass i,hv⟩

theorem spill {p : Needle} (hn : p.n = 1)
    {X : RShape D} (h : PlaysWell X)
    {f} (hk : Can X p.i p.f f s) (hm : Mist p.i f)
    (hs : 0 ≤ s) (hg : v ∈ D.finalGap p t) {d} (hr : Room p.i d v.val) :
    ∃ c, Pass p.i d c ∧ v ∈ test X c (t*s) := by
  have hg' : v ∈ D.finalGap p (max t 0) := by
    rcases le_total 0 t with ht|ht
    · rwa [max_eq_left ht]
    · exact final_zero (max_le ht le_rfl) v
  obtain ⟨c,hc,hv⟩ := hr.pour h.scene hk hm hs (le_max_right t _) hg'
  rw [hn,Nat.cast_one,div_one] at hv
  exact ⟨c,hc,h.reg.pulse_mono le_rfl
    (mul_le_mul_of_nonneg_right (le_max_left t _) hs) hv⟩

variable [D.Cursor]

theorem erase {p : Needle} {z : D.Folio G} (hz : z ∈ D.finalGap p s) (v : D.Folio G) :
    D.seek p s G v = D.seek p s G (v-z) := by
  rw [map_sub,seek_ker.mpr hz,sub_zero]

variable [RadAPI] {i x y : ℕ}

omit [D.Cursor] in
private theorem cleave {p q r : Needle} (hn : p.n = 1)
    {f} (hk : Can ((D.div q).triangle (D.div r)) p.i p.f f 1)
    (hm : Mist p.i f)
    {u : ℝ} (he : t+u ≤ s) (hg : v ∈ D.finalGap p s) :
    ∃ z ∈ D.finalGap q t, v-z ∈ D.finalGap r u := by
  have h := D.div_ok q
  have k := D.div_ok r
  obtain ⟨_,hr⟩ := hasRoom v p.i
  obtain ⟨_,hc,hv⟩ := spill hn (h.tri k) hk hm zero_le_one hg hr
  have hd := hc.dry.damp
  obtain ⟨z,hz,hg⟩ := h.split k hd hv t u (by rwa [mul_one])
  exact ⟨z,div_final hd hz,div_final hd hg⟩

private theorem chord [D.Mobile] (hne : x ≠ y) (a b) {u : ℝ}
    (he : t+u ≤ s) (hg : v ∈ D.finalGap (Latch.line i hne (a-b)).needle s) :
    D.seek (stamp (i,x) a) t G (D.seek (stamp (i,y) b) u G v) = 0 := by
  have r := ((D.jet_ok (i,x) a).tri (D.jet_ok (i,y) b)).reg
  have hk := chord_touch r
  rw [← line_eq i hne] at hk
  obtain ⟨_,hz,hg⟩ := cleave (by rfl) hk (.add (.top _) (.top _)) he hg
  rw [seek_eq.mpr hg]
  exact seek_ker.mpr (seek_low (D.out_stamp (by simpa using hne.symm) _) hz)

private theorem reciprocal [D.Mobile] (hne : x ≠ y) (a b) {u : ℝ}
    (he : t+u ≤ s) (hg : v ∈ D.finalGap (stamp (i,x) a) s) :
    D.seek (stamp (i,y) b) u G (D.seek (Latch.line i hne (a-b)).needle t G v) = 0 := by
  have r := ((D.div_ok (Latch.line i hne (a-b)).needle).tri (D.jet_ok (i,y) b)).reg
  obtain ⟨_,hz,hg⟩ := cleave (by rfl) (chord_back r) (.add (.top _) (.top _)) he hg
  rw [erase hz v]
  exact seek_ker.mpr (seek_low (D.out_stamp (Latch.line i hne (a-b)).apart' _) hg)

variable {z : Q} {P : Pin} {b : Intpt} {d : D.P}

omit [D.Cursor] in
private theorem slope_ok (hp : 0 ≤ P) : PlaysWell (D.slope z b P) :=
  (D.jet_ok ..).tri (D.unary_ok (D.fare_nonneg _ hp))

omit [D.Cursor] in
private theorem saver (hp : 0 ≤ P) (he : s ≤ t) {c} (hc : Pass z.1 d c)
    (hv : v ∈ test (D.slope z b P) c t) :
    ∃ u ∈ D.finalGap (stamp z b) s,
      Room z.1 (d-(t-s) • D.pin P) (v-u).val := by
  have hf := D.fare_nonneg z.1 hp
  obtain ⟨_,hu,hv⟩ := (D.jet_ok ..).split (D.unary_ok hf) hc.dry.damp hv s (t-s) (by linarith)
  exact ⟨_,div_final hc.dry.damp hu,_,hc.save P _,(unary_test hf (sub_nonneg.mpr he)).mp hv⟩

theorem touch (D : Desk) [D.Cursor] [D.Mobile] [D.Wash] : D.Touch where
  chord _ _ _ h a b := chord h a b
  reciprocal _ _ _ h a b := reciprocal h a b
  slope := by
    intro z a b s t P G v d hp he hst hg hr
    have h : PlaysWell (D.slope z b P) := slope_ok hp
    obtain ⟨_,hc,hv⟩ := spill rfl h (slope_touch hp h.reg he) (.top _) zero_le_one hg hr
    rw [mul_one] at hv
    obtain ⟨_,hu,hr⟩ := saver (z := z) hp hst hc hv
    rw [peek, erase hu v]
    exact hr.seek
  pitch := by
    intro g a b s t u P G v d p hp hn hP hq he hub hg hr
    have k : PlaysWell (D.slope g.y b P) := slope_ok hP
    have r := Shape.rate_smul g.np.le
    have h := D.div_ok g.needle
    have f := (h.alter r).tri k
    obtain ⟨_,hc,hv⟩ := spill rfl f (pitch_touch hP k.reg f.reg hp hn he hq)
      (.add (.top _) (.smul _ (.top _))) (inv_nonneg.mpr g.np.le) hg hr
    obtain ⟨z,hz,hd⟩ := (h.alter r).split k hc.dry.damp hv
      (s/g.n) ((t-s)/g.n) (by rw [← add_div, add_sub_cancel, div_eq_mul_inv])
    have hz' : z ∈ D.finalGap g.needle s := D.final_anti _
      (show s ≤ (s/g.n)⁺ • (g.n:ℝ) from (div_le_iff₀ g.np).mp (le_posPart _))
      (div_final hc.dry.damp (h.as_test r hz))
    obtain ⟨w,hw,hg⟩ := saver (z := g.y) hP hub hc hd
    have hw' : D.seek g.needle s G w ∈ D.finalGap (stamp g.y b) u :=
      seek_low (D.out_stamp g.apart' b) hw
    rw [peek,Latch.see,erase hz' v,erase hw',← map_sub]
    exact hg.seek.seek

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
