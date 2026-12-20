module

public import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Tray
import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Mark
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Arrows
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.StarBasic
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Cost

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Solo
open Sheet Term

variable {s : Kit} [s.Law] {I I' K : Type} [Fintype I] [Fintype I'] [Fintype K]
  {P : Pins I} {P' : Pins I'} {Y : s.N.Ob} {X : HMat I} {X' : HMat I'}

variable (hx : P.Legal X) (hx' : P'.Legal X')
  {e : PinEmb P P'} (he : e.Free) (sel : X'.select e.anc = X)
  (U : Term s P Y) {t T : ℝ}

section Individual

variable {v : Ind I'} {z : QCol I} {r : ℝ}
  (hb : v.b = s.M X' v.col + 1) (hf : e.Fresh v.ask)
  (hz : QMat.select e.anc * (X'.mat * v.col) = z)
  (hr : 1 ≤ r) (hw : r ≤ v.b) (k : ℕ)

include hx' hb hr hw

private theorem loss_ind (A : Term s P' Y) :
    loss X' A ((s.query P' v k).map (s.window v k 0 r) (s.project v k 0 r)) =
      1 * A.rk X' - (s.star v k (.single r A) 0).rk X' := by
  have hn := (query_unit s hx' v k hb hr hw).1
  have em := rk_mark hx' A (s.query P' v k) (s.project_on v k 0 r)
  rw [(sends_iff hx').mp hn, mul_zero, add_zero] at em
  rw [loss, one_mul, ← em, s.star_single, Pi.zero_apply, zero_add]
  rfl

include hx sel hf hz

private theorem lower_ind (ht : 0 ≤ t) (ht' : t ≤ 1) (ht'' : t ≤ r - 1) :
    Tests X' (U.lift e) ((s.query P' v k).map (s.window v k 0 r) (s.project v k 0 r))
      (U.F X z t t) t := by
  intro W A
  have fit : 1 + (r - 1) ≤ v.h := by linarith only [hw.trans v.fits]
  have lo := Kit.F_le_star hx' hf (U.amp W) A hb fit ht ht' ht'' k
  rw [sel, hz, F_amp hx _ U W ht ht, show 1 + (r - 1) = r by ring] at lo
  rw [mul_comm W.rk, loss_ind hx' hb hr hw]
  exact lo

include he

private theorem upper_ind (hT : 1 ≤ T) (hT' : r - 1 ≤ T) :
    loss X' (U.lift e) ((s.query P' v k).map (s.window v k 0 r) (s.project v k 0 r)) ≤
      U.F X z T T := by
  have fit : Fits 0 (Pens.single r U).w v.h :=
    ⟨fun _ => le_rfl, fun _ => zero_le_one.trans hr,
      fun _ => show 0 + r ≤ v.h from (zero_add r).trans_le (hw.trans v.fits),
      fun {_ _} h => (h (Subsingleton.elim ..)).elim⟩
  have q := Kit.rk_star hx' hf (.single r U) hb fit k
  rw [sel, hz] at q
  refine le_trans ?_ (F_mono hx z U zero_le_one (sub_nonneg.mpr hr) hT hT')
  rw [loss_ind hx' hb hr hw, rk_lift hx' he, sel, F, show 1 + (r - 1) = r by ring]
  rw [← q]
  exact le_rfl

end Individual

include hx hx' he sel

theorem accumulate_view (B : Solo I' K)
    (h : B.res s.a X' = (s.a : ℝ)⁻¹ • 1)
    (hb : ∀ i, (B.ind i).b = s.M X' (B.ind i).col + 1)
    (hf : ∀ i, e.Fresh (B.ind i).ask)
    {z : K → QCol I}
    (hz : ∀ i, QMat.select e.anc * (X'.mat * (B.ind i).col) = z i)
    {l : K → ℝ} (hw : ∀ i, l i ≤ (B.ind i).b)
    {L : ℝ} (hL : ∏ i, l i ≤ L)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ht'' : ∀ i, t ≤ l i - 1)
    (hT : 1 ≤ T) (hT' : ∀ i, l i - 1 ≤ T) :
    Accumulated Finset.univ (fun i => U.F X (z i) t t) (fun i => U.F X (z i) T T)
      t L (loss X' (U.lift e) (B.view s P' l)) := by
  have hl : 1 ≤ l := fun i => sub_nonneg.mp (ht.trans (ht'' i))
  have hl' : 0 ≤ l := zero_le_one.trans hl
  refine accumulate (B.apart_tile s l) (B.tileView s P' l) (U.lift e) hx' ht
    ?_ ?_ ?_ ?_ Finset.univ ?_ (B.view s P' l) (fun i _ => B.view_le s P' l i)
    (B.view_unit s hx' h hl hw).2.1.ge
  · exact fun i => (query_unit s hx' _ _ (hb i) (hl i) (hw i)).2
  · exact fun i => (hl i).trans_eq (B.rk_tile s hl' hw i).symm
  · exact fun i => lower_ind hx hx' sel U (hb i) (hf i) (hz i) (hl i) (hw i) _
      ht ht' (ht'' i)
  · exact fun i => upper_ind hx hx' he sel U (hb i) (hf i) (hz i) (hl i) (hw i) _
      hT (hT' i)
  · exact (B.rk_area s hl' hw).trans_le hL

end OAI.NumberTheory.BSD.RADCOM.C10.Solo
