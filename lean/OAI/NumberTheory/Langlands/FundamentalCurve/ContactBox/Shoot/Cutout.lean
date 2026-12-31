module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Patch
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactDates
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic

/-!
# The cutout (sector slit) through a pressure width
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open ArithmeticIntersections Arith Tower.Level
open scoped Ac NNReal

namespace Shoot

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level} (m : Shoot L)

open Set TimeGroup _root_.MeasureTheory _root_.Filter _root_.Topology

def cutout (e : Sector m.μ) (s : ℝ) (F : Light L.K) :=
  (m.hl e.tag).kernel (e.width s) (m.patch e F)

variable {e : Sector m.μ} {s t : ℝ} (he : e.area ⊆ MulAction.orbit L.Z m.χ)
    (hs : 0 < s) (ht : 0 < t) {F : Light L.K} (h : m.site.Covers s t F)

section
include he hs ht h

lemma press_width :
    ∃ g u, m.patch e F ≤ g ∧ g.fiber m.χ = e.span s ∧ g.mass = e.width s ∧
      u.fiber m.χ m.χ = t ∧ Contact.Erodes (m.patch e F) u g := by
  obtain ⟨v,r,q,c,safe,b⟩ := h
  have date := e.date hs.le
  have bound y : e.span s y ≤ s := indicator_le_self' (fun _ _ => hs.le) y
  have a z (hz : 0 < m.patch e F z) :
      z.1.toAdd ∈ Icc v (v+r) ∧ c * m.patch e F z + t / (q * scale z) ≤ e.span s (z • m.χ) := by
    rw [patch_eq] at hz ⊢
    split at hz
    · rename_i mem
      rw [ite_eq_left mem,Sector.span,Arc.spot,indicator_of_mem mem]
      exact b z hz
    · exact (lt_irrefl _ hz).elim
  obtain ⟨g,u,le,f,rfl,k⟩ := safe.pressure m.χ.hasPeriod_stab ht.le
    date.measurable date.nonneg bound a
  have eq : g.fiber m.χ = e.span s := by
    rw [f,Sector.span,Arc.spot,indicator_indicator,inter_eq_self_of_subset_right he]
  exact ⟨g,u,le,eq,by rw [← m.χ.integral_fiber,eq,e.full hs.le],rfl,k⟩

lemma fits : (m.patch e F).mass ≤ e.width s := by
  obtain ⟨_,_,le,_,eq,_⟩ := m.press_width he hs ht h
  exact (Profile.mass_le_mass le).trans eq.le

lemma cutout_rank :
    rk (rev (m.cutout e s F)) = (m.patch e F).mass / e.σ / s := by
  rw [cutout,m.kernel_rev e.tag (m.fits he hs ht h),e.width_eq hs.le,div_div]

lemma cutout_slot {X} (x : L.unary.pred X) :
    (m.χ.read t).sp ((m.hl e.tag).jet (e.width s) (m.patch e F) x) =
      (m.χ.read t).sp ((m.arc e.tag).wCut (e.width s) (e.span s) x) ⊔
        (m.χ.read t).sp (L.unary.ten.lcyl X (m.cutout e s F)) := by
  have hf := m.fits he hs ht h
  obtain ⟨g,u,_,fiber,eq,b,k⟩ := m.press_width he hs ht h
  refine ((m.hl e.tag).arcLaws _).packet_inside _ m.χ.eval t (e.date hs.le) hf ?_ x
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop (e.width s)] with w hw
  have hg : g.mass ≤ w := eq.le.trans hw
  rw [← fiber,← ((m.hl e.tag).arcLaws _).kernel hg (x := m.χ) rfl]
  exact m.mixed_erode e.tag k (hf.trans hw) hg ht b.ge

end

variable {X : B.R.N}

lemma jet_rk (k : ℝ) {w : ℝ≥0} {f : Profile L.K} (hf : f.mass ≤ w)
    (x : L.unary.pred X) :
    rk ((m.hl k).jet w f x) = (m.tape k).mult * f.mass * rk x +
      (m.tape k).mult * (w - f.mass) * L.unary.mass X := by
  have p := ((m.hl k).arcLaws _).shows (m.χ.endDate hf)
  rw [← (drift m.χ).tan.rank,((m.hl k).arcLaws _).jet hf rfl,p.rk_wCut,p.rk_den,m.arc_mult,
    m.χ.integral_fiber]

include hs in
lemma wind_rk (x : L.unary.pred X) (e : Sector m.μ) :
    rk ((m.arc e.tag).wCut (e.width s) (e.span s) x) =
      (m.tape e.tag).mult * e.width s * rk x := by
  have p := m.runs.shows e.tag (e.date hs.le)
  rw [p.rk_wCut,p.rk_den,m.arc_mult,e.full hs.le]
  ring

include he hs ht h in
lemma cutout_pair (x : L.unary.pred X) :
    let a := (m.χ.read t).sp (L.unary.ten.lcyl X (m.cutout e s F))
    let b := (m.χ.read t).sp ((m.arc e.tag).wCut (e.width s) (e.span s) x)
    rk (rev (a ⊔ b)) = rk (rev a) * rk (rev b) := by
  have q := m.cutout_slot he hs ht h x
  have r (y : L.unary.pred ((m.hl e.tag).wire (e.width s))) :
      rk (L.unary.ten.lcyl X y) = rk y * L.unary.mass X :=
    (rank_iso _ (tBraid ..) _).trans (L.unary.rk_cyl ..)
  have fit := m.fits he hs ht h
  dsimp only
  rw [sup_comm, ← q]
  simp only [tint_sp ((drift m.χ).tan.good _) ht,rk_rev,L.unary.rk_top,L.unary.mass_tensor,
    m.mass,r,m.jet_rk e.tag fit,m.wind_rk hs,cutout,m.kernel_rk e.tag fit]
  have hw : (e.width s : ℝ) ≠ 0 := by
    rw [e.width_eq hs.le]; exact (mul_pos e.pos hs).ne'
  by_cases hx : L.unary.mass X = 0
  · simp [hx]
  have := m.mult_pos e.tag
  field_simp
  ring

lemma cutout_mono {A} (le : A ≤ F) :
    (m.χ.read t).sp (m.cutout e s F) ≤ (m.χ.read t).sp (m.cutout e s A) :=
  m.kernel_read_anti e.tag _ _ (m.patch_mono _ le)

include he hs ht h in
lemma cutout_press {A Y} (ha : m.site.Covers s t A)
    (hy : Y.Away) (k : A.Clears F Y) (hd : t ≤ m.site.depth Y) :
    (m.χ.read t).sp (m.cutout e s F) ≤ (m.χ.read t).sp (m.cutout e s A) := by
  obtain ⟨_,u,q⟩ := m.press_patch e hy k
  exact m.erode e.tag u (m.fits he hs ht ha) (m.fits he hs ht h) ht
    ((ENNReal.ofReal_le_ofReal hd).trans q.ge)

end Shoot

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
