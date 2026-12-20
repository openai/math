module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Statement
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Mesh
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Polar
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Existence

/-!
# The numerical energy estimate

We accumulate collision savings across a mesh of the packet. The
error of replacing the twirled correlation by its main terms must
be controlled in polarized form for the lower bound.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Quaternion RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy
namespace Model

variable {B : EvalBase} {G : QGroup} (m : Model B G)
variable {w r : ℝ} {P Q : Profile G} (T : Finset B.good)

/-- Offsetting the comass term and self savings reduces increments
of h to a purely local price. -/
def offset (T : Finset B.good) (w : ℝ) (P : Profile G) : ℝ :=
  w * P.comass - saved m.R T P P

lemma cell_increment {I : Band} {b : ℝ} (hi : I.ell ≤ step)
    (hp : P.Lsc) (hp' : ∀ z ∈ P.support, z.t ≤ I.lo)
    (hq : m.Can I (square Q) b) (hw : (P+Q).mass < w)
    (hr : m.h w P ≤ ↑(r + m.offset T w P : ℝ)) :
    m.h w (P+Q) ≤ ↑(r + b + m.offset T w (P+Q) : ℝ) := by
  have hQ : Local I Q := by simpa using hq.toLocal.root
  have hd : P ⊓ Q = 0 := by
    apply disjoint_iff.mp
    exact (Profile.disjoint_iff_support_disjoint ..).mpr
      (disjoint_left.mpr (fun z hz hz' => (hp' z hz).not_gt (hQ.supp hz').1))
  obtain ⟨x,hx⟩ := saved_le_some m.R P Q T
  let y : Z G := ⟨0,x⟩
  have hy : y.R = 1 := Real.exp_zero
  have hwp : P.mass < w :=
    lt_of_le_of_lt (by rw [Profile.mass_add]; linarith [Q.mass_nonneg]) hw
  have hpR : m.h w (P.rt y) = m.h w P := by
    rw [m.scaling.rt hp hwp, hy, EReal.coe_one, one_mul]
  obtain ⟨D,hD⟩ := (hQ.rt y).box
  have hc : m.c D (Q.rt y) ≤ ↑b := by
    rw [← m.ξ_box (hQ.rt y).lsc hD, m.ξ_rt hQ, hy, EReal.coe_one, one_mul]
    exact (m.ξ_le_A_square _).trans hq.bound
  have he := m.collision.collision (hp.rt y) (hQ.lsc.rt y)
    (by rw [← Profile.rt_inf, hd, Profile.rt_zero]) hD
    ((hc.trans_lt (EReal.coe_lt_top _)).ne)
    (by rw [← Profile.rt_add, Profile.mass_rt]; exact hw)
    (by rw [hpR]; exact (hr.trans_lt (EReal.coe_lt_top _)).ne) T
  rw [hpR, ← Profile.rt_add, m.scaling.rt (hp.add hQ.lsc) hw,
    Profile.comass_rt, hy, EReal.coe_one, one_mul, one_mul] at he
  rw [sub_eq_add_neg] at he
  refine he.trans ((add_le_add_left (add_le_add (add_le_add_left hr _) hc) _).trans ?_)
  rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_add,
      EReal.coe_le_coe_iff, offset, offset,
      saved_add_left, saved_add_right, Profile.comass_add]
  have hz : saved m.R T Q (P+Q) = 0 := by
    apply saved_vanish
    intro z hz v hv
    have hlo : I.lo < z.t := (hQ.supp hz).1
    have hhi : v.t < I.hi := by
      rw [Profile.support_add] at hv
      exact hv.elim (fun h => (hp' v h).trans_lt I.lo_lt_hi) (fun h => (hQ.supp h).2)
    have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    unfold Band.ell step at hi
    linarith
  rw [hz]
  unfold y
  linarith only [hx]

def Sep (P Q : Profile G) : Prop :=
  ∃ d : ℝ, (∀ z ∈ P.support, z.t ≤ d) ∧ ∀ z ∈ Q.support, d < z.t

open Mesh in
lemma mesh_increment :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Finset B.good) (p q : Packet) (w r : ℝ),
      let P := p.profile G
      let Q := q.profile G
      Sep P Q → (P+Q).mass < w → m.h w P ≤ ↑(r + m.offset T w P : ℝ) →
      m.h w (P+Q) ≤ ↑(r + C * q.δ^2 + m.offset T w (P+Q) : ℝ) := by
  obtain ⟨c,hc,h⟩ := budget m
  refine ⟨25*c, by positivity, ?_⟩
  intro T p q w r P Q hs hw hr
  obtain ⟨d,hp,hq⟩ := hs
  let X n := P + partialSum d Q n
  let b (n : ℕ) := load (cell d n) q ^ 2 * c
  have hX (n : ℕ) :
      (X n).Lsc ∧ m.h w (X n) ≤
        ↑(r + (∑ i ∈ Finset.range n, b i) + m.offset T w (X n) : ℝ) := by
    induction n with
    | zero =>
      simp only [X, partial_zero, add_zero, Finset.range_zero, Finset.sum_empty]
      exact ⟨p.lsc_profile G, hr⟩
    | succ n ih =>
      have he : X (n+1) = X n + Q.piece (cell d n).strip := by
        simp only [X, partial_succ, add_assoc]
      rw [he, Finset.sum_range_succ, ← add_assoc]
      have hi := (cell_ell d n).le
      have hB := h (cell d n) hi q
      refine ⟨ih.1.add (by simpa [Q] using hB.toLocal.root.lsc),
        m.cell_increment T hi ih.1 ?_ hB ?_ ih.2⟩
      · intro z hz
        simp only [X, Profile.support_add, mem_union] at hz
        rw [cell_lo]
        rcases hz with hz|hz
        · exact (hp z hz).trans ((edge_zero d).symm.le.trans
            ((edge_strictMono d).monotone (Nat.zero_le _)))
        · exact le_of_not_ge fun hn => hz (partial_out d Q n hn)
      · rw [← he]
        exact (Profile.mass_mono (add_le_add_right (partial_le d Q _) _)).trans_lt hw
  obtain ⟨n,hn⟩ := partial_end d Q hq
  have ha : (X n) =ᵐ[kappa G] (P+Q : Profile G) := by
    filter_upwards [hn] with z hz
    simp only [X, Profile.add_apply, hz]
  have he : m.offset T w (X n) = m.offset T w (P+Q) := by
    have hec : (X n).comass = (P+Q).comass :=
      integral_congr_ae (ha.mono fun z hz => congrArg (z.R * ·) hz)
    rw [offset, offset, hec, saved_congr _ _ ha ha]
  rw [← m.collision.ae ha ((P+Q).mass_nonneg.trans_lt hw), ← he]
  refine (hX n).2.trans (EReal.coe_le_coe (add_le_add_left (add_le_add_right ?_ _) _))
  simp only [b, ← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (sum_load_sq ..) hc).trans_eq (by ring)

def mainTerm (a : ℕ) (w : ℝ) (p : Packet) : ℝ :=
  (w-p.mass) * p.comass + a * ‖p.q‖^2

lemma offset_add (hG : G.Full) (a : ℕ) (p q : Packet) (w : ℝ) :
    m.offset T w (p.profile G + q.profile G) =
      m.offset T w (p.profile G) - mainTerm a w p + mainTerm a w (p+q) +
        defect m.R T a q q / 2 + defect m.R T a p q := by
  simp only [offset, Profile.comass_add, p.comass_profile hG, q.comass_profile hG,
    saved_add_left, saved_add_right, mainTerm, defect, Packet.mass_add, Packet.comass_add,
    Packet.q_add, norm_add_sq_real, real_inner_self_eq_norm_sq]
  ring

variable {tr : Nat.Primes → ℤ} {a : ℕ}

lemma increment (hramp : RampLaw tr a) (hG : G.Full) (hR : m.R.Trace tr) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p q : Packet) (w r : ℝ),
      Sep (p.profile G) (q.profile G) → p.mass + q.mass < w →
      m.h w (p.profile G) ≤ ↑(r + mainTerm a w p : ℝ) →
      m.h w ((p+q).profile G) ≤ ↑(r + mainTerm a w (p+q) + C * (q.δ^2 + p.δ*q.δ) : ℝ) := by
  obtain ⟨C,hC,h⟩ := m.mesh_increment
  obtain ⟨D,hD,hd⟩ := defect_bound hramp hG hR
  refine ⟨C+D, by positivity, fun p q w r hs hw hr => ?_⟩
  obtain ⟨T,h₁,h₂⟩ := ((hd q q).and (hd p q)).exists
  rw [Packet.profile_add]
  have hw' : (p.profile G + q.profile G).mass < w := by
    rwa [Profile.mass_add, p.mass_profile hG, q.mass_profile hG]
  have he := h T p q w (r + mainTerm a w p - m.offset T w (p.profile G)) hs hw'
    (by rwa [sub_add_cancel])
  rw [m.offset_add T hG a] at he
  apply he.trans
  rw [EReal.coe_le_coe_iff]
  linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).2,
    mul_nonneg hC (mul_nonneg p.δ_nonneg q.δ_nonneg), mul_nonneg hD (sq_nonneg q.δ)]

lemma packetBound (hramp : RampLaw tr a) (hG : G.Full) (hR : m.R.Trace tr) :
    PacketBound a m.h := by
  obtain ⟨C,hC,h⟩ := m.increment hramp hG hR
  refine ⟨C,hC,?_⟩
  intro p t ht d
  let w := t+p.mass
  have hw : p.mass < w := by dsimp [w]; linarith
  have hw' : 0 < w := p.mass_nonneg.trans_lt hw
  have hu : d ≤ ↑(mainTerm a w p + C*p.δ^2 : ℝ) := by
    obtain ⟨l,hl⟩ := ((p.profile G).isCompact_closure_support.image Z.continuous_t).bddBelow
    have hs : Sep ((0 : Packet).profile G) (p.profile G) := by
      refine ⟨l-1, by simp, fun z hz => ?_⟩
      have : l ≤ z.t := hl ⟨_,subset_closure hz,rfl⟩
      linarith
    simpa [d,w] using h 0 p w 0 hs (by simpa using hw)
      (by simp [m.collision.zero hw', mainTerm])
  have hb : d ≠ ⊥ :=
    ((EReal.bot_lt_coe _).trans_le (m.scaling.lower (p.lsc_profile G)
      (show (p.profile G).mass < w by rwa [p.mass_profile hG]))).ne'
  have ht' : d ≠ ⊤ := (hu.trans_lt (EReal.coe_lt_top _)).ne
  let r := d.toReal - mainTerm a w p
  have he : d = ↑(r + mainTerm a w p : ℝ) := by
    rw [show r = _ from rfl, sub_add_cancel, EReal.coe_toReal ht' hb]
  rw [he, EReal.coe_le_coe_iff] at hu
  refine ⟨hb, ht', ?_⟩
  rw [show d.toReal - t * p.comass - a * ‖p.q‖^2 = r by
    simp only [r, mainTerm, w]; ring]
  refine ⟨?_, by linarith only [hu]⟩
  obtain ⟨u,hu⟩ := ((p.profile G).isCompact_closure_support.image Z.continuous_t).bddAbove
  have htend : Tendsto (fun e => r + C * (e^2 + p.δ * e)) (𝓝[>] 0) (𝓝 r) := by
    have hc : Continuous (fun e => r + C * (e^2 + p.δ * e)) := by fun_prop
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Ioi 0) (x := 0)
  apply ge_of_tendsto htend
  filter_upwards [Ioo_mem_nhdsGT ht] with e hε
  obtain ⟨q,hq,-,hd,hm,hs⟩ := Packet.exists_small_right G (-p.q) hε.1 u
  have hsep : Sep (p.profile G) (q.profile G) :=
    ⟨u,fun z hz => hu ⟨_,subset_closure hz,rfl⟩, fun _ hz => hs hz⟩
  have hwq : p.mass + q.mass < w := by unfold w; linarith [hε.2]
  have hl : ↑(mainTerm a w (p+q)) ≤ m.h w ((p+q).profile G) := by
    have hl := m.scaling.lower ((p+q).lsc_profile G)
      (show ((p+q).profile G).mass < w by rwa [Packet.mass_profile _ hG, Packet.mass_add])
    rw [Packet.mass_profile _ hG, Packet.comass_profile _ hG] at hl
    rw [mainTerm, Packet.q_add, hq, add_neg_cancel, norm_zero]
    simpa using hl
  have h1 := EReal.coe_le_coe_iff.mp (hl.trans (h p q w r hsep hwq he.le))
  refine le_trans (show 0 ≤ r + C * (q.δ^2 + p.δ * q.δ) by linarith only [h1]) ?_
  have := p.δ_nonneg
  have := q.δ_nonneg
  gcongr

end Model

public theorem numeric : Statement := by
  intro tr a G B R h c hramp hG hR hC hS
  exact Model.packetBound ⟨R,h,c,hC,hS⟩ hramp hG hR

end OAI.NumberTheory.BSD.RADCOM.C09.Energy
