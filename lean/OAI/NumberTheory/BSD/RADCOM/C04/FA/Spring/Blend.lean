module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Spring.Arena
import OAI.NumberTheory.BSD.RADCOM.C04.Age.Measure
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Independent

/-!
# Recombination across colors

Work on the tallest usable box for any band. Its color cuts have ranks adding up.
This entails an exact componentwise calculus of joins/meets/ranks; costs are
at most the sum across colors.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA.Spring

open Lift OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal

variable [OAI.NumberTheory.ShaFiniteness.FlagTheory.{1}] {E : Curve} {p : Triple} {T : Tariff E} {M : Bay}

namespace Station

variable {G : Bridge M p T} (s : Station G)
variable {v : QRow ℕ} {A B : Box} {k : ℕ} {P : E.Point KB} {β : ℝ}
variable {I : Band}

lemma bareC_over (k c) (hB : B.mass ≤ s.R.w) :
    M.Over s.R'.base (s.U'.bareC k c B) := by
  refine ⟨(s.base.le_iff (s.bareC k c hB)).mp ?_, (s.bareC_cost k c hB).1⟩
  obtain ⟨_, _, _, _, _, hb, _⟩ := s.ua0.path k c ((fieldLabels E k).zero_mem) hB
  rw [← hb.lo]
  exact (hb.bare rfl le_rfl).lo_le

lemma bareC_rank (k c) (hB : B.mass ≤ s.R.w) :
    s.R'.r (s.U'.bareC k c B) = s.R.portion E k * B.mass := by
  obtain ⟨_, _, _, _, _, hb, _⟩ := s.ua0.path k c ((fieldLabels E k).zero_mem) hB
  rw [s.r_eq (s.bareC k c hB), Arena.r, (hb.bare (A := B) rfl le_rfl).len_eq, hb.lo, hb.scale,
    Age.law_real_u (A := B) rfl le_rfl hb.pos, add_sub_cancel_left]

lemma coneC_over (hv : Probe p.axes v) (c) (hB : B.mass ≤ s.R.w)
    (hP : P ∈ fieldLabels E k) (hβ : 0 < β) :
    M.Over s.R'.base ((s.S' v).coneC k c P β B) := by
  refine ⟨(s.base.le_iff (s.coneC hv c hB hP hβ)).mp ?_, (s.coneC_cost hv c hB hP hβ).1⟩
  obtain ⟨_, _, _, _, _, hb, hc⟩ := (s.ua hv).path k c hP hB
  rw [← hb.lo]
  exact (hc.cone rfl le_rfl hβ).lo_le

lemma coneC_bare (hv : Probe p.axes v) (c) (hB : B.mass ≤ s.R.w)
    (hP : P ∈ fieldLabels E k) (hβ : 0 < β) :
    (s.S' v).coneC k c P β B ≤ s.U'.bareC k c B := by
  obtain ⟨_, _, b, _, i, hb, hc⟩ := (s.ua hv).path k c hP hB
  refine ((s.coneC hv c hB hP hβ).le_iff (s.bareC k c hB)).mp
    ((hc.cone rfl le_rfl hβ).le (hb.bare rfl le_rfl) ?_)
  filter_upwards [Age.ae_rectangle B b] with r hr
  have hi : 0 < r.y i := (Age.mem_rectangle.mp hr).2.2 i |>.1
  exact fun h => lt_trans (lt_add_of_pos_right _ (mul_pos hβ hi)) h

lemma sum_portion (k) (m : ℝ) :
    ∑ _c : Color E k, s.R.portion E k * m = s.R.ρ * m := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Arena.portion,
    ← mul_assoc, mul_div_cancel₀ _ (by positivity)]

/-- Tallest usable box. -/
def tall (I : Band) : Box := I.box (s.R.w / I.ell)

lemma h_tall (I) : (s.tall I).h = s.R.w / I.ell :=
  Band.h_box_of_nonneg _ (div_nonneg s.live.pos.le I.ell_pos.le)

lemma tall_ok (I) : (s.tall I).mass ≤ s.R.w := by
  rw [Box.mass, s.h_tall]
  exact (div_mul_cancel₀ _ I.ell_pos.ne').le

lemma le_tall (hB : B.mass ≤ s.R.w) (hI : B.band = I) :
    B.h ≤ (s.tall I).h := by
  subst I
  rw [s.h_tall, le_div_iff₀ B.ell_pos]
  exact hB

structure Blend (k : ℕ) (I : Band) (x : M.L) (y : Color E k → M.L) : Prop where
  eqn : x = ⨆ c, y c
  part (c) : M.Over s.R'.base (y c)
  cap (c) : y c ≤ s.U'.bareC k c (s.tall I)

lemma base_blend (k I) : s.Blend k I s.R'.base (fun _ => s.R'.base) :=
  ⟨iSup_const.symm, fun _ => s.base_over,
    fun c => (s.bareC_over k c (s.tall_ok I)).le⟩

lemma bare_blend (k) (hB : B.mass ≤ s.R.w) (hI : B.band = I) :
    s.Blend k I (s.U'.bare B) (fun c => s.U'.bareC k c B) := by
  refine ⟨s.bare_join k hB, fun c => s.bareC_over k c hB, fun c => ?_⟩
  obtain ⟨_, _, _, _, _, hb, _⟩ :=
    s.ua0.path k c ((fieldLabels E k).zero_mem) (s.tall_ok I)
  exact ((s.bareC k c hB).le_iff (s.bareC k c (s.tall_ok I))).mp
    ((hb.bare hI (s.le_tall hB hI)).le (hb.bare rfl le_rfl)
      (Filter.Eventually.of_forall fun _ h => lt_of_lt_of_le h (s.le_tall hB hI)))

lemma cone_blend (hv : Probe p.axes v) (hB : B.mass ≤ s.R.w) (hI : B.band = I)
    (hP : P ∈ fieldLabels E k) (hβ : 0 < β) :
    s.Blend k I ((s.S' v).cone P β B) (fun c => (s.S' v).coneC k c P β B) :=
  ⟨s.cone_join hv hB hP hβ, fun c => s.coneC_over hv c hB hP hβ,
    fun c => (s.coneC_bare hv c hB hP hβ).trans ((s.bare_blend k hB hI).cap c)⟩

namespace Blend

variable {s} {x x' : M.L} {y y' : Color E k → M.L} (h : s.Blend k I x y)
include h

lemma le (h' : s.Blend k I x' y') (hy : ∀ c, y c ≤ y' c) : x ≤ x' := by
  rw [h.eqn, h'.eqn]
  exact iSup_mono hy

lemma «over» : M.Over s.R'.base x := by
  refine ⟨(s.base_blend k I).le h (fun c => (h.part c).le), ?_⟩
  rw [h.eqn]
  exact Bay.fin_iSup fun c => (h.part c).fin

lemma fee : M.fee x ≤ ∑ c, M.fee (y c) := by
  rw [h.eqn]
  exact Bay.fee_iSup fun c => (h.part c).fin

lemma pays {r : ℝ} (hcost : ∑ c, M.fee (y c) ≤ r) : s.R'.AtMost x r :=
  ⟨h.over.fin, h.fee.trans hcost⟩

lemma gain (h' : s.Blend k I x' y') (hy : ∀ c, y' c ≤ y c) :
    s.R'.r x - s.R'.r x' ≤ (∑ c, s.R'.r (y c)) - ∑ c, s.R'.r (y' c) := by
  have e {u v} (hvu : v ≤ u) : s.R'.r u - s.R'.r v = gap u v := by
    rw [gap_eq, inf_eq_right.mpr hvu, Arena.r, Arena.r, sub_sub_sub_cancel_right]
  rw [e (h'.le h hy), h.eqn, h'.eqn, ← Finset.sum_sub_distrib]
  exact (gap_iSup_le_sum y y').trans (Finset.sum_le_sum fun c _ => (e (hy c)).ge)

/-- No loss in the rank sum since none at full tall box. -/
lemma rank : s.R'.r x = ∑ c, s.R'.r (y c) := by
  apply le_antisymm
  · have e : s.R'.r s.R'.base = 0 := sub_self _
    simpa [e] using h.gain (s.base_blend k I) (fun c => (h.part c).le)
  · have g := (s.bare_blend k (s.tall_ok I) rfl).gain h h.cap
    simp only [s.bare_rank (s.tall_ok I), s.bareC_rank k _ (s.tall_ok I),
      s.sum_portion] at g
    exact (sub_le_sub_iff_left _).mp g

lemma sup (h' : s.Blend k I x' y') :
    s.Blend k I (x ⊔ x') (fun c => y c ⊔ y' c) :=
  ⟨by rw [h.eqn, h'.eqn, iSup_sup_eq], fun c => (h.part c).sup (h'.part c),
    fun c => sup_le (h.cap c) (h'.cap c)⟩

lemma inf (h' : s.Blend k I x' y') :
    s.Blend k I (x ⊓ x') (fun c => y c ⊓ y' c) := by
  let z := ⨆ c, y c ⊓ y' c
  have hz : s.Blend k I z (fun c => y c ⊓ y' c) :=
    ⟨rfl, fun c => (h.part c).inf (h'.part c),
      fun c => inf_le_left.trans (h.cap c)⟩
  have e (u v) : s.R'.r (u ⊓ v) = s.R'.r u + s.R'.r v - s.R'.r (u ⊔ v) := by
    unfold Arena.r
    linarith only [len_val u v]
  have he : s.R'.r z = s.R'.r (x ⊓ x') := by
    rw [e, hz.rank, h.rank, h'.rank, (h.sup h').rank]
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hl : z ≤ x ⊓ x' :=
    le_inf (hz.le h fun _ => inf_le_left) (hz.le h' fun _ => inf_le_right)
  have : z = x ⊓ x' := by
    by_contra hn
    exact (strictMono_len (lt_of_le_of_ne hl hn)).ne (sub_left_inj.mp he)
  rw [← this]
  exact hz

end Blend

lemma bare_over (hB : B.mass ≤ s.R.w) :
    M.Over s.R'.base (s.U'.bare B) :=
  (s.bare_blend 0 hB rfl).over

lemma cone_over (hv : Probe p.axes v) (hB : B.mass ≤ s.R.w)
    (hP : P ∈ E.labels) (hβ : 0 < β) :
    M.Over s.R'.base ((s.S' v).cone P β B) := by
  obtain ⟨k, hP⟩ := hP
  exact (s.cone_blend hv hB rfl hP hβ).over

lemma cone_bare (hv : Probe p.axes v) (hB : B.mass ≤ s.R.w)
    (hP : P ∈ E.labels) (hβ : 0 < β) :
    (s.S' v).cone P β B ≤ s.U'.bare B := by
  obtain ⟨k, hP⟩ := hP
  exact (s.cone_blend hv hB rfl hP hβ).le (s.bare_blend k hB rfl)
    (fun c => s.coneC_bare hv c hB hP hβ)

lemma ripe_root : RipeRoot T s.R' s.U' where
  le hB := (s.bare_over hB).le
  mono hB := s.bare_mono hB
  length hB := s.bare_rank hB
  cost hB := by
    have h := s.bare_blend 0 hB rfl
    apply h.pays
    rw [h.rank, Finset.sum_mul]
    exact Finset.sum_le_sum fun c _ => (s.bareC_cost 0 c hB).2

lemma cone_cost (hv : Probe p.axes v) (hB : B.mass ≤ s.R.w)
    (hP : P ∈ fieldLabels E k) (hβ : 0 < β) :
    s.R'.AtMost ((s.S' v).cone P β B)
      (s.R.ρ * T.coneRate k B s.R.w (s.a v) P β) := by
  apply (s.cone_blend hv hB rfl hP hβ).pays
  calc
    _ ≤ ∑ _c : Color E k, s.R.ρ * T.cap k B (s.a v) P β s.R.w :=
      Finset.sum_le_sum fun c _ => (s.coneC_cost hv c hB hP hβ).2
    _ = _ := by
      rw [Tariff.coneRate, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_left_comm]

lemma unary (hv : Probe p.axes v) {d} (hh : 0 < B.h) (hP : P ∈ fieldLabels E k)
    (hd : 0 < d) (ha : d < s.a v) (hβ : 0 < β) (hr : (roof B β d).mass ≤ s.R.w)
    (ht : T.Unary k B (s.a v) P d β s.R.w) :
    let x := s.U'.bare B ⊓ (s.S' v).cone P β (roof B β d)
    s.R'.AtMost x (s.R'.r x * unaryRate T.C k B s.R.w (s.a v) (E.height P)) := by
  have hB := (Box.mass_le_mass (le_roof B hβ hd.le)).trans hr
  have h := (s.bare_blend k hB rfl).inf (s.cone_blend hv hr (band_roof ..) hP hβ)
  dsimp only
  apply h.pays
  rw [h.rank, Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ => ?_
  have hx := s.bareC k c hB
  have hy := s.coneC hv c hr hP hβ
  rw [s.r_inf hx hy]
  exact (s.flaw_pays hx hy (s.bareC_cost k c hB).1 (s.coneC_cost hv c hr hP hβ).1).trans
    ((s.ua hv).cost.unary k c hh hP hd ha hβ hr ht)

end Station
end OAI.NumberTheory.BSD.RADCOM.C04.FA.Spring
