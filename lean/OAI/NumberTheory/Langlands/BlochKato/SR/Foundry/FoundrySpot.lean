module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Foundry
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunAPI
import OAI.NumberTheory.Langlands.BlochKato.Gauge.Reads.GaugeTop
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Phase readings in local BT rooms
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Foundry

open Analysis.Langlands

open _root_.MeasureTheory _root_.Filter TimeGroup Section Fam
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {L : Bool → Lottery}
  {S : Foundry F L} {f g : Age G} {M N : F.Model}

/-- Typed version of spot, exposing the BT structure. -/
def loc (S : Foundry F L) (M : F.Model) (z) : (S.R.rel z).scope.Room :=
  (S.R.rel z).scope.pt M

lemma spot_eq_loc (S : Foundry F L) (M : F.Model) :
    S.spot M = S.loc M := rfl

namespace Valid

variable (h : S.Valid)

include h

lemma reads (z) : (S.R.rel z).Reads := h.radar.rel_laws.reads z

variable [F.Sound] [OrdinaryAPI]

lemma scope (z) : (S.R.rel z).scope.Valid := (h.reads z).valid

lemma keeps [Scope.SunAPI] : S.mint.Keeps where
  proj := .id _
  pool z := by
    change (S.pool z).Law
    let R := (S.R.rel z).scope
    have p := (h.scope z).sf
    have speed {g} (hg : 0 ≤ g) x :
        dist (R.sun (dilate g x)) 0 = g * dist x 0 :=
      (p.sun_norm _).trans (dist_dilate_zero x hg)
    refine {
      zero_left := p.J_zero_right
      zero_right := p.J_zero_left
      speed := speed
      lip := fun hg x y => (p.sun_dist ..).trans_eq (dist_dilate x y hg)
      mixed := ?_
      mid := ?_
      lower := ?_
      upper := ?_ }
    · intro m n x y
      rw [sub_sub_sub_comm, mul_comm]
      exact p.J_lip ..
    · intro m n x
      calc
        _ = (1-1/2) * R.J x m + 1/2 * R.J x n := by
          change (R.J x m + R.J x n)/2 = _
          ring
        _ ≤ _ := (p.J_concave x).2 (Set.mem_univ _) (Set.mem_univ _) (by norm_num) (by norm_num)
    · intro g hg m x
      change (dist m (R.sun (dilate g x)) / g) ^ 2 / 2 ≤
        dist m 0 ^ 2 / 2 / g ^ 2 + dist x 0 ^ 2 / 2 - R.J x m / g
      have w : g * R.J x m ≤ pairing m (R.sun (dilate g x)) :=
        (p.J_dilate x m hg.le).symm.trans_le
          ((p.J_pairing ..).trans_eq (pairing_comm ..))
      unfold pairing at w
      rw [speed hg.le] at w
      field_simp
      linarith
    · intro g hg x y
      change dist (R.sun (dilate g x)) 0 ^ 2 / 2 / g ^ 2 + dist y 0 ^ 2 / 2 -
        R.J y (R.sun (dilate g x)) / g ≤ dist x y ^ 2 / 2
      have w : g * pairing x y ≤ R.J y (R.sun (dilate g x)) := by
        rw [pairing_comm, ← pairing_dilate_right _ _ hg.le]
        exact p.J_sun ..
      unfold pairing at w
      rw [speed hg.le]
      field_simp
      linarith

variable [Scope.RoomAPI]

lemma bt_mass (z) : BT.mass (S.R.rel z).scope.Room = 1 := (h.scope z).fm.mass

lemma loc_mono (w : M ≤ N) (z) : S.loc M z ≤ S.loc N z :=
  (h.scope z).pt_mono trivial trivial w

lemma loc_inf (M N) (z) : S.loc (M ⊓ N) z = S.loc M z ⊓ S.loc N z :=
  (h.scope z).fm.pt_inf trivial trivial

lemma loc_sup (M N) (z) : S.loc (M ⊔ N) z = S.loc M z ⊔ S.loc N z :=
  (h.scope z).fm.pt_sup trivial trivial

lemma loc_free (z) : S.loc F.free z = 0 :=
  (h.reads z).pt_free

variable [PaintAPI]

omit [OrdinaryAPI] [Scope.RoomAPI] in
lemma loc_twist (M : F.Model) (d : B.D) :
    ∀ᵐ z ∂kappa G, S.loc (twist d M) z = shift (S.loc M z) (B.age d z) := by
  filter_upwards [h.radar.rel_val d] with z ez
  rw [← ez]
  exact F.pf.global_twist (h.reads z) M d

omit [OrdinaryAPI] [Scope.RoomAPI] in
lemma loc_same {d : B.D} (ne : Near d M N) :
    ∀ᵐ z ∂kappa G, B.age d z = 0 → S.loc M z = S.loc N z := by
  filter_upwards [h.radar.rel_val d] with z ez w
  exact F.pf.global_null (h.reads z) (ez.trans w) ne

lemma loc_dist (hf : 0 ≤ f) {K : ℝ} (hk : 0 ≤ K)
    (lo : M ≤ twist (K • B.rel f) N) (hi : N ≤ twist (K • B.rel f) M) :
    ∀ᵐ z ∂kappa G, dist (S.loc M z) (S.loc N z) ≤ 2*K * f z := by
  let d := K • B.rel f
  filter_upwards [h.loc_twist M d, h.loc_twist M (-d)] with z eh el
  have u := h.loc_mono hi z
  have l := h.loc_mono (le_twist_iff.mp lo) z
  dsimp [d] at eh el
  rw [eh] at u
  rw [el] at l
  simp only [map_neg, map_smul, Surface.age_rel, Age.neg_apply, Age.smul_apply] at l u
  have e : 0 ≤ K * f z := mul_nonneg hk (hf z)
  let x := S.loc M z
  calc
    _ ≤ dist (shift x (-(K * f z))) (shift x (K * f z)) :=
      BTMetric.dist_le_of_mem_Icc ⟨(shift_mono le_rfl (neg_nonpos.mpr e)).trans_eq
        (shift_zero x), (shift_zero x).symm.trans_le (shift_mono le_rfl e)⟩ ⟨l,u⟩
    _ = _ := by
      rw [BTMetric.dist_shift_shift_self, h.bt_mass, Real.sqrt_one,
        abs_of_nonpos (sub_nonpos.mpr ((neg_nonpos.mpr e).trans e))]
      ring

lemma backing (hf : 0 ≤ f) (hm : Modifies f M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂kappa G, dist (S.spot M z) 0 ≤ C * f z := by
  obtain ⟨a,ha,u,l⟩ := hm.near.bound (B.rel_nonneg.mpr hf)
  refine ⟨2*a, by positivity, ?_⟩
  filter_upwards [h.loc_dist hf ha l u] with z e
  rw [h.loc_free] at e
  exact e

lemma present (hf : 0 ≤ f) (hm : Modifies f M) :
    ∃ m, S.mint.Earn f m ((S.overlay f M).chi - S.mint.deduction f m) ∧
      ∀ᵐ z ∂kappa G, m z = S.spot M z := by
  obtain ⟨c,hc,b⟩ := h.backing hf hm
  let m : S.mint.Edit :=
    fun z => if dist (S.spot M z) 0 ≤ c * f z then S.spot M z else 0
  have e : ∀ᵐ z ∂kappa G, m z = S.spot M z := b.mono (fun _ hz => ite_eq_left hz)
  refine ⟨m, S.earns_sub_iff.mpr ⟨⟨c, fun z => ?_⟩, ?_⟩, e⟩
  · simp only [m]; split
    · exact ‹_›
    · rw [dist_self]; exact mul_nonneg hc (hf z)
  intro ε hε
  refine ⟨M,hm,?_,sub_le_self _ hε.le⟩
  filter_upwards [e] with z hz
  rw [hz, dist_self]
  exact mul_nonneg hε.le (hf z)

end Valid
end OAI.NumberTheory.Langlands.BlochKato.SR.Foundry
