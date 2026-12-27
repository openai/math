module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Generic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Sector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Cut
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below

/-!
# Scalar digit tests on local Kernels
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2 P2.Count P2.Primary Model

open SharedCat H2 _root_.CategoryTheory CategoryTheory Limits Filter Real Topology
open scoped Classical
variable {σ : Scale} {F : Level} {A : Plan σ F} {c d : Coords σ} {u w s : ℝ}
  {v : FPlace F} {D : ℝ}

namespace Pane

def Fast (a : Route) (s : ℝ) (M : Mat c d) : Prop :=
  ∀ z : AbsPlace, Belongs z a.target → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in σ.f, ∀ i j, z.abs (M n i j) ≤ σ.rad n (-s + ε)

lemma fast_uniform {a : Route} {M : Mat c d} (hM : Allowed σ F u M)
    (h : Fast a s M) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in σ.f, ∀ z : AbsPlace, Belongs z a.target →
      ∀ i j, z.abs (M n i j) ≤ σ.rad n (-s + ε) := by
  let W := {w : Place F // w.below ℚ = .finite (ratPlace a.prime)}
  have : Finite W := by unfold W; infer_instance
  have hw (w : W) : ∀ᶠ n in σ.f, ∀ z : AbsPlace, Belongs z a.target →
      z.res F = w.1 → ∀ i j, z.abs (M n i j) ≤ σ.rad n (-s + ε) := by
    by_cases ex : ∃ z : AbsPlace, Belongs z a.target ∧ z.res F = w.1
    · obtain ⟨z,hz,hzw⟩ := ex
      filter_upwards [h z hz ε he,hM.bound.mem] with n hn hn'
      intro y _ hy i j
      let b : F := ⟨M n i j,hn' (i,j)⟩
      change y.abs b ≤ _
      rw [AbsPlace.abs_coe,hy,← hzw,← AbsPlace.abs_coe]
      exact hn i j
    · exact Eventually.of_forall fun _ z hz hzw => (ex ⟨z,hz,hzw⟩).elim
  filter_upwards [eventually_all.mpr hw] with n hn
  exact fun z hz => hn ⟨_,(z.below F).trans hz.base_target⟩ z hz rfl

lemma fast_test (P : Pane A) (hD : 0 ≤ D)
    (a : Route) (ok : a.tint.Good F) {b : Shade F} (lands : Lands a b)
    (hv : InPart v a.sec)
    (hu : 0 ≤ u) (hw : u ≤ w) {M : Mat c d} (hM : Allowed σ F (w-u) M)
    (hf : Fast a s M) (B : FreqBox) (lt : D / exp B.x + B.h * logPeriod a.prime < s) :
    ⊤ ≤ (A.loc v D).pull (feed F u w M) (P.eval v D d w B b) := by
  let T (_ : Unit) : Sheet c := ⟨c,u,1,0⟩
  let U : Sheet c := ⟨d,w,M,B.h⟩
  have ht : Derive F a D B T U := by
    obtain ⟨ε,hε,h⟩ : ∃ ε, 0 < ε ∧ D / exp B.x + B.h * logPeriod a.prime + ε = s :=
      ⟨_, sub_pos.mpr lt, add_sub_cancel ..⟩
    refine ⟨ε/2,by positivity,?_⟩
    filter_upwards [fast_uniform hM hf (ε/2) (by positivity), hM.bound.mem] with n hn hn'
    intro i
    refine ⟨fun _ => M n i, fun k => ?_, fun _ j => ⟨hn' (i,j),fun z hz => ?_⟩⟩
    · simp [T,U,Matrix.one_apply]
    · have hn := hn z hz i j
      have he : 0 ≤ D / exp B.x + B.h * logPeriod a.prime :=
        add_nonneg (by positivity) (mul_nonneg B.pos.le (logPeriod_pos _).le)
      constructor
      · refine hn.trans ?_
        rw [Scale.rad,exp_le_one_iff]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith only [h,hε,he])
      · intro _
        refine hn.trans ?_
        rw [Scale.rad,exp_le_exp,neg_mul,← mul_neg]
        simp only [U,T,sub_zero]
        exact mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)
  have e := P.row_le v hD a ok b lands hv hu B T U
    (fun _ => ⟨le_rfl,allowed_one F c le_rfl,le_rfl⟩) ⟨hw,hM,B.pos.le⟩ ht
  simpa [Lens.row,T,U,B.pos,FreqBox.resize] using e

lemma eval_closed (P : Pane A) (hD : 0 ≤ D) (B : FreqBox)
    (ha : B.Active v.p w) (b : Shade F) (X : (A.loc v D).Cut (wire F c w))
    (hx : ∀ h (hh : 0 < h), h < B.h → X ≤ P.eval v D c w (B.resize h hh) b) :
    X ≤ P.eval v D c w B b := by
  rw [← sup_eq_right]
  symm
  refine eq_of_codim le_sup_right ?_
  rw [P.codim_eval v hD c B ha]
  have ht : Tendsto (fun h => D * (b.units c * (h*B.len))) (𝓝[<] B.h)
      (𝓝 (D * (b.units c * B.μ))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.mul
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul tendsto_const_nhds)))
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT B.pos] with h hh
  have ha' : (B.resize h hh.1).Active v.p w :=
    (mul_le_mul_of_nonneg_right hh.2.le (logPeriod_pos _).le).trans ha
  exact (P.codim_eval v hD c _ ha' b).ge.trans (codim_anti (sup_le (hx h hh.1 hh.2)
    (P.anti v hD c (active_width_nonneg ha) ((B.resize_le_self hh.1).mpr hh.2.le) b)))

lemma fast_digit (P : Pane A) (hD : 0 ≤ D)
    (a : Route) (ok : a.tint.Good F) {b : Shade F} (lands : Lands a b)
    (hv : InPart v a.sec)
    (hu : 0 ≤ u) (hw : u ≤ w) {M : Mat c d} (hM : Allowed σ F (w-u) M)
    (hf : Fast a s M) (B : FreqBox) (ha : B.Active v.p w)
    (dur : D ≤ B.digitDur a.prime s) :
    (A.loc v D).push (feed F u w M) ⊤ ≤ P.eval v D d w B b := by
  refine P.eval_closed hD B ha _ _ fun h hh hl => Subobject.push_le_iff_le_pull.mpr
    (P.fast_test hD a ok lands hv hu hw hM hf _ ?_)
  rw [FreqBox.resize_h,FreqBox.resize_x]
  rw [FreqBox.digitDur,← div_le_iff₀' (exp_pos _)] at dur
  linarith only [dur,mul_lt_mul_of_pos_right hl (logPeriod_pos a.prime)]

lemma fast_radix (c : Coords σ) (a : Route) (s : ℝ) :
    Fast a s (radMap c a.prime s) := by
  intro z hz ε he
  refine Eventually.of_forall fun n i j => ?_
  rw [Scale.rad,radMap_entry]
  split
  · rw [map_pow,abs_base_prime hz.base_target,inv_pow_exp,exp_le_exp]
    refine (neg_le_neg (expo_lower σ a.prime n s)).trans ?_
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le) (by positivity)
  · rw [map_zero]
    positivity

lemma pole_sector (b : Sector) {z : AbsPlace} (h : Belongs z b) :
    b.pole (.inl z) = 1 := by
  cases b with
  | whole => rw [Sector.pole,Pole.atBase_inl]; rw [_root_.ite_eq_left]; exact h
  | single => rw [Sector.pole,Cell.pole_apply]; rw [_root_.ite_eq_left]; simpa [Belongs] using h

lemma fast_pin (c : Coords σ) (a : Route) (p : Pole) (hp : Pin F p)
    (he : ∀ z, Belongs z a.target → p (.inl z) = s) :
    Fast a s (scalar F c p) := by
  intro z hz ε hε
  have hna : ¬ z.IsArch := by simp [AbsPlace.IsArch,hz.base_target]
  have e := (hp.mat_scalar c).point z ε hε
  rw [Pole.sub_apply,Pole.smul_apply,Pole.H_inl,_root_.ite_eq_right hna,mul_zero,zero_sub,he z hz] at e
  exact e.mono fun n hn i j => hn (i,j)

lemma target_pin (a : Route) (ok : a.tint.Good F) (hs : 0 ≤ s) :
    Pin F (s • a.target.pole) :=
  ⟨smul_nonneg hs a.target.pole_nonneg, a.target.isPin_pole.smul s, (a.atLevel_target ok).smul s⟩

lemma digit_pin (P : Pane A) (hD : 0 ≤ D)
    (a : Route) (ok : a.tint.Good F) {b : Shade F} (lands : Lands a b)
    (hv : InPart v a.sec)
    (c) (B : FreqBox) (ha : B.Active v.p w) (hs : 0 ≤ s)
    (dur : D ≤ B.digitDur a.prime s) :
    (wirePin F c w (s • a.target.pole)).fmap (A.loc v D).inc ≤
      P.eval v D c w B b := by
  let p := s • a.target.pole
  have hp : Pin F p := target_pin a ok hs
  change (wirePin F c w p).fmap _ ≤ _
  rcases le_total w p.width with h|h
  · have hz : wirePin F c w p = ⊥ := by
      rw [← size_eq_zero,size_wirePin c w hp,posPart_eq_zero.mpr (sub_nonpos.mpr h),mul_zero]
    rw [hz,Subobject.fmap_bot]
    exact bot_le
  rw [← image_feed_scalar c hp (sub_sub_cancel w p.width),Subobject.fmap_image,
    ← Subobject.push_top]
  exact P.fast_digit hD a ok lands hv (sub_nonneg.mpr h) (sub_le_self _ hp.width)
    (hp.at_gap c (sub_sub_cancel w p.width))
    (fast_pin c a p hp (s := s) fun _ hz => by
      rw [show p = _ from rfl,Pole.smul_apply,pole_sector _ hz,mul_one]) B ha dur

lemma all_single (P : Pane A) (hD : 0 ≤ D) (c) (hw : 0 ≤ w) (B) (g) :
    P.eval v D c w B (.ofTint .all trivial) ≤ P.eval v D c w B (.single F g) := by
  apply P.le_single _ hD _ hw
  rw [Shade.colors_ofTint]
  exact Tint.mem_fiber_all _

lemma digit_radix (P : Pane A) (hD : 0 ≤ D) (c)
    (hu : 0 ≤ u) (hw : u ≤ w) (B : FreqBox) (ha : B.Active v.p w)
    (dur : D ≤ B.digitDur v.p (w-u)) (g) :
    (A.loc v D).push (radix F c v.p u w) ⊤ ≤ P.eval v D c w B (.single F g) :=
  (P.fast_digit hD (.whole v.p) trivial (lands_tint _ _) rfl hu hw
    (allowed_radMap F c v.p (sub_nonneg.mpr hw))
    (fast_radix c _ (w-u)) B ha dur).trans
      (P.all_single hD c (hu.trans hw) B g)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Pane
