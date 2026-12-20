module

public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Criterion
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Wing
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Quota
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleSplit
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform
import Mathlib.Tactic.LinearCombination

/-!
# Bridges with slope laws and horizontal jets

Quota excess is expressed using slopes in order to have the tensor
inequality. We realize both this API and the light estimate on
horizontal packets here, using the same comparison of excess for
the kernel of an integral arrow with calls on the target.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

section Core
variable {W : Coh} [W.Core] {A B : W.C.Ob} {X Y : W.G.Cut}

private theorem bound (hx : W.Reg A X) {t c} :
    excess A t X ≤ c ↔ ∀ D, W.Reg A D → X ≤ D →
      W.qdeg A X - W.qdeg A D - t * (len D - len X) ≤ c := by
  rw [excess,hx.call_post_le_iff]
  refine forall_congr' fun D => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  suffices (W.D A).score t D - (W.D A).score t X =
      W.qdeg A X - W.qdeg A D - t * (len D - len X) by rw [this]
  change W.deg A D - t * len D - (W.deg A X - t * len X) = _
  unfold Coh.qdeg; ring

private theorem ker_call (ha : W.Bundle A) (hb : W.Bundle B) {f : W.C.Arr}
    (hf : f :ₒ A ⟶ B) (t : ℝ) :
    excess A t (W.η.arr f).ker ≤ (W.slope B).call t := by
  refine (bound (ha.reg_ker hf.src)).mpr ?_
  intro D hd hle
  rw [hb.slope_call]
  refine le_trans ?_ (hb.fullOn.score_le_H t (hd.map hb hf))
  have h := W.map_supermod hf hd hb.reg_bot
  rw [hb.deg_bot, add_zero, Arr.comap_bot, inf_of_le_right hle, bot_sup_eq] at h
  have e := (W.η.arr f).len_map_add (U := D) (by simpa [hf.src] using hd.le)
  rw [inf_of_le_right hle] at e
  change _ ≤ W.deg B _ - t * len _
  unfold Coh.qdeg
  linear_combination h + t * e

public theorem provideQuota : Quota where
  bound hx := bound hx
  tensor {W} _ {A B X Y} hx hy u v := by
    have on := (W.proj_on A X).mul (W.proj_on B Y)
    have h := ker_call (hx.bundle.mul hy.bundle)
      (hx.bundle_post.mul hy.bundle_post) on (u+v)
    rw [Coh.TensorCompat.mul hx.bundle_post hy.bundle_post, W.η.arr_mulT,
      hx.eta_proj, hy.eta_proj, Arr.ker_mul, Ob.ker_proj hx.le, Ob.ker_proj hy.le,
      Ob.src_proj, Ob.src_proj] at h
    refine h.trans ((SLaw.call_mul_le _ _ u v).trans_eq ?_)
    rw [hx.bundle_post.slope_mass, hy.bundle_post.slope_mass, hx.r_post, hy.r_post,
      mul_comm ((W.slope (W.post A X)).call u)]
    rfl

private theorem ker_semi {t : ℝ} (ha : W.Bundle A) (hb : W.Semi B t) {f : W.C.Arr}
    (hf : f :ₒ A ⟶ B) (he : (W.η.arr f).Epi) (u : ℝ) :
    excess A u (W.η.arr f).ker ≤ max (t-u) 0 * W.r A := by
  refine (ker_call ha hb.bundle hf u).trans ?_
  have hr : W.r B ≤ W.r A := by
    have h := (W.η.arr f).len_le_src
    change len (W.η.arr f).im ≤ _ at h
    rwa [he.im, (W.η.arr_on hf).src, (W.η.arr_on hf).tgt] at h
  rw [hb.bundle.slope_call, hb.bundle.fullOn.H_le_iff]
  intro X hx
  change W.Reg B X at hx
  have h := mul_le_mul (le_max_left (t-u) 0) ((len_mono hx.le).trans hr)
    X.len_nonneg (le_max_right ..)
  change W.deg B X - u*len X ≤ _
  linear_combination hb.le hx + h

end Core

section Jet
variable [JetLaw] (W : Coh) [W.Coords] (E : Curve) (c : ℝ)

private def wings : Wing W E where
  amb := W.unary 0 c
  pkt := W.jet E 0 c

private theorem light (m : Move E) {e : ℝ} (he : 0 < e) (he' : e < c) :
    Light (W.unary 0 c) c m (fun n => W.jet E 0 c (m.point n) e) := by
  let : Quota := provideQuota
  let t n := E.jetCost c (m.point n) e
  have ht : Tendsto (fun n => t n / m.height n) highFilter (𝓝 c) := by
    simp only [t, Curve.jetCost, add_div, mul_div_assoc c]
    have h := m.height_limit.const_mul c
    rw [mul_one] at h
    rw [show (𝓝 c) = 𝓝 (c + 0) by rw [add_zero]]
    exact h.add (tendsto_const_nhds.div_atTop m.high)
  have hg := ((ht.sub_const c).max (tendsto_const_nhds (x := 0))).mul_const (W.r (W.unary 0 c))
  rw [sub_self,max_self,zero_mul] at hg
  have hp := m.high.eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (hp.mono (fun n hn => div_nonneg (excess_nonneg (W.reg_jet ..) _) hn.le)) ?_
  filter_upwards [hp] with n hn
  obtain ⟨hb,f,hf,he,hker⟩ := W.arrow_jet E 0 (m.point n) he he'.le
  rw [← hker]
  refine (div_le_div_of_nonneg_right (ker_semi (W.bundle_unary ..) hb hf he _) hn.le).trans_eq ?_
  rw [mul_div_right_comm, ← max_div_div_right hn.le, sub_div,
    mul_div_cancel_right₀ _ hn.ne', zero_div]

private theorem wing_laws (hc : 0 < c) : (wings W E c).Laws c where
  pos := hc
  bundle := W.bundle_unary ..
  rank := (W.r_unary 0 c).trans (max_eq_left hc.le)
  reg _ _ := W.reg_jet ..
  anti _ := W.jet_antitone ..
  size P z := by
    change W.r (W.unary 0 c) - len (W.jet E 0 c P z) ≤ max z 0
    rw [W.r_unary,max_eq_left hc.le,W.len_jet]
    exact sub_le_comm.mp (le_max_left ..)
  light := light W E c
  contact := by
    intro p hp F s P Q l δ e D hp' hq' _ he hd _ hD
    rw [hD, ← he]
    exact W.contact_jet E 0 c hp s hp' hq' _ hd.le
  interpolate := by
    intro p hp F s k R P l z d e D X hr hP hl hcloud hz hz' hd _ hD
    rw [hD]
    exact W.interpolation_jet E 0 c hp s hP hr hl hcloud.others hcloud.one hz hz' hd

end Jet

public theorem provideCriterion
    [JetLaw] [DuoTheory] [ThreePoint] : Criterion where
  diagonal := by
    intro W _ E F σ w a Ps h B hu c hc u t s d htest tests ht
    let D : Duo W E := {
      Ps := Ps
      B := B
      a := a
      c := c
      V := kites F σ w B
      H := wings W E c
      v := h.laws B
      light := ThreePoint.light h B
      h := wing_laws W E c hc
    }
    have heq : D.gen = F.dbAmbient B w c := W.η.ob_mulT ..
    rw [← heq]
    exact DuoTheory.result D hu htest.h_pos htest ht

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
