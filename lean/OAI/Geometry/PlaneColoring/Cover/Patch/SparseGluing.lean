module

public import OAI.Geometry.PlaneColoring.StationaryLaw
public import Mathlib.Data.ZMod.Basic

/-!
# Gluing sparse changes

Patch together regular covers changed on widely spaced balls.
-/

@[expose] public section

noncomputable section

open Set Filter _root_.Topology TopologicalSpace _root_.MeasureTheory
open scoped ENNReal
namespace OAI.Geometry.PlaneColoring.Cover

namespace Patch
open Metric

lemma closure_interior {x : ℂ} {A B : Set ℂ} (h : A =ᶠ[𝓝 x] B) :
    x ∈ closure (interior A) ↔ x ∈ closure (interior B) := by
  have hc : ((interior A)ᶜ : Set ℂ) =ᶠ[𝓝 x] ((interior B)ᶜ : Set ℂ) := by
    filter_upwards [eventually_eventually_nhds.mpr h] with y hy
    exact propext (not_congr (EventuallyEqSet.mem_interior_iff hy))
  simpa only [interior_compl, mem_compl_iff, not_iff_not] using hc.mem_interior_iff

/-- A family of sets which locally agrees with a regular cover on every
ball of radius 2 is itself a regular cover. -/
def ofLocal (f : Color → Set ℂ)
    (h : ∀ x, ∃ H : Cover, ∀ y ∈ ball x 2, ∀ a, f a =ᶠ[𝓝 y] H a) :
    Cover where
  region := f
  cover x := by
    obtain ⟨H,hx⟩ := h x
    obtain ⟨a,ha⟩ := H.cover x
    exact ⟨a, (hx x (mem_ball_self (by norm_num)) a).mem_iff.self_of_nhds.mpr ha⟩
  regular a := by
    ext x
    obtain ⟨H,hx⟩ := h x
    have e := hx x (mem_ball_self (by norm_num)) a
    rw [closure_interior e, H.regular]
    exact e.mem_iff.self_of_nhds.symm
  unique := by
    intro x a b ha hb
    obtain ⟨H,hx⟩ := h x
    have e := hx x (mem_ball_self (by norm_num))
    exact H.unique ((e a).mem_interior_iff.mp ha) ((e b).mem_interior_iff.mp hb)
  proper := by
    intro x y a hx hy hu
    obtain ⟨H,he⟩ := h x
    have hym : y ∈ ball x 2 := by rw [mem_ball, dist_comm, hu]; norm_num
    exact H.proper ((he x (mem_ball_self (by norm_num)) a).mem_interior_iff.mp hx)
      ((he y hym a).mem_interior_iff.mp hy) hu

abbrev Coset (N : ℕ) := ZMod N × ZMod N

def red (N : ℕ) : Site →+ Coset N where
  toFun z := (z.1,z.2)
  map_zero' := by simp
  map_add' := by simp

variable {N : ℕ}

lemma far {z w : Site} (h : red N z = red N w) (hne : z ≠ w) :
    (N : ℝ) ≤ dist (Site.vec z) (Site.vec w) := by
  have e : red N (z-w) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨p,hp⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z-w).1 N).mp (congrArg Prod.fst e)
  obtain ⟨q,hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z-w).2 N).mp (congrArg Prod.snd e)
  have eq : z-w = N • ((p,q) : Site) := Prod.ext (by simpa using hp) (by simpa using hq)
  have hn : ((p,q) : Site) ≠ 0 := fun he => sub_ne_zero.mpr hne (by rw [eq, he, smul_zero])
  have hh := Site.dist_vec_lower hn
  rw [map_zero, dist_zero_right] at hh
  rw [dist_eq_norm, ← map_sub, eq, map_nsmul, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
  exact le_mul_of_one_le_right (by positivity) ((by norm_num : (1:ℝ) ≤ 3).trans hh)

/-- Data to be glued: background cover, one replacement per site, agreed
off its ball. All covers in global coordinates. -/
abbrev Data (r : ℝ) :=
  {p : Cover × (Site → Cover) //
    ∀ z, AgreeOff (closedBall (Site.vec z) r) (p.2 z) p.1}

variable {r : ℝ} (hN : 2 * (r + 2) < N)

def Here (r : ℝ) (c : Coset N) (x : ℂ) (z : Site) : Prop :=
  red N z = c ∧ dist x (Site.vec z) ≤ r

def sets (c : Coset N) (p : Data r) (a : Color) : Set ℂ :=
  {x | (∀ z, Here r c x z → x ∈ p.val.2 z a) ∧
    ((¬∃ z, Here r c x z) → x ∈ p.val.1 a)}

lemma sets_out {c : Coset N} (p : Data r) (a : Color) {x : ℂ}
    (h : ¬∃ z, Here r c x z) : x ∈ sets c p a ↔ x ∈ p.val.1 a :=
  ⟨fun hx => hx.2 h, fun hx => ⟨fun z hz => (h ⟨z,hz⟩).elim, fun _ => hx⟩⟩

include hN

lemma unique {c : Coset N} {x : ℂ} {z w : Site}
    (hz : Here (r+2) c x z) (hw : Here (r+2) c x w) : z = w := by
  by_contra h
  have hd := dist_triangle (Site.vec z) x (Site.vec w)
  rw [dist_comm (Site.vec z) x] at hd
  linarith [far (hz.1.trans hw.1.symm) h, hz.2, hw.2]

omit hN in
lemma here_mono {c : Coset N} {x y : ℂ} {z : Site} (hy : y ∈ ball x 2)
    (hz : Here r c y z) : Here (r+2) c x z :=
  ⟨hz.1, (dist_triangle _ y _).trans (by
    rw [mem_ball, dist_comm] at hy
    linarith [hz.2])⟩

lemma sets_in {c : Coset N} (p : Data r) (a : Color) {x : ℂ} {z : Site}
    (hz : Here r c x z) : x ∈ sets c p a ↔ x ∈ p.val.2 z a := by
  refine ⟨fun hx => hx.1 z hz, fun hx => ⟨?_, fun hn => (hn ⟨z,hz⟩).elim⟩⟩
  intro w hw
  have hs := mem_ball_self (x := x) (show (0:ℝ) < 2 by norm_num)
  exact unique hN (here_mono hs hz) (here_mono hs hw) ▸ hx

lemma local_model (c : Coset N) (x : ℂ) :
    ∃ f : Data r → Cover, Continuous f ∧
      ∀ p y, y ∈ ball x 2 → ∀ a, y ∈ sets c p a ↔ y ∈ f p a := by
  by_cases h : ∃ z, Here (r+2) c x z
  · obtain ⟨z,hz⟩ := h
    refine ⟨fun p => p.val.2 z, by fun_prop, fun p y hy a => ?_⟩
    by_cases hn : ∃ w, Here r c y w
    · obtain ⟨w,hw⟩ := hn
      cases unique hN hz (here_mono hy hw)
      exact sets_in hN p a hw
    · exact (sets_out p a hn).trans (p.property z y (fun e => hn ⟨z,hz.1,e⟩) a).symm
  · refine ⟨fun p => p.val.1, by fun_prop, fun p y hy a => sets_out p a ?_⟩
    rintro ⟨z,hz⟩
    exact h ⟨z, here_mono hy hz⟩

-- Explicit hN binding for def
def glue (hN : 2 * (r + 2) < N) (c : Coset N) (p : Data r) : Cover :=
  ofLocal (sets c p) (by
    intro x
    obtain ⟨f,_,hf⟩ := local_model hN c x
    refine ⟨f p, fun y hy a => ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hy] with t ht using propext (hf p t ht a))

lemma continuous_glue (c : Coset N) : Continuous (glue hN c) := by
  refine continuous_of_isClosed fun a => ⟨isOpen_iff_mem_nhds.mpr ?_⟩
  rintro ⟨p,x⟩ hx
  obtain ⟨f,hfc,hf⟩ := local_model hN c x
  have hs := mem_ball_self (x := x) (show (0:ℝ) < 2 by norm_num)
  have hc : IsClosed {q : Data r × ℂ | q.2 ∈ f q.1 a} :=
    isClosed_mem_of (hfc.comp continuous_fst) continuous_snd a
  have hn : x ∉ f p a := mt (hf p x hs a).mpr hx
  filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hs),
    hc.isOpen_compl.mem_nhds (x := (p,x)) hn] with q hq hq'
  exact mt (hf q.1 q.2 hq a).mp hq'

omit hN
def Change (r : ℝ) (f : Cover → Cover) : Prop :=
  ∀ H, AgreeOff (closedBall 0 r) (f H) H

def inFrame {f : Cover → Cover} (hf : Change r f) (H : Cover) : Data r :=
  ⟨⟨H, fun z => (f (H.shift (Site.vec z))).shift (-Site.vec z)⟩, by
    intro z x hx a
    have hn : x + -Site.vec z ∉ closedBall (0 : ℂ) r := by
      simpa [dist_eq_norm, sub_eq_add_neg] using hx
    rw [mem_shift, hf _ _ hn, mem_shift, neg_add_cancel_right]⟩

def patch (hN : 2 * (r + 2) < N) (c : Coset N) {f : Cover → Cover} (hf : Change r f)
    (H : Cover) : Cover := glue hN c (inFrame hf H)

variable {f : Cover → Cover}

include hN
lemma patch_in {c : Coset N} (hf : Change r f) (H : Cover) (a : Color)
    {x : ℂ} {z : Site} (hz : Here r c x z) :
    x ∈ patch hN c hf H a ↔ x + -Site.vec z ∈ f (H.shift (Site.vec z)) a :=
  sets_in hN _ _ hz

lemma patch_out {c : Coset N} (hf : Change r f) (H : Cover) (a : Color)
    {x : ℂ} (h : ¬∃ z, Here r c x z) :
    x ∈ patch hN c hf H a ↔ x ∈ H a :=
  sets_out _ _ h

lemma patch_zero (hf : Change r f) (H : Cover) {x : ℂ} (hx : x ∈ closedBall 0 r) (a : Color) :
    x ∈ patch hN 0 hf H a ↔ x ∈ f H a := by
  have hz : Here r (0 : Coset N) x 0 := ⟨map_zero _, by simpa using hx⟩
  simpa using patch_in hN hf H a hz

lemma patch_id (c : Coset N) (hf : Change r id) (H : Cover) :
    patch hN c hf H = H := by
  ext a x
  by_cases h : ∃ z, Here r c x z
  · obtain ⟨z,hz⟩ := h
    rw [patch_in hN _ _ _ hz]
    simp
  · exact patch_out hN _ _ _ h

lemma patch_shift (c : Coset N) (hf : Change r f) (H : Cover) (w : Site) :
    patch hN (c - red N w) hf (H.shift (Site.vec w)) = (patch hN c hf H).shift (Site.vec w) := by
  ext a x
  rw [mem_shift]
  have he (z) : Here r (c - red N w) x z ↔ Here r c (x + Site.vec w) (z+w) := by
    simp [Here, eq_sub_iff_add_eq]
  by_cases h : ∃ z, Here r (c - red N w) x z
  · obtain ⟨z,hz⟩ := h
    rw [patch_in hN _ _ _ hz, patch_in hN _ _ _ ((he z).mp hz),
      Cover.shift_shift, map_add, neg_add_rev, ← add_assoc, add_neg_cancel_right]
  · have h' : ¬∃ z, Here r c (x + Site.vec w) z := by
      rintro ⟨z,hz⟩
      exact h ⟨z-w, (he _).mpr (by simpa using hz)⟩
    rw [patch_out hN _ _ _ h, patch_out hN _ _ _ h', mem_shift]

lemma patch_measurable (c : Coset N) (hf : Change r f) (hm : Measurable f) :
    Measurable (patch hN c hf) := by
  have hframe : Measurable (inFrame hf) :=
    Measurable.subtype_mk (measurable_id.prodMk (Measurable.of_eval fun z =>
      (continuous_shift _).measurable.comp (hm.comp (continuous_shift _).measurable)))
  exact (continuous_glue hN c).measurable.comp hframe

lemma patch_tendsto (c : Coset N) {f : ℕ → Cover → Cover} (hf : ∀ n, Change r (f n))
    (ht : ∀ H, Tendsto (fun n => f n H) atTop (𝓝 H)) (H : Cover) :
    Tendsto (fun n => patch hN c (hf n) H) atTop (𝓝 H) := by
  have hi : Change r id := fun _ _ _ _ => Iff.rfl
  have ht' : Tendsto (fun n => inFrame (hf n) H) atTop (𝓝 (inFrame hi H)) :=
    tendsto_subtype_rng.mpr (tendsto_const_nhds.prodMk_nhds
      (tendsto_pi_nhds.mpr fun z => ((continuous_shift _).tendsto _).comp (ht _)))
  rw [show 𝓝 H = 𝓝 (patch hN c hi H) by rw [patch_id]]
  exact ((continuous_glue hN c).tendsto _).comp ht'

end OAI.Geometry.PlaneColoring.Cover.Patch
