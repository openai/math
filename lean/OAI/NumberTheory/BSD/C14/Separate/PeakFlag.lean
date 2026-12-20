module

public import OAI.NumberTheory.BSD.C14.Separate.Shop
public import OAI.NumberTheory.BSD.C03.Form.LatTensor
public import OAI.NumberTheory.BSD.C03.Slope.Conv
import OAI.NumberTheory.BSD.Prob.Energy.Closed
import OAI.NumberTheory.BSD.C03.Form.TensorMaps
import OAI.NumberTheory.BSD.Prob.Degree.Opt
public import OAI.NumberTheory.BSD.C05.Flags.Dual
public import OAI.NumberTheory.BSD.C03.Form.Merge
public import OAI.NumberTheory.BSD.C03.Tiles.Maps
import OAI.NumberTheory.BSD.C14.Dual.TensorFlat
import OAI.NumberTheory.BSD.C03.Place.ShiftSlope
import OAI.NumberTheory.BSD.C03.Slope.BundleGrid

/-!
# HN dual levels of forms

For a lattice on a neutral bundle, assemble them into a (bounded)
square-integrable flag.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate
open ShaFiniteness Stage Obj AC HeckeWeil.AR OrderDual
open scoped HeckeWeil.AR.DualLen

variable {A : AC} {B T : A.Bundle} {X Y : A.G.Obj} {v : A.BarePlace}

@[expose] def hlevel (M : A.Form X) (x : ℝ) : X.DCut :=
  toDual (M.bundle.strict (-x))

lemma hlevel_antitone (M : A.Form X) : Antitone (hlevel M) :=
  fun _ _ h => M.bundle.antitone_strict (neg_le_neg h)

lemma hlevel_map {M : A.Form X} {N : A.Form Y} {f : X ⟶ₒ Y}
    (h : M.Integral N f) (x : ℝ) :
    f.dmap (hlevel N x) ≤ hlevel M x :=
  Obj.Hom.map_le.mp (Bundle.Integral.map_strict_le h _)

lemma hlevel_bargain {M : A.Form X} {f : B.fiber ⟶ₒ X}
    (h : B.form.Integral M f) (x : ℝ) :
    Bargain B (-x) (f.dmap (hlevel M x)) := by
  have hi : B.Integral M.bundle f := by
    rw [← Bundle.form_integral, M.bundle_form]; exact h
  exact Bargain.dmap_strict_integral hi _

lemma hlevel_anti {M N : A.Form X} (h : M ≤ N) (x : ℝ) : hlevel N x ≤ hlevel M x := by
  have := hlevel_map (show M.Integral N X.id from h) x
  simpa using this

lemma hlevel_bundle (B : A.Bundle) (x : ℝ) : hlevel B.form x = toDual (B.strict (-x)) := by
  have := B.bundleIso.map_strict (-x)
  unfold hlevel
  simp at this
  exact congrArg toDual this.symm

lemma hlevel_shift (v : A.BarePlace) (M : A.Form X) (t x : ℝ) :
    hlevel (v.shift t M) x = hlevel M (x + v.n * t) := by
  have := hlevel_bundle (v.tw t M.bundle) x
  rw [v.form_tw, M.bundle_form, v.strict_tw, ← neg_add'] at this
  exact this

section
variable [A.Tensor] [A.Conv] {t : ℝ}

lemma hlevel_left (ht : T.Semistable t) (M : A.Form X) (x : ℝ) :
    hlevel (T.form.tens M) x = ⊤ ⊗ᵈ hlevel M (x+t) := by
  have := hlevel_bundle (T ⊗ᵦ M.bundle) x
  rw [Bundle.tens_form, M.bundle_form, ht.strict_tens_left] at this
  apply ofDual.injective
  rw [DCut.ofDual_tens, ofDual_top, Obj.Cut.bot_cross, this, hlevel, ← neg_add']
  rfl

lemma hlevel_right (ht : T.Semistable t) (M : A.Form X) (x : ℝ) :
    hlevel (M.tens T.form) x = hlevel M (x+t) ⊗ᵈ ⊤ := by
  have := hlevel_bundle (M.bundle ⊗ᵦ T) x
  rw [Bundle.tens_form, M.bundle_form, ht.strict_tens_right] at this
  apply ofDual.injective
  rw [DCut.ofDual_tens, ofDual_top, Obj.Cut.cross_bot, this, hlevel, ← neg_add']
  rfl

end

-- Finiteness of square energy here is elementary: HN slopes are bounded on both sides.
open Set MeasureTheory in
private lemma finite_of_bounded {a b : ℝ} (hl : B.SlopesGE a) (hu : B.SlopesLE b) :
    B.D.Finite := by
  let c := max (-a) b
  apply Degree.finite_iff_area.mpr
  apply IntegrableOn.mono_set (t := Icc 0 c ∪ Ici c)
  apply IntegrableOn.union
  · exact (B.D.continuous_call.add (B.D.continuous_put.comp continuous_neg)).integrableOn_Icc
  · refine (integrableOn_zero).congr_fun ?_ measurableSet_Ici
    intro t ht
    change 0 = B.call t + B.put (-t)
    rw [(hu.mono ((le_max_right ..).trans ht)).call_eq,
      (hl.mono (neg_le.mp ((le_max_left ..).trans ht))).put_eq, add_zero]
  · intro t ht
    exact (le_total t c).imp (fun h => ⟨(mem_Ioi.mp ht).le,h⟩) id

private lemma lat_finite (h : B.Neutral) (L : v.Lat B) : L.bundle.D.Finite := by
  obtain ⟨a,b,lo,hi⟩ := L.near
  have ilo : (v.tw a B).Integral L.bundle B.fiber.id := by
    rw [← Bundle.form_integral, v.form_tw, L.bundle_form]
    exact lo
  have ihi : L.bundle.Integral (v.tw b B) B.fiber.id := by
    rw [← Bundle.form_integral, v.form_tw, L.bundle_form]
    exact hi
  have ss (t) : (v.tw t B).Semistable (v.n * t) := by
    rwa [v.semistable_tw, sub_self]
  exact finite_of_bounded (ilo.slopesGE Function.surjective_id (ss _).slopesGE)
    (ihi.slopesLE Function.injective_id (ss _).slopesLE)

/-- Dual HN flag after a lattice change on a neutral bundle. -/
def tally (L : v.Lat B) : F B.DCut :=
  dualF L.bundle.D.probe

lemma tally_cut (h : B.Neutral) (L : v.Lat B) (x : ℝ) :
    cut (tally L) x = hlevel L.form x := by
  have opt (t) := L.bundle.closed_D.opt_cut (lat_finite h L) t
  rw [tally, cut_dualF, hlevel]
  exact congrArg toDual
    (L.bundle.closed_D.strictBetween_eq_iSup L.bundle.good_bot bot_le opt (-x)).symm

lemma tally_len (h : B.Neutral) (L : v.Lat B) :
    len (tally L) = -(v.n * len L) := by
  rw [tally, len_dualF, (lat_finite h L).len_probe]
  change -L.bundle.price ⊤ = _
  rw [Bundle.price_top]
  change -L.form.mass = _
  rw [L.mass_eq, h.1, zero_mul, zero_add]

lemma tally_anti (h : B.Neutral) : Antitone (tally (B := B) (v := v)) := by
  intro L N le
  refine HeckeWeil.AR.le_iff_cut.mpr fun x => ?_
  rw [tally_cut h, tally_cut h]
  exact hlevel_anti le x

lemma tally_anchor (h : B.Neutral) (hv : v.n = 1) (t : ℝ) :
    tally (anchor t : v.Lat B) = anchor (-t) := by
  apply cut_ext; intro x
  rw [tally_cut h, BarePlace.Lat.form_anchor, hlevel_shift, hv, one_mul, hlevel_bundle,
    Bundle.Semistable.strict h, cut_anchor]
  by_cases hx : x ≤ -t
  · rw [ite_eq_left hx, ite_eq_right (by linarith), toDual_bot]
  · rw [ite_eq_right hx, ite_eq_left (by linarith), toDual_top]

variable [A.Tensor]

lemma integral_flag_scut (w : A.Place) (f : B ⟶ᵦ T)
    {x : F B.Cut} {y : F T.Cut} (hx : Simple x) (hy : Simple y)
    (h : ∀ t, f.fiber.map (scut x t) ≤ scut y t) :
    (w.flag B x).Integral (w.flag T y) f.fiber := by
  apply w.integral_flag (w.validFlag_simple hx) (w.validFlag_simple hy) f.integral
  intro t
  rw [cut_eq_iInf_scut y]
  exact le_iInf₂ fun s hs => (f.fiber.map_mono (cut_le_scut x hs)).trans (h s)

@[expose] def mist (w : A.Place) (K : A.Bundle) (p : F K.DCut) : w.Lat K :=
  w.flag K (undualF p)

section
variable (w : A.Place) (K : A.Bundle) {p q : F K.DCut}

lemma mist_integral {y : F T.DCut} (f : K ⟶ᵦ T)
    (hp : Simple p) (hy : Simple y)
    (h : ∀ t, f.fiber.dmap (cut y t) ≤ cut p t) :
    (mist w K p).Integral (mist w T y) f.fiber := by
  apply integral_flag_scut w f ((simple_undualF _).mpr hp) ((simple_undualF _).mpr hy)
  intro t
  rw [scut_undualF, scut_undualF]
  exact Obj.Hom.map_le.mpr (h _)

lemma mist_anchor (x : ℝ) : mist w K (anchor x) = anchor (-x) := by
  rw [mist, undualF_anchor, w.flag_anchor]

private lemma valid_mist (hp : Simple p) : w.ValidFlag K (undualF p) :=
  w.validFlag_simple ((simple_undualF _).mpr hp)

lemma mist_len (hp : Simple p) : len (mist w K p) = -len p :=
  (valid_mist w K hp).len.trans (len_undualF p)

lemma mist_anti (hp : Simple p) (hq : Simple q) (h : p ≤ q) :
    mist w K q ≤ mist w K p :=
  (valid_mist w K hq).mono (valid_mist w K hp) (undualF_le_undualF_iff.mpr h)

lemma mist_bounds (hp : Simple p) (hb : Boxed p) :
    anchor (-1) ≤ mist w K p ∧ mist w K p ≤ anchor 1 := by
  constructor
  · rw [← mist_anchor]; exact mist_anti _ _ hp (simple_anchor _) hb.2
  · convert mist_anti w K (simple_anchor _) hp hb.1 using 1
    rw [mist_anchor, neg_neg]

end

variable {V : Type} [Fintype V] (s : StageLights A V)

@[expose] def weather (K : A.Bundle) (p : V → F K.DCut) : s.root.Lat K :=
  s.splits.merge K (fun i => mist (s.place i) K (p i))

@[expose] def forecast (K : A.Bundle) (p : V → F K.DCut) : F K.DCut :=
  tally (weather s K p)

lemma forecast_zero (K : A.Bundle) (h : K.Neutral) :
    forecast s K (fun _ => 0) = 0 := by
  simp only [← anchor_zero, forecast, weather, mist_anchor, s.splits.merge_anchor,
    tally_anchor h s.n, neg_zero]

variable {K : A.Bundle} {p : V → F K.DCut}

lemma forecast_trace (hp : Offer K p) :
    len (forecast s K p) = ∑ i, (s.place i).n * len (p i) := by
  rw [forecast, tally_len hp.neutral, weather, s.splits.len_merge,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [mist_len _ _ (hp.simple i), mul_neg, neg_neg]

lemma forecast_arrow {q : V → F T.DCut} (f : K ⟶ᵦ T)
    (hp : Offer K p) (hq : Offer T q)
    (h : ∀ i t, f.fiber.dmap (cut (q i) t) ≤ cut (p i) t) (x : ℝ) :
    f.fiber.dmap (cut (forecast s T q) x) ≤ cut (forecast s K p) x := by
  rw [forecast, forecast, tally_cut hp.neutral, tally_cut hq.neutral]
  apply hlevel_map
  exact (s.splits.integral_merge_iff f _ _).mpr fun i =>
    mist_integral _ _ f (hp.simple i) (hq.simple i) (h i)

lemma weather_lower (hp : Offer K p) (hb : ∀ i, Boxed (p i)) :
    0 ≤ shift (weather s K p) 1 := by
  have lo : anchor (-1) ≤ weather s K p := by
    rw [weather, ← s.splits.merge_anchor, s.splits.merge_le_merge]
    exact fun i => (mist_bounds _ _ (hp.simple i) (hb i)).1
  refine le_trans ?_ (shift_mono 1 lo)
  simp [anchor, shift_shift]

lemma forecast_hlevel (hp : Offer K p) (z x : ℝ) :
    hlevel (shift (weather s K p) z).form x = cut (forecast s K p) (x+z) := by
  rw [BarePlace.Lat.form_shift, hlevel_shift, s.n, one_mul,
    forecast, tally_cut hp.neutral]

lemma forecast_cheap (hp : Offer K p) (hb : ∀ i, Boxed (p i))
    (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Bargain K 3 (cut (forecast s K p) x) := by
  have hi : K.form.Integral (shift (weather s K p) 1).form K.fiber.id :=
    weather_lower s hp hb
  have h := hlevel_bargain hi (x-1)
  rw [forecast_hlevel _ hp, sub_add_cancel, Obj.Hom.id_dmap] at h
  exact h.mono (by linarith only [hx.1])

variable [A.Conv]

lemma forecast_pair (hp : Offer K p) (f : B ⟶ᵦ T) {c} (ht : T.Semistable c)
    (z x : ℝ) :
    (f.fiber ⊗ₕ K.fiber.id).dmap
      (hlevel (T.form.tens (shift (weather s K p) z).form) (x-z-c))
    = f.fiber.drange ⊗ᵈ cut (forecast s K p) x := by
  rw [hlevel_left ht, sub_add_cancel, forecast_hlevel _ hp, sub_add_cancel,
    Obj.Hom.dmap_tens, Obj.Hom.dmap_top, Obj.Hom.id_dmap]

lemma forecast_cheap_pair (f : B ⟶ᵦ T) {c} (ht : T.Semistable c) (hc : c ≤ 1)
    (hp : Offer K p) (hb : ∀ i, Boxed (p i))
    (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Bargain (B ⊗ᵦ K) 3 (f.fiber.drange ⊗ᵈ cut (forecast s K p) x) := by
  rw [← forecast_pair s hp f ht 1]
  refine (hlevel_bargain ?_ _).mono (by linarith only [hc,hx.1])
  rw [Bundle.tens_form]
  exact f.formIntegral.tens (weather_lower s hp hb)

end OAI.NumberTheory.BSD.C14.Separate
