module

public import OAI.NumberTheory.BSD.C14.Separate.Envelope
import OAI.NumberTheory.BSD.C03.Place.Cylinder
import OAI.NumberTheory.BSD.C03.Form.ShiftPrice
import OAI.NumberTheory.BSD.C14.Dual.TensorFlat
import OAI.NumberTheory.BSD.C14.Dual.Strict
import OAI.NumberTheory.BSD.C03.Slope.HN
import OAI.NumberTheory.BSD.Cat.Grid.Complete

/-!
# Fresh clear factor comparison, and conclusion of pricing

Let `U` be a clear dual cut on `L`; write `T` for the corresponding
primal quotient. A comparison of rectangles with factor `U` to
levels in a flag on `K ⊗ L` transfers to the global prices by
the map to `K ⊗ T`: the relation is exactly that this map pulls
back the rectangles with unrestricted second factor to sublevels
in the flag on `K ⊗ L`.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate
open ShaFiniteness Stage Obj AC HeckeWeil.AR OrderDual
open scoped HeckeWeil.AR.DualLen
variable {A : AC} [A.Tensor] {K L T B : A.Bundle}

private lemma tile_cyl (v : A.Place) (K T : A.Bundle) (a b : ℝ) (U : K.Cut) :
    v.tile (K ⊗ᵦ T) a b (U ⊗ₛ ⊤) = (v.tile K a b U).tens 0 := by
  rw [Place.tile_eq, Place.tile_eq, ← tensRight_cut, v.spec_cyl, v.embed_cyl,
    BarePlace.Lat.tens_shift_left]

private lemma integral_cyl (v : A.Place) {x : F B.Cut} {y : F K.Cut}
    (hx : v.ValidFlag B x) (hy : v.ValidFlag K y) (f : B ⟶ᵦ K ⊗ᵦ T)
    (h : ∀ s, f.fiber.map (scut x s) ≤ scut y s ⊗ₛ ⊤) :
    (v.flag B x).Integral ((v.flag K y).tens 0) f.fiber := by
  refine hx.induct (fun w => w.Integral ((v.flag K y).tens 0) f.fiber)
    (fun le hi => hi.mono le le_rfl)
    (fun hi hj => (BarePlace.Lat.sup_integral_iff ..).mpr ⟨hi,hj⟩)
    (fun hi => v.integral_of_shift_forall_pos hi) ?_
  intro s
  obtain ⟨a,ha⟩ := hy.covers s
  refine ⟨a,BarePlace.Lat.Integral.mono ?_ le_rfl (BarePlace.Lat.tens_mono ha le_rfl)⟩
  rw [← tile_cyl]
  apply v.integral_tile f.integral
  rw [cut_eq_iInf_scut y, ← Cut.cross_bot, Cut.iInf_cross]
  refine le_iInf fun t => ?_
  rw [Cut.iInf_cross]
  refine le_iInf fun ht => ?_
  rw [Cut.cross_bot]
  exact (f.fiber.map_mono (cut_le_scut _ ht)).trans (h t)

private lemma mist_cyl (v : A.Place) {x : F K.DCut} {y : F B.DCut}
    (hx : Simple x) (hy : Simple y) (f : B ⟶ᵦ K ⊗ᵦ T) {t : ℝ}
    (h : ∀ r, f.fiber.dmap (cut x r ⊗ᵈ ⊤) ≤ cut y (r+t)) :
    (mist v B y).Integral ((shift (mist v K x) (-t)).tens 0) f.fiber := by
  have valid := v.validFlag_simple (B := K) ((simple_undualF _).mpr hx)
  rw [mist, mist, Place.flag, Place.flag, ← valid.laminate_shift]
  apply integral_cyl v (v.validFlag_simple ((simple_undualF _).mpr hy)) (valid.shift (-t)) f
  intro s
  rw [scut_undualF, scut_shift, scut_undualF]
  have h' := h (-(s - -t))
  rw [show -(s - -t) + t = -s by ring] at h'
  apply Obj.Hom.map_le.mpr
  rw [← Cut.cross_bot, ← ofDual_top, ← DCut.ofDual_tens]
  exact h'

omit [A.Tensor] in
set_option backward.isDefEq.respectTransparency false in
private lemma clear_rep {U : L.DCut} (h : L.DClear U) :
    ∃ T : A.Bundle, T.Neutral ∧ ∃ f : L ⟶ᵦ T, f.fiber.dmap ⊤ = U := by
  let f := L.proj (ofDual U) h.dgood
  have lo := f.integral.slopesGE (ofDual U).proj_surjective
    (Bundle.Semistable.slopesGE h.neutral)
  refine ⟨_, (Bundle.semistable_iff_slopes _).mpr ⟨?_, lo⟩, f, ?_⟩
  · simpa only [Bundle.SlopesLE, Bundle.SlopesGE, Bundle.put_eq, h.dgood.mass_quot,
      h.fee_eq_zero, sub_zero, zero_mul, add_zero] using lo
  · rw [Obj.Hom.dmap_top, Bundle.proj_fiber, Cut.drange_proj, toDual_ofDual]

variable [A.Conv] {V : Type} [Fintype V] (s : StageLights A V)

private lemma cylinder {p : V → F K.DCut} {q : V → F B.DCut} {t : ℝ}
    (f : B ⟶ᵦ K ⊗ᵦ T) (ht : T.Neutral) (hp : Offer K p) (hq : Offer B q)
    (h : ∀ i x, f.fiber.dmap (cut (p i) x ⊗ᵈ ⊤) ≤ cut (q i) (x+t)) (x : ℝ) :
    f.fiber.dmap (cut (forecast s K p) x ⊗ᵈ ⊤) ≤ cut (forecast s B q) (x+t) := by
  have hi : (weather s B q).form.Integral ((shift (weather s K p) (-t)).form.tens T.form)
      f.fiber := by
    change (weather s B q).Integral ((shift (weather s K p) (-t)).tens 0) f.fiber
    rw [weather, weather, ← s.splits.merge_shift, ← s.splits.merge_zero, ← s.splits.merge_tens,
      s.splits.integral_merge_iff]
    exact fun i => mist_cyl _ (hp.simple i) (hq.simple i) f (h i)
  have := hlevel_map hi (x+t)
  rw [hlevel_right ht, add_zero, forecast_hlevel _ hp, add_neg_cancel_right,
    ← tally_cut hq.neutral] at this
  exact this

public theorem open_market : Nonempty (Shop s) := by
  refine ⟨{
    pay := forecast s
    zero := forecast_zero s
    trace := forecast_trace s
    arrow := fun f => forecast_arrow s f
    external := ?_
    cheap := forecast_cheap s
    cheap_pair := fun f => forecast_cheap_pair s f
    shadow := fun l _ q hB hK lo hi simple => envelope l q simple hB hK lo hi }⟩
  intro K L p q U t hp hq hu h x
  obtain ⟨T,ht,f,rfl⟩ := clear_rep hu
  have e (X : K.DCut) : (K.id ⊗ₕᵦ f).fiber.dmap (X ⊗ᵈ ⊤) = X ⊗ᵈ f.fiber.dmap ⊤ := by
    rw [Bundle.Hom.tens_fiber, Bundle.id_fiber, Obj.Hom.dmap_tens, Obj.Hom.id_dmap]
  rw [← e]
  apply cylinder s _ ht hp hq
  intro i y
  rw [e]
  exact h i y

end OAI.NumberTheory.BSD.C14.Separate
