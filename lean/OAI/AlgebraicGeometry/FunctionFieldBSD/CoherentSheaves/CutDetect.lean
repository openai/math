module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutFiltration
import OAI.NumberTheory.Transcendence.Geo.Log.Pole
import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Integral
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.NumberTheory.Transcendence.Geo.QC.Push

/-!
# Nonvanishing via cut layers

Two nonzero sections tensor to a nonzero section if their vanishing orders,
measured with respect to the cut filtration, add to less than the thickness.
We give a version using late vanishings. This is used for rank-one detection.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open scoped TensorProduct

namespace IsPowFlat

variable {R S M N P Q : Type*} [CommRing R] [CommRing S]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
  [Module R M] [Module R N] [Module S P] [Module S Q]

lemma tmul_ne_zero [Module.Free R M] [IsDomain S] [Module.IsTorsionFree S Q]
    {s : R} {d a b : ℕ} (h : IsPowFlat N s d)
    (hab : a+b < d) {f : R →+* S} (hs : f s = 0)
    {m : M} {n : N} (u : M →ₛₗ[f] P) (v : N →ₛₗ[f] Q)
    (hm : u m ≠ 0) (hn : v n ≠ 0) :
    (s^a • m) ⊗ₜ[R] (s^b • n) ≠ 0 := by
  intro e
  apply hm
  let B := Module.Free.chooseBasis R M
  rw [← B.linearCombination_repr m, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [u.map_smulₛₗ, ← B.coord_apply]
  suffices f (B.coord i m) = 0 by rw [this, zero_smul]
  have h0 := congrArg (fun z => TensorProduct.lid R N ((B.coord i).rTensor N z)) e
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul, map_zero] at h0
  rw [mul_smul, smul_comm (B.coord i m), ← mul_smul, ← pow_add] at h0
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  obtain ⟨z, hz⟩ := (h (a := k+1) (b := a+b) (by omega) _).mp h0
  have := congrArg v hz
  simp only [v.map_smulₛₗ, map_mul, hs, pow_succ, mul_zero, zero_smul] at this
  exact (smul_eq_zero.mp this.symm).resolve_right hn

end IsPowFlat

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} {M : X.Mod}

lemma VB.eval_ne_zero [IsIntegral X] (h : M.VB) {e : M.Sections} (he : e ≠ 0)
    (x : X) : e x () ≠ 0 :=
  fun hx => he (h.sections_stalk_injective x hx)

namespace PowFlat

variable {Y : Scheme.{0}} [IsIntegral Y] {s : X.Raw} {L : X.Line} {d : ℕ}
  {i : Y ⟶ X} {N : Y.Mod} {u : Map i.map𝒪 M N}

/-- Leading term data: layer with a nonzero section, with order detected
in every stalk along the cut. -/
lemma leading (hm : M.PowFlat s d) (hs : L.Reg s) (hi : i.IsHypersurface s)
    (hu : u.IsBC) (hN : N.VB) {e : M.Sections} (he : e ≠ 0) :
    ∃ k : ℕ, k < d ∧ Nontrivial (N.twist (i.lineMap L ^ (-(k:ℤ)))).Sections ∧
      ∀ y : Y, ∃ m : M (i y), e (i y) () = s (i y)^k • m ∧ u y m ≠ 0 := by
  have := hi.closed
  by_contra h
  suffices ∀ k ≤ d, ∀ x, e x () ∈ (M.cutSub (s^k)).stalk x by
    apply he
    specialize this d le_rfl
    rw [hm.cutSub_last] at this
    ext x
    have := this x
    rw [Sub.bot_stalk] at this
    exact this
  intro k hk
  induction k with
  | zero =>
    intro x
    rw [pow_zero, cutSub_one, Sub.top_stalk]
    trivial
  | succ k ih =>
    specialize ih (by omega)
    let e' : (M.cutSub (s^k)).mod.Sections :=
      ⟨fun x _ => ⟨e x (), ih x⟩, fun _ _ hx => e.map hx⟩
    obtain ⟨w, hw⟩ := hm.shortExact_layer hs hi hu hk
    let N' := N.twist (i.lineMap L ^ (-(k:ℤ)))
    let z : N'.Sections := (N'.counit i).sections (w.sections e')
    by_cases hz : z = 0
    · have hz' : w.sections e' = 0 :=
        (N'.isPush_counit i).bijective_sections.injective (by rw [map_zero]; exact hz)
      intro x
      have hx : w x (e' x ()) = 0 := congrArg (fun v => v.app x ()) hz'
      obtain ⟨v, hv⟩ := (hw.exact x _).mp hx
      change (e' x ()).val ∈ _
      rw [← hv]
      exact v.2
    · exfalso
      refine h ⟨k, hk, ⟨⟨_,_,hz⟩⟩, fun y => ?_⟩
      obtain ⟨m, em⟩ := exists_of_mem_cutSub (ih (i y))
      refine ⟨m, em.symm, ?_⟩
      rw [Ne, hi.exact_stalk hu y m]
      rintro ⟨m, rfl⟩
      apply (show N'.VB from hN.twist _).eval_ne_zero hz y
      have hmem : e (i y) () ∈ (M.cutSub (s ^ (k+1))).stalk (i y) :=
        (hs.pow _).cut.mem_cutSub.mpr ⟨m, by rw [pow_succ, Pi.mul_apply, mul_smul]; exact em⟩
      have hw' : w (i y) (e' (i y) ()) = 0 :=
        (hw.exact _ _).mpr ⟨⟨_, hmem⟩, rfl⟩
      change N'.counit i y (w (i y) (e' (i y) ())) = 0
      rw [hw', map_zero]

/-- If the second half of layers have no sections, two nonzero sections
tensor nontrivially, in fact at every stalk along the cut. -/
lemma tmul_ne_zero {M' : X.Mod} {N' : Y.Mod} {u' : Map i.map𝒪 M' N'}
    (hm : M.PowFlat s d) (hm' : M'.PowFlat s d)
    (hs : L.Reg s) (hi : i.IsHypersurface s)
    (hu : u.IsBC) (hu' : u'.IsBC)
    (hM : M.VB) (hM' : M'.VB)
    (hn : ∀ k : ℕ, d ≤ 2*k → k < d →
      Subsingleton (N.twist (i.lineMap L ^ (-(k:ℤ)))).Sections)
    (hn' : ∀ k : ℕ, d ≤ 2*k → k < d →
      Subsingleton (N'.twist (i.lineMap L ^ (-(k:ℤ)))).Sections)
    {e : M.Sections} {e' : M'.Sections} (he : e ≠ 0) (he' : e' ≠ 0) (y : Y) :
    e (i y) () ⊗ₜ[X.Os (i y)] e' (i y) () ≠ 0 := by
  obtain ⟨a, ha, na, fa⟩ := hm.leading hs hi hu (hu.vb hM) he
  obtain ⟨b, hb, nb, fb⟩ := hm'.leading hs hi hu' (hu'.vb hM') he'
  have ha' : ¬_ := fun h => not_nontrivial_iff_subsingleton.mpr (hn a h ha) na
  have hb' : ¬_ := fun h => not_nontrivial_iff_subsingleton.mpr (hn' b h hb) nb
  obtain ⟨m, em, nm⟩ := fa y
  obtain ⟨n, en, nn⟩ := fb y
  rw [em, en]
  have : Module.Free (X.Os (i y)) (M (i y)) := (hM (i y)).free
  have : Module.Free (Y.Os y) (N' y) := ((hu'.vb hM') y).free
  exact (hm' (i y)).tmul_ne_zero (S := Y.Os y) (by omega) (congrFun hi.eq_zero y) (u y) (u' y) nm nn

end PowFlat

end OAI.NumberTheory.Transcendence.ModSh
