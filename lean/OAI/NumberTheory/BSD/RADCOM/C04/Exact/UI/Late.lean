module

public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI.Kernel
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI.Codim
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.PlaceArr

/-!
# Kernel proposals meet the completion criterion

Specializations through limit lines agree with limits of local kernels:
inclusion plus no missing length, via asymptotic local surjectivity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.TestRF
open Sheet Filter Topology

variable {ι : Type*} {U : Ultrafilter ι}
  {W : ι → Coh} [∀ i, (W i).Here] {V : Coh} [V.Here]
  {P : GoodSet} {X : ∀ i, (W i).C.RF} {R : V.C.RF} {c : ℝ}

variable [Small.{1} ι] [UPTheory] {L : Limit U W V}

variable (h : TestRF U P X R c)

variable {T : V.C.Radial} (a : L.Cover (fun i => (X i).tape) T)
variable (lines : ∀ p : Nat.Primes, L.Lines (fun i => (W i).place p) (V.place p))

variable {p : Nat.Primes}

include h

theorem spec_K (hp : p ∈ P) {d : ℝ} (hd : 0 ≤ d)
    {B : Box} {w : ℝ} (hw : B.h * logPrime p ≤ w) :
    ((lines p).red hd (a.pt w)).Cut
      (fun i => (((W i).place p).redArr d ((X i).eval B w)).ker)
      ((V.place p).spec d (T.obj w) (K a B w)) := by
  have r := (h.bound_K a hp hw).1
  have spec := (lines p).spec_reg hd (a.pt w) (h.cut_K a B w)
    ((h.reg_evalKer B w).mono fun _ b => b.dom _) r
  refine spec.of_ge ?_ ?_ ?_
  · filter_upwards [h.valid,h.bundle_T w,h.bundle_S B w] with i hi t s
    exact ((W i).place p).le_ker_red hd (hi.eval ..) t s
  · filter_upwards [h.valid] with i hi
    change _ ≤ (((W i).place p).red d ((X i).T w)).full
    wt
  · change Tendsto _ _ (𝓝 (V.charge.codim ((V.place p).red d (T.obj w))
      ((V.place p).spec d (T.obj w) (K a B w))))
    rw [Charge.codim,charge_obj,Place.d_red _ hd r.bundle,(r.dom _).charge_spec hd,
      place_weight,one_mul,← mul_sub]
    change Tendsto _ _ (𝓝 (d * (V.η.ob (T.obj w)).codim (K a B w)))
    exact (h.codim_K a hp hw).symm ▸ h.red_eval_codim hp hd hw

include lines

theorem lower_K (hp : p ∈ P) {B : Box}
    {s : ℝ} (hs : 0 ≤ s) {w : ℝ} (hw : B.h * logPrime p ≤ w + s) :
    ((V.place p).redArr (B.lowDepth p s) (T.rad p w (w+s))).im ≤
      (V.place p).spec (B.lowDepth p s) (T.obj (w+s)) (K a B (w+s)) := by
  have hd := B.lowDepth_nonneg p s
  refine ((a.rad p w (w+s)).red (lines p) hd).im.mono (h.spec_K a lines hp hd hw) ?_
  filter_upwards [h.laws, h.sharp B hp (le_add_of_nonneg_right (a := w) hs)] with i hi r
  rw [add_sub_cancel_left] at r
  rwₒ [← Place.vanishes_comp,(hi.eval_hom B).rad]
  exact (((W i).place p).vanishes_iff _ r.on.tgt |>.mpr r.lower).pre (by wt)

theorem late {b : ℝ} (bound : R.Bound b) : T.LateKernels P b (K a) := by
  obtain ⟨p₀,hp₀⟩ := P.exists_mem
  refine {
    tape := h.tape a
    reg := fun B => (eventually_ge_atTop _).mono fun _ hw => (h.bound_K a hp₀ hw).1
    codim := fun B => (eventually_ge_atTop (B.h * logPrime p₀)).mono fun _ hw => by
      rw [h.codim_K a hp₀ hw,h.tape_mult a]
    bound := fun B => (eventually_ge_atTop (B.h * logPrime p₀)).mono fun w hw => by
      rw [h.tape_mult a,mul_assoc c,mul_assoc c]
      exact (h.bound_K a hp₀ hw).2.trans (mul_le_mul_of_nonneg_left (bound B w) h.nonneg)
    radix := fun B => .of_forall fun _ p _ _ _ => h.radix_K a B p _ _
    mono := fun l => .of_forall (h.mono_K a l)
    period := ?_
    crossing := ?_
    lower := fun B _ hp _ hs => (eventually_ge_atTop _).mono fun _ hw =>
      h.lower_K a lines hp hs (hw.trans (le_add_of_nonneg_right hs))
  }
  · intro p hp t κ _ _ A part
    filter_upwards [eventually_ge_atTop (t * logPrime p),
      eventually_all.mpr (fun j => eventually_ge_atTop ((A j).h * logPrime p))] with w hw l
    rw [h.tape_mult a]
    exact (h.codim_period hp part hw (lines p) a
      (fun j => h.spec_K a lines hp zero_le_one (l j))).ge
  · intro p hp d hd B A ha
    filter_upwards [eventually_ge_atTop (B.h * logPrime p), eventually_ge_atTop (A.h * logPrime p)]
      with w u v
    exact (h.spec_K a lines hp hd u).mono (h.spec_K a lines hp hd v) (h.crossing hp hd ha w)

end OAI.NumberTheory.BSD.RADCOM.Coh.TestRF
