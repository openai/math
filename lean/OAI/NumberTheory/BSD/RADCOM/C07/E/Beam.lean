module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Local
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Arrows

/-!
# Local phase beams

`ray` combines projection to shorter duration with crossing
to a destination box; commutes with evaluation. We calculate
leakage of tape and slot cuts into ray kernels, after applying a mask.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Arr

namespace Sheet.LocLen
variable {C : Sheet} (ℓ : C.LocLen)


lemma gap_to_inf {U : C.Cut} (hu : ℓ.Local U) (V V' : C.Cut) :
    ℓ.gap U (V ⊓ V') ≤ ℓ.gap U V + ℓ.gap U V' := by
  simpa only [inf_idem] using ℓ.gap_inf_le hu hu V V'

lemma Congr.gap_ker_eq [C.Reg] {ℓ : C.LocLen} {f g : C.Arr} (h : ℓ.Congr f g)
    {U : C.Cut} (hu : ℓ.Local U) (hu' : U ≤ f.src.full) :
    ℓ.gap U f.ker = ℓ.gap U g.ker := by
  have H := (h.comp_right (f.src.incl U)).arr_eq (by
    rw [im_comp, Ob.im_incl hu']
    exact hu.map _)
  rw [arr, arr, im_comp, im_comp, Ob.im_incl hu'] at H
  rw [ker, ker, ← ℓ.gap_map _ hu hu',
    ← ℓ.gap_map _ hu (by rw [← h.par.1]; exact hu'), gap_bot, gap_bot]
  exact H

end Sheet.LocLen

namespace PhaseRF

/-- Validity of combined crossing/suffix from M at D to B at d
with exponent n (band shift from destination back to source). -/
structure Fit (p : Nat.Primes) (M : Box) (D : ℝ) (B : Box) (d : ℝ) (n : ℤ) : Prop where
  nonneg : 0 ≤ d
  le : d ≤ D
  cross : Box.Cross p d M B
  translate : B.translate (n * logPrime p) ≤ M


namespace Fit

open Filter

variable {p : Nat.Primes} {M B : Box} {D d : ℝ} {n : ℤ}

lemma eventually (p : Nat.Primes) (I : Band) (hD : 0 ≤ D) (n : ℤ) (B : Box)
    (h : B.band.translate (n * logPrime p) ≤ I) :
    ∀ᶠ t in atTop, Fit p (I.box t) D B D n := by
  let c := logPrime p * min B.nuLo I.nuLo
  have hc : 0 < c := mul_pos (logPrime_pos _) (by positivity)
  filter_upwards [eventually_ge_atTop B.h, eventually_ge_atTop (D / c + B.h)]
    with t ht ht'
  have : B.translate (n * logPrime p) ≤ I.box t := ⟨h, ht.trans (le_max_left ..)⟩
  refine ⟨hD, le_rfl, Box.Cross.of_translate n this ?_, this⟩
  exact (div_le_iff₀' hc).mp (le_sub_iff_add_le.mpr (ht'.trans (le_max_left ..)))

lemma weaker (h : Fit p M D B d n) {A : Box} (le : A ≤ B) {b}
    (hb : 0 ≤ b) (hd : b ≤ d) :
    Fit p M D A b n :=
  ⟨hb, hd.trans h.le, (h.cross.right le).mono hd,
    ((Box.translate_le_translate_iff _).mpr le).trans h.translate⟩

lemma thinner {I : Band} {a} (h : Fit p M D (I.box a) d n)
    {a'} (ha : a' ≤ a) {b} (hb : 0 ≤ b) (hd : b ≤ d) :
    Fit p M D (I.box a') b n :=
  h.weaker (A := I.box a') ⟨le_rfl, max_le_max ha le_rfl⟩ hb hd

end Fit


variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} (F : PhaseRF W S G)
  (p : S) (w : ℝ)

local notation "v" => W.place p.val

abbrev LT (d : ℝ) := (v).red d (F.fam.T w)

abbrev LS (d : ℝ) (B : Box) := (v).red d (F.fam.S B w)

abbrev eva (d : ℝ) (B : Box) := (v).redArr d (F.fam.eval B w)

abbrev dropT (D d : ℝ) := (v).down D d (F.fam.T w)

/-- Specialized tape kernel. -/
abbrev specKer (d : ℝ) (P : Profile G) := (v).spec d (F.fam.T w) (F.ker w P)

/-- Combined crossing and shortening duration. -/
def ray (M : Box) (D : ℝ) (B : Box) (d : ℝ) :=
  F.fam.cross p d M B w ⊚ (v).down D d (F.fam.S M w)


@[wt] lemma src_ray (M D B d) : (F.ray p w M D B d).src = F.LS p w D M := by
  rw [ray, src_comp, (v).src_down]

@[wt] lemma tgt_ray (M D B d) : (F.ray p w M D B d).tgt = F.LS p w d B := by
  rw [ray, tgt_comp, (F.fam.cross_on ..).2]

lemma dropT_on {D d} (hd : 0 ≤ d) (hD : d ≤ D) :
    F.dropT p w D d :ₒ F.LT p w D ⟶ F.LT p w d :=
  (v).down_on hd hD _

lemma dropT_self (d) : F.dropT p w d d = (F.LT p w d).id :=
  (v).down_self ..

variable {F}

lemma Valid.eva_on (h : F.Valid) (d B) :
    F.eva p w d B :ₒ F.LT p w d ⟶ F.LS p w d B :=
  (v).redArr_on d (h.rf.valid.eval B w)


variable {p} {M B : Box} {D d : ℝ} {n : ℤ}

lemma Valid.epi_ray (h : F.Valid) (q : Fit p.val M D B d n) :
    (F.ray p w M D B d).Epi := by
  apply (h.rf.epi_cross p.property q.nonneg q.cross w).comp ((v).epi_down ..)
  rw [((v).down_on q.nonneg q.le _).2, (F.fam.cross_on ..).1]

lemma Valid.ray_eva (h : F.Valid) (q : Fit p.val M D B d n) :
    F.ray p w M D B d ⊚ F.eva p w D M =
      F.eva p w d B ⊚ F.dropT p w D d := by
  unfold ray eva dropT
  rw [comp_assoc, (v).down_redArr q.nonneg q.le (h.rf.valid.eval ..),
    ← comp_assoc, (h.rf.isCross p.property q.nonneg q.cross).eval]

variable (F) [EvalTheory] (ω : (W.place p.val).Ev)

lemma localLT (hd : 0 ≤ d) : ω.len.Local (F.LT p w d).full :=
  ω.local_full ((v).local_red hd _)

lemma localLS (hd : 0 ≤ d) (B : Box) : ω.len.Local (F.LS p w d B).full :=
  ω.local_full ((v).local_red hd _)


/-- Mask translated to destination (destination z ↦ source z * a^n). -/
def back (a : Z G) (n : ℤ) (U : Set (Z G)) : Set (Z G) :=
  (· * a^n) ⁻¹' U

omit [EvalTheory] in
lemma measurableSet_back (a : Z G) (n : ℤ) {U : Set (Z G)} (h : MeasurableSet U) :
    MeasurableSet (back a n U) :=
  h.preimage (by fun_prop)

omit [EvalTheory] in
@[simp] lemma back_zero (a : Z G) (U : Set (Z G)) : back a 0 U = U := by
  simp [back]

variable {F} {R : Rotation (W.evalBase S) G} [LocalTheory] {U : Set (Z G)}

local notation "a" => R.α (Sigma.mk p ω)

namespace Seeded

variable (h : F.Seeded R)

include h

/-- Ray transports masks. -/
lemma congr_ray (q : Fit p.val M D B d n) (hU : MeasurableSet U) :
    ω.len.Congr
      (F.loc p d B w (back a n U) ⊚ F.ray p w M D B d)
      (F.ray p w M D B d ⊚ F.loc p D M w U) := by
  rw [ray, ← comp_assoc, comp_assoc (F.fam.cross ..), ←
    (h.toValid.local p.property (q.nonneg.trans q.le)).down q.nonneg q.le M w hU,
    ← comp_assoc]
  apply LocLen.Congr.comp_right
  refine LocLen.Congr.of_len (by wt) ?_ ?_
  · rw [src_comp, (F.fam.cross_on ..).1]
    exact F.localLS w ω q.nonneg M
  · have := h.transport.loc_cross p.property q.nonneg ω q.cross q.translate w
      (measurableSet_back a n hU)
    simpa [back, ← Set.preimage_comp, Function.comp_def] using this


variable [KernelTheory]

/-- Leak of a masked slot cut to a ray kernel is leak of its ray
image to the destination piece. -/
lemma gap_ray (q : Fit p.val M D B d n) (hU : MeasurableSet U)
    {X : W.C.Cut} (hX : X ≤ (F.LS p w D M).full) :
    ω.len.gap X ((F.loc p D M w U).comap (F.fam.crossKer p w M D B d)) =
      ω.len.gap ((F.ray p w M D B d).map X)
        (F.locSlotKer p d B w (B.profile.piece (back a n U))) := by
  have hx := (F.localLS w ω (q.nonneg.trans q.le) M).of_le hX
  have H := h.toValid.k.loc p.property q.nonneg
  rw [ω.len.gap_map _ hx (by rwa [src_ray]),
    H.piece _ _ _ (measurableSet_back _ _ hU), H.box]
  change ω.len.gap X ((F.loc ..).comap (F.ray p w M D B d).ker) =
    ω.len.gap X ((F.ray ..).comap (F.loc ..).ker)
  rwₒ [← ker_comp, ← ker_comp]
  exact ((h.congr_ray w ω q hU).gap_ker_eq hx (by rwa [src_comp, src_ray])).symm


lemma gap_ray_eva (q : Fit p.val M D B d n) (hU : MeasurableSet U) (X : W.C.Cut) :
    ω.len.gap ((F.eva p w D M).map X)
        ((F.loc p D M w U).comap (F.fam.crossKer p w M D B d)) =
      ω.len.gap ((F.eva p w d B).map ((F.dropT p w D d).map X))
        (F.locSlotKer p d B w (B.profile.piece (back a n U))) := by
  have hx := (F.eva p w D M).map_le_full X
  rw [(h.toValid.eva_on ..).2] at hx
  rw [h.gap_ray w ω q hU hx, ← map_comp, h.toValid.ray_eva w q, map_comp]

/-- Feeding a tape condition into a masked ray.
The evaluated slot image lies (modulo nulls) in the masked kernel. -/
lemma feed (q : Fit p.val M D B D n) (hU : MeasurableSet U)
    {P : Profile G} (hP : B.profile.piece (back a n U) ≤ P)
    {X : W.C.Cut} (hX : X ≤ F.specKer p w D P) :
    ω.len.gap ((F.eva p w D M).map X)
      ((F.loc p D M w U).comap (F.fam.crossKer p w M D B D)) = 0 := by
  rw [h.gap_ray_eva w ω q hU, dropT_self, Ob.map_id]
  have k := h.toValid.k.loc p.property q.nonneg
  exact ω.len.gap_of_le (((F.eva p w D B).map_mono
    (inf_le_left.trans hX)).trans ((k.eval ..).trans (k.anti B w hP)))

end Seeded


omit [LocalTheory]
namespace Valid

variable (h : F.Valid)

include h

omit [EvalTheory] in
lemma eva_le (d B X) :
    (F.eva p w d B).map X ≤ (F.LS p w d B).full := by
  simpa only [(h.eva_on ..).2] using (F.eva p w d B).map_le_full X

lemma local_eva (hd : 0 ≤ d) (B X) :
    ω.len.Local ((F.eva p w d B).map X) :=
  (F.localLS w ω hd B).of_le (h.eva_le ..)

variable [KernelTheory]

omit [EvalTheory] in
lemma specKer_le (hd : 0 ≤ d) (P : Profile G) :
    F.specKer p w d P ≤ (F.LT p w d).full :=
  (W.extended p.val).spec_le hd (h.k.host_ker ..)

lemma local_specKer (hd : 0 ≤ d) (P : Profile G) :
    ω.len.Local (F.specKer p w d P) :=
  (F.localLT w ω hd).of_le (h.specKer_le w hd P)

end Valid

omit [EvalTheory] in
lemma piece_back_rt (B : Box) (x : Z G) (n : ℤ) (hU : MeasurableSet U) :
    (B.profile.piece (back x n U)).rt (x^n) =
      (B.translate ((x^n).t)).profile.piece U := by
  classical
  rw [B.profile_translate]
  ext z
  simp only [Profile.rt_apply, Profile.piece_apply _ hU,
    Profile.piece_apply _ (measurableSet_back x n hU), Set.indicator]
  simp only [back, Set.mem_preimage, inv_mul_cancel_right]

end PhaseRF
end OAI.NumberTheory.BSD.RADCOM
