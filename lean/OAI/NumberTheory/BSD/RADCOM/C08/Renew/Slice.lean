module
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.Task
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Twist
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.RawTask
public import OAI.NumberTheory.BSD.RADCOM.C07.PrSlot.Task
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Action

/-!
# Induced slices on slots

* `Plain.neutral`, `Plain.coded`.
* `Induces.hatted`: canonical hat slice realizes hatted endpoints.
  `.plain`: the explicit cylinder also works for plain slices.
  `.r`, `.d`: interval-object rank and degree for any such slices.
* `PhaseRF.Ready`: at test-profile and box slots apply the above,
  with shifted widths. Slice arrows on slot exits are epic.
* `LineInput`: rank and degree limits; new line targets neutral.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Coh Renew
variable {W : Coh} {G : QGroup}

namespace Renew
variable {s t : W.C.Slice}

theorem Plain.neutral (h : Plain s) : W.Neutral s.obj := by
  refine ⟨h.sat.obj, ?_, ?_⟩
  · rw [h.sat.d_obj, h.hi.eq, h.lo.eq, sub_self, zero_mul]
  · intro X x
    have le := h.lo.neutral.le (h.sat.reg_pull x)
    rw [h.sat.deg_pull x, h.lo.eq, add_zero] at le
    rwa [zero_mul]

theorem Plain.coded (h : Plain s) (Φ : CoreAction W G) [Φ.Basic] : Coded Φ s :=
  ⟨h.sat, h.lo.code Φ, h.hi.code Φ⟩

namespace Induces

variable {Φ : CoreAction W G} {S : W.C.Ob} {ρ : ℝ} {P : Profile G} {hat : Hat W}
  (h : Induces Φ S ρ P hat)

include h

theorem hatted (c : Coded Φ s) : Hatted S hat s (hatSlice S hat s) := by
  have lo := h.reg c.lo
  have hi := h.reg c.hi
  have le := h.mono c.lo c.hi (W.η.slice s).lo_le_hi
  exact ⟨lo.slice hi le, rfl, lo.eta_lo_slice hi le, lo.eta_hi_slice hi le⟩

theorem plain [W.Strict] (p : Plain s) : Hatted S hat s (S.whole * s) where
  sat := h.bundle.whole.mul p.sat
  host := rfl
  lo := by
    rw [h.clear p.lo, h.bundle.whole.eta_mul p.sat, W.eta_whole,
      p.sat.eta.lo_whole_mul]
  hi := by
    rw [h.clear p.hi, h.bundle.whole.eta_mul p.sat, W.eta_whole,
      Slice.hi_mul, Ob.hi_whole]

theorem r (c : Coded Φ s) (ht : Hatted S hat s t) :
    W.r t.obj = W.r s.obj * W.r S := by
  rw [c.sat.r_obj, ht.sat.r_obj, ht.hi, ht.lo, h.length c.hi, h.length c.lo]
  ring

theorem d (c : Coded Φ s) (ht : Hatted S hat s t) :
    W.d t.obj = W.r s.obj * W.d S + W.d s.obj * (ρ * P.comass) := by
  rw [c.sat.r_obj, c.sat.d_obj, ht.sat.d_obj, ht.hi, ht.lo, ht.host, h.deg c.hi, h.deg c.lo]
  ring

end Induces

namespace Hatted
variable {S : W.C.Ob} {hat : Hat W} (h : Hatted S hat s t)
include h

theorem lo_eq : t.lo = W.sat (S * s.host) (hat s.host (W.η.slice s).lo) := by
  rw [← h.sat.sat_lo, h.host, h.lo]

theorem hi_eq : t.hi = W.sat (S * s.host) (hat s.host (W.η.slice s).hi) := by
  rw [← h.sat.sat_hi, h.host, h.hi]

theorem exists_iso {u : W.C.Slice} (hu : Hatted S hat s u) :
    ∃ j, (j :ₒ t.obj ⟶ u.obj) ∧ j.Iso := by
  obtain ⟨j,o,i⟩ := h.sat.exists_over_iso hu.sat (h.host.trans hu.host.symm)
    (h.lo.trans hu.lo.symm) (h.hi.trans hu.hi.symm)
  exact ⟨j,o.obj,i⟩

end Hatted
end Renew

namespace PhaseRF

variable [W.Here] [EvalTheory] {S : GoodSet} (F : PhaseRF W S G)
  (R : Rotation (W.evalBase S) G) (s : W.C.Slice)

/-- Exit arrow on induced slice of box slot to profile slot. -/
@[expose] noncomputable def hatExit (B : Box) (P : Profile G) (w : ℝ) : W.C.Arr :=
  (F.boxSlice R s B w).act (F.hatSlice R s B P w) (F.prExit B P w * s.host.id)

namespace Ready
variable {F R s} (h : F.Ready R) {B : Box} {P : Profile G}
include h

theorem mark_box [KernelTheory] (B : Box) : F.Mark B B.profile :=
  ⟨h.k.test_box B,le_rfl⟩

variable [PrSlotTheory]

theorem rank_PS (hp : F.Mark B P) (w : ℝ) :
    W.r (F.PS B P w) = F.fam.ρ * P.mass := by
  rw [h.ps.rank hp.regular, inf_eq_left.mpr hp.le, show F.intensity = _ from h.haar,
    Intensity.m_haar]

theorem d_PS (hp : F.Mark B P) (w b : ℝ) :
    W.d (F.PS B P (w+b)) = W.d (F.PS B P w) + b * (F.fam.ρ * P.comass) := by
  rw [h.ps.d hp.regular, inf_eq_left.mpr hp.le, show F.intensity = _ from h.haar,
    Intensity.M_haar]

theorem hatSlice_box (s B w) :
    F.hatSlice R s B B.profile w = F.boxSlice R s B w := by
  rw [hatSlice, h.ps.PS_box]; rfl

variable [W.Scaled] [W.TorComplete] [HatTheory] (c : Coded R.rotor.action s)
include c

omit [PrSlotTheory] in
theorem hatted (hp : F.Mark B P) (w : ℝ) :
    Hatted (F.PS B P w) (F.hat R B P w) s (F.hatSlice R s B P w) :=
  (h.hats.indu hp w).hatted c

theorem r_hat (hp : F.Mark B P) (w : ℝ) :
    W.r (F.hatSlice R s B P w).obj = W.r s.obj * (F.fam.ρ * P.mass) := by
  rw [(h.hats.indu hp w).r c (h.hatted c hp w), h.rank_PS hp]

theorem d_hat (hp : F.Mark B P) (w b : ℝ) :
    W.d (F.hatSlice R s B P (w+b)).obj = W.r s.obj * W.d (F.PS B P w) +
      (W.d s.obj + b * W.r s.obj) * (F.fam.ρ * P.comass) := by
  rw [(h.hats.indu hp _).d c (h.hatted c hp _), h.d_PS hp]
  ring

variable [KernelTheory]

omit c in
theorem indu_box (B w) :
    Induces R.rotor.action (F.fam.S B w) F.fam.ρ B.profile (F.boxHat R B w) := by
  rw [← h.ps.PS_box]; exact h.hats.indu (h.mark_box B) w

theorem box_hatted (B w) :
    Hatted (F.fam.S B w) (F.boxHat R B w) s (F.boxSlice R s B w) :=
  (h.indu_box ..).hatted c

private theorem exit_hi (hp : F.Mark B P) (w : ℝ) :
    (F.prExit B P w * s.host.id).map (F.boxSlice R s B w).hi = (F.hatSlice R s B P w).hi := by
  rw [(h.box_hatted c ..).hi_eq, (h.hatted c hp ..).hi_eq]
  exact h.hats.exit hp w c.hi

theorem over_hatExit (hp : F.Mark B P) (w : ℝ) :
    (F.boxSlice R s B w).Over (F.hatSlice R s B P w) (F.prExit B P w * s.host.id)
      (F.hatExit R s B P w) := by
  apply Slice.Span.over
  have x := h.box_hatted c B w
  have y := h.hatted c hp w
  refine ⟨x.sat.valid, y.sat.valid, ?_, ?_, (h.exit_hi c hp w).le⟩
  · rw [x.host, y.host]
    exact (F.prExit_on ..).mul (by wt)
  · rw [x.lo_eq, y.lo_eq]
    exact (h.hats.exit hp w c.lo).le

theorem epi_hatExit (hp : F.Mark B P) (w : ℝ) :
    (F.hatExit R s B P w).Epi := by
  rw [(h.over_hatExit c hp w).epi_iff, h.exit_hi c hp]
  exact le_sup_left

end Ready
end PhaseRF

namespace Renew.LineInput
open Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
    [W.Here] {D : Coh} {L : Ultra U (fun _ => W) D}
    {Φ : CoreAction W G} {c : ι → ℝ} {s n : ι → W.C.Slice} {j : L.BLink} {t : ℝ}
    (h : LineInput Φ c s n j t)
include h

theorem tendsto_r : Tendsto (fun i => W.r (s i).obj) U (𝓝 1) := by
  obtain ⟨a,e,_,r⟩ := h.semi
  have lim := a.r
  rw [r] at lim
  apply lim.congr'
  filter_upwards [e] with i he
  rw [he, Place.r_shift]

theorem rank : D.r j.tgt = 1 := by
  have sub {f g : ι → W.G.Cut} (hfg : Tendsto (fun i => dist (f i) (g i)) U (𝓝 0)) :
      Tendsto (fun i => len (f i) - len (g i)) U (𝓝 0) :=
    squeeze_zero_norm (fun _ => abs_sub_le_d1 _ _) hfg
  apply tendsto_nhds_unique j.r
  have lim := h.tendsto_r.sub ((sub h.near.hi).sub (sub h.near.lo))
  rw [sub_self, sub_zero] at lim
  apply lim.congr'
  filter_upwards [h.src, h.code, h.plain] with i e u v
  rw [e, u.sat.r_obj, v.sat.r_obj]
  ring

variable [L.BundleLaws]

theorem tendsto_d :
    Tendsto (fun i => W.d (s i).obj + (c i - t) * W.r (s i).obj) U (𝓝 0) := by
  obtain ⟨a,e,semi,_⟩ := h.semi
  have lim := a.d.sub (a.r.const_mul t)
  rw [semi.eq, sub_self] at lim
  apply lim.congr'
  filter_upwards [e] with i he
  rw [he, Place.r_shift, Place.d_shift, W.place_weight]
  ring

theorem neutral : D.Neutral j.tgt := by
  have u : ∀ᶠ i in U, W.Neutral (j.src i) := by
    filter_upwards [h.plain, h.src] with i p e
    rw [e]; exact p.neutral
  refine neutral_iff.mpr ⟨j.bundle_tgt, ?_, ?_⟩
  · apply tendsto_nhds_unique j.d
    exact tendsto_const_nhds.congr' (u.mono fun _ p => p.eq.symm)
  · intro Y y
    obtain ⟨X,q⟩ := j.exists_recover y
    apply le_of_tendsto q.lim
    filter_upwards [q.ev, u] with i x p
    exact p.le x

variable [EvalTheory] [PhaseRF.PrSlotTheory] [HatTheory] [W.Scaled] [W.TorComplete]
  {S : GoodSet} {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G} {B : Box} {P : Profile G}

omit h in
theorem tendsto_d_hat (h : LineInput R.rotor.action c s n j t)
    (r : F.Ready R) (hp : F.Mark B P) (w : ℝ) :
    Tendsto (fun i => W.d (F.hatSlice R (s i) B P (w + (c i - t))).obj) U
      (𝓝 (W.d (F.PS B P w))) := by
  have l := (h.tendsto_r.mul_const (W.d (F.PS B P w))).add
    (h.tendsto_d.mul_const (F.fam.ρ * P.comass))
  rw [one_mul, zero_mul, add_zero] at l
  exact l.congr' (h.code.mono fun _ hi => (r.d_hat hi hp ..).symm)

end Renew.LineInput

/-! ### Tape sections: functoriality along tape arrows -/
namespace PhaseRF.Ready
variable [EvalTheory] [W.Here] [W.TorComplete] [W.Scaled]
  [InputThm] [C08.SectionTheory] [KernelTheory]
  {S : GoodSet} {R : Rotation (W.evalBase S) G} [R.rotor.Law] [R.rotor.HasTapes]
  {F F' : PhaseRF W S G} (h : F.Ready R)
  {A : W.C.Ob} {X} (c : R.rotor.action.Code A X)
include h c

theorem Γ_rad {p : Nat.Primes} (hp : p ∈ S) {u v} (hu : u ≤ v) :
    (W.η.arr (F.fam.tape.rad p u v * A.id)).comap (F.Γ R v A X) = F.Γ R u A X := by
  rwₒ [W.η.arr_mul, W.η.arr_id]
  exact ((h.input u).Γ_eq_kernel_comap (h.input v) c.core
    (W.η.arr_on (h.rf.valid.tape.rad p u v)) zero_lt_one
    (fun P _ _ => (h.k.comap_ker_rad hp hu P).symm)).symm

theorem Γ_hom (h' : F'.Ready R) {f} (hf : F.IsHom F' f) (w : ℝ) :
    (W.η.arr (f (.tape w) * A.id)).map (F.Γ R w A X) ≤ F'.Γ R w A X := by
  rwₒ [W.η.arr_mul, W.η.arr_id]
  exact (h.input w).map_kernel_Γ_le (h'.input w) c.core
    (W.η.arr_on (hf.fam.on (.tape w))) zero_lt_one
    (fun P _ _ => h.k.ker_hom h'.toValid hf w P)

end PhaseRF.Ready
end OAI.NumberTheory.BSD.RADCOM
