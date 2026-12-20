module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Joint
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic

/-!
# Period consequences: local epimorphisms

At any good prime, the other radices on slots are local isomorphisms.
Hence in reductions the joint evaluation in the period condition remains
epic as we increase width (by another radix). Gives

* local epi for single-slot evaluation, in active width range;
* local epi for slot restrictions;
* local epi for joint slot restriction in a subdivision (later, local iso).

No length arguments in this file.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table

open Filter

theorem IsHom.epi_rad {C : Sheet} {X Y : C.Radial} {m} (hm : X.IsHom Y m)
    (hy : Y.Valid)
    {p u v} (he : (m u).Epi) (hs : (Y.rad p u v).Epi) :
    (m v).Epi :=
  Arr.Epi.of_comp ((hm.rad p u v).symm ▸ hs.comp he (by wt))

namespace PeriodRF

variable {W : Coh} [W.Here] {F : W.C.RF} {P : GoodSet} (h : F.PeriodRF P)
  {p : Nat.Primes} (hp : p ∈ P)
include h hp

local notation "R" p:arg d:arg => Ob.tensorLeft (Coh.Place.tape (Coh.place W p) d)

theorem isoRad (B : Box) {q : Nat.Primes} (hq : q ∈ P) (hne : p ≠ q)
    {d : ℝ} (hd : 0 ≤ d) :
    ((R p d).table (F.slot B)).IsoRad q :=
  fun _ _ hu ↦ h.other B hp hq hne hu d hd

theorem tailSep (B : Box) {d : ℝ} (hd : 0 ≤ d) :
    ((R p d).table (F.slot B)).TailSep := by
  obtain ⟨q,hq,ne⟩ := P.exists_mem_ne p
  exact (h.isoRad hp B hq ne.symm hd).tailSep ((h.valid.slot B).map _)

theorem localEpi_joint {t : ℝ} {ι : Type} [Finite ι] {A : ι → Box}
    (part : Box.Period p t A) {w : ℝ} (hw : t * logPrime p ≤ w) :
    (W.place p).LocalEpi (F.joint A w) := by
  intro d hd
  obtain ⟨q,hq,ne⟩ := P.exists_mem_ne p
  exact ((h.joint_hom A).map (R p d) h.valid.tape (by wt)).epi_rad
    ((F.valid_slotsRadial A).map _) ((h.period hp part d hd).epi)
    ((h.valid.slots_isoRad _ A q (fun _ ↦ h.isoRad hp _ hq ne.symm hd) hw).epi)

theorem localEpi_eval {B : Box} {w : ℝ} (hw : B.h * logPrime p ≤ w) :
    (W.place p).LocalEpi (F.eval B w) := by
  obtain ⟨_,_,A,part,i,rfl⟩ := B.exists_period_mem p
  intro d hd
  exact h.valid.epi_arr_eval (R p d) (h.localEpi_joint hp part hw d hd) i

theorem eventually_localEpi_eval (B : Box) :
    ∀ᶠ w in atTop, (W.place p).LocalEpi (F.eval B w) :=
  (eventually_ge_atTop _).mono fun _ hw ↦ h.localEpi_eval hp hw

theorem eventually_epi_red_eval (B : Box) {d : ℝ} (hd : 0 ≤ d) :
    ∀ᶠ w in atTop, ((W.place p).redArr d (F.eval B w)).Epi :=
  (h.eventually_localEpi_eval hp B).mono fun _ he ↦ he d hd

theorem localEpi_res {B A : Box} (ha : A ≤ B) (w : ℝ) :
    (W.place p).LocalEpi (F.res B A w) := by
  obtain ⟨q,hq,ne⟩ := P.exists_mem_ne p
  intro d hd
  have vb := h.valid.slot B
  have va := h.valid.slot A
  refine ((h.res_hom B A).map (R p d) vb va).epi_of_tail (vb.map _) (va.map _)
    (h.isoRad hp B hq ne.symm hd) (h.isoRad hp A hq ne.symm hd) ?_ w
  refine (h.eventually_epi_red_eval hp A hd).mono fun u he ↦ Arr.Epi.of_comp
    (f := (R p d).arr (F.eval B u)) ?_
  rwₒ [← (R p d).arr_comp, h.res_eval ha]
  exact he

theorem localEpi_jointRes {ι : Type} [Finite ι] {B : Box} {A : ι → Box}
    (part : B.Split A) (w : ℝ) :
    (W.place p).LocalEpi (F.jointRes B A w) := by
  obtain ⟨q,hq,ne⟩ := P.exists_mem_ne p
  obtain ⟨κ,_,Y,hY⟩ := part.extend_period p
  intro d hd
  have vb := h.valid.slot B
  have va := F.valid_slotsRadial A
  refine ((h.jointRes_hom B A).map (R p d) vb va).epi_of_tail (vb.map _) (va.map _)
    (h.isoRad hp B hq ne.symm hd)
    (h.valid.slots_isoRad _ A q (fun _ ↦ h.isoRad hp _ hq ne.symm hd)) ?_ w
  refine (eventually_ge_atTop (B.h * logPrime p)).mono fun u hu ↦ Arr.Epi.of_comp
    (f := (R p d).arr (F.eval B u)) ?_
  rwₒ [← (R p d).arr_comp, h.jointRes_eval part.le]
  exact h.valid.epi_arr_joint_sub (R p d) (h.localEpi_joint hp hY hu d hd)
    Sum.inl (Sum.inl_injective)

end PeriodRF
end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
