module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Marking
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Widen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.RootBasic
import OAI.NumberTheory.Langlands.BLine.HarmBasic
import OAI.NumberTheory.Langlands.BLine.LineBasic
import OAI.NumberTheory.Langlands.Study.StudyWittBasic
import OAI.ArithmeticGeometry.Langlands.Depth
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Using high comparison for expressions known subharmonic along all Cues
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open ArithmeticGeometry.Langlands

open Filter Set BLine

class WithLine : Prop where
  study (p : Nat.Primes) : ∃ S : Study (Tilt p (Cp p)),
    S.Domain univ ∧ S.RegOn univ id

variable {p : Nat.Primes} {F : GField} {r : Request F}
  {ι : F →+* Cp p} {a : Scope}

theorem tests_of_cue [WithLine] (f : AinfC p → ℝ → ℝ)
    (hb : ∀ {y}, Thick a.δ y → ∃ C, ∀ t ∈ a.J, |f y t| ≤ C)
    (h0 : ∀ {y}, Thick a.δ y → ContinuousWithinAt (f y) a.J 0)
    (hc : ∀ {y y'} {d : ℚ} {t}, Thick a.δ y → Thick a.δ y' → 0 < d →
      r.Close ι y y' d → t ∈ a.J → t < r.rate p * d → f y t = f y' t)
    (h : ∀ {S U} {c : Cue p}, Study.Domain S U → c.Good S U a →
      WPSHOn U (fun z => f (c.y z) (c.t z))) :
    Tests r ι a f := by
  obtain ⟨S,hu,hs⟩ := WithLine.study p
  refine ⟨hb,h0,hc,?_,?_⟩
  · intro y hy x H hm ht
    obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp
      (hm.eventually.and (hm.continuousAt (isOpen_Ioo.mem_nhds ht)))

    exact h (c := ⟨fun _ => y,H⟩) (hu.mono ho (subset_univ _)) {
      reg := Study.wRegOn_const _
      harm := fun _ hm => (hU hm).1
      thick := fun _ => hy
      height := fun hz => mem_of_eq_of_mem (hU hz).1.extend_pt.symm
        (Ioo_subset_Icc_self (hU hz).2)
    } x hx
  · intro x hx H hm ht
    obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp
      ((hm.eventually.and (hm.continuousAt (isOpen_Ioo.mem_nhds ht))).and
        ((continuous_eval 0).continuousAt (gt_mem_nhds hx)))
    have hd := hu.mono ho (subset_univ _)
    have bd {z} (hz : pt z ∈ U) : ‖z‖ ≤ pRad p a.δ := by
      have : pt z 0 < pRad p a.δ := (hU hz).2
      simpa using this.le
    exact h (c := ⟨cpTeich,H⟩) hd {
      reg := (hs.mono (subset_univ _)).cpTeich hd.sub fun x hx => by
        filter_upwards [(tendsto_pt_cn x) (ho.mem_nhds hx)] with z hz
        exact (bd hz).trans (by
          simpa using (pRad_le_pRad (p := p)).mpr
            (show (0:ℝ) ≤ a.δ by exact_mod_cast a.pos.le))
      harm := fun _ hm => (hU hm).1.1
      thick := fun hz => thick_cpTeich a.pos.le (bd hz)
      height := fun hz => mem_of_eq_of_mem (hU hz).1.1.extend_pt.symm
        (Ioo_subset_Icc_self (hU hz).1.2)
    } x hx

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
