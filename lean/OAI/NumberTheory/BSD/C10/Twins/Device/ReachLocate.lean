module
public import OAI.NumberTheory.BSD.C10.Twins.Device.ReachOuter
public import OAI.NumberTheory.BSD.C10.Twins.Device.MaskMap
public import OAI.NumberTheory.BSD.C10.Twins.Device.Located
import OAI.NumberTheory.BSD.C10.Twins.Device.Locate
import OAI.NumberTheory.BSD.Central.Nearest.Env
import OAI.NumberTheory.BSD.Cat.Ultra.LimitMore
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.C03.Strong.Sat

/-!
# Locating through the expansion

In the vertical case. Need upper semicontinuity for sequences of good cuts
under the mid-level mold, and pressure convergence (clear penalty targets) at
low level. Then by selecting optimizers already at low level one obtains
optimizers in the generic realization which are located without preference to
the larger neutral stage (their defect agrees with defect against the old stage).
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Reach

open ShaFiniteness Stage HeckeWeil.AR Filter
open scoped Topology

variable {G : PhaseGroup} {A D : Deck G} {p : A.Plot D} {I : Type}
variable {s : D.Shop I} {f : s.Flashback p.story}

variable {a : I → A.A.N.Obj} {x : s.M.Obj} {n : s.N.Obj} {y : s.B.G.Obj}
variable (R : Reach p a)
variable {H : f.PM.Link a x}
variable {j : s.old.Link x n} {k : s.view.Link n y}

theorem located {E : Degree y.Cut} {K : Mask A a} (hp : K.Pure .ver)
    (pressure : ∀ (t) (P : Penalty x.Cut) (c : x.Cut → ∀ i, (a i).Cut),
      (∀ u, H.relCut (c u) u) →
      Tendsto (fun z : (_ : I) × ℕ => (K z.1 z.2).W t (P.push (fun u => c u z.1))) (plusJ s.u)
        (𝓝 (E.pressure t (P.push (k.comp j).cut))))
    (upper : ∀ (V : ∀ i, (p.B.A.nG.obj (R.b i)).Cut),
      (∀ i, (p.B.A.nb (R.b i)).Good (V i)) →
      (∀ i, V i ≤ (K.map p.e R.e i 0).cut) →
      ∀ U, (R.h H (k.comp j)).relCut (fun i => (R.g i).fiber.cut (V i)) U →
      ∀ d, Tendsto (fun i => (K.map p.e R.e i 0).d (V i)) s.u (𝓝 d) →
        E.reg U ∧ d ≤ E.d U) :
    Located (k.comp j) k.defect E := by
  have hall : ∀ u, ∃ c, H.relCut c u := f.ultra_PM.cut_surj H
  choose c hc using hall
  refine located_of_mold (u := s.u) (fun i => K i 0) c ?_ ?_
  · intro t P
    refine (tendsto_uSum_iff ?_).mp (pressure t P c hc)
    exact .of_forall fun i => tendsto_const_nhds.congr fun j => by
      change _ = (K i j).W _ _
      rw [hp.ver rfl i j]
  intro V hv hle
  let e (i) := p.e.F.nbLink (R.e i)
  let V' i := (e i).fiber.cut (V i)
  let W i := (R.g i).fiber.cut (V' i)
  have hU := (R.h H (k.comp j)).rel_cut W
  refine ⟨(R.h H (k.comp j)).cut W, ?_, ?_, ?_, ?_⟩
  · have hm := f.sqm.compat_bottom R.joint j H
    exact (f.defect_comp R.e R.z hm (R.compat_n k hm) hU (fun i => ⟨V i, rfl⟩)).symm
  · exact (s.tr.limit.tendsto_len_one hU).congr fun i =>
      ((R.g i).fiber.len_cut _).trans ((e i).fiber.len_cut _)
  · intro u
    have hu := R.rel_d (l := k.comp j) (hc u)
    refine (s.tr.limit.tendsto_gap_one hU hu).congr fun i => ?_
    have eq : p.B.A.nG.cut ((R.e i).cut (c u i)) =
        (e i).fiber.cut (A.A.nG.cut (c u i)) := by
      rw [AC.nG_cut, AC.nG_cut]
      exact p.e.F.clearCut_link_cut ..
    exact ((R.g i).fiber.gap_cut ..).trans (by rw [eq]; exact (e i).fiber.gap_cut ..)
  · intro d hd
    refine upper V' (fun i => (e i).good (hv i))
      (fun i => (e i).fiber.cut_mono (hle i)) _ hU d ?_
    exact hd.congr fun i => ((K i 0).d_map p.e (R.e i) (hv i)).symm

end OAI.NumberTheory.BSD.C10.Reach
