module

public import OAI.NumberTheory.BSD.RADCOM.Pencil.BLimit.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BArr
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Ren

/-!
# Passes: rank convergence, comparison, rename
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet Coh Ultra Filter Topology

variable {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} {V : Coh}
  [Small.{1} ι] [UPTheory] {T : Tower}
  {L : Ultra U W V} {F : ∀ i, Pen T (W i).C} {G G' : Pen T V.C}
  {b b' : HMat ℕ → L.BLink} {D : Set (HMat ℕ)}

theorem BSource.admissible (p : BSource L F D b) : Admissible U F D :=
  fun _ hu => (b _).adm.congr ((p.src hu).mono fun _ e => e.symm)

namespace BPass

theorem r (p : BPass L F G D b) {u} (hu : u ∈ D) :
    Tendsto (fun i => (W i).r ((F i).obj u)) U (𝓝 (V.r (G.obj u))) := by
  rw [p.tgt hu]
  exact (b u).r.congr' ((p.src hu).mono fun _ e => congrArg _ e.symm)

theorem isoOn_cmp [L.BundleLaws] (p : BPass L F G D b) (p' : BPass L F G' D b') :
    G.IsoOn G' (fun u => (b u).cmp (b' u)) D where
  on hu := by rw [p.tgt hu, p'.tgt hu]; exact BLink.cmp_on ..
  natural hu hv hs := (p.arr hu hv hs).cmp (p'.arr hu hv hs)
  isIso hu := by
    apply BLink.iso_cmp
    filter_upwards [p.src hu, p'.src hu] with i h h'
    exact h.symm.trans h'

theorem eqOn (p : BPass L F G D b) (p' : BPass L F G' D b) : G.EqOn G' D where
  obj hu := (p.tgt hu).trans (p'.tgt hu).symm
  map hu hv hs := (p.arr hu hv hs).unique (p'.arr hu hv hs)

open Tower in
theorem ren [T.BasicLaws] (p : BPass L F G G.dom b)
    {S : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ i ∈ S, color (f i) = color i) :
    BPass L (fun i => (F i).ren S f) (G.ren S f) (G.ren S f).dom
      (fun u => b (u.ren f)) where
  src hu := p.src hu.2
  tgt hu := p.tgt hu.2
  arr {u v s} hu hv hs := by
    have h := T.ren_mem_on hs (hv.1.on.sub hu.1.on) hf
    rw [HMat.ren_sub] at h
    exact p.arr hu.2 hv.2 h

end BPass
end OAI.NumberTheory.BSD.RADCOM.Pen
