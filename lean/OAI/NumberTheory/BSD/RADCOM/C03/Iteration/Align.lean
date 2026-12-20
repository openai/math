module
public import OAI.NumberTheory.BSD.RADCOM.C03.Iteration.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Endpt.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr
import OAI.NumberTheory.BSD.RADCOM.DepChoice

/-!
## Flattening endpoint comparisons
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Limit.Flatten
open Sheet Filter Topology
universe u v w

variable {ι : Type u} {κ : ι → Type v} {Ω : Type w}
  [Small.{1} ι] [∀ i, Small.{1} (κ i)] [Small.{1} Ω] [UPTheory]
  {U : Ultrafilter ι} {V : ∀ i, Ultrafilter (κ i)}
  (z : ∀ i, κ i → Ω)
  (W : Ω → Coh) {X : ι → Coh} {Y : Coh}
  (K : ∀ i, Limit (V i) (fun j => W (z i j)) (X i))
  (L : Limit U X Y) (M : Limit (fubiniOn U V z) W Y)

variable {z W K L M} {ν : Flatten z W K L M}
variable {l l' : ∀ i, (K i).g.UPLink} {m m' : L.g.UPLink} {n n' : M.g.UPLink}
namespace Glue
open Endpt

variable {s t : ∀ ω, (W ω).G.Slice}

theorem compat (g : ν.Glue l m n)
    (h : ∀ᶠ i in U, Compat (l i) (fun j => s (z i j))) :
    Compat n s where
  valid := fubiniOn.eventually.mpr (h.mono fun _ hi => hi.valid)
  eq := by
    rw [fubiniOn.eventually]
    filter_upwards [h,g.src] with i hi hs
    filter_upwards [hi.eq,hs] with j e e' using e'.trans e

theorem under (g : ν.Glue l m n) (g' : ν.Glue l' m n')
    (h : ∀ᶠ i in U, Under (l i) (fun j => s (z i j)) (l' i) (fun j => t (z i j))) :
    Under n s n' t := by
  have s₀ : Compat n s := g.compat (h.mono fun _ hi => hi.src)
  have t₀ : Compat n' t := g'.compat (h.mono fun _ hi => hi.tgt)
  refine ⟨s₀,t₀,?_,g.tgt.trans g'.tgt.symm,?_⟩
  · refine ⟨⟨s₀.valid,t₀.valid,?_,?_,?_⟩,?_,?_⟩
    · exact fubiniOn.eventually.mpr (h.mono fun _ hi => hi.lane.near.host)
    · exact fubiniOn.tendsto (h.mono fun _ hi => hi.lane.near.lo) tendsto_const_nhds
    · exact fubiniOn.tendsto (h.mono fun _ hi => hi.lane.near.hi) tendsto_const_nhds
    · exact fubiniOn.eventually.mpr (h.mono fun _ hi => hi.lane.lo)
    · exact fubiniOn.eventually.mpr (h.mono fun _ hi => hi.lane.hi)
  · rw [g.tgt]
    exact (g.arr_iff g' (d := via s t) (e := fun i => (l i).tgt.id)
      (h.mono fun _ hi => hi.arr)).mpr
      (.id_of m (g.mid.mono fun _ e => e.symm))

/-- Aligned endpoint links remain aligned under composition
with the same outer link. -/
theorem align (g : ν.Glue l m n) (g' : ν.Glue l' m n')
    (h : ∀ᶠ i in U, Align (l i) (fun j => s (z i j)) (l' i) (fun j => t (z i j))) :
    Align n s n' t := by
  unfold Align at h
  obtain ⟨k,hk⟩ := h.depChoice' l
  obtain ⟨a,ha⟩ := hk.depChoice' (fun i j => s (z i j))
  let : ∀ ω, Nonempty (W ω).G.Slice := fun ω => ⟨s ω⟩
  obtain ⟨r,er⟩ := ν.inj.extend (X := fun ω => (W ω).G.Slice) a
  obtain ⟨p,gp⟩ := ν.exists_flat k m
    ((ha.and g.mid).mono fun _ ⟨hi,e⟩ => hi.1.eq.trans e)
  refine ⟨p,r,gp.under g ?_,gp.under g' ?_⟩
  · filter_upwards [ha] with i hi
    simp only [er]
    exact hi.1
  · filter_upwards [ha] with i hi
    simp only [er]
    exact hi.2

end Glue
end OAI.NumberTheory.BSD.RADCOM.Coh.Limit.Flatten
