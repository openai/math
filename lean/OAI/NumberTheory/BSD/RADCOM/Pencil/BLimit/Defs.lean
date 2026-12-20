module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Eventual
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Defs

/-!
# Pencil limits with bundle links

`BPass` relates a sequence of raw pens to one on the limit,
through chosen bundle links at each width. Use `blim` to construct
such a pen.

`U` is the ultrafilter, `L` the ultra cone.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet Coh Ultra Filter

variable {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} {V : Coh}
variable [Small.{1} ι] [UPTheory] {T : Tower}
variable (L : Ultra U W V) (F : ∀ i, Pen T (W i).C) (G : Pen T V.C)
    (S : Finset ℕ) (D : Set (HMat ℕ)) (b : HMat ℕ → L.BLink)

structure BSource : Prop where
  src {u} : u ∈ D → ∀ᶠ i in U, (F i).obj u = (b u).src i

/-- `F` has limit `G` on domain `D`, through `b`. -/
structure BPass : Prop extends BSource L F D b where
  tgt {u} : u ∈ D → G.obj u = (b u).tgt
  arr {u v s} : u ∈ D → v ∈ D → s ∈ T.H (v-u) →
    (b u).Arr (b v) (fun i => (F i).map u v s) (G.map u v s)

/-- Limit pencil constructor. -/
def blim : Pen T V.C :=
  Pen.of S D (fun u => (b u).tgt)
    (fun u v s => (b u).arr (b v) (fun i => (F i).map u v s))

@[simp] theorem blim_supp : (blim L F S D b).supp = S := rfl
@[simp] theorem blim_dom : (blim L F S D b).dom = D := rfl
@[simp] theorem blim_obj (u) : (blim L F S D b).obj u = (b u).tgt := rfl

/-- Stage values admissible at all widths in D. -/
def Admissible (U : Ultrafilter ι) (F : ∀ i, Pen T (W i).C) (D : Set (HMat ℕ)) : Prop :=
  ∀ ⦃u⦄, u ∈ D → Adm U W (fun i => (F i).obj u)

variable {L F G D b}

theorem BSource.bPass [L.BundleLaws] (h : BSource L F D b) (S) :
    BPass L F (blim L F S D b) D b where
  toBSource := h
  tgt _ := rfl
  arr {u v s} hu hv _ := by
    have pass := BundleLaws.arr (b u) (b v) (f := fun i => (F i).map u v s) (by
      filter_upwards [h.src hu, h.src hv] with i hu hv
      rw [← hu, ← hv]
      exact Pen.map_on ..)
    rw [blim, Pen.of_map]
    · exact pass
    · exact pass.on

variable {D' : Set (HMat ℕ)}

theorem BSource.mono (h : BSource L F D b) (hle : D' ⊆ D) : BSource L F D' b where
  src hu := h.src (hle hu)

theorem BPass.mono (h : BPass L F G D b) (hle : D' ⊆ D) : BPass L F G D' b where
  toBSource := h.toBSource.mono hle
  tgt hu := h.tgt (hle hu)
  arr hu hv := h.arr (hle hu) (hle hv)

namespace BPass
variable (h : BPass L F G D b)
include h

theorem bundle {u} (hu : u ∈ D) : V.Bundle (G.obj u) :=
  h.tgt hu ▸ (b u).bundle_tgt

theorem bun (hdom : G.dom ⊆ D) : G.All V.Bundle :=
  fun _ hu => h.bundle (hdom hu)

open Topology
variable [L.BundleLaws]

theorem d {u} (hu : u ∈ D) :
    Tendsto (fun i => (W i).d ((F i).obj u)) U (𝓝 (V.d (G.obj u))) := by
  rw [h.tgt hu]
  exact (BundleLaws.d (b u)).congr' ((h.src hu).mono fun _ e => congrArg _ e.symm)

theorem slope {u} (hu : u ∈ D) :
    Tendsto (fun i => (W i).slope ((F i).obj u)) U (𝓝 (V.slope (G.obj u))) := by
  rw [h.tgt hu]
  exact (BundleLaws.slope (b u)).congr' ((h.src hu).mono fun _ e => congrArg _ e.symm)

end BPass
end OAI.NumberTheory.BSD.RADCOM.Pen
