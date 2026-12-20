module

public import OAI.NumberTheory.BSD.RADCOM.Pencil.BLimit.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Admissible

/-! Default links for bundle pencil limits. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet Coh Ultra Filter

variable {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} {V : Coh}
variable [Small.{1} ι] [UPTheory] {T : Tower} [∀ i, (W i).Metric]

variable (L : Ultra U W V) (F : ∀ i, Pen T (W i).C)

/-- Default links (canonical bundle links at admissible widths). -/
def links (u : HMat ℕ) : L.BLink :=
  L.raw (fun i => (F i).obj u)

/-- Canonical link limit. -/
abbrev blimit (S : Finset ℕ) (D : Set (HMat ℕ)) : Pen T V.C :=
  blim L F S D (links L F)

namespace Admissible

variable {F} {D D' : Set (HMat ℕ)} {u v : HMat ℕ}

theorem src (h : Admissible U F D) (hu : u ∈ D) :
    (links L F u).src = fun i => (F i).obj u :=
  L.raw_src (h hu)

theorem g (h : Admissible U F D) (hu : u ∈ D) :
    (links L F u).g = L.g.upLink (h hu).fits :=
  L.raw_g (h hu)

theorem bSource (h : Admissible U F D) : BSource L F D (links L F) where
  src hu := by rw [h.src L hu]; exact .of_forall fun _ => rfl

theorem bPass [L.BundleLaws] (h : Admissible U F D) (S) :
    BPass L F (blimit L F S D) D (links L F) :=
  (h.bSource L).bPass S

theorem g_eq {F' : ∀ i, Pen T (W i).C}
    (h : Admissible U F D) (k : Admissible U F' D') (hu : u ∈ D) (hv : v ∈ D')
    (e : ∀ i, (W i).η.ob ((F i).obj u) = (W i).η.ob ((F' i).obj v)) :
    (links L F u).g = (links L F' v).g := by
  rw [h.g L hu, k.g L hv]
  congr 1
  exact funext e

end Admissible

variable {L F}
theorem BPass.neutral [V.Metric] [L.BundleLaws]
    {G : Pen T V.C} {D} {b : HMat ℕ → L.BLink}
    (p : BPass L F G D b) {u} (hu : u ∈ D)
    (h : ∀ᶠ i in U, (W i).Neutral ((F i).obj u)) :
    V.Neutral (G.obj u) := by
  rw [p.tgt hu]
  apply BLink.neutral
  filter_upwards [h,p.src hu] with i hi he
  rwa [← he]

end OAI.NumberTheory.BSD.RADCOM.Pen
