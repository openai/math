module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.BLimit.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.BundleDefs
import OAI.NumberTheory.BSD.RADCOM.Pencil.BLimit.API

/-!
# Generic cuts on a bundle pencil limit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Coh Ultra Sheet Filter Topology OAI.NumberTheory.HeckeWeil.AR

variable {ι : Type*} {U : Ultrafilter ι} {W : ι → Coh} {V : Coh}
variable [Small.{1} ι] [UPTheory] {T : Tower}
variable {L : Ultra U W V} {F : ∀ i, Pen T (W i).C} {G : Pen T V.C}
variable {b : HMat ℕ → L.BLink} {X : ∀ i, HMat ℕ → (W i).G.Cut}

/-- Generic cut limit along links. -/
def bgCut (b : HMat ℕ → L.BLink) (X : ∀ i, HMat ℕ → (W i).G.Cut)
    (u : HMat ℕ) : V.G.Cut :=
  (b u).g.cut (fun i => X i u)

namespace BPass
variable {u v d : HMat ℕ} {s t : T.A}

section
variable {D : Set (HMat ℕ)} (p : BPass L F G D b)
include p

lemma gArr (hu : u ∈ D) (hv : v ∈ D) (hs : s ∈ T.H (v-u)) :
    (b u).g.Arr (b v).g (fun i => (F i).gen.map u v s) (G.gen.map u v s) :=
  (p.arr hu hv hs).eta

lemma bgCut_le (X : ∀ i, HMat ℕ → (W i).G.Cut) (hu : u ∈ D) :
    bgCut b X u ≤ (G.gen.obj u).full := by
  change _ ≤ (V.η.ob (G.obj u)).full
  rw [p.tgt hu, BLink.eta_tgt]
  exact (b u).g.cut_le_full _

lemma bgCut_link (hu : u ∈ D)
    (hx : ∀ᶠ i in U, X i u ≤ ((F i).gen.obj u).full) :
    (b u).g.Cut (fun i => X i u) (bgCut b X u) := by
  apply (b u).g.cut_self
  filter_upwards [hx, p.src hu, (b u).eta_src] with i h e g
  rwa [← g, ← e]

lemma codim (hu : u ∈ D)
    (hx : ∀ᶠ i in U, X i u ≤ ((F i).gen.obj u).full) :
    Tendsto (fun i => (W i).r ((F i).obj u) - len (X i u)) U
      (𝓝 (V.r (G.obj u) - len (bgCut b X u))) :=
  (p.r hu).sub (p.bgCut_link hu hx).len

lemma action (hu : u ∈ D) (hv : v ∈ D) (hs : s ∈ T.H (v-u))
    (hx : ∀ᶠ i in U, ((F i).gen.map u v s).map (X i u) ≤ X i v) :
    (G.gen.map u v s).map (bgCut b X u) ≤ bgCut b X v := by
  unfold bgCut
  rw [← (p.gArr hu hv hs).cut_map]
  exact (b v).g.cut_mono hx

lemma detect (hu : u ∈ D) (hv : v ∈ D)
    (hs : s ∈ T.H (v-u)) (ht : t ∈ T.H (v-u))
    (hx : ∀ᶠ i in U, (F i).gen.Detect (X i) u v s t) :
    G.gen.Detect (bgCut b X) u v s t := by
  unfold Detect bgCut
  rw [← (p.gArr hu hv hs).cut_comap, ← (p.gArr hu hv ht).cut_comap, ← (b u).g.cut_inf]
  exact (b u).g.cut_mono hx

lemma generate (hu : u ∈ D) (hv : v ∈ D)
    (hs : s ∈ T.H (v-u)) (ht : t ∈ T.H (v-u))
    (hx : ∀ᶠ i in U, (F i).gen.Generate (X i) u v s t) :
    G.gen.Generate (bgCut b X) u v s t := by
  unfold Generate bgCut
  rw [← (p.gArr hu hv hs).cut_map, ← (p.gArr hu hv ht).cut_map, ← (b v).g.cut_sup]
  exact (b v).g.cut_mono hx

end

variable (p : BPass L F G G.dom b)
variable (mem : ∀ u ∈ G.dom, ∀ᶠ i in U, u ∈ (F i).dom)
include p mem

lemma stable (hx : ∀ᶠ i in U, (F i).gen.Stable (X i)) :
    G.gen.Stable (bgCut b X) where
  le hu := p.bgCut_le X hu
  action hu hv hs := by
    apply p.action hu hv hs
    filter_upwards [hx, mem _ hu, mem _ hv] with i h a b
    exact h.action a b hs

lemma lexCut (hx : ∀ᶠ i in U, (F i).gen.LexCut (X i)) :
    G.gen.LexCut (bgCut b X) where
  toStable := p.stable mem (hx.mono fun _ h => h.toStable)
  detect hu hv hd hp := by
    refine p.detect hu hv ?_ ?_ ?_
    · rw [add_sub_cancel_left]; exact hp.left
    · rw [add_sub_cancel_left]; exact hp.right
    filter_upwards [hx, mem _ hu, mem _ hv] with i h a b
    exact h.detect a b hd hp

lemma flatCut (hx : ∀ᶠ i in U, (F i).gen.FlatCut (X i)) :
    G.gen.FlatCut (bgCut b X) where
  toLexCut := p.lexCut mem (hx.mono fun _ h => h.toLexCut)
  generate hu hv hw hd hp := by
    refine p.generate hv hw ?_ ?_ ?_
    · rw [add_sub_cancel_left]; exact hp.left
    · rw [add_sub_cancel_left]; exact hp.right
    filter_upwards [hx, mem _ hu, mem _ hv, mem _ hw] with i h a b c
    exact h.generate a b c hd hp

end BPass
end OAI.NumberTheory.BSD.RADCOM.Pen
