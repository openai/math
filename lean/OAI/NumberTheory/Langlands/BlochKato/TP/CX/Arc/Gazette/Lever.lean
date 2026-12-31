module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Gazette.Glance
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Sash

/-!
# One leg in the negative projection wipe

A glance probes the nominal slot; here we take its image in the
leg-slot of a hall patch centered at z. The map pays its fee at x.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

namespace Gazette

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {E : Point} {p : ℕ} [Fact p.Prime]
  (g : Gazette K E p) (T : Zoom E)
  {J : Finset ℕ} {x y z : ℕ} {k : Set (Paint K)}

abbrev caps (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] (p : ℕ) [Fact p.Prime] (x : ℕ) :=
  [timer p (tack K x)]

abbrev liftS (x : ℕ) (k) (d e) (Y : Warp E.R (Paint K)) (m : ℕ) :=
  sash (caps K p x) (Y.F m) k (g.line x d e)

abbrev level (x : ℕ) (k) (d e) := g.liftS x k d e g.cell

abbrev mouthS (x : ℕ) (k) (n : ℕ) :=
  sash (caps K p x) (g.cell.F (height p n)) k (g.base x n)

set_option backward.isDefEq.respectTransparency.types false in
structure Lever (x z : ℕ) where
  seam0 : Seam K
  bump : ℝ
  pos : Hall p g.cell z
  raise : g.cell.CoOp pos.Y ∅ 0
  leg (m : ℕ) : Op (g.cell.F m) (pos.Y.F m)
    {seam x z seam0} (tack K x (dye g.S bump))

namespace Lever

variable {g} (L : g.Lever x z)

abbrev path (k) := plus x z L.seam0 k

abbrev top (k) (d e) := g.liftS x (L.path k) d e L.pos.Y

abbrev foot (k) (d e) := g.level x (L.path k) (d+L.bump) (e+L.bump)

def dial (t : g.Medium MonoT) (k d e) :=
  g.glance t x z L.seam0 k (d+L.bump) (e+L.bump)

theorem cost (d e) :
    g.line x (d+L.bump) (e+L.bump) + tack K x (dye g.S L.bump) ≤ g.line x d e := by
  unfold line slipway
  rw [ink_add, ink_self, map_add]
  exact (by abel : _ = _).le

def arm (k d e m) : Welt.Map (L.foot k d e m) (L.top k d e m) :=
  hem _ ((L.leg m).cut (into ..)) (L.cost d e)

def hook (k d e m) : Welt.Map (g.level x k d e m) (L.top k d e m) :=
  (hem _ ((L.raise.cut (empty_subset _)).op m) (add_zero _).le).comp
    (hemRes _ _ (addIn ..) _)

structure Sound (t : g.Medium MonoT) : Prop where
  card : Postcard L.seam0
  bump : 0 ≤ L.bump
  pos : L.pos.Lit
  raise : L.pos.Raise L.raise
  whistle : ∀ᶠ n in uf.f,
    ((L.leg _).whisper hush).comp (g.pip t x z L.seam0 n) = L.pos.hid _ _


theorem arm_smooth (k d e m) : Smooth (L.arm k d e m) := smooth_hem _ _ _

theorem arm_chirp (k d e m) :
    Chirp (Subset.refl _) (L.arm k d e m).body (((L.leg m).whisper hush).cut (into ..)) := by
  rw [← Ghost.whisper_cut]
  exact Chirp.map ..

theorem hook_smooth (k d e m) : Smooth (L.hook k d e m) :=
  (smooth_hem _ _ _).comp (smooth_res _ _ _ _)

variable {L T} {t : g.Medium MonoT}

namespace Sound

variable (hL : L.Sound t)
include hL


theorem dial_zero {w} {d e} (hw : g.Faint T t x z k w) (hd : 0 < d) (he : 0 < e) :
    send T (L.dial t k d e) (dot w) = 0 :=
  hw.glance_zero (add_pos_of_pos_of_nonneg hd hL.bump)
    (add_pos_of_pos_of_nonneg he hL.bump) hL.card

theorem hook_chirp (k d e m) :
    Chirp (addIn ..) (L.hook k d e m).body (L.pos.hid m _) := by
  rw [← hL.raise.cut]
  exact ⟨_,_,_,rfl,rfl⟩

theorem tree (tr : Tree J k) (hx : x ∈ J) (hz : z ∉ J) :
    Tree (insert z J) (L.path k) :=
  tr.insert_seam hx hz hL.card.nonneg hL.card.compact hL.card.flip.compact

theorem cold [ForestTheorem] (hp : (rat p).toPlace ∈ g.S)
    (tr : Tree J k) (hx : x ∈ J) (hz : z ∉ J) (e : ℝ) :
    ∀ᶠ d in atTop, ∀ m, Subsingleton ((L.top k d e m).body.cycles 0) := by
  have cl := hL.pos.climate _ (Finset.mem_insert_self z J)
  exact (cl.frost (hL.tree tr hx hz) (Finset.mem_insert_of_mem hx)
    (erased_nonempty hp) e).mono fun _ v => v.cold


theorem lever (tr : Tree J k) (hx : x ∈ J) (hz : z ∉ J) (d e : ℝ) :
    ∀ᶠ n in uf.f,
      ∃ f : Welt.Map (g.mouthS x k n) (L.foot k d e (height p n)),
        f.body = L.dial t k d e n ∧
        ∀ u : Welt.Map (g.mouthS x k n) (g.level x k d e (height p n)),
          Smooth u → Chirp (Subset.refl _) u.body (Ghost.id hush _ k) →
          (L.hook k d e _).comp u = (L.arm k d e _).comp f := by
  have sil := (hL.pos.climate _ (Finset.mem_insert_self z J)).silent (hL.tree tr hx hz)
  filter_upwards [hL.whistle, g.glance_chirp t x z L.seam0 k (d+L.bump) (e+L.bump)]
    with _ whistle chirp
  obtain ⟨f,sf,ef⟩ := chirp.smooth (caps K p x)
  rw [← ef] at chirp
  refine ⟨f,ef, fun _ su eu => ((L.hook_smooth k d e _).comp su).ext
    ((L.arm_smooth k d e _).comp sf)
    (((hL.hook_chirp ..).comp eu).eq ((L.arm_chirp ..).post chirp) (sil _) ?_)⟩
  rw [Ghost.cut_id,Ghost.comp_id, ← Ghost.cut_comp, whistle, Hall.hid_cut]

end Sound

end Lever
end Gazette

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
