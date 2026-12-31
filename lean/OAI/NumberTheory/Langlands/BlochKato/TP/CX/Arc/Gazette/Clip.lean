module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Gazette.Lever
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Squeeze
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Clock

/-!
# Wipe criterion with a finite family of legs

If the legs jointly satisfy a divisibility criterion on cap sections,
the probes erase the large projection when the small one vanishes.
Varying the small radius gives full erasure (by the squeeze bound).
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

set_option backward.isDefEq.respectTransparency.types false in
structure Clip (x : ℕ) where
  neg : Hall p g.cell x
  drop : neg.Y.CoOp g.cell ∅ 0

namespace Clip

variable {g} (b : g.Clip x)

abbrev base (k d e) := g.liftS x k d e b.neg.Y

def restore (k d e m) : Welt.Map (b.base k d e m) (g.level x k d e m) :=
  hem _ ((b.drop.cut (empty_subset k)).op m) (add_zero _).le

structure Sound (k : Set (Paint K)) : Prop where
  neg : b.neg.Lit
  drop : b.neg.Drop b.drop
  pull (d e m) : (b.restore k d e m).Pull

variable {b}

theorem Sound.restored (hb : b.Sound k) (hp : (rat p).toPlace ∈ g.S) (d e : ℝ) :
    ∀ᶠ n in uf.f,
      ∃ f : Welt.Map (g.mouthS x k n) (b.base k d e (height p n)),
        f.body = b.neg.drape g.S k d e n ∧
        Smooth ((b.restore k d e _).comp f) ∧
        Chirp (Subset.refl _) ((b.restore k d e _).comp f).body (Ghost.id hush _ k) := by
  filter_upwards [hb.neg.chirp hp k d e] with n chirp
  obtain ⟨f,sf,ef⟩ := chirp.smooth (caps K p x)
  rw [← ef] at chirp
  refine ⟨f,ef,(smooth_hem _ _ _).comp sf,?_⟩
  rw [← hb.neg.look_hid]
  exact (hb.drop.chirp ..).post chirp

end Clip

variable {g T} {t : g.Medium MonoT}

def Divides {ι : Type} (k : Set (Paint K)) (b c : g.Clip x) (L : ι → g.Lever x z) : Prop :=
  ∀ d e, ∃ n : ℕ, ∀ m (s : (g.level x k d e m).Sec),
    s ∈ (b.restore k d e m).sec.range →
    (∀ i, ((L i).hook k d e m).sec s ∈ ((L i).arm k d e m).sec.range) →
    p ^ n • s ∈ (c.restore k d e m).sec.range

def Ratchet (t : g.Medium MonoT) (z : ℕ) (k : Set (Paint K)) (b c : g.Clip x) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (L : ι → g.Lever x z),
    (∀ i, (L i).Sound t) ∧ Divides k b c L


theorem Ratchet.squeeze [ForestTheorem] {b c : g.Clip x} (h : Ratchet t z k b c)
    (hb : b.Sound k) (hc : c.Sound k)
    (hp : (rat p).toPlace ∈ g.S) (cl : Climate p g.cell J)
    (tr : Tree J k) (hx : x ∈ J) (hz : z ∉ J)
    {w} (hw : g.Faint T t x z k w) {e} (he : 0 < e) :
    ∀ᶠ d in atTop, Squeeze T p (dot w) (c.neg.drape g.S k d e) (b.neg.drape g.S k d e) := by
  obtain ⟨ι,inst,L,hL,div⟩ := h
  filter_upwards [eventually_all.mpr fun i => (hL i).cold hp tr hx hz e,
    eventually_gt_atTop 0] with d cold hd
  obtain ⟨j,dv⟩ := div d e
  refine ⟨ι,inst,_, fun i => (L i).dial t k d e, j, fun i => (hL i).dial_zero hw hd he,?_⟩
  filter_upwards [hb.restored hp d e, hc.restored hp d e,
    eventually_all.mpr fun i => (hL i).lever tr hx hz d e] with n bf cf leg u
  obtain ⟨f,ef,sf,hf⟩ := bf
  obtain ⟨q,eq,sq,hq⟩ := cf
  choose l el hl using leg
  simp only [← ef, ← eq, ← el]
  refine Welt.wipe f q (b.restore k d e _) (c.restore k d e _) l
    (fun i => (L i).arm k d e _) (fun i => (L i).hook k d e _) _
    (sf.ext sq (hf.eq hq (cl.silent tr _) rfl))
    (fun i => hl i _ sf hf)
    (cl.hot tr hx (pegs_slip g.S hx n) _) (fun i => cold i _)
    (hc.pull ..) ?_ u
  intro s hs
  obtain ⟨s',eq⟩ := dv _ _ ⟨s,rfl⟩ hs
  exact ⟨s'.val, congrArg Subtype.val eq⟩


theorem subdued [ForestTheorem] (hp : (rat p).toPlace ∈ g.S) (cl : Climate p g.cell J)
    (tr : Tree J k) (hx : x ∈ J) (hz : z ∉ J) (loaf : Loaf (g.cell.F 1))
    (b : ℝ → g.Clip x) (hb : ∀ r, 0 < r → (b r).Sound k)
    (rent : ∃ c, ∀ r, 0 < r → (b r).neg.rent 1 ≤ c * r)
    {r} (hr : 0 < r) (ratchet : ∀ δ ∈ Ioo 0 r, Ratchet t z k (b δ) (b r)) :
    g.Subdued T t z (b r).neg k := by
  intro w hw i
  cases i
  refine Hall.erase T hp tr hx cl loaf (fun r => (b r).neg)
    (fun _ h => (hb _ h).neg) (fun _ h => ⟨_,(hb _ h).drop⟩) rent
    (w := dot w) (fun _ _ => hw.sealed) hr ?_
  intro e he δ hδ
  exact (ratchet δ hδ).squeeze (hb _ hδ.1) (hb _ hr) hp cl tr hx hz hw he

end Gazette

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
