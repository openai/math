module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board.BoardLayout
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Puppet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Genuine
import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Layout.Rigidity
import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Pages

/-!
# Spike relay

A native board doesn't need amplification in its own space: it suffices to bridge
to a donor. Then for an evaluated puppet layout we can recover

* unary infima prior to full slot action (for the wire upgrade), and
* catalog realization after full slot action.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ArithmeticGeometry.Langlands.Script Spike ED

variable {C : Ac.{0}} [Abel C] [Measured C] [Scalar C]
variable {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
variable [Division] [TorsionData]

def Board.Resonant (b : Board C Bool P V) (h : V → ℝ) : Prop :=
  ∃ a, b.grid.Physical a ∧ b.pairLayout.Native a h ∧
    ∀ {X : Type} [AddCommGroup X] [Module K0 X] {d : Carpet K0 X} {f : ℝ} {G : Layout P V X},
      G.Sound d h f → (∀ c, b.pairLayout.Triggered c → G.Hit c) →
      ∃ t : Bridge a d f, b.pairLayout.Links G t

def Environment.Resonant (E : Environment P V) (h : V → ℝ) : Prop :=
  ∀ e, (E.pair e).Resonant h

namespace Board

variable {b : Board C Bool P V}

theorem Valid.resonant [IsOrderedAddMonoid P] [AddCommGroup V] [Module Torsion.P V]
    {h : V → ℝ} (hb : b.Valid h)
    {a : Carpet K0 b.grid.Space} (ha : b.grid.Physical a)
    {Y : Type} [AddCommGroup Y] [Module K0 Y] {e : Carpet K0 Y} {F : Layout P V Y}
    (g : F.Donor e h) {s : Bridge a e 1} (hs : b.pairLayout.Full F s) :
    b.Resonant h := by
  refine ⟨_, ha, hb.native_pair ha, ?_⟩
  intro X _ _ d f G hg hit
  obtain ⟨t, ht⟩ := g.spike hg fun c hc =>
    hit c ((hs.flip one_ne_zero).trigger (by simp) hc)
  rw [←one_mul f]
  exact ⟨s.trans t, fun c => ⟨_, hs.links c, ht c⟩⟩

namespace Resonant

variable {R : Type} [CommRing R] [Algebra K0 R] {E : Point} [Module E.R R]
variable {F : Puppet P R V} {f : ℝ}

theorem unary (hb : b.Resonant F.h) (hs : Soft E K0 R) (hg : F.Basic E f)
    (hit : ∀ c : Champ P V, c.Triggered b.grid.wire b.lineAt → F.layout.Hit c)
    {i p q} (hp : Layout.Unary i p) (hq : Layout.Unary i q) :
    F.W (p ⊓ q) = F.W p ⊓ F.W q := by
  obtain ⟨a, _, hn, hs'⟩ := hb
  obtain ⟨_, ht⟩ := hs' (hg.sound hs) hit
  exact ht.inf hn hp hq

variable {A D : Type} [AddCommGroup A] [Module ℝ A] [Preorder A]
variable {j : A → P} {H : A} {c : Catalog D A} {μ : Catalog.MixedRate D V}

theorem realized [IsOrderedAddMonoid P] (hb : b.Resonant F.h) (hp : b.Physical c μ j)
    (api : PagesAPI) (hs : Soft E K0 R) (hg : F.Basic E f) (hpr : F.Proper)
    (hit : ∀ k : Champ P V, k.Triggered b.grid.wire b.lineAt → F.layout.Hit k)
    (hj : ∀ a r, j (a + r • H) = j a + Poles.strip r)
    {x : Bool → V → Mark R}
    (hx : ∀ i (l : Lens V), l.Valid → eval (x i l.v) l = F.coeff i l) :
    c.Realized μ E H F.h x (fun p => F.W (j ∘ p)) f := by
  obtain ⟨a, ha, hn, hs'⟩ := hb
  obtain ⟨Z, hz⟩ := hp a ha
  have k := hg.sound hs
  obtain ⟨t, ht⟩ := hs' k hit
  have g := ht.full hn (hpr.proper hg hs)
  exact Spike.realized api hs (hpr.runs j H hj x hx)
    (fun i _ hl _ => k.good i hl _)
    (Bridge.volume hg.nonneg (fun _ => g.wire _) (fun i _ hl _ => g.col i hl _) hz
      (arrives_felt hs fun _ => k.nice _))

end Resonant
end Board
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
