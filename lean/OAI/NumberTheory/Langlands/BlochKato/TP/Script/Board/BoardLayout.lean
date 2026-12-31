module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Layout.CompleteLayout
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridCarpet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridBasic

/-!
# Layout from a board pair

Any valid board gives a native slot-comparison layout. If it is also
witnessed, its layout is a donor: larger-context fills come directly
from commuting actors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board

open Spike ED ArithmeticGeometry.Langlands.Script
open scoped Ac

variable {C : Ac.{0}} [Abel C] {P V : Type} [AddCommGroup P] [Lattice P]

section
variable {α : Type} (b : Board C α P V)

lemma lineAt_plot (i l p) :
    b.lineAt i l p = plot (b.grid.incl p) (b.lane i l p) := by
  ext x
  constructor
  · rintro ⟨y, hy, e⟩
    exact ⟨_, hy, by rw [plot.show_tuple]; exact funext e⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun j => bipro.proj (fun _ => b.grid.obj p) j y,
      by simpa [col], fun _ => rfl⟩

end

variable (b : Board C Bool P V)

def pairLayout : Layout P V b.grid.Space := ⟨b.grid.wire, b.lineAt⟩

private lemma line_bound {i l p x} (hx : x ∈ b.lineAt i l p) (j) :
    x j ∈ b.grid.wire p :=
  let ⟨_, _, h⟩ := hx
  ⟨_, h j⟩

variable [Measured C] [Scalar C] [Division] [TorsionData] [Module ℝ P] [Poles P]
  [AddCommGroup V] [Module Torsion.P V]

namespace Valid

variable {b} {h : V → ℝ} (hb : b.Valid h)
include hb

private lemma localize {i l p x} (hl : l.Valid) (hx : b.line i l x)
    (hw : ∀ j, x j ∈ b.grid.wire p) :
    x ∈ b.lineAt i l p := by
  choose y hy using hw
  obtain ⟨q, z, hz, he⟩ := hx
  refine ⟨y, (hb.col_inc _ _ hl (show p ≤ p ⊔ q from le_sup_left) y).mp ?_, hy⟩
  have hi := (hb.col_inc _ _ hl (show q ≤ p ⊔ q from le_sup_right) z).mpr hz
  convert! hi using 1
  ext j
  exact b.grid.incl_injective _ (by rw [Grid.incl_inc, Grid.incl_inc, hy, he])

private lemma line_mono' (i) {l : Lens V} (hl : l.Valid) :
    Monotone (b.lineAt i l) :=
  fun _ _ e _ hx => localize hb hl ⟨_, hx⟩ fun j => b.grid.wire_mono e (b.line_bound hx j)

variable [IsOrderedAddMonoid P]
variable {a : Carpet K0 b.grid.Space}

omit hb [Division] [TorsionData] in
private lemma fattens (p : Bool → P) : Monotone (fat p) :=
  fun _ _ h _ => add_le_add le_rfl (Poles.strip_mono h)

lemma native_pair (ha : b.grid.Physical a) : b.pairLayout.Native a h where
  nonneg := zero_le_one
  nice := ha.wire_nice
  size p := (ha.wire_size p).trans (by rw [hb.rect.length, mul_one])
  good i _ _ p := by
    change a.Good (b.lineAt i _ p)
    rw [lineAt_plot]
    exact ha.good _
  rank i l hl p := by
    change a.rank (b.lineAt i l p) = _
    rw [lineAt_plot, ha.rank, mul_one, Sb.rk_eq]
    simpa [charge, axial_eq] using hb.rank i l hl p
  meet p q := by
    change b.grid.wire (embed (p ⊓ q)) = b.grid.wire (embed p) ⊓ b.grid.wire (embed q)
    rw [← hb.rect.meet]
    congr 1
    funext i
    exact Poles.box_inf ..
  w_fat p := b.grid.wire_mono.comp (fattens p)
  col_fat i _ hl p := (line_mono' hb i hl).comp (fattens p)
  inf := hb.rect.meet
  mono := line_mono' hb
  bound := fun _ => b.line_bound
  clip := fun hl _ hx => localize hb hl ⟨_, hx⟩

end Valid

private def recoord (o : Option (Lens V)) (l : Lens V) (e : o = some l) :
    l.Index → Block.Coord o :=
  cast (congrArg Block.Coord e.symm) -- cast is function

namespace Valid
variable {b} {h : V → ℝ} (hb : b.Valid h)
include hb

private lemma allowed_iff (s : ℝ) {c : Block P V} (hc : c.Valid)
    {x : c.Index → b.grid.Space} :
    x ∈ b.pairLayout.token s c ↔
      (∀ j, x j ∈ b.grid.wire (c.pad s)) ∧
      ∀ l (e : c.col = some l), b.line c.axis l (fun j => x (recoord _ _ e j)) := by
  rcases c with ⟨i, p, r, _|l⟩
  · exact ⟨fun hx => ⟨fun | () => hx, by rintro _ ⟨⟩⟩, fun hx => hx.1 ()⟩
  · change x ∈ b.lineAt i l _ ↔ _
    exact ⟨fun hx => ⟨b.line_bound hx, by rintro _ ⟨⟩; exact ⟨_, hx⟩⟩,
      fun hx => localize hb (hc _ rfl) (hx.2 l rfl) hx.1⟩

variable [IsOrderedAddMonoid P] {S : Set b.grid.Actor} (wit : b.Witness S)
include wit

private lemma amplify_sol (c : Champ P V) (hc : ∀ i, (c.block i).Valid)
    {x} (hx : c.Solves (b.pairLayout.token 0) x) (hx0 : x c.sel ≠ 0) :
    ∃ u ∈ S, Function.Injective u ∧ u.Shifts (c.block c.sel.1).pole ∧
      ∀ s, solo ((b.pairLayout.wire (tile 0 (both s))).map u.act : Set b.grid.Space) ⊆
        c.prize (b.pairLayout.token s) := by
  let L (i) := {l // (c.block i).col = some l}
  have hsub (i) : Subsingleton (L i) :=
    ⟨fun x y => Subtype.ext (Option.some.inj (x.2.symm.trans y.2))⟩
  have hm (i) := (allowed_iff hb _ (hc i)).mp (hx.mem i)
  obtain ⟨f, hS, hshift, he, hline, hinj⟩ := wit.solve
    (fun j : c.Index => (c.block j.1).pole) c.eqn
    (fun t : Σ i, L i => (c.block t.1).axis)
    (fun t => t.2.1)
    (fun t j => ⟨t.1, recoord _ _ t.2.2 j⟩)
    c.sel (fun t => hc _ _ t.2.2) (fun ε hε => by
      refine ⟨x, fun j => ?_, hx.eqn, fun t => (hm _).2 _ t.2.2, hx0⟩
      exact b.grid.wire_mono (fattens _ hε.le) ((hm j.1).1 j.2))
  refine ⟨f c.sel, hS _, hinj, hshift _, ?_⟩
  rintro s z ⟨y, hy, e⟩
  refine ⟨fun j => f j y, ⟨?_, ?_⟩, e⟩
  · intro i
    refine (allowed_iff hb _ (hc i)).mpr ⟨fun j => ?_,
      fun l el => hline ⟨i, ⟨l, el⟩⟩ y⟩
    have ee : (c.block i).pad s = embed (tile 0 (both s)) + (c.block i).pole := by
      rw [Block.pad, add_comm]
      congr 1
      ext; simp [embed, tile, Poles.strip_eq]
    rw [ee]
    exact hshift ⟨i, j⟩ _ hy
  · intro i
    have := congrArg (fun u : b.grid.Actor => u y) (he i)
    simpa using this

omit [IsOrderedAddMonoid P] in
private lemma slide (t : Place) :
    ∃ u ∈ S, Function.Injective u ∧ u.Shifts (embed (tile t 0)) := by
  obtain ⟨f, hS, hshift, _, _, hi⟩ := wit.solve
    (fun _ : Unit => embed (tile t 0)) (fun i : Empty => i.elim)
    (fun i : Empty => i.elim) (fun i => i.elim) (fun i => i.elim) ()
    (by rintro ⟨⟩) (fun ε hε => by
      have h (i) : 0 < Poles.width
          ((embed (P:=P) (tile t 0) + fun _ : Bool => (Poles.strip ε : P)) i) := by
        simpa [embed, Poles.width_box, tile]
      obtain ⟨x, hx, h0⟩ := hb.rect.exists_ne h
      exact ⟨fun _ => x, fun _ => hx, by rintro ⟨⟩, by rintro ⟨⟩, h0⟩)
  exact ⟨_, hS _, hi, hshift _⟩

variable {a : Carpet K0 b.grid.Space} (ha : b.grid.Physical a)

omit hb wit [Measured C] [Scalar C] [AddCommGroup V] [Module Torsion.P V]
    [Division] [TorsionData] [IsOrderedAddMonoid P] in
private lemma shift_wire {u : b.grid.Actor} {p : Box} (hs : u.Shifts (embed p)) (q : Box) :
    (b.pairLayout.wire q).map u.act ≤ b.pairLayout.wire (q+p) := by
  rintro _ ⟨x, hx, rfl⟩
  have e : embed (P:=P) (q+p) = embed q + embed p := by ext; simp [embed]
  change u x ∈ b.grid.wire (embed _)
  rw [e]
  exact hs _ hx

include ha

lemma donor_pair : b.pairLayout.Donor a h := by
  have n := hb.native_pair ha
  have l := n.toSound.film
  have keep (u : b.grid.Actor) (hi : Function.Injective u) : Keeps a u.act :=
    fun _ hx => ha.actor u hi hx
  refine ⟨n.toSound, b.grid.wire_mono, fun k hx => Grid.smul_mem_wire k hx, n.bound, ?_⟩
  rintro c t δ hd hc _ hp ⟨x, hx, h0⟩
  obtain ⟨u, hu, iu, su, win⟩ := amplify_sol hb wit c hc hx h0
  rw [hp] at su
  refine ⟨u.act, ⟨l, hd.le, shift_wire su, keep u iu, ?_⟩, fun s _ => win s⟩
  intro r
  obtain ⟨v, hv, iv, sv⟩ := slide hb wit r
  refine ⟨v.act, keep v iv, ?_, fun p => ?_⟩
  · ext y
    change v (u y) = u (v y)
    rw [←Grid.Actor.mul_apply, ←Grid.Actor.mul_apply, (wit.comm v hv u hu).eq]
  · obtain ⟨hm, he⟩ := keep v iv (l.nice p)
    apply hm.eq (l.nice _) (shift_wire sv p)
    rw [he, l.size, l.size, Poles.vol_add_zero (by simp)]

end Valid
end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board
