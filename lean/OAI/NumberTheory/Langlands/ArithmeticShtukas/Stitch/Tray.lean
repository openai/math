module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Circuit.Tip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Morsels
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Placid
import OAI.NumberTheory.Langlands.Price.Complete
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Neighborhood

/-!
# Meals on flights
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

open MeasureTheory.Langlands

set_option autoImplicit false

open DG _root_.CategoryTheory
open LatticeModifications Cache Sweep Detect Mountain Bill Replay
open Filter _root_.Topology _root_.MeasureTheory UpperHalfPlane

variable {W : Type} {X Y : Cast}

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
  {L : Sweep.Grid}

variable [NormedAddCommGroup W] [NormedSpace ℝ W]

variable [Probe.PricingAPI]
  {i : Poster W L.d X} {j : Poster W L.d Y}
  {K : Set W} {b : Booth W (Jordan μ) Y.base.toDial}
  {p : Bridge X.base.toDial b.cache}
  {n : ℕ} {Ω : Jordan μ}
  {s : Climate G W} {last : Option (Partnering Y)}

/-- Rich bookings on these chapters. -/
structure Tray (L : Sweep.Grid)
    (i : Poster W L.d X) (j : Poster W L.d Y)
    (s : Climate G W) (l : G → ℝ) (K : Set W)
    (b : Booth W (Jordan μ) Y.base.toDial)
    (p : Bridge X.base.toDial b.cache) (n : ℕ) (U V : Set G) where
  Ω : Jordan μ
  compact : IsCompact (Ω : Set G)
  interior : (Ω : Set G) ∈ 𝓝 1
  chapters : ℕ → Finpartition Ω
  collar : Plaid.Collar Ω chapters
  morsels : Morsels s b l U V chapters
  circuit : Circuit L i j K b p n Ω

variable {l : G → ℝ} {U V : Set G}

lemma Airing.serves [hμ : IsHaarMeasureForMapOrZero μ]
    (h : Airing s K i j last b p)
    (left : i.OK L) (right : j.OK L) (t : Plaid.Texture l μ)
    (cv : IsCompact V) (u : U ∈ 𝓝 1)
    (hn : n < dawn L) {δ : ℝ} (hp : 0 < δ)
    {f : ℝ} (hf : Floor f) :
    ∃ d : Tray L i j s l K b p n U V,
      ∀ m, (d.circuit.pilot m).Tiny δ ∧ Photos last f hf d.Ω n (d.circuit.pilot m).D := by
  have := hμ.haar
  obtain ⟨U',v,servo⟩ := h.circuits left right hn hp hf
  obtain ⟨Ω,compact,interior,sub,z,fast,col⟩ := t.2 _ (inter_mem u v)
  have pos := jordan_pos interior
  obtain ⟨avg,c,r⟩ := servo Ω (fun _ hx => (sub hx).2) pos
  obtain ⟨me⟩ := avg.morsels pos (fun _ hx => (sub hx).1) fast cv
  exact ⟨⟨Ω,compact,interior,z,col,me,c⟩,r⟩

namespace Tray

variable (d : Tray L i j s l K b p n U V)

abbrev pilot := d.circuit.pilot

structure Cells where
  pack (a m : ℕ) (v : X.H.Act) :
    Replay.Pack ((d.pilot a).D.stage.S.obj v) (d.chapters m).parts
  label (a m v r) :
    (pack a m v).proj r ≫ (pack a m v).incl r =
      ((d.pilot a).D.stage.tap r.val).app v

def menu (cells : d.Cells) : Menu G W L X.H Y.H n where
  r := d.morsels.row
  z := d.circuit.z
  shot a :=
    { E := (d.pilot a).D.stage.edge
      b := (d.pilot a).D.stage.bow
      tap := fun _ r => (d.pilot a).D.stage.tap r.val
      packs := cells.pack a }
  deg := b.terms.deg

lemma stable (c : d.Cells) : Stable (d.menu c) s l V U :=
  ⟨c.label,d.morsels.fits,d.morsels.sharp⟩

lemma tips (c : d.Cells) (r : Index) (w : W) :
    Tips (d.menu c) (i.pay r) (j.pay r) w := by
  refine ⟨d.circuit.tipped_box r w, ?_⟩
  intro v m k
  change Zoom.tipped _ _ _ ((d.morsels.meal m).share k * _)
  erw [d.morsels.share]
  exact d.circuit.tipped_shard _ _ ((d.chapters m).le k.property)
    (d.morsels.positive ..) (d.morsels.avg m k w) (fun a => (c.pack a m v).obj k)
    (fun _ => ⟨_,_,(c.pack _ m v).same k,c.label ..⟩)

lemma final_credit (c : d.Cells) {f} {hf : Floor f} {v : Partnering Y}
    (g : ℝ) (gp : 0 < g)
    (a : ℕ) (photos : Photos (some v) f hf d.Ω n (d.pilot a).D)
    {ε} (drift : (d.pilot a).Placid ε) :
    Last Y.left (Y := Y.H) ⟨v f hf,Y.colors,g,gp⟩ X.portable
      n ((d.menu c).shot a).E ((d.menu c).shot a).tags := by
  cases n with
  | zero =>
    refine photos ?_ d.compact d.interior d.chapters d.collar v rfl
    apply Price.MapBounded.trans _ ((d.pilot a).right.bright.left I le_rfl).mapBounded
    refine ⟨⟨ε, ?_⟩, ⟨_, drift.mass⟩⟩
    have h (v) : Drift (X.H.P I) (Y.H.P I) 1 ε v ((d.pilot a).D.stage.S.obj v) :=
      drift.stage 0 v
    exact ⟨fun {_ v} => (h v).lower, fun {_ v} => (h v).upper⟩
  | succ _ => trivial

end Tray

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
