module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Badge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Badge

/-! # Badge applies to the unit-loaded arrows -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory LatticeModifications Emission Supply Diagonal Caravel PIT Filter Bench

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {y : Yard s} {L : Lock y} {m : L.Officers}


namespace Lock
variable (L : Lock y)

abbrev pad (X : L.Wire) : L.Wire := tUnit L.Wire ⊗ₒ X

variable {L}

abbrev Line.pad {X Y : L.Wire} (f : L.Line X Y) : L.Line (L.pad X) (L.pad Y) :=
  ⟨Thread.left _ f.1, f.2.mono fun _ h => h.wl _⟩
end Lock

namespace Quay
variable (x : Quay y)

abbrev river : Reservoir.River x.I where
  A _ := s.D

abbrev wire := x.river.thread x.U
abbrev purse (P : K) : x.wire := (x.lock ⟨1, by norm_num⟩).hilum P
abbrev patch : Kerf.Lot x.river := fun _ => y.region

/-- One reading at one width. -/
structure Signal (d : Duration) (B : x.wire) where
  c : Pilot (x.captain d)
  Z : (x.pier d).C.Obj
  t : c.seat ((x.lock d).pad B) ⟶ Z

namespace Signal
variable {x} {d : Duration} {B : x.wire} (z : x.Signal d B)

abbrev sight : Sight (x.captain d) := ⟨z.c, _, z.Z, z.t⟩


/-- Delivered Kerf Badge, using unit-padded arrow on an unpadded payer. -/
abbrev mark (u : x.Fee) (P : K) : Kerf.Badge x.river x.U x.patch (x.purse P) B where
  target := u d z.Z
  read n hn f hf b := (x.pier d).price.readIm (u d) b
    (z.c.drive (Lock.Line.pad ⟨n, hn⟩) ≫ z.c.drive (Lock.Line.pad ⟨f, hf⟩) ≫ z.t)

end Signal
end Quay

variable (c : Pilot m)

/-- Naturality of peeling one layer of unit padding. -/
private abbrev peel (w : (L.pier m).Wind) (X : L.Wire) :
    c.seat (L.pad X) ≅ c.seat X :=
  c.live.unloaded (by rfl) w X

private theorem peel_pad (w : (L.pier m).Wind) {X Y : L.Wire} (f : L.Line X Y) :
    c.drive f.pad ≫ (peel c w Y).hom = (peel c w X).hom ≫ c.drive f :=
  c.live.unloaded_load (by rfl) w X Y _ f.2

private theorem peel_drive (w : (L.pier m).Wind) {X Y : L.Wire} (f : L.Line X Y) :
    ∃ g : L.Line X (L.pad Y), c.drive g = (peel c w X).inv ≫ c.drive f.pad := by
  let l : L.Line X (L.pad X) :=
    ⟨fun i => s.D.bench.F.map (tLUnit _).inv, .of_forall fun _ => Stored.supports_passive ..⟩
  let g : L.Line X (L.pad Y) := ⟨_, (l.2.and f.pad.2).mono fun _ h => h.1.seq h.2⟩
  exact ⟨g,
    (c.live.ply_seq (by rfl) w _ _ _ _ _ _ l.2 f.pad.2 g.2 (.of_forall fun _ => rfl)).symm⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Storm-admission variant. -/
theorem Storm.pad {c : Pilot m} {q : Sirocco} {P : K}
    {X : L.Wire} {Z : (L.pier m).C.Obj}
    {t : c.seat (L.pad X) ⟶ Z} {u : (L.pier m).Rate}
    (w : (L.pier m).Wind) (hu : IsCharge (C := (L.pier m).C.triCat) u)
    (n : L.Line (L.hilum P) (L.hilum P)) (hn : Stamp q P n)
    (f : L.Line (L.hilum P) X)
    (h : ∀ b ∈ Set.Ioo q.lo q.hi, (L.pier m).price.readIm u b
        (c.drive n.pad ≫ c.drive f.pad ≫ t) ≤ -q.gap) :
    Storm q P c u t := by
  obtain ⟨g, hg⟩ := peel_drive c w f
  refine Or.inr ⟨n, hn, g, fun b hb => le_trans ?_ (h b hb)⟩
  refine le_of_eq ((L.pier m).price.readIm_iso hu b
    (peel c w (L.hilum P)) (Iso.refl Z) ?_).symm
  rw [Iso.refl_hom, Category.comp_id, hg, ← Category.assoc (g := c.drive n), ← peel_pad]
  simp

open Topology

namespace Quay

omit [Wires.ExtensionKit] [Serre.Available] in
private theorem eventually_small {ε : ℝ} (hε : 0 < ε) : ∀ᶠ d in Kerf.small, d.val < ε :=
  tendsto_comap.eventually (gt_mem_nhds hε)

theorem Badge.washed {x : Quay y} {u : x.Fee} {A : x.Test} (h : x.Badge u A)
    (hu : ∀ d, IsCharge (C := (x.pier d).C.triCat) (u d))
    (w : ∀ d, (x.pier d).Wind) (P : K)
    {B : x.wire} (z : ∀ d, x.Signal d B) (accept : ∀ d, A d (z d).sight) :
    Kerf.Washed fun d => (z d).mark u P where
  quiet := Metric.tendsto_nhds.mpr fun δ hδ => by
    obtain ⟨ε, hε, p⟩ := h.quiet hδ
    exact (eventually_small hε).mono fun d hd => by
      rw [Real.dist_eq, sub_zero]
      exact p d hd _ (accept d)
  clean δ hδ := by
    obtain ⟨α, hα, ε, hε, p⟩ := (h P (lo := -0.29) (hi := -0.27)
      (by norm_num) (by norm_num) (by norm_num) hδ).exists
    refine ⟨α, ⟨hα.1, hα.2.le⟩, (eventually_small hε).mono ?_⟩
    intro d hd n hn f hf st
    by_contra! bad
    apply p d hd _ (accept d)
    apply Storm.pad (w d) (hu d) ⟨n, hn⟩ _ ⟨f, hf⟩
    · intro b hb
      change ((z d).mark u P).read n hn f hf b ≤ -(δ * α)
      rw [mul_comm δ]
      exact (bad b ⟨hb.1.le, hb.2.le⟩).le
    · rw [sub_mul, one_mul] at st
      exact st.mono fun _ a => ⟨a.rank, a.delay, a.reaches⟩

end Quay
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

