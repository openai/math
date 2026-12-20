module

public import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Board
public import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Local

/-! Closure and transport of the OK predicate. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Board
open Sheet Atlas Crash OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open Addr

variable {W : Coh} [W.Metric] {R ι κ : Type} [AddCommGroup R] [Fintype R]
  [Fintype ι] [Fintype κ]
variable [W.Strict] [BackAPI]
variable {M : Type 1} [RankLat M] {p : Param} {L : Lodge W R}
  {v : W.Place} {t : Torch W R ι κ} {ρ err : ℝ}
  (b : Board M p L v t ρ err)


variable {b} {j : ℕ} {y z : F M} {s s' : Finset Addr} {A B : W.C.Ob}
  {e d : Chart W Addr} {f : W.G.Back.NFlag}

namespace Fits
variable (h : b.Fits j y s A e f)
include h

theorem ok : b.OK j y := ⟨_, _, _, _, h⟩

theorem away_left : Disjoint s ({packet j} : Finset Addr) :=
  (Finset.disjoint_union_right.mp h.away).1

theorem stage : b.atlas.Loc (s ∪ {packet j}) (A * L.pkt) (e * b.left j) :=
  h.loc.mul (b.loc_left j) h.away_left

theorem host : f.host = W.H (A * L.pkt) := h.cheap.cheap.test.host

variable [W.TensorCompat] [Coh.BackLocal]

theorem change (hd : b.atlas.Loc s B d) : ∃ g, b.Fits j y s B d g := by
  obtain ⟨u, on, i, rfl⟩ := h.loc.bridge hd
  have w : u * L.pkt.back.id :ₒ (A * L.pkt).back ⟶ (B * L.pkt).back := by wt
  refine ⟨_, hd, h.away, h.cheap.act b.lodge on i, ?_⟩
  rw [← h.image, hd.pre_mul (b.loc_left j) on.tgt,
    (hd.mul (b.loc_left j) h.away_left).send_pre w (by wt) h.host]

theorem extend (dj : Disjoint s' s) (away : Disjoint s' (pad j))
    (hd : b.atlas.Loc s' B d) :
    b.Fits j y (s' ∪ s) (B * A) (d * e) (f.ll (W.H B)) := by
  refine ⟨hd.mul h.loc dj, Finset.disjoint_union_left.mpr ⟨away, h.away⟩,
    h.cheap.ll hd.register, ?_⟩
  have dj' := Finset.disjoint_union_right.mpr
    ⟨dj, (Finset.disjoint_union_right.mp away).1⟩
  rw [mul_assoc, hd.send_ll h.stage dj' h.host, h.image]

theorem enlarge (sub : s ⊆ s') (away : Disjoint s' (pad j))
    (hd : b.atlas.Loc s' B d) :
    ∃ g, b.Fits j y s' B d g := by
  have ext := h.extend Finset.disjoint_sdiff.symm (away.mono_left Finset.sdiff_subset)
    (b.atlas.loc_std (s' \ s))
  rw [Finset.sdiff_union_of_subset sub] at ext
  exact ext.change hd

end Fits

open scoped unitInterval

variable [W.TensorCompat] [Coh.BackLocal]

theorem OK.mix (hy : b.OK j y) (hz : b.OK j z) (a : I) : b.OK j (chord y z a) := by
  obtain ⟨s, _, _, _, h⟩ := hy
  obtain ⟨s', _, _, _, k⟩ := hz
  have away := Finset.disjoint_union_left.mpr ⟨h.away, k.away⟩
  have loc := b.atlas.loc_std (s ∪ s')
  obtain ⟨_, p⟩ := h.enlarge Finset.subset_union_left away loc
  obtain ⟨_, q⟩ := k.enlarge Finset.subset_union_right away loc
  refine ⟨_, _, _, _, loc, away, p.cheap.mix q.cheap a, ?_⟩
  rw [p.stage.send_mix p.host q.host, p.image, q.image, dil_chord]

theorem OK.spin (hy : b.OK j y) (he : b.atlas.Loc s A e)
    (hd : b.atlas.Loc s A d) (dj : Disjoint s (pad j)) :
    b.OK j (run (b.atlas.spin e d) y) := by
  obtain ⟨t, _, _, _, h⟩ := hy
  have away := Finset.disjoint_union_left.mpr ⟨dj, h.away⟩
  obtain ⟨_, w⟩ := h.enlarge Finset.subset_union_right away (b.atlas.loc_std _)
  have l := b.loc_left j
  have loc := he.rotate_loc hd w.loc Finset.subset_union_left
  refine ⟨_, _, _, _, loc, away, w.cheap, ?_⟩
  rw [run, ← (b.atlas.spin e d).embed.toPush.pushF_dil, ← w.image,
    (he.spin_rotate_mul hd w.loc l Finset.subset_union_left w.away_left).send w.stage
      (loc.mul l w.away_left) w.host]

end OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Board
