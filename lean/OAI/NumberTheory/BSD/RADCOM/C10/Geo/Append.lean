module

public import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Half
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Cat
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Legal
import OAI.NumberTheory.BSD.RADCOM.HMat.Schur
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Extending a geometry by a block

`Geo.Append` (no new pins), `Geo.Dock` (install half-unit pins).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Filter
open Function (Embedding)

variable {I J : Type}

namespace Pins

variable [Finite I]

abbrev enlarge (P : Pins I) (J : Type) : Pins (I ⊕ J) :=
  P.map .inl

theorem enlarge_mat (P : Pins I) (J : Type) [Finite J] :
    (P.enlarge J).mat = P.mat.vcat 0 := by
  change (QMat.select Sum.inl).adj * P.mat = _
  hmat

/-- Add queries while adding anchors. -/
abbrev addEmb (P : Pins I) [Finite J] (a : I ↪ J) (R : Pins J) :
    PinEmb P ((P.map a).cat R) :=
  (P.mapEmb a).trans ((P.map a).inl R)

theorem addEmb_anc (P : Pins I) [Finite J] (a : I ↪ J) (R : Pins J) :
    (P.addEmb a R).anc = a := rfl

theorem free_addEmb (P : Pins I) [Finite J] (a : I ↪ J) (R : Pins J)
    (Y : QMat R.J J)
    (ho : Y * (QMat.select a).adj = 0) (hi : Y * R.mat = 1) :
    (P.addEmb a R).Free := by
  refine ⟨QMat.vcat 0 Y, ?_, ?_⟩
  · change (QMat.vcat 0 Y : QMat (P.J ⊕ R.J) J) * (QMat.select a).adj = 0
    hmat [ho]
  · change (QMat.vcat 0 Y : QMat (P.J ⊕ R.J) J) *
      (((QMat.select a).adj * P.mat).hcat R.mat) =
        (1 : QMat (P.J ⊕ R.J) (P.J ⊕ R.J)) -
          (QMat.select (Sum.inl : P.J → P.J ⊕ R.J)).adj * QMat.select (Sum.inl : P.J → P.J ⊕ R.J)
    hmat [ho, hi]

theorem free_addEmb_inl (P : Pins I) [Finite J] (R : Pins (I ⊕ J))
    (Y : QMat R.J J) (hi : Y * R.mat.bot = 1) :
    (P.addEmb .inl R).Free := by
  refine P.free_addEmb _ R (QMat.hcat 0 Y) ?_ ?_
  · change QMat.hcat 0 Y * (QMat.select (Sum.inl : I → I ⊕ J)).adj = 0
    hmat
  · hmat [hi]

/-- Add a half-unit pin per new row. -/
abbrev dock (P : Pins I) (J : Type) [Fintype J] : Pins (I ⊕ J) :=
  (P.enlarge J).cat (.half .inr)

abbrev dockEmb (P : Pins I) (J : Type) [Fintype J] :
    PinEmb P (P.dock J) :=
  P.addEmb .inl (.half .inr)

theorem half_inr_mat (I J : Type) [Finite I] [Fintype J] :
    (half (.inr : J ↪ I ⊕ J)).mat =
      QMat.vcat 0 ((1/2 : ℝ) • (1 : QMat J J)) := by
  change ((1/2 : ℝ) • (QMat.select (Sum.inr : J → I ⊕ J)).adj) =
    QMat.vcat 0 ((1/2 : ℝ) • (1 : QMat J J))
  hmat

section
variable (P : Pins I) (J : Type) [Fintype J]

theorem dock_mat :
    (P.dock J).mat = QMat.block P.mat 0 0 ((1/2 : ℝ) • (1 : QMat J J)) := by
  unfold dock
  rw [cat_mat, enlarge_mat, half_inr_mat]
  change (P.mat.vcat 0).hcat (QMat.vcat 0 ((1/2 : ℝ) • (1 : QMat J J))) = _
  hmat

theorem free_dockEmb : (P.dockEmb J).Free := by
  apply free_addEmb_inl P _ ((2 : ℝ) • (1 : QMat J J))
  rw [half_inr_mat]
  hmat

end

omit [Finite I] in
theorem Half.cat {P R : Pins I} (f : P.J ↪ I) (g : R.J ↪ I)
    (h : P.Half f) (k : R.Half g) (pos : P.J ⊕ R.J ↪ I)
    (l : ∀ j, pos (.inl j) = f j) (r : ∀ j, pos (.inr j) = g j) :
    (P.cat R).Half pos := by
  classical
  refine QMat.ext ?_
  rintro i (j|j) <;>
    simp [h.mat, k.mat, QMat.adj_apply, QMat.select_apply]
  all_goals first | erw [l] | erw [r]

theorem Half.dock {P : Pins I} {f : P.J ↪ I} (h : P.Half f)
    (J : Type) [Fintype J] :
    (P.dock J).Half (f.sumMap (.refl J)) :=
  Half.cat _ _ (h.map .inl) (half_half _) _ (fun _ => rfl) (fun _ => rfl)

variable [Finite J] {P : Pins I} {X : HMat I}

theorem Legal.enlarge (hx : P.Legal X) (C : QMat I J) (Y : HMat J) :
    (P.enlarge J).Legal (X.block C Y) ↔
      ((X - P.floor).block C (Y - 1)).PosDef := by
  have hp := hx.base_pos
  have f : (P.enlarge J).floor = P.floor.block 0 1 := by
    rw [Pins.enlarge, P.floor_map_formula _ hp]
    change 1 + (P.floor - 1).pull (QMat.select Sum.inl) = _
    hmat
  rw [legal_iff, and_iff_right (P.base_map_pos _ hp), f, HMat.sub_block, sub_zero]

theorem Legal.eventually_enlarge (hx : P.Legal X) (C : QMat I J) (Y : HMat J) :
    ∀ᶠ t : ℝ in atTop, (P.enlarge J).Legal (X.block C (Y + t • 1)) := by
  let L := (X - P.floor)⁻¹.pull C + 1 - Y
  filter_upwards [eventually_gt_atTop ‖L‖] with t ht
  rw [hx.enlarge, HMat.posDef_block_iff, and_iff_right hx.margin, HMat.schur]
  rw [show _ - _ = t • (1 : HMat J) - L by unfold L; abel]
  refine (HMat.posDef_one.smul (sub_pos.mpr ht)).of_le ?_
  rw [sub_smul]
  exact sub_le_sub le_rfl (HMat.le_norm_smul_one L)

end Pins

namespace Geo

variable {C D : Type}

section Color

variable {a : I → C} {b : J → C} {d : D → C}

theorem colored_smul {x : QMat I J} (t : ℝ) (hx : x.Colored a b) :
    (t • x).Colored a b :=
  hx.smul_of_mem (fun _ => trivial)

theorem colored_vcat {x : QMat I D} {y : QMat J D}
    (hx : x.Colored a d) (hy : y.Colored b d) :
    (x.vcat y).Colored (Sum.elim a b) d := by
  refine ⟨?_, fun _ _ => trivial⟩
  rintro (i|j) k h
  · exact hx.color h
  · exact hy.color h

theorem colored_hcat {x : QMat D I} {y : QMat D J}
    (hx : x.Colored d a) (hy : y.Colored d b) :
    (x.hcat y).Colored d (Sum.elim a b) := by
  refine ⟨?_, fun _ _ => trivial⟩
  rintro k (i|j) h
  · exact hx.color h
  · exact hy.color h

theorem colored_block {x : HMat I} {y : HMat J} {z : QMat I J}
    (hx : x.mat.Colored a a) (hz : z.Colored a b) (hy : y.mat.Colored b b) :
    (x.block z y).mat.Colored (Sum.elim a b) (Sum.elim a b) := by
  refine ⟨?_, fun _ _ => trivial⟩
  rintro (i|i) (j|j) h
  · exact hx.color h
  · exact hz.color h
  · exact hz.adj.color h
  · exact hy.color h

end Color


variable {Ω : Samples} {a : D → C} (G : Geo Ω a)

/-- Pin data for a block append. -/
structure AddPins (J : Type) where
  P : Pins (G.I ⊕ J)
  pe : PinEmb G.P P
  pos : P.J ↪ G.I ⊕ J
  half : P.Half pos
  anc : pe.anc = .inl
  free : pe.Free

abbrev noPins (J : Type) : AddPins G J :=
  ⟨G.P.enlarge J, G.P.mapEmb .inl, _, G.half.map .inl, rfl, G.P.free_mapEmb _⟩

abbrev dockPins (J : Type) [Fintype J] : AddPins G J :=
  ⟨G.P.dock J, G.P.dockEmb J, _, G.half.dock J, rfl, G.P.free_dockEmb J⟩

variable [Fintype J]

/-- Block append with specified pins. -/
structure Addon (b : J → C) (p : AddPins G J) where
  cross : QMat G.I J
  bot : HMat J
  B : QMat J D
  cross_color : cross.Colored G.c b
  bot_color : bot.mat.Colored b b
  B_color : B.Colored b a
  legal : p.P.Legal (G.X.block cross bot)

/-- Append with no new pins. -/
abbrev Append (b : J → C) := Addon G b (noPins G J)

/-- Append with pins on all new anchors. -/
abbrev Dock (b : J → C) := Addon G b (dockPins G J)


namespace Addon

variable {G} {b : J → C} {p : AddPins G J} (A : Addon G b p)

/-- Geometry after appending. -/
abbrev geo : Geo Ω a where
  I := G.I ⊕ J
  P := p.P
  pos := p.pos
  c := Sum.elim G.c b
  X := G.X.block A.cross A.bot
  noise ω := (G.noise ω).block 0 0
  B := G.B.vcat A.B
  pins := p.half
  X_color := colored_block G.X_color A.cross_color A.bot_color
  B_color := colored_vcat G.B_color A.B_color
  noise_nonneg ω := by
    rw [show ((G.noise ω).block 0 0 : HMat (G.I ⊕ J)) =
      (G.noise ω).pull (QMat.select Sum.inl) by hmat]
    exact HMat.pull_nonneg (G.noise_nonneg ω) _
  noise_cont := by
    rintro (i|i) (j|j)
    · exact G.noise_cont i j
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  legal := A.legal

theorem geo_X : A.geo.X = G.X.block A.cross A.bot := rfl

theorem geo_B : A.geo.B = G.B.vcat A.B := rfl

theorem geo_noise (ω : Ω) : A.geo.noise ω = (G.noise ω).block 0 0 := rfl

theorem geo_cov (Z : HMat D) (ω : Ω) : A.geo.cov Z ω =
    (G.cov Z ω).block (A.cross + G.B * Z.mat * A.B.adj) (A.bot + Z.push A.B) := by
  change (G.X.block A.cross A.bot + Z.push (G.B.vcat A.B)
    + (G.noise ω).block 0 0) = (G.X + Z.push G.B + G.noise ω).block _ _
  hmat

def extension : Ext G A.geo where
  pe := p.pe
  free := p.free
  color := by rw [p.anc]; rfl
  X_eq := by
    rw [p.anc]
    change (G.X.block A.cross A.bot).select Sum.inl = _
    hmat
  B_eq := by
    rw [p.anc]
    change QMat.select Sum.inl * (G.B.vcat A.B) = _
    hmat
  noise_eq ω := by
    rw [p.anc]
    change ((G.noise ω).block 0 0 : HMat (G.I ⊕ J)) =
      (G.noise ω).pull (QMat.select Sum.inl)
    hmat

theorem extension_pe : A.extension.pe = p.pe := rfl

end Addon

theorem legal_enlarge (c : QMat G.I J) (Y : HMat J) :
    (G.P.enlarge J).Legal (G.X.block c Y) ↔
      (G.margin.block c (Y - 1)).PosDef := by
  rw [G.legal.enlarge, margin, floor_eq]

theorem eventually_enlarge (c : QMat G.I J) (Y : HMat J) :
    ∀ᶠ t : ℝ in atTop, (G.P.enlarge J).Legal (G.X.block c (Y + t • 1)) :=
  G.legal.eventually_enlarge _ _


theorem Append.of_large {b : J → C}
    {c : QMat G.I J} (hc : c.Colored G.c b)
    {Y : HMat J} (hY : Y.mat.Colored b b)
    {B : QMat J D} (hB : B.Colored b a)
    {Z : HMat D} (hz : Z ∈ G.dom) :
    ∀ᶠ t : ℝ in atTop, ∃ A : Append G b,
      A.cross = c ∧ A.bot = Y + t • 1 ∧ A.B = B ∧ Z ∈ A.geo.dom := by
  change G.P.Legal (G.X + Z.push G.B) at hz
  filter_upwards [G.eventually_enlarge c Y,
    hz.eventually_enlarge (c + G.B * Z.mat * B.adj) (Y + Z.push B)]
      with t h ht
  have hy : (Y + t • (1 : HMat J)).mat.Colored b b :=
    hY.add (colored_smul t QMat.Graded.one)
  refine ⟨⟨c, Y + t • 1, B, hc, hy, hB, h⟩, rfl, rfl, rfl, ?_⟩
  change (G.P.enlarge J).Legal (G.X.block c (Y + t • 1) + Z.push (G.B.vcat B))
  rw [show _ + _ = (G.X + Z.push G.B).block (c + G.B * Z.mat * B.adj)
    (Y + Z.push B + t • 1) by hmat]
  exact ht

end Geo
end OAI.NumberTheory.BSD.RADCOM.C10
