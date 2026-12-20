module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Stage
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.GeometryBasic

/-!
# Rig for pairing a box and a cone
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open First OAI.NumberTheory.HeckeWeil.AR C04.FA Tape Set Filter Topology
open scoped ENNReal

namespace Bargain

variable {E : Curve} {k : ℕ} {C D a w : ℝ} {c : C04.FA.Color E k}

/-- Prefix cylinder. -/
def brim (B : Box) (P : Label E k) (d : ℝ) : Motif E k :=
  ⟨B, P, fun _ y => y ≤ d, fun _ h => h⟩

/-- Single-column cone, closed convention. -/
def tent (B : Box) (P : Label E k) (β : ℝ) : Motif E k :=
  ⟨B, P, fun u y => u + β*y ≤ B.h, fun h => (add_le_add h le_rfl).trans⟩

structure Rig (a : ℝ) where
  B : Box
  d : ℝ
  β : ℝ
  thick : 0 < B.h
  pos : 0 < d
  lt : d < a
  slope : 0 < β

namespace Rig

variable (R : Rig a)

abbrev outer := roof R.B R.β R.d

lemma h_outer : R.outer.h = R.B.h + R.β * R.d := h_roof _ R.slope R.pos.le

lemma le : R.B ≤ R.outer := le_roof _ R.slope R.pos.le

lemma narrow (hw : R.outer.mass ≤ w) : R.B.mass ≤ w := (Box.mass_le_mass R.le).trans hw

def hit (u y : ℝ) : Prop := u + R.β*y ≤ R.outer.h

lemma hit_inside {u y} (hu : u ≤ R.B.h) (hy : y ≤ R.d) : R.hit u y := by
  rw [hit, R.h_outer]; exact add_le_add hu (mul_le_mul_of_nonneg_left hy R.slope.le)

lemma hit_outside {u y} (hu : R.B.h ≤ u) (h : R.hit u y) : y ≤ R.d := by
  rw [hit, R.h_outer] at h
  exact le_of_mul_le_mul_left (by linarith) R.slope

lemma hit_limit {u y} (hu : 0 < u) (h : R.hit u y) : y ≤ R.d + R.B.h / R.β := by
  rw [hit, R.h_outer] at h
  rw [← sub_le_iff_le_add', le_div_iff₀ R.slope]; linarith

variable (P : Label E k)

/-- Cone. -/
abbrev sail := tent R.outer P R.β

/-- Its meet with the box. -/
def piece : Motif E k := ⟨R.B, P, R.hit, (R.sail P).down⟩

/-- Its join with the box. -/
def joint : Motif E k :=
  ⟨R.outer, P, fun u y => R.hit u y ∨ u ≤ R.B.h,
    fun le => Or.imp ((R.sail P).down le) le.trans⟩

/-- Box on outer box. -/
def hull : Motif E k :=
  ⟨R.outer, P, fun u _ => u ≤ R.B.h, fun le => le.trans⟩

end Rig

namespace Stage

variable (G : Stage C D a c w) (R : Rig a) (P : Label E k) {v : ℝ}
variable [GeometryAPI]

lemma len_brim {B} (hw : B.mass ≤ w) {d} (hd : d ∈ Icc 0 a) :
    len (G.run (brim B P d)) = G.scale * B.mass * (d/a) := by
  apply G.run_len
  filter_upwards [G.base] with n ⟨_,h⟩
  have := h.page.geo.len_front hw (colorsOver _ c) G.i
    (fun _ => rational h.sub P) (show d ∈ _ from h.span.symm ▸ hd)
  rw [h.span, h.scale] at this
  exact this

lemma hull_eq {n} [(G.T n).Valid] (h : G.Here n) (hw : R.outer.mass ≤ v) :
    G.cut v (R.hull P) n = G.cut v (bare R.B) n := by
  rw [G.cut_bare n (R.narrow hw)]
  have he : R.outer.band.box R.B.h = R.B :=
    Box.ext rfl (Band.h_box_of_nonneg _ R.B.h_nonneg)
  rw [← he, h.page.geo.packet_ageTest hw _ (named h.sub P) R.le.2]
  rfl

variable [JetRowThm]

lemma eq_joint (hw : R.outer.mass ≤ v) :
    ∀ᶠ n in G.U, G.cut v (R.sail P) n ⊔ G.cut v (bare R.B) n = G.cut v (R.joint P) n := by
  filter_upwards [G.base] with n ⟨_,h⟩
  rw [← G.hull_eq R P h hw]
  exact (h.page.event_union hw _ (named h.sub P) ((R.sail P).desc _) ((R.hull P).desc _)).symm

lemma run_joint (hw : R.outer.mass ≤ w) :
    G.run (R.sail P) ⊔ G.run (bare R.B) = G.run (R.joint P) :=
  (G.X.cone.lim_sup ..).symm.trans (G.X.cone.congr (G.eq_joint R P hw))

omit [GeometryAPI] in
lemma eq_piece (hw : R.outer.mass ≤ v) :
    ∀ᶠ n in G.U, G.cut v (R.sail P) n ⊓ G.cut v (bare R.B) n = G.cut v (R.piece P) n := by
  filter_upwards [G.base] with n ⟨_,h⟩
  rw [G.cut_bare n (R.narrow hw)]
  exact h.page.event_restrict hw R.le Subset.rfl (named h.sub P) ((R.sail P).desc _)

omit [GeometryAPI] in
lemma run_piece (hw : R.outer.mass ≤ w) :
    G.run (R.sail P) ⊓ G.run (bare R.B) = G.run (R.piece P) :=
  (G.X.cone.lim_inf ..).symm.trans (G.X.cone.congr (G.eq_piece R P hw))

omit [GeometryAPI] in
lemma run_le (M N) (hp : M.P = N.P) (hle : M.B ≤ N.B) (hw : N.B.mass ≤ w)
    (ht : ∀ u ∈ Ioc 0 M.B.h, ∀ y, M.test u y → N.test u y) :
    G.run M ≤ G.run N := by
  apply G.X.cone.mono
  filter_upwards [G.base] with n ⟨_,h⟩
  unfold cut Motif.cut
  rw [hp]
  exact h.page.event_le hw hle _ (named h.sub N.P) (M.desc _) (N.desc _)
    fun u hu _ _ => ht u hu _

omit [GeometryAPI] in
lemma brim_le (hw : R.B.mass ≤ w) :
    G.run (brim R.B P R.d) ≤ G.run (R.piece P) :=
  G.run_le _ _ rfl le_rfl hw fun _ hu _ => R.hit_inside hu.2

lemma piece_len_lower (hw : R.B.mass ≤ w) :
    G.scale * R.B.mass * (R.d / a) ≤ len (G.run (R.piece P)) :=
  (G.len_brim P hw ⟨R.pos.le, R.lt.le⟩).ge.trans (len_mono (G.brim_le R P hw))

end Stage
end Bargain

end OAI.NumberTheory.BSD.RADCOM.Jet
