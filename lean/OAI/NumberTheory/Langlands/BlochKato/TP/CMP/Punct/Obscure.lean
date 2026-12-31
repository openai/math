module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Note

/-!
# Obscure lag triangles
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Octave

open Real (exp)
open Studio Set Filter Function
open scoped _root_.Topology NNReal Classical

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {v : Place ℚ} (O : Octave K v)

def line (C : Set O.G) (w : Win) : Rail K := Rail.voice K (O.shades C) w

theorem line_val (C w z) :
    O.line C w z = if O.tint z ∈ C then w z.1.toAdd else 0 :=
  (Rail.voice_apply _ _ z).trans (by split <;> simp_all only [shades_mem] <;> split <;> first | rfl | contradiction)

theorem line_pos {C w z} :
    0 < O.line C w z ↔ 0 < w z.1.toAdd ∧ O.tint z ∈ C := Rail.voice_pos

theorem line_mono {C D} {w v} (h : C ⊆ D) (g : w ≤ v) :
    O.line C w ≤ O.line D v := by
  intro z
  rw [line_val]
  split
  · rw [line_val,ite_eq_left (h (by assumption))]
    exact g _
  exact Rail.nonneg ..

theorem line_add (C w v) : O.line C (w + v) = O.line C w + O.line C v :=
  Rail.voice_add ..

namespace Tile

open scoped Pointwise

variable {O} (T U : O.Tile) (C : Set O.G) (w : Win)

def mix := T.hue / U.hue

def Obscure : Prop :=
  ∀ (k : ℤ), T.mix U * O.φ ^ k ∈ C →
    ∀ x ∈ T.zone, ∀ y ∈ U.zone, x-y+k*v.period ∉ footprint w

variable {T U C w}

private def mid (T : O.Tile) (C : Set O.G) : Set O.G := {g | T.hue / g ∈ C}

private theorem Obscure.hide (h : T.Obscure U C w) (H : ℝ) :
    ∃ v' : Win, (∀ x ∈ T.zone - footprint w, H ≤ v' x) ∧
      ∀ (k : ℤ), U.hue * O.φ ^ k ∈ mid T C →
        ∀ y ∈ U.zone, ¬ 0 < v' (y + k*v.period) := by
  let D := {k : ℤ | U.hue * O.φ ^ k ∈ mid T C}
  let p (k : ℤ) := k * v.period
  have c : IsClosed (U.zone + p '' D) :=
    (((Homeomorph.mulRight₀ _ O.pos.ne').isClosedEmbedding.comp
      Int.isClosedEmbedding_coe_real).isClosedMap D (isClosed_discrete D)).add_left_of_isCompact
        isCompact_Icc
  have dis : T.zone - footprint w ⊆ (U.zone + p '' D)ᶜ := by
    rintro _ ⟨x,hx,l,hl,rfl⟩ ⟨y,hy,_,⟨k,e,rfl⟩,eq⟩
    apply h (-k) _ x hx y hy
    · rwa [show x-y+((-k:ℤ) : ℝ)*v.period = l by unfold p at eq; push_cast; linarith]
    · rw [mix,zpow_neg,←div_eq_mul_inv,←div_mul_eq_div_div]; exact e
  obtain ⟨f,-,eq,out⟩ := shutter (by rw [sub_eq_add_neg]; exact isCompact_Icc.add (compact_footprint _).neg) c.isOpen_compl dis
  exact ⟨f.times (fun _ => max H 0) (fun _ => le_max_right ..) contDiff_const,
    fun _ e => by rw [Win.times_apply,eq _ e,one_mul]; exact le_max_left ..,
    fun k e y hy q => out (foot (pos_of_mul_pos_left q (le_max_right ..)))
      ⟨y,hy,_,⟨k,e,rfl⟩,rfl⟩⟩

end Tile
end Octave
namespace Octave.Tile

open Real (exp)
open Studio Set Filter Function
open scoped _root_.Topology NNReal Classical
open Oven
open scoped Pointwise
open Fringe
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] {F : Oven K} {O : Octave K F.v}
  {A B : Finset ℕ} {i j : ℕ} {c d e : ℕ → Paint K} {a b : ℝ}
  {T U V : O.Tile}
  {C : Set O.G} {w : Win}

/-- Composing possible supports of a seam with a drum at T
requires only an umbrella lag away from all returns of U. -/
theorem Obscure.cover (h : T.Obscure U C w) (s : ℝ≥0) :
    ∃ p : Track K, p.Tight ∧ F.Skew U.drum p ∧
      ∀ n, Triad (O.line C w).val ((s • T.drum) n).val (p n).val := by
  obtain ⟨H,B⟩ := ((compact_footprint w).image
    (Real.continuous_exp.mul (w.smooth.continuous.add
      (continuous_const (y := s * (1/F.v.period)))))).bddAbove
  obtain ⟨f,r,d⟩ := h.hide H
  refine ⟨fun n => O.line (T.mid C) (slide (τ n + τ n) f), ?_,
    Eventually.of_forall ?_, fun n => triad_iff.mpr ?_⟩
  · obtain ⟨a,e⟩ := isBounded_iff_forall_norm_le.mp (compact_footprint f).isBounded
    obtain ⟨H',B'⟩ := ((compact_footprint f).image f.smooth.continuous).bddAbove
    apply Track.tight_of (neg_le_self (abs_nonneg a)) (H := H')
    intro n z y
    obtain ⟨zf,t⟩ := O.line_pos.mp y
    have : tick n z ∈ footprint f := foot (show 0 < f (tick n z) from zf)
    rw [line_val,ite_eq_left t]
    exact ⟨abs_le.mp ((e _ this).trans (le_abs_self _)), B' (mem_image_of_mem _ this)⟩
  · intro n x hx a b e y z
    obtain ⟨k,l,col⟩ := O.echo n x hx e
    obtain ⟨ta,ca⟩ := U.drum_carries n a y
    obtain ⟨tb,cb⟩ := O.line_pos.mp z
    rw [col,ca] at cb
    apply d k cb _ (Ioo_subset_Icc_self ta)
    rw [← l]; exact tb
  · intro a b y z
    obtain ⟨ta,ca⟩ := O.line_pos.mp y
    obtain ⟨tb,cb⟩ := T.drum_carries.smul s n b z
    have e : O.tint (a⁻¹*b) ∈ T.mid C := by
      change T.hue / _ ∈ C
      rwa [map_mul,map_inv,cb,←div_eq_inv_mul,div_div_cancel]
    rw [Pi.smul_apply,Rail.smul_apply,line_val,ite_eq_left ca,line_val,ite_eq_left e,slide_apply]
    refine le_trans ?_ (r _ ⟨_,Ioo_subset_Icc_self tb,_,foot ta,?_⟩)
    · refine le_trans ?_ (B (mem_image_of_mem _ (foot ta)))
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (drum_high ..) s.coe_nonneg)) (Real.exp_pos _).le
    · change (b.1.toAdd - _) - _ = -a.1.toAdd + b.1.toAdd - _
      ring

end Octave.Tile

namespace Rail

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

abbrev toll (p : Rail K) (i j : ℕ) := p.repeatTrack.cut i j

variable (i j : ℕ)

theorem toll_nonneg (p : Rail K) : 0 ≤ p.toll i j := Track.cut_nonneg _ _ _

theorem toll_mono {p q : Rail K} (h : p ≤ q) : p.toll i j ≤ q.toll i j :=
  fun _ => Rail.cut_mono _ _ h

@[simp] theorem add_toll (p q : Rail K) :
    (p+q).toll i j = p.toll i j + q.toll i j := Track.add_cut ..

@[simp] theorem flip_toll (p : Rail K) : p.flip.toll i j = p.toll j i := Track.flip_cut ..

end Rail
namespace Oven

open Studio Filter Function
open scoped _root_.Topology Classical
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {c d e : ℕ → Paint K} {a b : ℝ}

/-- Pair of distinct active axes, with z active separately. -/
structure Pair (A d i j) : Prop where
  left : F.Flag A d i
  right : F.Flag A d j
  ne : i ≠ j

variable {F} (m : F.Pair A d i j)

include m

omit [Stabilizers K] in
theorem Pair.symm : F.Pair A d j i := ⟨m.right,m.left,Ne.symm m.ne⟩

omit [Stabilizers K] in
theorem Pair.change (go : F.Good A e) : F.Pair A e i j :=
  ⟨{m.left with toGood := go}, {m.right with toGood := go}, m.ne⟩

variable [F.Oiled]

theorem Pair.toll (p : Rail K) : F.Pass A (p.toll i j) :=
  p.tight.pass F.oil m.left.sub m.left.here m.right.here m.ne m.left.ne

theorem Pair.pay (p : Rail K) : F.Pair A (d - p.toll i j) i j :=
  m.change (m.left.toGood.less (m.toll p))

end Oven

namespace Octave.Tile

open Real (exp)
open Studio Set Filter Function
open scoped _root_.Topology NNReal Classical
open Oven
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] {F : Oven K} [F.Oiled] {O : Octave K F.v}
  {A B : Finset ℕ} {i j : ℕ} {c d e : ℕ → Paint K} {a b : ℝ}
  {T U V : O.Tile}
  {C : Set O.G} {w : Win} (m : F.Pair A d i j)

include m

/-- Obscure seams impose no restriction on the pair sector. -/
theorem Obscure.absent (h : T.Obscure U C w) :
    (T.key i * U.key j).part (F.box A d) ≤ F.box A (d - (O.line C w).toll i j) := by
  have n := (m.pay (O.line C w)).left
  have sub : (U.key j).part (F.box A d) ≤
      F.box A (d - (O.line C w).toll i j) ⊔ F.hole A d i T.drum := by
    have sol (s) : Solid (F.damp A d i T.drum s) :=
      m.left.solid_muff F.oil (T.beat.tight.smul s)
    rw [hole,sup_iInf_of_solid n.toGood.solid.shut _ (fun s => (sol s).shut)
      ⟨0,sol _⟩ (F.damp_anti ..).directed_ge]
    refine le_iInf fun s => ?_
    obtain ⟨p,t,k,y⟩ := h.cover s
    exact (off m.right t k).trans (m.left.toGood.tri (w := (O.line C w).repeatTrack)
      F.oil m.left.here m.right.here m.left.perm m.ne m.left.ne m.right.ne
        (Eventually.of_forall y))
  rw [Key.part_mul]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (sub hx)
  rw [map_add,null m.left hb,add_zero]
  exact T.keeps n ha

theorem Obscure.compare (h : T.Obscure U C w) {p q : Rail K}
    (le : q ≤ p + O.line C w) :
    (T.key i * U.key j).part (F.box A (d - p.toll i j)) ≤ F.box A (d - q.toll i j) := by
  refine (h.absent (m.pay p)).trans ?_
  rw [sub_sub,← Rail.add_toll]
  exact F.box_mono le_rfl (Eventually.of_forall (sub_le_sub_left (Rail.toll_mono i j le) d))

end Octave.Tile
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
