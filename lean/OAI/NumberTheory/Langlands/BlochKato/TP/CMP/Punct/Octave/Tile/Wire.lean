module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Obscure

/-!
# Wire kernels on a pair of tiles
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

namespace Tile

variable {O} (T U : O.Tile)

/-- Rail playing on direct colors. -/
def wire (w : Win) := O.line {T.mix U} w

theorem wire_pos {w z} (h : 0 < T.wire U w z) :
    0 < w z.1.toAdd ∧ O.tint z = T.mix U := O.line_pos.mp h

theorem wire_val (w) {z} (h : O.tint z = T.mix U) : T.wire U w z = w z.1.toAdd := by
  rw [wire,line_val,ite_eq_left (mem_singleton_iff.mpr h)]

@[simp] theorem wire_zero : T.wire U 0 = 0 := by
  apply Rail.eq
  intro z
  rw [wire,line_val]
  split <;> rfl

def turn (w : Win) : Win :=
  ⟨fun x => exp (-x) * w (-x),
   fun _ => mul_nonneg (Real.exp_pos _).le (w.nonneg _),
   contDiff_id.neg.exp.mul (w.smooth.comp contDiff_id.neg),
   (w.compact.comp_homeomorph (Homeomorph.neg ℝ)).mul_left⟩

theorem wire_turn (w) : U.wire T (turn w) = (T.wire U w).flip := by
  apply Rail.eq
  intro z
  change _ = (T.wire U w).val.flip z
  rw [Seam.flip_apply,wire,wire,line_val,line_val,map_inv]
  simp only [mem_singleton_iff, inv_eq_iff_eq_inv, mix, inv_div]
  split
  · rfl
  · rw [mul_zero]

/-- Strict height on the direct lift. -/
def Tall (r : ℝ) (w : Win) : Prop :=
  0 < r → ∀ x ∈ T.zone, ∀ y ∈ U.zone, r < exp x * w (x-y)

/-- Isolating height bound on direct, footprint away from
other deck delays. -/
structure Short (r : ℝ) (w : Win) : Prop where
  max : ∀ x ∈ T.zone, ∀ y ∈ U.zone, exp x * w (x-y) ≤ r
  alone (k : ℤ) : k ≠ 0 →
    ∀ x ∈ T.zone, ∀ y ∈ U.zone, x-y+k*v.period ∉ footprint w

variable {T U} {R S : O.Tile} {r : ℝ} {w : Win}

theorem Tall.turn (h : T.Tall U r w) : U.Tall T r (Tile.turn w) := by
  intro hr y hy x hx
  change _ < _ * (exp (-(y-x)) * w (-(y-x)))
  rw [neg_sub,←mul_assoc,←Real.exp_add,add_sub_cancel]
  exact h hr x hx y hy

theorem Short.sub (h : T.Short U r w) (f : R.Sub T) (g : S.Sub U) : R.Short S r w :=
  ⟨fun _ x _ y => h.max _ (f.zone x) _ (g.zone y),
   fun _ e _ x _ y => h.alone _ e _ (f.zone x) _ (g.zone y)⟩

theorem wire_sub (f : R.Sub T) (g : S.Sub U) (w) : R.wire S w = T.wire U w := by
  simp [wire,mix,f.hue,g.hue]

open scoped Pointwise in
private theorem Short.clip (h : T.Short U r w) {g} (hr : 0 < r)
    (p : T.Tall U r g) :
    ∃ q, T.Obscure U {T.mix U} q ∧ T.wire U w ≤ T.wire U g + T.wire U q := by
  have c : IsCompact (T.zone - U.zone) := by
    rw [sub_eq_add_neg]
    exact isCompact_Icc.add isCompact_Icc.neg
  have le : T.zone - U.zone ⊆ {z | w z < g z} := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact lt_of_mul_lt_mul_left
      ((h.max _ hx _ hy).trans_lt (p hr _ hx _ hy)) (Real.exp_pos _).le
  obtain ⟨l,q,e,left,right⟩ := chop c
    (isOpen_lt w.smooth.continuous g.smooth.continuous) le w
  have wg (x) : l x ≤ w x := e ▸ le_add_of_nonneg_right (q.nonneg _)
  have qw : q ≤ w := e ▸ fun x => le_add_of_nonneg_left (l.nonneg _)
  refine ⟨q,?_,?_⟩
  · intro k _ x hx y hy z
    by_cases hk : k = 0
    · exact right z ⟨x,hx,y,hy,by simp [hk]⟩
    exact h.alone k hk _ hx _ hy (footprint_mono qw z)
  unfold wire
  rw [←line_add,←e]
  refine O.line_mono Subset.rfl fun x => add_le_add ?_ le_rfl
  rcases (l.nonneg x).eq_or_lt with a|a
  · rw [← a]; exact g.nonneg _
  exact (wg x).trans (le_of_lt (left (foot a)))

end Tile
end Octave

namespace Octave.Tile

open Real (exp)
open Studio Set Filter Function
open scoped _root_.Topology NNReal Classical
open Oven
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] {F : Oven K} [F.Oiled] {O : Octave K F.v}
  {A B : Finset ℕ} {i j : ℕ} {c d e : ℕ → Paint K} {a b : ℝ}
  {T U V : O.Tile}

def cable (T U : O.Tile) (A : Finset ℕ) (d : ℕ → Paint K) (i j : ℕ) (r : ℝ) : F.Site :=
  shut (⨆ R : O.Tile, ⨆ (_ : R.Sub T), ⨆ S : O.Tile, ⨆ (_ : S.Sub U),
    ⨆ w, ⨆ (_ : R.Tall S r w),
      (R.key i * S.key j).part (F.box A (d - (R.wire S w).toll i j)))

variable {R S : O.Tile} {r : ℝ} {w : Win}

theorem cable_shut : Shut (T.cable U A d i j r) := shut_shut

theorem spawn (f : R.Sub T) (g : S.Sub U) (y : R.Tall S r w) :
    (R.key i * S.key j).part (F.box A (d - (R.wire S w).toll i j)) ≤
      T.cable U A d i j r := by
  refine le_trans ?_ le_shut
  exact le_iSup_of_le R (le_iSup_of_le f (le_iSup_of_le S
    (le_iSup_of_le g (le_iSup_of_le w (le_iSup_of_le y le_rfl)))))

theorem cable_le {p : F.Site} (hp : Shut p)
    (h : ∀ R S w, Sub R T → Sub S U → R.Tall S r w →
      (R.key i * S.key j).part (F.box A (d - (R.wire S w).toll i j)) ≤ p) :
    T.cable U A d i j r ≤ p := by
  apply hp.min
  simp only [iSup_le_iff]
  exact fun _ f _ g _ => h _ _ _ f g

theorem cable_anti (h : a ≤ b) : T.cable U A d i j b ≤ T.cable U A d i j a :=
  cable_le cable_shut fun _ _ _ f g y => spawn f g
    (fun ha _ x _ z => h.trans_lt (y (ha.trans_le h) _ x _ z))

theorem cable_sub (f : R.Sub T) (g : S.Sub U) :
    R.cable S A d i j r ≤ T.cable U A d i j r :=
  cable_le cable_shut fun _ _ _ a b => spawn (a.trans f) (b.trans g)

theorem cable_flip : T.cable U A d i j r ≤ U.cable T A d j i r := by
  refine cable_le cable_shut fun R S w f g y => ?_
  apply le_trans _ (spawn g f y.turn)
  rw [mul_comm,wire_turn,Rail.flip_toll]

theorem cable_symm : T.cable U A d i j r = U.cable T A d j i r :=
  le_antisymm cable_flip cable_flip

theorem cable_mono (p : A ⊆ B) (h : F.Below d e) :
    T.cable U A d i j r ≤ T.cable U B e i j r :=
  cable_le cable_shut fun _ _ _ f g y => le_trans (Key.mono _
    (F.box_mono p (h.mono fun _ x => sub_le_sub x le_rfl))) (spawn f g y)

variable (m : F.Pair A d i j)
include m

theorem cable_keeps {k : F.Key} (h : k.Fits A) :
    k.Keeps (T.cable U A d i j r) :=
  show T.cable U A d i j r ≤ (T.cable U A d i j r).comap k.op from
    cable_le (cable_shut.comap _) fun _ _ _ f g y _ x => spawn f g y
      ((h (m.pay _).left.toGood).part _ x)

theorem sector_fit : (T.key i * U.key j).Fits A :=
  (T.fits m.left).mul (U.fits m.right)

theorem cable_sector : T.cable U A d i j r ≤ (T.key i * U.key j).part (F.box A d) :=
  cable_le ((m.left.toGood.solid.map _).shut) fun R S w f g _ =>
    le_trans (Key.mono _ (F.box_mono le_rfl (Eventually.of_forall
      (sub_le_self d ((R.wire S w).toll_nonneg i j)))))
      ((sector_fit m m.left.toGood).le_part (Key.le_mul
        ((Key.mul_left ..).trans (f.le m.left.axis))
        ((Key.mul_right ..).trans (g.le m.right.axis))))

theorem cable_box : T.cable U A d i j r ≤ F.box A d :=
  (cable_sector m).trans (sector_fit m m.left.toGood).le

theorem cable_solid : Solid (T.cable U A d i j r) :=
  cable_shut.solid m.left.toGood.solid (cable_box m)

theorem cable_zero (h : r ≤ 0) :
    T.cable U A d i j r = (T.key i * U.key j).part (F.box A d) := by
  refine le_antisymm (cable_sector m)
    (le_trans ?_ (spawn T.refl U.refl (w := 0) (fun hr => (hr.not_ge h).elim)))
  rw [wire_zero,show (0 : Rail K).toll i j = 0 from (Track.zero_cut ..),sub_zero]

theorem Short.contact (h : T.Short U r w) (hr : 0 < r) :
    T.cable U A d i j r ≤ F.box A (d - (T.wire U w).toll i j) := by
  refine cable_le (m.pay _).left.toGood.solid.shut fun R S w' f g y => ?_
  obtain ⟨_,z,e⟩ := (h.sub f g).clip hr y
  rw [← wire_sub f g]
  exact z.compare m e

theorem cable_restrict (h : S.Sub U) :
    (S.key j).part (T.cable U A d i j r) ≤ T.cable S A d i j r := by
  apply Submodule.map_le_iff_le_comap.mpr
  refine cable_le (cable_shut.comap _) fun P Q w f g y => ?_
  rintro _ ⟨x,hx,rfl⟩
  rw [Submodule.mem_comap,← Key.mul_apply, mul_left_comm]
  have z : Q.Sub S ∨ S.Sub Q ∨ S.Apart Q := by
    have e := g.deck.trans h.deck.symm
    rcases le_total S.level Q.level with l|l
    · exact (refine e l).imp id (fun q => Or.inr q.symm)
    exact Or.inr (refine e.symm l)
  rcases z with z|z|z
  · rw [mul_comm (S.key j), (Key.le _ _).mp (z.le m.right.axis)]
    exact spawn f z y (Key.mem_part _ hx)
  · rw [(Key.le _ _).mp (z.le m.right.axis)]
    rw [← wire_sub P.refl z] at hx
    exact spawn f S.refl (w := w) (fun hr _ a _ b => y hr _ a _ (z.zone b))
      (Key.mem_part _ hx)
  · rw [z.zero m.right.axis,mul_zero]
    exact Submodule.zero_mem _

omit m

theorem cable_shift_le (k : ℤ) :
    T.cable U A d i j r ≤
      (T.shift k).cable (U.shift k) A d i j (exp (k*F.v.period)*r) := by
  refine cable_le cable_shut fun R S w f g y => ?_
  apply le_trans _ (spawn (f.shift k) (g.shift k) (w := w) ?_)
  · simp [wire,mix]
  intro hr x hx z hz
  have a : x - k*F.v.period ∈ R.zone := R.zone_shift.mp (by rwa [sub_add_cancel])
  have b : z - k*F.v.period ∈ S.zone := S.zone_shift.mp (by rwa [sub_add_cancel])
  have h := mul_lt_mul_of_pos_left
    (y (pos_of_mul_pos_right hr (Real.exp_pos _).le) _ a _ b)
    (Real.exp_pos (k*F.v.period))
  rwa [← mul_assoc,←Real.exp_add,add_sub_cancel,sub_sub_sub_cancel_right] at h

theorem cable_shift :
    (T.shift 1).cable (U.shift 1) A d i j (O.p*r) = T.cable U A d i j r := by
  apply le_antisymm
  · refine le_trans (cable_shift_le (-1)) ?_
    simp [shift,Real.exp_neg,← O.freq]
  · simpa [O.freq] using (cable_shift_le (T := T) (U := U) (A := A) (d := d)
      (i := i) (j := j) (r := r) 1)

end Octave.Tile
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
