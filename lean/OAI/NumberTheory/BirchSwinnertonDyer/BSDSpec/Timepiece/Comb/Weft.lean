module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Ratchet

/-!
# Seams at a fixed subgroup and characters
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Timepiece.Comb

open scoped Classical
open Function

variable {p : Nat.Primes} {E : Enamel p}

namespace Fur


@[ext] lemma ext {m n : Fur E} (h : ∀ τ, m τ = n τ) : m = n := by
  cases m; cases n
  congr
  exact LocallyConstant.ext h

lemma zero_le (m : Fur E) (τ) : 0 ≤ m τ := m.nonneg _

lemma lc (m : Fur E) : IsLocallyConstant (fun τ => m τ) := m.isLocallyConstant

def cut (m : Fur E) {s : Set E.J} (hs : IsClopen s) : Fur E where
  toLocallyConstant := m.toLocallyConstant.indicator hs
  nonneg := by
    intro τ
    change 0 ≤ m.toLocallyConstant.indicator hs τ
    rw [LocallyConstant.indicator_apply_eq_if]
    exact ite_nonneg (m.zero_le τ) le_rfl

lemma cut_apply (m : Fur E) {s : Set E.J} (hs : IsClopen s) (τ : E.J) :
    m.cut hs τ = if τ ∈ s then m τ else 0 :=
  LocallyConstant.indicator_apply_eq_if (hU := hs) ..

def const (E : Enamel p) (d : ℝ) : Fur E :=
  ⟨LocallyConstant.const _ (max 0 d), fun _ => le_max_left ..⟩

lemma const_apply (d : ℝ) (τ) : const E d τ = max 0 d := rfl

lemma of_fibers {I : Type} [Fintype I] (c : E.J → I) {m : Fur E} {b : I → Fur E}
    (h : ∀ i τ, b i τ = if c τ = i then m τ else 0) : m.Branches b := by
  intro τ
  refine ⟨by simp [h], fun i j hi hj => ?_⟩
  rw [h] at hi hj
  grind


def coupon (H : E.Level) (r : ℝ) : Fur E :=
  (const E (r * H.toSubgroup.index)).cut H.isClopen

lemma index_pos (H : E.Level) : (0 : ℝ) < H.toSubgroup.index :=
  Nat.cast_pos.mpr (Nat.card_pos (α := E.J ⧸ H.toSubgroup))

lemma coupon_apply (H : E.Level) (r : ℝ) (σ : E.J) :
    coupon H r σ = if σ ∈ H then max 0 r * H.toSubgroup.index else 0 := by
  simp [coupon, cut_apply, const_apply, max_mul_of_nonneg _ _ (index_pos H).le]

lemma coupon_top (r : ℝ) (σ : E.J) :
    coupon (E := E) ⊤ r σ = max 0 r := by
  rw [coupon_apply, _root_.ite_eq_left (by trivial)]
  change max 0 r * ((⊤ : Subgroup E.J).index : ℝ) = _
  simp

lemma coupon_spot (H : E.Level) {r : ℝ} (hr : 0 ≤ r) :
    (coupon H r).Spot H (r * H.toSubgroup.index) := by
  intro τ; simp [coupon_apply, hr]

lemma coupon_mono (H : E.Level) {r s} (h : r ≤ s) (τ) : coupon H r τ ≤ coupon H s τ := by
  rw [coupon_apply, coupon_apply]
  split
  · gcongr
  · exact le_rfl

lemma coupon_support {H : E.Level} {r τ} (h : 0 < coupon H r τ) :
    τ ∈ H ∧ 0 < r ∧ coupon H r τ = r * H.toSubgroup.index := by
  rw [coupon_apply] at h ⊢
  split at h <;> rename_i hm
  · have hr : 0 < r := by contrapose! h; simp [h]
    exact ⟨hm, hr, by simp [hm, hr.le]⟩
  · exact (lt_irrefl _ h).elim


lemma coupon_covers (H : E.Level) (r s : ℝ) :
    (coupon H (r+s)).Covers (coupon H r) (coupon H s) := by
  intro σ τ h k
  obtain ⟨hσ, hr, e⟩ := coupon_support h
  obtain ⟨hτ, hs, f⟩ := coupon_support k
  exact le_of_eq (by
    rw [e, f, coupon_apply, _root_.ite_eq_left (show σ * τ ∈ H from H.mul_mem hσ hτ), max_eq_right (add_pos hr hs).le, add_mul])

end Fur

open Fur

lemma ratchet_depth_pos (p : Nat.Primes) : 0 < depth p := by
  have hp : (1 : ℝ) < p := by exact_mod_cast p.prop.one_lt
  unfold depth
  exact div_pos (zero_lt_one.trans hp) (by linarith)

lemma Fur.coupon_prim (H : E.Level) : (coupon H (E.h H)).Spot H (depth p) := by
  have h := coupon_spot H (div_pos (ratchet_depth_pos p) (index_pos H)).le
  rw [div_mul_cancel₀ _ (index_pos H).ne'] at h
  exact h

variable {A : Type*} [Ring A] [Calculus A] {G : Grid A}

/-- Resize the width parameter, keeping the projection formulas. -/
def Slot.resize {P : G.Pair} {r t} (U : Slot P r) (e : max 0 t = max 0 r) :
    Slot P t :=
  have he i a : P.strip i a (a+t) = P.strip i a (a+r) := by
    have m := congr_arg (a + ·) e
    rw [add_max, add_max, add_zero] at m
    unfold Grid.Frame.strip Rail.part; rw [m]
  ⟨U.write, U.supported, fun i a => he i a ▸ U.range i a,
    fun i a => he i a ▸ U.fix i a, U.common, U.filtered⟩

namespace Twist

variable (T : Twist E G)


lemma width_coupon (H : E.Level) (r : ℝ) : T.width (coupon H r) = max 0 r :=
  (T.coset _ H 1 _ (fun σ => by rw [one_mul, coupon_apply])).trans
    (mul_div_cancel_right₀ _ (index_pos H).ne')

lemma leaf_same (F : G.Frame Tri) (m n : Fur E) :
    Leaf (T.slot (F.along xy) m) (T.slot (F.along yz) n) :=
  T.leaf _ _ _ _ 1 rfl (T.move_one _).symm
    (F.axis.injective.ne (show (0 : Tri) ≠ 2 by decide))

/-- Weft on all charts, using thicknesses constant on H (zero off H). -/
def weft (H : E.Level) : Weft G where
  slot P r := (T.slot P (coupon H r)).resize (by rw [T.width_coupon]; simp)
  shrink P _ _ h := show _ = _ from T.shrink P _ _ (coupon_mono _ h)
  reverse P r := show _ = _ from T.reverse P (coupon H r) (coupon H r)
    (fun τ => by rw [coupon_apply, coupon_apply, inv_mem_iff])
  leaf F r s := T.leaf_same F (coupon H r) (coupon H s)
  triangle F r s := show _ = _ from T.triangle F _ _ _ (coupon_covers H r s)


lemma weft_write (H : E.Level) (P : G.Pair) (r) :
    ((T.weft H).slot P r).write = (T.slot P (coupon H r)).write := rfl

abbrev base : Weft G := T.weft ⊤

lemma isBase : T.IsBase T.base := by
  intro P r m h
  have hr : 0 ≤ r := h 1 ▸ m.zero_le 1
  have e : coupon ⊤ r = m := Fur.ext fun τ => by rw [h, coupon_top, max_eq_right hr]
  exact (T.weft_write ⊤ P r).trans (by rw [e])

def prim (H : E.Level) (P : G.Pair) : Slot P (E.h H) :=
  (T.weft H).slot P (E.h H)

lemma prim_write (H : E.Level) (P : G.Pair) (m : Fur E) (hm : m.Spot H (depth p)) :
    (T.prim H P).write = (T.slot P m).write := by
  have e : coupon H (E.h H) = m :=
    Fur.ext fun τ => (coupon_prim H τ).trans (hm τ).symm
  exact (T.weft_write H P _).trans (by rw [e])

lemma prim_mono {H K : E.Level} (h : H ≤ K) (P : G.Pair) :
    (T.prim H P).Restricts (T.prim K P) :=
  show _ = _ from T.shrink P (coupon H (E.h H)) (coupon K (E.h K)) (fun τ => by
    rw [coupon_prim H τ]
    split
    · rename_i hτ
      rw [coupon_prim K τ, _root_.ite_eq_left (show τ ∈ K from h hτ)]
    · exact (coupon _ _).zero_le _)


/-! ## Relabel the first chart -/

@[simp] lemma turn_one (i : G.Chart) : T.turn i 1 = i := by simp [turn, T.move_one]

lemma turn_mul (i : G.Chart) (g h) :
    T.turn i (g*h) = T.turn (T.turn i g) h := by simp [turn, T.move_mul]

def turnLeft (P : G.Pair) (g : E.W) : G.Pair :=
  ⟨P.axis, fun b => if b then P.kind b else T.move (P.kind b) g⟩

def turnBoth (P : G.Pair) (g : E.W) : G.Pair :=
  ⟨P.axis, fun b => T.move (P.kind b) g⟩

lemma slot_turnLeft (P : G.Pair) (g : E.J) {m n : Fur E} (h : ∀ τ, m (g * τ) = n τ) :
    (T.slot P m).Restricts (T.slot (T.turnLeft P g) n) ∧
    (T.slot (T.turnLeft P g) n).Restricts (T.slot P m) := by
  have hk : E.k g = 0 := by unfold Enamel.k; rw [((E.inertia _).mp g.prop).1]; rfl
  apply T.relabel P (T.turnLeft P g) _ _ g 1 rfl rfl (T.move_one _).symm
  · simp
  · intro τ σ hσ
    have : τ = g * σ := Subtype.ext (by simp [hσ])
    rw [this, h, hk, zpow_zero, one_mul]


lemma prim_turnLeft (P : G.Pair) {g : E.J} {H : E.Level} (hg : g ∈ H) :
    (T.prim H P).Restricts (T.prim H (T.turnLeft P g)) ∧
    (T.prim H (T.turnLeft P g)).Restricts (T.prim H P) := by
  have h (τ : E.J) : coupon H (E.h H) (g * τ) = coupon H (E.h H) τ := by
    have ht : g * τ ∈ H ↔ τ ∈ H := H.toSubgroup.mul_mem_cancel_left hg
    rw [coupon_prim H (g * τ), coupon_prim H τ]
    simp_rw [ht]
  exact ⟨(T.slot_turnLeft P g h).1, (T.slot_turnLeft P g h).2⟩


end Twist
end BSDSpec.Timepiece.Comb

/-! ## Painting by a wild character -/

namespace BSDSpec.Timepiece.Comb

open scoped Classical
open Fur
variable {p : Nat.Primes} {E : Enamel p}
  {H K : E.Level} {ψ : E.J → ZMod p} {B : ℕ}
  (w : E.Wild H K ψ B)

namespace Fur

lemma fiber_coset (w : E.Wild H K ψ B) {τ : E.J} (hτ : τ ∈ H) (σ : E.J) :
    σ ∈ H ∧ ψ σ = ψ τ ↔ τ⁻¹ * σ ∈ K := by
  rw [w.kernel]
  have e : τ⁻¹ * σ ∈ H ↔ σ ∈ H :=
    H.toSubgroup.mul_mem_cancel_left (H.toSubgroup.inv_mem hτ)
  rw [e]
  by_cases h : σ ∈ H
  · have he := w.mul hτ (e.mpr h)
    rw [mul_inv_cancel_left] at he
    rw [he, add_eq_left]
  · simp [h]

include w in
lemma clopen_fiber (i : ZMod p) : IsClopen {τ | τ ∈ H ∧ ψ τ = i} := by
  obtain ⟨τ, hτ, rfl⟩ := w.onto i
  have e : {σ | σ ∈ H ∧ ψ σ = ψ τ} = (fun σ => τ⁻¹ * σ) ⁻¹' (K : Set E.J) :=
    Set.ext (fiber_coset w hτ)
  rw [e]
  exact K.isClopen.preimage (by fun_prop)

/-- Branch thickness, coupon restricted by the character value. -/
def dye (w : E.Wild H K ψ B) (r : ℝ) (i : ZMod p) : Fur E :=
  (coupon H r).cut (clopen_fiber w i)


lemma dye_apply (r : ℝ) (i : ZMod p) (τ) :
    dye w r i τ = if ψ τ = i then coupon H r τ else 0 := by
  rw [dye, cut_apply, _root_.Set.mem_ofPred_eq]
  by_cases h : τ ∈ H
  · simp [h]
  · simp [coupon_apply, h]

lemma dye_support {r : ℝ} {i : ZMod p} {τ} (h : 0 < dye w r i τ) :
    τ ∈ H ∧ ψ τ = i ∧ 0 < coupon H r τ := by
  rw [dye_apply] at h
  split at h
  · exact ⟨(coupon_support h).1, by assumption, h⟩
  · exact (lt_irrefl _ h).elim

lemma dye_mono {r s} (h : r ≤ s) (i τ) : dye w r i τ ≤ dye w s i τ := by
  rw [dye_apply, dye_apply]
  split
  · exact coupon_mono _ h _
  · exact le_rfl

lemma dye_covers (r s : ℝ) (i j : ZMod p) :
    (dye w (r+s) (i+j)).Covers (dye w r i) (dye w s j) := by
  intro σ τ h k
  obtain ⟨hσ, rfl, hσ'⟩ := dye_support w h
  obtain ⟨hτ, rfl, hτ'⟩ := dye_support w k
  rw [dye_apply, dye_apply, dye_apply, _root_.ite_eq_left rfl, _root_.ite_eq_left rfl, _root_.ite_eq_left (w.mul hσ hτ)]
  exact coupon_covers H r s σ τ hσ' hτ'


lemma dye_eq_empty {r} (hr : r ≤ 0) (i : ZMod p) : dye w r i = coupon H r :=
  Fur.ext fun τ => by simp [dye_apply, coupon_apply, hr]

lemma dye_branches (r : ℝ) : (coupon H r).Branches (dye w r) :=
  of_fibers ψ (fun i τ => by rw [dye_apply]; split_ifs <;> rfl)

end Fur

private lemma empty_rep {A : Type*} [Ring A] [Calculus A] {G : Grid A} {P : G.Pair}
    {r : ℝ} (U : Slot P r) (hr : r ≤ 0) : U.rep = 0 := by
  have h : P.strip false 0 (0+r) = 0 := by
    simp [Grid.Frame.strip, Rail.part, hr]
    exact map_zero diagonal
  rw [Slot.rep, ← U.range, h, zero_mul]

namespace Tick

open CategoryTheory

variable {C : Type*} [Category* C] [Abelian C] {l : C → ℝ} {X : C}
  [Calculus (End X)] {G : Grid (End X)}

private def ValidPaint (T : Tick E l G) (w : E.Wild H K ψ B) (P : G.Pair) (r : ℝ)
    (D : Paint p ((T.weft H).slot P r)) : Prop :=
  (∀ i, (D.slot i).write = (T.slot P (dye w r i)).write) ∧
  D.split.Cost (B * r) ∧ (0 < r → D.Strong l B)


private lemma exists_paint (T : Tick E l G) (w : E.Wild H K ψ B) (P : G.Pair) (r : ℝ) :
    ∃ D, ValidPaint T w P r D := by
  by_cases hr : 0 < r
  · obtain ⟨U, h, D, hD, c, s⟩ := T.pigment P H K ψ B w r hr
      (coupon H r) (dye w r) (coupon_spot _ hr.le) (dye_apply w r)
    have e : U = (T.weft H).slot P r := by
      suffices ∀ V : Slot P r, U.write = V.write → U = V from this _ h
      intro V e; cases U; cases V; congr
    subst U
    exact ⟨D, hD, c, fun _ => s⟩
  · have h := not_lt.mp hr
    obtain ⟨S⟩ := T.split P _ _ (dye_branches w r)
    let V (i : ZMod p) : Slot P (r / (p : ℝ)) :=
      (T.slot P (dye w r i)).resize (by
        rw [dye_eq_empty _ h, T.width_coupon, max_eq_left h,
          max_eq_left (div_nonpos_of_nonpos_of_nonneg h (by positivity)), max_self])
    let D : Paint p ((T.weft H).slot P r) := ⟨V,
      ⟨S.put, S.supported, S.projects, S.output, S.input, S.read, S.surjective⟩⟩
    refine ⟨D, fun _ => rfl, fun i => ?_, fun k => (hr k).elim⟩
    rw [← D.split.output, empty_rep _ h, zero_mul]
    intro t
    rw [zero_mul, mul_zero]


@[no_expose] def paint (T : Tick E l G) (w : E.Wild H K ψ B) (P : G.Pair) (r : ℝ) :
    Paint p ((T.weft H).slot P r) :=
  (T.exists_paint w P r).choose

variable (T : Tick E l G) (w : E.Wild H K ψ B) (P : G.Pair)

lemma paint_write (r) (i) :
    ((T.paint w P r).slot i).write = (T.slot P (dye w r i)).write :=
  (T.exists_paint w P r).choose_spec.1 i

lemma paint_rep (r) (i) :
    ((T.paint w P r).slot i).rep = (T.slot P (dye w r i)).rep := by
  unfold Slot.rep; rw [T.paint_write]

lemma paint_cost (r) : (T.paint w P r).split.Cost (B * r) :=
  (T.exists_paint w P r).choose_spec.2.1

lemma paint_strong {r} (hr : 0 < r) : (T.paint w P r).Strong l B :=
  (T.exists_paint w P r).choose_spec.2.2 hr

lemma paint_shrink {r s} (h : r ≤ s) (i) :
    ((T.paint w P r).slot i).Restricts ((T.paint w P s).slot i) := by
  rw [Slot.Restricts, T.paint_rep, T.paint_rep]
  exact T.shrink _ _ _ (dye_mono w h i)


def ink : Paint p (T.prim H P) := T.paint w P (E.h H)

lemma ink_strong : (T.ink w P).Strong l B :=
  T.paint_strong w P (div_pos (ratchet_depth_pos p) (index_pos H))

/-- Character mask at primitive width, read on the *second* leaf. -/
def reverseInk : LM Bool (End X) :=
  (T.prim H P).write true 0 * (T.ink w P).mask

end Tick
end BSDSpec.Timepiece.Comb

end OAI.NumberTheory.BirchSwinnertonDyer
