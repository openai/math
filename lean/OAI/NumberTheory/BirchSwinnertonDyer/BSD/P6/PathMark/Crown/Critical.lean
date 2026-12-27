module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Slot

/-!
# Critical projection

Project away words containing any letter strictly above the
critical line. We can also prescribe the u-exponent (equivalently,
on a rank-pure input, the total weight from letters).
After such projection the differential depends only on the same
projection of the input.

The differential of a surviving letter projects to a quadratic
expression on surviving letters. At a given weight a cycle in
degree twice that weight minus two projects to a similar expression.
We derive the coassociativity identity combining these coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown

open Paint

namespace Font

open Classical

variable (F : Font)

/-- All letters critical. -/
def Right (w : F.Mn) : Prop := ∀ x ∈ w.2, F.Crit x

@[simp] theorem right_nil (n) : F.Right (n, []) := by simp [Right]
@[simp] theorem right_cons (n x L) : F.Right (n, x::L) ↔ F.Crit x ∧ F.Right (n, L) := by
  simp [Right]

@[simp] theorem right_cat (v w) :
    F.Right (F.cat v w) ↔ F.Right v ∧ F.Right w := by
  simp [Right, cat]
  grind

theorem length {w} (hw : F.Right w) :
    F.g.deg w + w.2.length = 2 * (F.g.rk w - w.1) := by
  rcases w with ⟨n, L⟩
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨hx, hw⟩ := (F.right_cons ..).mp hw
    unfold Crit at hx
    have := ih hw
    dsimp only at this
    simp; omega

def part (p : ℕ → Prop) : F.Page →ₗ[ℚ] F.Page :=
  Free.lift fun w => if F.Right w ∧ p w.1 then dot w else 0

abbrev proj := F.part (fun _ => True)

theorem part_dot (p w) :
    F.part p (dot w) = if F.Right w ∧ p w.1 then dot w else 0 := Free.lift_dot ..

theorem part_apply (p a w) :
    F.part p a w = if F.Right w ∧ p w.1 then a w else 0 := by
  induction a using Free.ind with
  | atom v =>
    rw [part_dot]
    by_cases h : v = w
    · subst w
      split <;> simp_all
    · split <;> simp [dot, h]
  | _ => split <;> simp_all

theorem proj_mul (a b) :
    F.proj (F.mul a b) = F.mul (F.proj a) (F.proj b) := by
  induction a using Free.ind with
  | atom v =>
    induction b using Free.ind with
    | atom w =>
      by_cases hv : F.Right v <;> by_cases hw : F.Right w <;>
        simp [proj, part_dot, hv, hw, mul_dot]
    | _ => simp_all
  | _ => simp_all

theorem proj_u (n) : F.proj (F.u n) = F.u n := by simp [proj, u, part_dot]

/-- Labels on a subalphabet T. -/
abbrev Label (T : Set F.X) := {x : F.X // x ∈ T ∧ F.Crit x}

abbrev labelsFinite {T} (ht : T.Finite) : Fintype (F.Label T) :=
  (show Set.Finite {x | x ∈ T ∧ F.Crit x} from ht.subset fun _ => And.left).fintype

private theorem reconstruct {J : Type} [Fintype J] (f : J → F.Mn) (hf : Function.Injective f)
    {a : F.Page} (ha : Over (fun w => w ∈ Set.range f) a) :
    a = ∑ j, a (f j) • dot (f j) := by
  induction ha using Over.ind with
  | atom w hw =>
    obtain ⟨j, rfl⟩ := hw
    rw [Fintype.sum_eq_single j]
    · simp [dot]
    · intro k hk
      simp [dot, hf.ne (Ne.symm hk)]
  | zero => simp
  | add _ _ _ _ ha hb =>
    simp only [Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
    rw [← ha, ← hb]
  | smul c _ _ ha =>
    simp only [Finsupp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    rw [← ha]

theorem quadratic {T} [Fintype (F.Label T)] {a r m} (ha : F.g.Pure a r (2*m - 2))
    (ht : F.On T a) {k : ℕ} (hk : r - (k : ℤ) = m) :
    F.part (· = k) a =
      ∑ y : F.Label T, ∑ z : F.Label T, a (k, [y.1, z.1]) • dot (k, [y.1, z.1]) := by
  let f (p : F.Label T × F.Label T) : F.Mn := (k, [p.1.1, p.2.1])
  have hf : Function.Injective f := by
    rintro ⟨y, z⟩ ⟨y', z'⟩
    simp [f, Subtype.val_inj]
  have h : Over (fun w => w ∈ Set.range f) (F.part (· = k) a) := by
    intro w hw
    rw [part_apply] at hw
    split at hw
    · rename_i h
      have hl : w.2.length = 2 := by
        have := ha _ hw
        have := F.length h.1
        omega
      rcases w with ⟨n, L⟩
      obtain ⟨hc, rfl : n = _⟩ := h
      obtain ⟨y, z, rfl⟩ := List.length_eq_two.mp (show L.length = 2 from hl)
      have label : ∀ x ∈ [y, z], x ∈ T ∧ F.Crit x :=
        fun x hx => ⟨ht _ hw x hx, hc x hx⟩
      exact ⟨(⟨y, label y (by simp)⟩, ⟨z, label z (by simp)⟩), rfl⟩
    · contradiction
  rw [F.reconstruct f hf h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  simp [f, part_apply, y.2.2, z.2.2]

theorem lower {a r m} (ha : F.g.Pure a r (2*m - 2)) (hm : 2 ≤ m)
    {k : ℕ} (hk : r - (k : ℤ) < m) :
    F.part (· = k) a = 0 := by
  ext w
  rw [part_apply]
  split
  · rename_i h
    change a w = 0
    by_contra hw
    obtain ⟨hr, hd⟩ := ha w hw
    have := F.length h.1
    have hl : w.2.length = 0 := by omega
    have : F.g.deg w = 0 := by simp [Font.g, List.length_eq_zero_iff.mp hl]
    omega
  · rfl

end Font

open Font

namespace Sheet

variable {F : Font} (S : Sheet F) (hb : F.Bound)

include hb

/-- The critical inequality. -/
theorem critical {x w} (hw : S.flaw x w ≠ 0) (hc : F.Right w) :
    F.Crit x ∧ w.1 = 0 ∧ w.2.length = 2 := by
  have := hb x
  have := F.length hc
  obtain ⟨hr, hd⟩ := S.pure x w hw
  obtain ⟨hn, hm⟩ := S.minimal x w hw
  have : w.2.length ≠ 0 := fun h => hn (List.length_eq_zero_iff.mp h)
  have h0 : w.1 = 0 := by omega
  have h1 : w.2.length ≠ 1 := by
    intro h
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp h
    apply (hm y (by simp [hy])).ne
    simpa [Font.g, h0, hy] using hr
  unfold Crit
  omega

open Classical

theorem proj_inactive {x} (hx : ¬ F.Crit x) : F.proj (S.flaw x) = 0 := by
  ext w
  rw [proj, part_apply]
  split
  · rename_i h
    exact not_ne_iff.mp fun hw => hx (S.critical hb hw h.1).1
  · rfl

theorem proj_quadratic {T} [Fintype (F.Label T)] (ht : S.Closed T)
    {x} (hc : F.Crit x) (hx : x ∈ T) :
    F.proj (S.flaw x) = ∑ y : F.Label T, ∑ z : F.Label T,
      S.flaw x (0, [y.1, z.1]) • dot (0, [y.1, z.1]) := by
  have hd : F.deg x - 1 = 2 * F.rk x - 2 := by unfold Crit at hc; omega
  rw [← F.quadratic ((S.pure x).change rfl hd) (ht x hx) (by simp)]
  ext w
  by_cases hw : S.flaw x w = 0
  · simp [proj, part_apply, hw]
  by_cases h : F.Right w
  · simp [proj, part_apply, h, (S.critical hb hw h).2.1]
  · simp [proj, part_apply, h]

theorem stable (v) :
    Over (fun w => F.Right w → F.Right v ∧ w.1 = v.1) (S.d (dot v)) := by
  rcases v with ⟨n, L⟩
  induction L with
  | nil =>
    rw [← u, Ink.d_u]
    exact .zero
  | cons x L ih =>
    rw [dot_cons, S.more, Grade.sign_dot, map_smul, LinearMap.smul_apply]
    refine Over.add (ih.map (f := F.mul.flip (F.letter x)) ?_) (Over.smul ?_ _)
    · intro v hv
      rw [LinearMap.flip_apply, letter, mul_dot]
      apply Over.atom
      intro h
      simp at h
      exact ⟨by simp [h.2, (hv h.1).1], (hv h.1).2⟩
    · refine (over_support (S.flaw x)).map ?_
      intro v hv
      rw [mul_dot]
      apply Over.atom
      intro h
      rw [right_cat] at h
      obtain ⟨hc, he, _⟩ := S.critical hb hv h.2
      exact ⟨by simp [hc, h.1], by simp [cat, he]⟩

theorem descends (p a) :
    F.part p (S.d (F.part p a)) = F.part p (S.d a) := by
  induction a using Free.ind with
  | atom v =>
    rw [part_dot]
    split
    · rfl
    · rename_i h
      rw [map_zero, map_zero]
      symm
      ext w
      rw [part_apply]
      split
      · rename_i hw
        refine not_ne_iff.mp fun hne => ?_
        obtain ⟨h₁, h₂⟩ := S.stable hb v w hne hw.1
        exact h ⟨h₁, h₂ ▸ hw.2⟩
      · rfl
  | zero => simp
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | smul _ _ ha => simp only [map_smul, ha]

/-! ## Cubic identity -/

end Sheet

open Classical

namespace Font

variable (F : Font)

private theorem coeff_u (a k L) :
    F.mul (F.u k) a (k, L) = a (0, L) := by
  induction a using Free.ind with
  | atom w => rcases w with ⟨n, M⟩; rw [u, mul_dot]; simp [cat, dot, Finsupp.single_apply]
  | _ => simp_all

private theorem coeff_r (a x y L) :
    F.mul a (F.letter x) (0, y::L) = if x = y then a (0, L) else 0 := by
  induction a using Free.ind with
  | atom w =>
    rcases w with ⟨n, M⟩
    rw [letter, mul_dot]
    by_cases h : x = y <;> simp [cat, dot, Finsupp.single_apply, h]
  | _ => split <;> simp_all

private theorem coeff_l (a x y L) :
    F.mul (F.letter x) a (0, L++[y]) = if x = y then a (0, L) else 0 := by
  induction a using Free.ind with
  | atom w =>
    rcases w with ⟨n, M⟩
    rw [letter, mul_dot]
    by_cases h : x = y <;> simp [cat, dot, Finsupp.single_apply, h]
  | _ => split <;> simp_all

end Font

namespace Sheet

variable {F : Font} (S : Sheet F)

private theorem cubic {T} (k : ℕ) (y z u v w : F.Label T) :
    S.d (dot (k, [y.1, z.1])) (k, [u.1, v.1, w.1]) =
      (if y = u then S.flaw z.1 (0, [v.1, w.1]) else 0) -
      (if z = w then S.flaw y.1 (0, [u.1, v.1]) else 0) := by
  rw [dot_cons, dot_cons, assoc, ← Font.u, S.shift, coeff_u, S.more, Ink.d_letter,
    (F.letter_pure _).sign_eq, F.crit_sign z.2.2, neg_one_smul, map_neg,
    LinearMap.neg_apply, ← sub_eq_add_neg, Finsupp.sub_apply, coeff_r,
    show [u.val, v.val, w.val] = [u.val, v.val] ++ [w.val] from rfl, coeff_l]
  simp [Subtype.val_inj]

/-- Extract the cubic coefficient in da after projection.
Here a can be the differential of a critical letter, or the given cycle. -/
theorem quadratic_identity (hb : F.Bound) {T} [Fintype (F.Label T)] {a r m}
    (ha : F.g.Pure a r (2*m - 2)) (ht : F.On T a) (hc : S.d a = 0)
    {k : ℕ} (hk : r - (k : ℤ) = m) (u v w : F.Label T) :
    ∑ y : F.Label T, a (k, [y.1, w.1]) * S.flaw y.1 (0, [u.1, v.1]) =
    ∑ z : F.Label T, a (k, [u.1, z.1]) * S.flaw z.1 (0, [v.1, w.1]) := by
  have h : S.d (F.part (· = k) a) (k, [u.1, v.1, w.1]) = 0 := by
    have e : F.part (· = k) (S.d (F.part (· = k) a)) (k, [u.1, v.1, w.1]) = 0 := by
      rw [S.descends hb, hc, map_zero]
      rfl
    rw [part_apply, _root_.ite_eq_left] at e
    · exact e
    · simp [u.2.2, v.2.2, w.2.2]
  rw [F.quadratic ha ht hk] at h
  symm
  apply sub_eq_zero.mp
  simpa [map_sum, Finsupp.finsetSum_apply, cubic, mul_sub, mul_ite,
    Finset.sum_sub_distrib, Finset.sum_ite_irrel] using h

end Sheet

/-! ## The subalgebra on the chosen alphabet -/

variable {F : Font} {T : Set F.X}

theorem Font.On.mul {a b} (ha : F.On T a) (hb : F.On T b) :
    F.On T (F.mul a b) := by
  refine ha.map₂ hb fun v hv w hw => ?_
  rw [mul_dot]
  apply Over.atom
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact hw x h
  · exact hv x h

theorem Sheet.on_d (S : Sheet F) (ht : S.Closed T) {a} (ha : F.On T a) :
    F.On T (S.d a) := by
  refine ha.map ?_
  rintro ⟨n, L⟩ hw
  change ∀ x ∈ L, x ∈ T at hw
  induction L with
  | nil =>
    rw [← u, Ink.d_u]
    exact .zero
  | cons x L ih =>
    rw [dot_cons, S.more]
    have hx := hw x List.mem_cons_self
    have h (y) (hy : y ∈ L) := hw y (List.mem_cons_of_mem _ hy)
    exact Over.add (On.mul (ih h) (.atom (by simpa)))
      (On.mul (F.g.sign_over (.atom h)) (ht x hx))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown
