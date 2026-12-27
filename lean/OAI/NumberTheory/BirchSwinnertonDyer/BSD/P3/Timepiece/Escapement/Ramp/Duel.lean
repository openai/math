module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Room.Layer

/-!
# Division through a cable; application to binary gluing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Classical

namespace Room
open WSys Subobject Quad

variable {C : Type*} [Category* C] [Abelian C]
variable {P : Type*} [PartialOrder P] [AddCommGroup P] [IsOrderedAddMonoid P]
variable {U : Room P C} {m : Market P} {d : ℝ}
variable {p q v : P} {a b k : ℝ}

variable [Length C] [Length.Complete C] [Module ℝ P]

/-- Division of layers at angle k, losing b in score. The caller supplies
the grow arrow and its width. -/
def Division (U : Room P C) (m : Market P) (p q : P) (k b : ℝ) : Prop :=
  ∀ {s t : P} (i : s ≤ t), t - s = q → ∀ {a : ℝ} {R : Quad}, R.Tall (m.mass p) →
    R.x.lo + k * m.mass p ≤ a → a + b < R.x.hi →
    -- High layer covered modulo p from the specified layer
    U.layer m t p k (a + b) R ≤
      U.ink t p R ⊔ (U.layer m s p k a R).push (U.grow i R) ∧
    -- and all lifts have that score
    (U.layer m t p k (a + b) R).pull (U.grow i R) ≤ U.layer m s p k a R

lemma division_zero (U : Room P C) (m : Market P) (p : P) (k : ℝ) :
    U.Division m p 0 k 0 := by
  intro s t i hi a R _ _ _
  obtain rfl := sub_eq_zero.mp hi
  rw [add_zero, U.grow_id, push_id, pull_id]
  exact ⟨le_sup_right, le_rfl⟩

lemma Division.add (g : U.Division m p q k a) (h : U.Division m p v k b)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    U.Division m p (q + v) k (a + b) := by
  intro s t i eq x R L lo hi
  have eq' : t - v - s = q := by rw [sub_right_comm, eq, add_sub_cancel_right]
  have j := sub_nonneg.mp (hq.trans_eq eq'.symm)
  have j' := sub_le_self t hv
  rw [← add_assoc] at hi ⊢
  obtain ⟨u, w⟩ := g j eq' L lo ((le_add_of_nonneg_right hb).trans_lt hi)
  obtain ⟨u', w'⟩ := h j' (sub_sub_cancel _ _) L (lo.trans (le_add_of_nonneg_right ha)) hi
  rw [← U.grow_comp j j', pull_comp, push_comp]
  refine ⟨u'.trans (sup_le le_sup_left ((push_mono _ u).trans ?_)),
    (pull_mono _ w').trans w⟩
  rw [push_sup]
  exact sup_le_sup (U.grow_ink_le _ hp R) le_rfl

omit [Length.Complete C] [Length C] in
private lemma square {X Y A B : C} {π : X ⟶ A} [Epi π] {ω : Y ⟶ B}
    {f : X ⟶ Y} {g : A ⟶ B} (sq : π ≫ g = f ≫ ω)
    {S : Subobject A} {T : Subobject B}
    (cover : T ≤ imageSubobject g) (back : T.pull g ≤ S) :
    T.pull ω ≤ kernelSubobject ω ⊔ (S.pull π).push f ∧
    (T.pull ω).pull f ≤ S.pull π := by
  constructor
  · rw [← pull_push, ← push_comp, ← sq, push_comp, push_pull_of_epi]
    exact pull_mono _ ((push_pull_of_le cover).ge.trans (push_mono _ back))
  · rw [← pull_comp, ← sq, pull_comp]
    exact pull_mono _ back

variable [PosSMulMono ℝ P] {M E : ℝ}

lemma Fair.division (h : U.Fair d m) (hp : 0 ≤ p) (hq : 0 ≤ q) (hM : 1 ≤ M)
    (le : M ≤ k) (contact : m.touch p q M E) :
    U.Division m p q k (M * m.mass q) := by
  rintro s t i eq a ⟨X, Y⟩ L lo hi
  rcases (h.mass_nonneg hp).eq_or_lt with hr|hr
  · constructor
    · rw [h.ink_top hp hr.symm, top_sup_eq]
      exact le_top
    · exact le_top.trans (h.layer_top hp hr.symm).ge
  obtain ⟨c, path, rfl⟩ := exists_straight hp hr t
  have : offset c q 0 = s := by change c 0 - q = _; rw [← eq, sub_sub_cancel]
  subst s
  have n := h.depthMeter hp hq hM le contact hr path (long_span hr L)
  rw [h.layer_tilt hp n.slope hr path L, h.layer_tilt hp n.slope hr (path.offset q) L,
      ← path.kernel U hr X Y]
  refine square (U.window_depthShot (offset_le c hq) Y _) (n.cover ?_) (n.back ?_)
  · rwa [add_comm]
  · simpa only [span, mul_zero, zero_add] using hi

/-- Equal rate means full forward gain on every window. -/
lemma Fair.reaches (h : U.Fair d m) (hp : 0 ≤ p) (hq : 0 ≤ q) (hM : 1 ≤ M)
    (le : M ≤ k) (contact : m.touch p q M (M * m.mass p * m.mass q)) :
    U.Reaches m p q k (M * m.mass q) := by
  rcases (h.mass_nonneg hp).eq_or_lt with hr|hr
  · exact h.reaches_free hp hr.symm
  rw [mul_right_comm] at contact
  rintro t ⟨X, Y⟩
  obtain ⟨c, path, rfl⟩ := exists_straight hp hr t
  -- Arrange a big window inside which to apply balanced shift.
  obtain ⟨Z, i, lo, hi⟩ := Shot.exists_center (span hr) X k (M * m.mass q) X.lo
  obtain ⟨A, j, L⟩ := (Quad.mk Z Y).exists_tall (m.mass p)
  have l : (Quad.mk X A).Tall (m.mass p) :=
    (add_le_add i.w_le (le_refl (m.mass p))).trans_lt L
  rw [← (h.deep _ hq).pre (preY X j)]
  change _ ≤ U.layer m (c 0) p k (X.lo + M * m.mass q) _
  refine (push_mono _ ?_).trans (layer_push hp (preY X j).le)
  have n := h.depthMeter hp hq hM le contact hr path (long_span hr L)
  rw [mul_div_cancel_right₀ _ hr.ne'] at n
  have e := inY (span hr) i
  have fw := n.forward lo hi e
  have bottom : X.lo ≤ k * (span hr).lo + X.lo := by simp
  rw [(n.src.mono e).tilt_top n.slope bottom, push_top, image_depthShot] at fw
  rw [h.layer_tilt hp n.slope hr path l, U.ink_eq _ hq]
  exact push_le_iff_le_pull.mp fw

end Room

/-! ### From division to insertion certificates -/

section

open Subobject

variable {C : Type*} [Category* C] [Abelian C] {X Y B : C}

/-- Lattice inequalities with H the high-radius and L the low-radius cut, I the
first ideal, J the second, K the combined ideal. -/
def Lace (I J K H L : Subobject Y) : Prop :=
  H ≤ (I ⊓ L) ⊔ (J ⊓ L) ∧ (I ⊔ H) ⊓ (J ⊔ H) ≤ K ⊔ L

variable {I J K H L : Subobject Y}

lemma Lace.push (h : Lace I J K H L) (g : Y ⟶ B) (k : kernelSubobject g ≤ H) :
    Lace (I.push g) (J.push g) (K.push g) (H.push g) (L.push g) := by
  constructor
  · refine (push_mono g h.1).trans ?_
    rw [push_sup]
    exact sup_le_sup (le_inf (push_mono _ inf_le_left) (push_mono _ inf_le_right))
      (le_inf (push_mono _ inf_le_left) (push_mono _ inf_le_right))
  · rw [← push_sup, ← push_sup, ← push_sup, ← push_inf_of_le _ (le_sup_of_le_right k)]
    exact push_mono _ h.2

/-- Cover and preimage control across multiplication, plus radial forward
gain at the lower cut. -/
lemma Lace.make [Length C] {f : X ⟶ Y} {i T : Subobject X}
    {I H L : Subobject Y} (sub : i.push f ≤ I) (low : H ≤ L)
    (forward : T.push f ≤ L)
    (cover : I ⊔ H ≤ I ⊔ (i ⊔ T).push f)
    (back : (I ⊔ H).pull f ≤ i ⊔ T) :
    Lace I (imageSubobject f) (i.push f) H L := by
  constructor
  · rw [push_sup, ← sup_assoc, sup_eq_left.mpr sub] at cover
    have b := le_inf low (le_sup_right.trans cover)
    rw [← inf_sup_assoc_of_le _ forward, inf_comm L] at b
    exact b.trans (sup_le_sup le_rfl (le_inf (push_le_image _ _) forward))
  · rw [← inf_sup_assoc_of_le _ le_sup_right]
    refine sup_le ?_ (le_sup_of_le_right low)
    rw [inf_comm, ← push_pull]
    refine (push_mono f back).trans ?_
    rw [push_sup]
    exact sup_le_sup le_rfl forward

end

namespace Room
open WSys Subobject Quad

variable {C : Type*} [Category* C] [Abelian C]
variable {P : Type*} [PartialOrder P] [AddCommGroup P] [IsOrderedAddMonoid P]
variable {U : Room P C} {m : Market P} {d : ℝ}
variable {R : Quad} {p q : P} {b u k : ℝ}

variable [Length C] [Length.Complete C] [Module ℝ P]
variable [PosSMulMono ℝ P]

namespace Fair
variable (h : U.Fair d m)
include h

lemma cable (g : m.Cable p q k b) : U.Division m p q k b := by
  induction g with
  | zero => exact U.division_zero m p _
  | contact hp hq hM le x => exact h.division hp hq hM le x
  | add gp gq up uq =>
    exact up.add uq gp.first gp.second gq.second (gp.lag h.mass_nonneg) (gq.lag h.mass_nonneg)

variable {δ : ℝ}

private lemma lace_tall (g : m.Cable p q k b) (nn : 0 ≤ δ)
    (pay : (k - 1) * m.mass p + b - m.mass q ≤ δ)
    (c : R.Focus (m.mass p + m.mass q) δ u)
    (L : R.Tall (m.mass p)) (t : P) :
    Lace (U.ink t p R) (U.ink t q R) (U.ink t (p + q) R)
      ((U.atTwist t).F R (u + δ)) ((U.atTwist t).F R u) := by
  let z := u - m.mass q - R.y.lo + (k - 1) * m.mass p
  have i := sub_le_self t g.second
  have mass := h.mass_nonneg g.first
  have lo : R.x.lo + k * m.mass p ≤ z := by
    unfold z
    linarith only [c.1]
  have high : z + b ≤ u + δ - R.y.lo := by
    unfold z
    linarith only [pay]
  have hi : z + b < R.x.hi := high.trans_lt (sub_lt_iff_lt_add.mpr c.2.1)
  obtain ⟨cover, back⟩ := h.cable g i (sub_sub_cancel ..) L lo hi
  -- Translate radial scores to and from angle k.
  have enter : U.ink t p R ⊔ (U.atTwist t).F R (u + δ) ≤ U.layer m t p k (z + b) R := by
    rw [← h.layer_radial g.first L]
    refine layer_angle (fun v hv _ _ e => high.trans (e.trans (add_le_add le_rfl ?_)))
    exact mul_le_mul_of_nonneg_right g.angle (mul_nonneg hv.1 mass)
  have exit : U.layer m (t - q) p k z R ≤
      U.ink (t - q) p R ⊔ (U.atTwist (t - q)).F R (u - m.mass q) := by
    rw [← h.layer_radial g.first L]
    refine layer_angle fun v hv x _ e => ?_
    have f := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left mass hv.2)
      (sub_nonneg.mpr g.angle)
    unfold z at e
    linarith only [e, f]
  -- Multiply back, regaining q's width.
  have fw := h.forward i R (u - m.mass q)
  rw [sub_sub_cancel, sub_add_cancel] at fw
  rw [U.ink_eq t g.second, ← U.grow_ink_add t g.second g.first]
  exact Lace.make (U.grow_ink_le i g.first R)
    ((U.atTwist t).F_anti R (le_add_of_nonneg_right nn)) fw
    ((enter.trans cover).trans (sup_le_sup le_rfl (push_mono _ exit)))
    (((pull_mono _ enter).trans back).trans exit)

lemma knot (t : P) (g : m.Cable p q k b) (nn : 0 ≤ δ)
    (pay : (k - 1) * m.mass p + b - m.mass q ≤ δ) :
    (U.atTwist t).Knot (U.ink t p) (U.ink t q) (U.ink t (p + q))
      (m.mass p + m.mass q) δ := by
  have lace {R : Quad} {u : ℝ} (c : R.Focus (m.mass p + m.mass q) δ u) :
      Lace (U.ink t p R) (U.ink t q R) (U.ink t (p + q) R)
        ((U.atTwist t).F R (u + δ)) ((U.atTwist t).F R u) := by
    obtain ⟨Y, z, L⟩ := R.exists_tall (m.mass p)
    have c' : (Quad.mk R.x Y).Focus (m.mass p + m.mass q) δ u := by
      simp only [Focus, ← z.1]
      exact ⟨c.1, c.2.1, c.2.2.trans_le (by gcongr; exact z.2)⟩
    have i : R.Pre ⟨R.x, Y⟩ := preY R.x z
    have e := (h.exact t).normal ⟨R.x, Y⟩
    rw [← (h.deep _ g.first).pre i, ← (h.deep _ g.second).pre i,
        ← (h.deep _ (add_nonneg g.first g.second)).pre i, ← e.pre_F i, ← e.pre_F i u]
    exact (h.lace_tall g nn pay c' L t).push _ (e.kernel_le_F z c.2.2.le)
  exact ⟨U.ink_anti t g.first (le_add_of_nonneg_right g.second),
    U.ink_anti t g.second (le_add_of_nonneg_left g.first), nn,
    fun c => (lace c).1, fun c => (lace c).2⟩

end Fair
end Room
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp
