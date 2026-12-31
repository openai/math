module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film
import OAI.NumberTheory.Langlands.Cyc.Contact
import OAI.CategoryTheory.Langlands.GenRedGap

/-!
# Late jump

The estimate in the regime of windows long compared to the
radial depth, and contact long compared to the window.
By monotonicity, this controls the middle regime as well.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Film

open CategoryTheory.Langlands

open scoped Ac
open Cyc

variable {N : Ac.{0}} [Tensor N]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
variable {S : WireSys N} {F : TFun N (FB C)} {p : ℕ} [Fact p.Prime]
  {X Y : N} {f : Film p S F}


structure Far (R : ℝ) (z z' : K p) (d : ℝ) : Prop where
  good : Good z
  good' : Good z'
  same : v z = v z'
  pos : 0 < d
  late : R*v z ≤ d
  contact : Contact (R*d) z z'

variable {x : S.pred X}

/-- Late jump estimate. -/
def Late (f : Film p S F) (x : S.pred X) :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ ⦃z z' d⦄, Far R z z' d →
    dist (f.cut z d x) (f.cut z' d x) ≤ ε*d

omit [GenericKit.{0}] in
lemma Far.mono {R R' : ℝ} {z z' : K p} {d : ℝ} (h : Far R z z' d) (r : R' ≤ R) :
    Far R' z z' d :=
  { h with
      late := (mul_le_mul_of_nonneg_right r h.good.vpos.le).trans h.late
      contact := h.contact.mono (mul_le_mul_of_nonneg_right r h.pos.le) }

lemma Jump.late (h : f.Jump x) : f.Late x := by
  intro ε p
  obtain ⟨R,-,k⟩ := h ε p
  exact ⟨R,fun _ _ _ q => k q.good q.good' q.pos q.contact⟩

lemma Late.jump (h : f.Late x)
    (short : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 1 ≤ L ∧
      ∀ ⦃z z'⦄, Good z → Good z' → ∀ ⦃d : ℝ⦄, 0 < d →
        L*d ≤ v z → L*d ≤ v z' → dist (f.cut z d x) (f.cut z' d x) ≤ ε*d) :
    f.Jump x := by
  intro ε p
  obtain ⟨L,hL,s⟩ := short ε p
  obtain ⟨r,k⟩ := h ε p
  let R := max r 1
  have hR : 1 ≤ R := le_max_right ..
  have Rp := zero_lt_one.trans_le hR
  have LP := zero_lt_one.trans_le hL
  have l := le_mul_of_one_le_left LP.le hR
  have m := le_mul_of_one_le_left (mul_pos Rp LP).le hR
  refine ⟨R*(R*L), by positivity, fun z z' hz hz' d hd c => ?_⟩
  have bound := mul_le_mul_of_nonneg_right (l.trans m) hd.le
  rcases le_or_gt (L*d) (v z) with tiny | big
  · exact s hz hz' hd tiny ((le_min bound tiny).trans (c.symm.v_le hz' hz))
  have hd' := le_mul_of_one_le_left hd.le (hL.trans l)
  have far : Far R z z' (R*L*d) :=
    ⟨hz,hz',(c.match hz hz'.disk (big.trans_le bound)).2,hd.trans_le hd',
     by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left big.le Rp.le,
     by rwa [← mul_assoc]⟩
  rw [dist_eq_rdist, ← div_le_iff₀ hd]
  apply (mono_rdist_genRed (f.genCut z x) (f.genCut z' x) hd').trans
  rw [div_le_iff₀ far.pos, ← dist_eq_rdist]
  exact k (far.mono (le_max_left ..))

lemma dist_le (f : Film p S F) (z) {d : ℝ} (hd : 0 ≤ d) (x y : S.pred X) :
    dist (f.cut z d x) (f.cut z d y) ≤ d * dist x y := by
  rw [← (f.view z).dist_app x y, dist_eq_rdist, dist_eq_rdist]
  exact ((genRedMono d _).rdist_le (f.genCut z x) (f.genCut z y)).trans_eq (by
    rw [genRedMono_scale,max_eq_left hd]
    rfl)

lemma Late.of_approx
    (h : ∀ ε : ℝ, 0 < ε → ∃ y, f.Late y ∧ dist x y ≤ ε) : f.Late x := by
  intro ε p
  have q : 0 < ε/3 := by positivity
  obtain ⟨y,h,d⟩ := h _ q
  obtain ⟨R,k⟩ := h _ q
  refine ⟨R,fun z z' t w => ?_⟩
  apply (dist_triangle4 _ (f.cut z t y) (f.cut z' t y) _).trans
  rw [dist_comm (f.cut z' t y)]
  apply (add_le_add (add_le_add (f.dist_le _ w.pos.le ..) (k w)) (f.dist_le _ w.pos.le ..)).trans
  linarith [mul_le_mul_of_nonneg_left d w.pos.le]

lemma Late.static (h : ∀ z z', Good z → Good z' → f.genCut z x = f.genCut z' x) : f.Late x :=
  fun ε p => ⟨0,fun z z' d k => by
    change dist (genRed d (f.genCut z x)) (genRed d (f.genCut z' x)) ≤ _
    rw [h z z' k.good k.good',dist_self]
    exact (mul_pos p k.pos).le⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Film
