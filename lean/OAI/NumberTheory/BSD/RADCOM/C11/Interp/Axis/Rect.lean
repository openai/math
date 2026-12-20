module
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Axis.Surface

/-!
# Adjusted rectangles
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.XY

open Sheet OAI.NumberTheory.HeckeWeil.AR C11EC AG
open scoped Classical

abbrev Size := Fin 2 → ℕ
def rect (d : Size) : BMat := Matrix.diagonal (fun i => (d i : ℤ))

lemma rect_symm (d) : (rect d).IsSymm := Matrix.isSymm_diagonal _

lemma rect_det (d) : (rect d).det = d 0 * d 1 := by
  simp [rect]

lemma rect_pos {d} (hd : ∀ i, 1 ≤ d i) : BinPos (rect d) :=
  .diagonal _ (fun i => by exact_mod_cast hd i)

lemma rect_diag (d) (i) : rect d i i = d i := Matrix.diagonal_apply_eq ..

lemma rect_dir (d) (i) : qval (rect d) (dir i) = d i :=
  (qval_single ..).trans (rect_diag d i)

lemma rect_pull (d) (i c) :
    (thetaMat (rect d)).pull (path (anchor i c) (dir i)) = d i • theta := by
  rw [rect, thetaMat_diagonal, line_pull_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Line.pull_zsmul, ← Line.pull_comp, along, Line.pull_id, natCast_zsmul]
  · intro j _ ne
    rw [Line.pull_zsmul, ← Line.pull_comp, across ne, pull_theta_tor, smul_zero]


section
variable {Λ : Type}

/-- A uniform rectangle threshold. -/
structure Long (T : Λ → BMat) (b : ℕ) : Prop where
  one_le : 1 ≤ b
  well (t : Λ) {d : Size} (hd : ∀ i, b ≤ d i) :
    Well T (thetaMat (rect d - T t)) (rect d - T t)

open Filter

lemma high_dom (B : BMat) (hs : B.IsSymm) :
    ∀ᶠ b : ℕ in atTop, ∀ d : Size, (∀ i, b ≤ d i) → Dom (rect d + B) := by
  have he : ∀ᶠ b : ℕ in atTop, ∀ i, (|B 0 1| - B i i).toNat < b :=
    eventually_all.2 fun _ => eventually_gt_atTop _
  filter_upwards [he] with b hb d hd
  refine ⟨(rect_symm d).add hs,fun i => ?_⟩
  simp only [rect,Matrix.add_apply,
    Matrix.diagonal_apply_ne _ (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.diagonal_apply_eq, zero_add]
  have := hb i
  have := hd i
  omega

lemma exists_long [Finite Λ] (T : Λ → BMat) (hs : ∀ t, (T t).IsSymm) :
    ∃ b, Long T b := by
  have h : ∀ᶠ b : ℕ in atTop, ∀ t (d : Size), (∀ i, b ≤ d i) →
      Dom (rect d + -T t) :=
    eventually_all.2 fun _ => high_dom _ (hs _).neg
  have h' : ∀ᶠ b : ℕ in atTop, ∀ t u (d : Size), (∀ i, b ≤ d i) →
      Dom (rect d + (-T t + T u)) :=
    eventually_all.2 fun _ => eventually_all.2 fun _ =>
      high_dom _ ((hs _).neg.add (hs _))
  obtain ⟨b,hb,h₁,h₂⟩ := ((eventually_ge_atTop 1).and (h.and h')).exists
  refine ⟨b,hb,fun t d hd => ?_⟩
  rw [sub_eq_add_neg]
  exact ⟨isMat_thetaMat (h₁ t d hd).symm, h₁ t d hd,
    fun u => by rw [add_assoc]; exact h₂ t u d hd⟩

lemma high_test (A : BMat) (b : ℕ) {w : BVec}
    (hw : IsCoprime (w 0) (w 1)) (N : ℤ) :
    ∃ d : Size, (∀ i, b ≤ d i) ∧ N ≤ qval (rect d - A) w ∧
      BinPos (rect d - outer (perp w)) := by
  obtain ⟨m,hm⟩ := (high_dom _ (outer_symm (perp w)).neg).exists
  let n := b + m + (N + qval A w).toNat
  refine ⟨fun _ => n, fun _ => by dsimp [n]; omega, ?_, ?_⟩
  · let d₁ : Size := fun _ => 1
    have h₁ := (rect_pos (d := d₁) (fun _ => le_rfl)).qval_pos
      (rect_symm _) (ne_zero_of_primitive hw)
    have e : rect (fun _ => n) = (n : ℤ) • rect d₁ := by
      ext i j
      by_cases h : i = j <;> simp [rect, h, d₁]
    rw [sub_qval,e,smul_qval,le_sub_iff_add_le]
    exact (show N + qval A w ≤ n by dsimp [n]; omega).trans
      (le_mul_of_one_le_right (by positivity) (by omega))
  · rw [sub_eq_add_neg]
    exact (hm _ (fun _ => by dsimp [n]; omega)).pos

end

def axL (A : BMat) (i : Fin 2) (c : Γ) (n : ℕ) : Line M :=
  n • theta - adj (anchor i c) (dir i) A

def axD (A : BMat) (i : Fin 2) (n : ℕ) : ℤ :=
  n - qval A (dir i)

lemma ax_pull (d A i c) :
    (thetaMat (rect d - A)).pull (path (anchor i c) (dir i)) =
      axL A i c (d i) := by
  rw [thetaMat_sub, Line.pull_sub, rect_pull]
  rfl

lemma ax_qval (d A i) :
    qval (rect d - A) (dir i) = axD A i (d i) := by
  rw [sub_qval, rect_dir]
  rfl

lemma ax_twist {A : BMat} (ha : A.IsSymm) (i c n) :
    IsTwist (axL A i c n) (axD A i n) := by
  unfold axL axD
  exact (show IsTwist (n • theta) n by simpa using isTwist_theta.nsmul n).sub
    (isTwist_adj ha ..)

lemma Long.ax_pos {Λ : Type} {T : Λ → BMat} {b : ℕ} (hb : Long T b)
    {n} (hn : b ≤ n) (i t) :
    Positive T (dir i) (axD (T t) i n) := by
  have hp := (hb.well t (d := fun _ => n) (fun _ => hn)).positive (dir_prim i)
  rwa [ax_qval] at hp

namespace Sharp

variable {Ω : Type*} {C : Ω → Sheet} {D : Sheet}
variable [∀ ω, (C ω).Linear KB] [D.Linear KB]
variable {X : (ω : Ω) → (C ω).Ob} {W : D.Ob}
variable {gr : GrAssign X W}
variable [∀ ω, (C ω).Length] [D.Length]
variable {Λ : Type} [Fintype Λ] {sel : Selector W.End Λ} {T : Λ → BMat}
variable {ops : (ω : Ω) → GaugeOp (X ω) (Fin 2)}
variable (h : Sharp gr ops sel T)
variable {b : ℕ} (hb : Long T b)

def ax (_h : Sharp gr ops sel T) (i : Fin 2) (c : Γ) (n : ℕ) (t : Λ) :=
  gr.grSec ops (anchor i c) (dir i) (axL (T t) i c n) (axD (T t) i n)

def plane (_h : Sharp gr ops sel T) (d : Size) (t : Λ) :=
  gr.grSurfSec ops (thetaMat (rect d - T t)) (rect d - T t)

include hb

lemma ax_sep (i c) {n} (hn : b ≤ n) {S : Finset Γ} (hc : S.card = n) (t) :
    Separates sel (h.ax i c n t) t S :=
  h.curve_sep _ (dir_prim i) (ax_twist (h.symm t) ..)
    (hb.ax_pos hn i t) t (by rw [axD, sub_add_cancel, hc])

variable [GaugeOp.SecService]

lemma ax_perfect (i c) {n} (hn : b ≤ n) (t) :
    Perfect sel (h.ax i c n t) (Large T (dir i) (axD (T t) i n))
      (fun u => axD (T t) i n + qval (T u) (dir i)) :=
  h.curve_perfect _ (dir_prim i) (ax_twist (h.symm t) ..) (hb.ax_pos hn i t)

variable {d : Size} (hd : ∀ i, b ≤ d i)
include hd

lemma plane_ax {t} {f : Tor2 → D.El} (hf : Tuple sel (h.plane d t) t f) (i c) :
    Tuple sel (h.ax i c (d i) t) t (fun x => f (pathT (anchor i c) (dir i) x)) := by
  have e := h.surf_tuple_path (hb.well t hd) hf (anchor i c) (dir_prim i)
  rw [ax_pull, ax_qval] at e
  exact e

lemma plane_perfect (t) :
    Perfect sel (h.plane d t) (surfBig T (rect d - T t))
      (fun u => (rect d - T t + T u).det) :=
  h.surf_perfect (hb.well t hd)

lemma plane_box {R S : Finset Γ} (hr : R.card = d 0) (hs : S.card = d 1) (t) :
    Separates sel (h.plane d t) t (boxSites R S) ∧
    ((boxSites R S).card : ℤ) = (rect d - T t + T t).det := by
  constructor
  · intro f hf
    have v := h.surf_spreads (hb.well t hd) hf
    rw [sub_add_cancel] at v
    exact v.box R S (by rw [rect_diag,hr]) (by rw [rect_diag,hs])
  · rw [sub_add_cancel, card_boxSites, hr, hs, rect_det, Nat.cast_mul]

/-- Row and column membership suffices. -/
lemma plane_of_axes [D.Ranked] {t} (f : Tor2 → D.El)
    (fixed : ∀ z, f z ∈ sel.cut {t})
    (hf : ∀ i c, Tuple sel (h.ax i c (d i) t) t
      (fun x => f (pathT (anchor i c) (dir i) x))) :
    Tuple sel (h.plane d t) t f := by
  obtain ⟨R,hr⟩ := Infinite.exists_subset_card_eq Γ (d 0)
  obtain ⟨S,hs⟩ := Infinite.exists_subset_card_eq Γ (d 1)
  obtain ⟨sep,c⟩ := h.plane_box hb hd hr hs t
  obtain ⟨g,hg,he⟩ := (h.plane_perfect hb hd t).fill sep c f fixed
  suffices e : g = f from e ▸ hg
  have step (i a) {U : Finset Γ} (u : U.card = d i) :=
    (h.ax_sep hb i a (hd i) u t).ext (h.plane_ax hb hd hg i a) (hf i a)
  have rows (y) (hy : y ∈ S) : ∀ x, g ![x,y] = f ![x,y] := by
    have e := step 0 y hr
    simp only [hor] at e
    exact e fun x hx => he _ (pair_box hx hy)
  funext z
  rw [← pair_form z]
  have e := step 1 (z 0) hs
  simp only [vert] at e
  exact e (fun y hy => rows y hy _) _

end Sharp
end OAI.NumberTheory.BSD.RADCOM.C11.XY
