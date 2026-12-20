module
public import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Patch
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Pull
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Standard
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Linear
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const

/-!
# Splitting at the rectangle, from a split over the axis

Substitution along the relation pulls an axis tube over the rectangle.
The latter is defined by nilpotence of order 4K in each variable;
linearization in the residue disk shows the coordinate of the sum is
nilpotent to order 4aK. Factoring the pencil at this tube is left
to the axis service.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C15.Endpoint
open LitMult Filter AG Space

variable {a : ℕ} {E : Curve}

/-! ## Rectangle to tube -/

section

variable {A : Type} [CommRing A] [IsLocalRing A]
  {P Q : E.Proj A} {n m k : ℕ}

lemma residue (h : P.z ^ n = 0) : P.map (IsLocalRing.residue A) = 0 := by
  have hz : IsLocalRing.residue A P.z = 0 :=
    by_contradiction fun e => pow_ne_zero n e (by rw [← map_pow, h, map_zero])
  rw [P.map_z, Curve.Proj.factor_eq_one_of_local] at hz
  simpa using hz


variable [E.Smooth A]

lemma nil_add (h : P.z ^ n = 0) (g : Q.z ^ m = 0) (hk : n + m ≤ k + 1) :
    (P+Q).z ^ k = 0 := by
  obtain ⟨u,v,-,-,e⟩ := Curve.z_add_linear _ (residue h) (residue g)
  rw [e]
  apply (Commute.all ..).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero _ _ hk
  · rw [mul_pow, h, zero_mul]
  · rw [mul_pow, g, zero_mul]

lemma nil_zsmul (h : P.z ^ n = 0) (j : ℤ) : (j • P).z ^ n = 0 := by
  obtain ⟨u,-,e⟩ := Curve.z_zsmul_linear _ (residue h) j
  rw [e, mul_pow, h, zero_mul]

lemma nil_sum {ι : Type} {p : ι → E.Proj A} (h : ∀ i, (p i).z ^ n = 0)
    (s : Finset ι) : (∑ i ∈ s, p i).z ^ max 1 (s.card*n) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul]
    exact nil_add (h i) ih (by omega)

end

def matrix (v : Fin a → ℤ) : QMat ℕ ℕ :=
  QMat.unitCol 0 * row v

lemma select (v : Fin a → ℤ) : QMat.unitRow 0 * matrix v = row v := by
  rw [matrix, ← QMat.mul_assoc, QMat.unitRow_mul_unitCol_self, QMat.one_mul]

lemma matrix_int (v : Fin a → ℤ) : (matrix v).Integral True color color :=
  (QMat.Graded.unitCol 0).mul (row_int v True)

lemma pull_center (v : Fin a → ℤ) : (center a).pull (matrix v) = S v := by
  rw [center, width_nsmul_pull, ← QMat.sq_unitRow, ← QMat.sq_mul, select, S, Nat.cast_smul_eq_nsmul]

lemma color_z (i : Fin a) : color (z i) = .E := (Mix.startPost i).color_z


open CategoryTheory in
lemma matrix_axis (E : Curve) (v : Fin a → ℤ) :
    E.lin kbI color color (matrix v) ≫ E.projE 0 =
      ∑ i, v i • E.projE (z i) := by
  change _ ≫ E.axisAt KB .E color 0 =
    ∑ i, v i • E.axisAt KB .E color (z i)
  rw [← E.row_unitRow_any kbI,
    ← E.row_mul (a := .E) kbI (QMat.Graded.unitRow (c := color) 0) (matrix_int v), select]
  unfold row
  simp only [Int.cast_smul_eq_zsmul]
  change E.row kbI .E color (∑ i, v i • QMat.unitRow (z i)) = _
  generalize (Finset.univ : Finset (Fin a)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h : (QMat.unitRow (z i)).Integral True (fun _ => .E) color :=
      color_z i ▸ QMat.Graded.unitRow _
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm,
      E.row_add kbI (h.zsmul _), E.row_zsmul kbI h, ih, E.row_unitRow_any, add_comm]


lemma tube_of_thick {P : Fin a → E.Point KB} {v : Fin a → ℤ}
    (rel : ∑ i, v i • P i = 0) {D : ℕ} (ha : 0 < a) (hD : 0 < D)
    {R : LR KB} {w : E.world R} (hw : Thick z P D w) :
    Tube E a D (E.lin kbI color color (matrix v) w) := by
  let f := (Curve.Proj.mapAddHom (algebraMap KB R)).comp (E.project KB).toAddMonoidHom
  let q (i : Fin a) : E.Proj R := E.projE (z i) w
  let δ i : E.Proj R := v i • (q i - f (P i))
  have e : ∑ i, v i • f (P i) = 0 := by
    rw [← map_zero f, ← rel, map_sum]
    simp_rw [map_zsmul]
  have eq : ∑ i, δ i = ∑ i, v i • q i := by
    simp only [δ, smul_sub, Finset.sum_sub_distrib, e, sub_zero]
  have hd (i) : (δ i).z ^ (4 * D^2) = 0 := by
    apply nil_zsmul
    specialize hw i
    rw [Curve.zAt_apply] at hw
    exact hw
  have nil := nil_sum hd Finset.univ
  rw [Finset.card_univ, Fintype.card_fin,
    show a * (4 * D^2) = 4 * a * D^2 by ring, max_eq_right (by exact Nat.succ_le_of_lt (by positivity)),
    eq] at nil
  rw [Tube, ← Space.comp_apply, matrix_axis, Hom.sum_apply]
  simp only [Hom.zsmul_apply]
  exact nil


/-! ## Pulling a patch -/

namespace Patch

variable {T : Tower} [T.Bridge] {C : ℝ} {L : HMat ℕ}
variable {Ω Ω' : ℕ → {R : LR KB} → T.E.world R → Prop}

lemma mem (p : Patch T L Ω C) : ∀ i, p.φ i ∈ T.H (dbl L)
  | false => p.pen.left
  | true => p.pen.right

lemma allowed (p : Patch T L Ω C) : L.Allowed :=
  (p.good false).allowed

section
variable [T.Levels] {B : QMat ℕ ℕ}

lemma pull_rep (p : Patch T L Ω C) (hB : B.Integral True color color) (i : Bool) :
    rep T (L.pull B) (T.pull B (p.φ i)) =ᶠ[divFilter]
      pull (dbl L) B (rep T L (p.φ i)) := by
  rw [rep, dbl, ← HMat.add_pull]
  exact T.baseMult_pull hB (p.allowed.add p.allowed) (p.mem i)

variable [T.Laws] [CubeLaw] [Arithmetic]

lemma substitute (p : Patch T L Ω C) (hB : B.Integral True color color)
    (hΩ : ∀ D, 0 < D → ∀ {R : LR KB} (w : T.E.world R),
      Ω' D w → Ω D (T.E.lin kbI color color B w)) :
    Nonempty (Patch T (L.pull B) Ω' C) := by
  refine ⟨⟨fun i => T.pull B (p.φ i), ?_,
    fun i => pull L B (p.τ i), fun i => (p.good i).pull hB, ?_⟩⟩
  · rw [dbl, ← HMat.add_pull]
    exact p.pen.pull hB.coeff
  filter_upwards [p.split, p.allowed.eventually_doubled_sq,
    eventually_all.mpr (p.pull_rep hB), divFilter.eventually_pos] with D h hd hrep hD
  obtain ⟨V,hV,eq⟩ := h
  refine ⟨T.E.widthPull kbI color color (D^2 • L) B V, ?_,
    fun i R w hw => ?_⟩
  · rw [Curve.dLine, ← width_nsmul_pull]
    exact T.E.widthPull_mem kbI hd hB hV
  rw [hrep i, pull, pull, ← Fn.mul_apply, ← T.E.widthPull_mul kbI hd hd hB]
  rw [show D^2 • L + D^2 • L = D^2 • dbl L from (smul_add ..).symm]
  rw [Curve.widthPull, Line.cpull_apply, Line.cpull_apply, Fn.mul_apply, eq i _ (hΩ D hD w hw)]

end


/-! ## A patch supplies the two image inclusions -/

variable {A : HMat ℕ} {ι : Type} [Fintype ι]
  {d : ι → HMat ℕ} {m : ι → LitMult T.E}

def Absorbs (T : Tower) (Ω : ℕ → {R : LR KB} → T.E.world R → Prop)
    (A : HMat ℕ) (d : ι → HMat ℕ) (m : ι → LitMult T.E) : Prop :=
  ∀ᶠ D in divFilter, ∀ f ∈ (T.E.dLine D A).sects,
    (∀ {R : LR KB} (w : T.E.world R), Ω D w → f w = 0) →
    ∃ g : ι → T.E.world.Fn,
      (∀ i, g i ∈ (T.E.dLine D (A - d i)).sects) ∧ f = ∑ i, m i D * g i

lemma rep_mem (T : Tower) [T.Bridge] (a : T.A) (L : HMat ℕ) (D : ℕ) :
    rep T L a D ∈ (T.E.dLine D (dbl L)).sects :=
  T.levelSection_mem ..

lemma under {X : Space KB} {a b : Line X} {f g : X.Fn}
    (hf : f ∈ b.sects) (hg : g ∈ (a-b).sects) : f*g ∈ a.sects := by
  simpa using Line.mul_mem hf hg

lemma cover (p : Patch T L Ω C) (s : Absorbs T Ω A d m) (i) :
    ImgLE A (dbl L) (rep T L (p.φ i)) (also d L) (also m (p.τ i)) := by
  filter_upwards [s, p.split, (p.good i).mem, p.allowed.eventually_doubled_sq]
    with D s spl ht hd
  intro f hf
  obtain ⟨V,hV,e⟩ := spl

  rw [dbl, ← sub_sub, T.E.dLine_sub hd.standard] at hf
  have hVf := under hV hf
  have mem : rep T L (p.φ i) D * f - p.τ i D * (V*f) ∈ (T.E.dLine D A).sects := by
    rw [T.E.dLine_sub hd.standard] at hf hVf
    refine Submodule.sub_mem _ (under (rep_mem ..) ?_) (under ht hVf)
    rw [dbl, T.E.dLine_add hd.standard, ← sub_sub]
    exact hf
  obtain ⟨g,hg,eq⟩ := s _ mem fun w hw => by
    rw [Fn.sub_apply, Fn.mul_apply, Fn.mul_apply, Fn.mul_apply, e i w hw,
      mul_assoc, sub_self]
  refine ⟨also g (V*f), ?_, ?_⟩
  · rintro (_|j)
    · exact hVf
    · exact hg j
  rw [Fintype.sum_option]
  exact (sub_eq_iff_eq_add'.mp eq)

lemma vanish (p : Patch T L Ω C) (s : Absorbs T Ω A d m) :
    ImgLE A (L + dbl L)
      (p.τ false * rep T L (p.φ true) - p.τ true * rep T L (p.φ false)) d m := by
  have hd : (dbl L).Allowed := p.allowed.add p.allowed
  filter_upwards [s, p.split, (p.good false).mem, (p.good true).mem,
    T.E.eventually_dLine_add (A := L) hd,
    T.E.eventually_dLine_sub (A := A) (p.allowed.add hd)] with D s spl h0 h1 ha hs
  intro f hf
  obtain ⟨V,-,e⟩ := spl
  rw [hs, ha] at hf
  rw [Pi.sub_apply, Pi.mul_apply, Pi.mul_apply]
  apply s
  · exact under (Submodule.sub_mem _ (Line.mul_mem h0 (rep_mem ..))
      (Line.mul_mem h1 (rep_mem ..))) hf
  · intro R w hw
    simp only [Fn.mul_apply, Fn.sub_apply, e _ w hw]
    ring

lemma pair (p : Patch T L Ω C) (s : Absorbs T Ω A d m) :
    Nonempty (Pair T A L d m C) :=
  ⟨⟨p.φ, p.pen, p.τ, p.good, p.cover s, p.vanish s⟩⟩

end Patch

public theorem splitting [AxisPatch] [Rectangle] [CubeLaw] [Arithmetic] :
    Splitting where
  split T := by
    intro _ _ _ a ha
    obtain ⟨C, ⟨p⟩⟩ := AxisPatch.axis T ha
    refine ⟨C, fun v m x P hm hs rel => ?_⟩
    have h : Nonempty (Patch T (S v) (Thick z P) C) := by
      rw [← pull_center]
      exact p.substitute (matrix_int v)
        (fun _ hD _ _ hw => tube_of_thick rel ha hD hw)
    exact h.some.pair (Rectangle.decompose z_inj color_z hm hs)

end OAI.NumberTheory.BSD.RADCOM.C15.Endpoint
