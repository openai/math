module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.BitBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Concrete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DWt.Decaying
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Depth BSD.Bound

namespace BSD.P3.Vol.Bit

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    {I : Type*} {X : I → PropCat C}

/-- Bit propagation hypothesis. Allows a loss `ε * n`. -/
structure Propagation (u : I → ℝ) (l : I → Label) (ε : ℝ) (B : ∀ i, Bit (X i)) : Prop where
  lt : ε < Real.log 2
  a (i : I) : (l i).a = 0
  b (i : I) : (l i).b = 0
  bit : PWt (fun p : I × ℕ => |u p.1| + ell p.2)
    (fun p => l p.1) (fun p => ε * p.2)
    (fun p => ((B p.1).bit p.2).asHom.mat)

section

variable [Linear ℝ C] [CostLinear ℝ C] {A : PropCat C}

def dseries (B : Bit A) : Mat A.seq A.seq := ∑' n, (B.term n).asHom.mat

/-- The time operator, formed by summing the series. With arbitrary fallback zero. -/
def dtime (B : Bit A) : End A := by
  classical
  exact if h : IsPropagator (weightSys.{0} C) B.dseries then ⟨B.dseries,h⟩ else 0

lemma dtime_mat {B : Bit A} (h : IsPropagator (weightSys.{0} C) B.dseries) :
    B.dtime.asHom.mat = B.dseries := by
  unfold dtime; rw [_root_.dite_eq_left h]

lemma pref_mat (B : Bit A) (n : ℕ) :
    (B.pref n).asHom.mat = ∑ i ∈ Finset.range n, (B.term i).asHom.mat :=
  MatSystem.mat_sum _ (fun i => (B.term i).asHom)

@[simp]
lemma dtime_trunc (B : Bit A) (n : ℕ) : (B.trunc n).dtime = B.pref n := by
  have h : (B.trunc n).dseries = (B.pref n).asHom.mat := by
    unfold dseries
    rw [tsum_eq_sum (s := Finset.range n)]
    · rw [pref_mat]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [term_trunc, _root_.ite_eq_left (Finset.mem_range.mp hi)]
    · intro j hj
      rw [term_trunc, _root_.ite_eq_right (mt Finset.mem_range.mpr hj)]
      rfl
  exact MatSystem.hom_ext ((dtime_mat (h.symm ▸ (B.pref n).asHom.good)).trans h)

end

variable {u : I → ℝ} {l : I → Label} {ε : ℝ} {B : ∀ i, Bit (X i)}

namespace Propagation

lemma mono (h : Propagation u l ε B) {v : I → ℝ} (hu : Poly v u) :
    Propagation v l ε B :=
  ⟨h.lt,h.a,h.b,h.bit.mono (by growth_bound)⟩

lemma reindex (h : Propagation u l ε B) {J : Type*} (f : J → I) :
    Propagation (fun j => u (f j)) (fun j => l (f j)) ε (fun j => B (f j)) :=
  ⟨h.lt,fun _ => h.a _,fun _ => h.b _,
    h.bit.preindex (fun p : J × ℕ => (f p.1,p.2))⟩

lemma pin (h : Propagation u l ε B) (i : I) :
    Propagation (fun _ : Unit => 0) (fun _ => l i) ε (fun _ => B i) :=
  (h.reindex _).mono (Poly.const _ (u i))

lemma bit_at (h : Propagation u l ε B) (n : I → ℕ) (hn : Moderate u (fun i => n i)) :
    PWt u l (fun i => ε * n i) (fun i => ((B i).bit (n i)).asHom.mat) :=
  (h.bit.reindex fun i => (i,n i)).mono ((Poly.refl _).abs.add hn.ell)

lemma source (h : Propagation u l ε B) :
    Format u (fun i => (X i).toShape) :=
  (h.bit_at (fun _ => 0) (.const ..)).source

lemma regular (h : Propagation u l ε B) : Regular u l :=
  (h.bit_at (fun _ => 0) (.const ..)).regular

lemma id (h : Propagation u l ε B) :
    PWt u l (fun _ => 0) (fun i => Mat.id (X i).seq) :=
  DWt.id' h.source h.regular (by simp [Label.s, h.a, h.b])

lemma trunc (h : Propagation u l ε B) (n : I → ℕ) :
    Propagation u l ε (fun i => (B i).trunc (n i)) :=
  ⟨h.lt,h.a,h.b,h.bit.mask (by
    intro p y x
    rw [bit_trunc]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl)⟩

/-- Shift by polynomially many bits. -/
lemma shift (h : Propagation u l ε B) {k : I → ℕ} (hk : Poly u (fun i => k i)) :
    Propagation u l ε (fun i => (B i).shift (k i)) := by
  refine ⟨h.lt,h.a,h.b,?_⟩
  simp only [bit_shift]
  refine ((h.bit.reindex (fun p : I × ℕ => (p.1,k p.1 + p.2))).mono ?_).of_le_add
    (p := fun p => ε * k p.1) ?_ ?_
  · dsimp; push_cast; growth_bound
  · growth_bound
  · intro p; push_cast; exact le_of_eq (by ring)

variable [Linear ℝ C] [CostLinear ℝ C]

lemma term (h : Propagation u l ε B) :
    PWt (fun p : I × ℕ => |u p.1| + ell p.2)
      (fun p => l p.1) (fun p => 0 - (Real.log 2 - ε)*p.2)
      (fun p => ((B p.1).term p.2).asHom.mat) := by
  apply (h.bit.smul (a := fun p => mesh (p.2+1)) (e := fun p => -(Real.log 2 * (p.2+1)))
    (fun p => by
      rw [Real.norm_eq_abs, abs_of_pos (mesh_pos _), mesh_exp, Nat.cast_add, Nat.cast_one])).of_le
  intro p
  linarith [Real.log_pos (show (1:ℝ) < 2 by norm_num)]

private lemma series (h : Propagation u l ε B) :
    (∀ i, Summable fun n => ((B i).term n).asHom.mat) ∧
      PWt u l (fun _ => 0) (fun i => (B i).dseries) :=
  DWt.series_nat (sub_pos.mpr h.lt) h.term

lemma dtime_eq (h : Propagation u l ε B) (i : I) :
    (B i).dtime.asHom.mat = (B i).dseries :=
  dtime_mat (h.series.2.pbound i).isPropagator

lemma hasSum (h : Propagation u l ε B) (i : I) :
    HasSum (fun n => ((B i).term n).asHom.mat) (B i).dtime.asHom.mat :=
  (h.dtime_eq i).symm ▸ (h.series.1 i).hasSum

lemma dtime (h : Propagation u l ε B) :
    PWt u l (fun _ => 0) (fun i => (B i).dtime.asHom.mat) :=
  h.series.2.congr fun i => (h.dtime_eq i).symm

lemma pref (h : Propagation u l ε B) (n : I → ℕ) :
    PWt u l (fun _ => 0) (fun i => ((B i).pref (n i)).asHom.mat) := by
  simpa only [dtime_trunc] using (h.trunc n).dtime

lemma tail (h : Propagation u l ε B) :
    PWt (fun p : I × ℕ => |u p.1| + ell p.2) (fun p => l p.1)
      (fun p => -((Real.log 2 - ε)*p.2))
      (fun p => ((B p.1).dtime - (B p.1).pref p.2).asHom.mat) := by
  have t := DWt.series_tail_nat (f := fun i n => ((B i).term n).asHom.mat)
    (u := u) (l := l) (r := fun _ => ()) (w := fun _ => 0) (sub_pos.mpr h.lt) h.term
  simp only [zero_sub] at t
  apply t.congr
  rintro ⟨i,n⟩
  change _ = (B i).dtime.asHom.mat - ((B i).pref n).asHom.mat
  rw [h.dtime_eq, dseries, pref_mat]
  exact eq_sub_of_add_eq' ((h.series.1 i).sum_add_tsum_nat_add n)

lemma tail_at (h : Propagation u l ε B) {n : I → ℕ}
    (hn : Moderate u (fun i => n i)) :
    PWt u l (fun i => -((Real.log 2 - ε)*n i))
      (fun i => ((B i).dtime - (B i).pref (n i)).asHom.mat) :=
  (h.tail.reindex fun i => (i,n i)).mono ((Poly.refl _).abs.add hn.ell)

lemma tail_pin (h : Propagation u l ε B) (i : I) :
    PWt (fun n : ℕ => ell n) (fun _ => l i)
      (fun n => -((Real.log 2 - ε)*n))
      (fun n => ((B i).dtime - (B i).pref n).asHom.mat) := by
  simpa only [abs_zero, zero_add] using (h.pin i).tail.reindex (fun n => ((),n))

open Filter Topology

lemma tendsto_pref (h : Propagation u l ε B) (i : I) {A D : PropCat C}
    (f : A ⟶ X i) (g : X i ⟶ D) :
    Tendsto (fun n => (f ≫ (B i).pref n ≫ g).mat) atTop
      (𝓝 (f ≫ (B i).dtime ≫ g).mat) := by
  obtain ⟨_,hf⟩ := f.pbound
  obtain ⟨_,hg⟩ := g.pbound
  have hcomp := (hf.pconst _).comp ((h.tail_pin i).comp (hg.pconst _))
  simp only [add_zero, zero_add] at hcomp
  have ht : Tendsto (fun n => (f ≫ ((B i).dtime.asHom - ((B i).pref n).asHom) ≫ g).mat) atTop (𝓝 0) :=
    hcomp.tendsto_zero (sub_pos.mpr h.lt)
  simpa only [Preadditive.sub_comp, Preadditive.comp_sub, MatSystem.mat_sub, sub_sub_cancel, sub_zero]
    using (tendsto_const_nhds (x := (f ≫ (B i).dtime ≫ g).mat)).sub ht

lemma square (h : Propagation u l ε B) (i : I)
    {J : Type*} {Y : J → PropCat C} {v l' ε'} {D : ∀ j, Bit (Y j)}
    (h' : Propagation v l' ε' D) (j : J)
    {f : X i ⟶ Y j} (hf : ∀ n, (B i).bit n ≫ f = f ≫ (D j).bit n) :
    (B i).dtime ≫ f = f ≫ (D j).dtime := by
  have he (n) : (B i).pref n ≫ f = f ≫ (D j).pref n := by
    induction n with
    | zero => rw [pref_zero, pref_zero]; erw [Limits.zero_comp, Limits.comp_zero]
    | succ n ih =>
      rw [pref_succ, pref_succ]
      erw [Bit.term, Bit.term, Preadditive.add_comp, Preadditive.comp_add, ih, Linear.smul_comp,
        Linear.comp_smul, hf]
  have h1 := h.tendsto_pref i (𝟙 _) f
  have h2 := h'.tendsto_pref j f (𝟙 _)
  simp only [Category.id_comp, Category.comp_id, he] at h1 h2
  exact MatSystem.hom_ext (tendsto_nhds_unique h1 h2)

lemma commute_dtime (h : Propagation u l ε B) (i : I) {x : End (X i)}
    (hx : ∀ n, Commute x ((B i).bit n)) :
    Commute x (B i).dtime :=
  h.square i h i hx

lemma dtime_commute_pref (h : Propagation u l ε B) (i : I) (n : ℕ) :
    Commute (B i).dtime ((B i).pref n) :=
  (B i).commute_pref (fun k => (h.commute_dtime i ((B i).commute k)).symm) n

lemma tendsto_pref_mat (h : Propagation u l ε B) (i : I) :
    Tendsto (fun n => ((B i).pref n).asHom.mat) atTop (𝓝 (B i).dtime.asHom.mat) := by
  simpa only [Category.id_comp, Category.comp_id] using h.tendsto_pref i (𝟙 _) (𝟙 _)

lemma dtime_shift (h : Propagation u l ε B) (i : I) (k : ℕ) :
    (B i).dtime = (B i).pref k + mesh k • ((B i).shift k).dtime := by
  have h₁ := (tendsto_add_atTop_iff_nat k).mpr (h.tendsto_pref_mat i)
  have h₂ :=
    ((h.shift (k := fun _ => k) (.const ..)).tendsto_pref i (mesh k • 𝟙 _) (𝟙 _))
  simp only [Linear.smul_comp, Category.id_comp, Category.comp_id] at h₂
  apply MatSystem.hom_ext
  apply tendsto_nhds_unique h₁
  refine (h₂.const_add (((B i).pref k).asHom.mat)).congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [Nat.add_comm n k, Bit.pref_add]
  rfl

end Propagation
end BSD.P3.Vol.Bit

end OAI.NumberTheory.BirchSwinnertonDyer
