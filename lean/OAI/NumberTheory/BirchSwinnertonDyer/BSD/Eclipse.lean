module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Removal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.BandRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Hypotheses
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Seam


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD

open _root_.CategoryTheory CategoryTheory Log SharedCat

namespace SharedCat.Removals

variable {R : P2.Realization}
    {ι : Type} {J : Finset ι}
    {X : Subsets J ⥤ Raw R.A} (r : Removals X)

lemma rank_residual_cons {s t : Subsets J} {i : ι} (h : AddsFr i s t) (l : List ι) :
    R.rankA.raw ((r.residual (i::l)).app t) =
      R.rankA.raw ((r.residual l).app t) - R.rankA.raw ((r.residual l).app s) := by
  apply eq_sub_of_add_eq
  have rank := R.rankA_add_orthogonal ((r.residual (i::l)).app t)
    (r.r h ≫ (r.residual l).app s ≫ X.map h.hom) (r.residual_app_idem ..)
    (by simp only [Category.assoc, r.retract_assoc h, r.residual_app_idem_assoc])
    (by rw [Category.assoc, Category.assoc,
        r.map_residual_eq_zero List.mem_cons_self h.notMem, Limits.comp_zero, Limits.comp_zero])
  rw [R.rankA.raw_retract_right _ _ (r.retract h),
    R.rankA.raw_retract_left _ _ (r.retract h)] at rank
  rw [← rank, r.residual_step h, sub_add_cancel]

/-- Product formula for removals on a cube with per-direction
rank ratios. `g i` is the relative rank of what remains after
the i-th projection. -/
theorem rank_residual
    (d : Subsets J → ℝ) (g : ι → ℝ)
    (init : ∀ t, R.rankA.mat (X.obj t).proj = d t)
    (step : ∀ ⦃i s t⦄, AddsFr i s t → d s = d t * (1 - g i))
    (l : List ι) (nd : l.Nodup) (t : Subsets J) (full : ∀ i ∈ l, i ∈ t.val) :
    R.rankA.raw ((r.residual l).app t) = d t * (l.map g).prod := by
  induction l generalizing t with
  | nil => rw [List.map_nil,List.prod_nil,mul_one]; exact init t
  | cons i l ih =>
    obtain ⟨n,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨s,h⟩ := AddsFr.of_mem (full i List.mem_cons_self)
    have ft j (m : j ∈ l) := full j (List.mem_cons_of_mem _ m)
    have fs j (m : j ∈ l) : j ∈ s.val :=
      (h.mem_iff.mp (ft j m)).resolve_left (by rintro rfl; exact n m)
    rw [r.rank_residual_cons h, ih nd t ft, ih nd s fs, step h, List.map_cons,List.prod_cons]
    ring

theorem rank_residual_le
    (d : Subsets J → ℝ) (g : ι → ℝ)
    (init : ∀ t, R.rankA.mat (X.obj t).proj = d t)
    (step : ∀ ⦃i s t⦄, AddsFr i s t → d s = d t * (1 - g i))
    {α : ℝ} (a : 0 ≤ α) (cost : ∀ i ∈ J, g i ∈ Set.Icc 0 α)
    (l : List ι) (nd : l.Nodup) (t : Subsets J) :
    R.rankA.raw ((r.residual l).app t) ≤ d t * α ^ l.length := by
  have n : 0 ≤ d t := (R.rankA.nonneg _).trans (init t).le
  by_cases full : ∀ i ∈ l, i ∈ t.val
  · rw [r.rank_residual d g init step l nd t full]
    apply mul_le_mul_of_nonneg_left _ n
    clear nd
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
      have ci := cost i (t.property (full i List.mem_cons_self))
      exact (mul_le_mul_of_nonneg_left (ih (fun j m => full j (List.mem_cons_of_mem _ m)))
        ci.1).trans (mul_le_mul_of_nonneg_right ci.2 (by positivity))
  · push Not at full
    obtain ⟨i,hi,p⟩ := full
    rw [r.residual_zero hi p, R.rankA.raw_zero]
    positivity

end SharedCat.Removals

namespace P6.Epoch

open P4 P3.Stars P3.Telescope Real

variable (e : Epoch)

def coreDensity (e : Epoch) : ℝ := Fintype.card e.V.obj.ι / e.R.b

lemma coreDensity_nonneg : 0 ≤ e.coreDensity := div_nonneg (by positivity) e.R.b_pos.le

/-- Band rank per length, unscaled. -/
def density (A : Aster ℝ Unit) : ℝ :=
  e.coreDensity * ∏ i ∈ A.face.erase A.root, (A.wind i ()).mass / e.R.b

lemma density_nonneg (A : Aster ℝ Unit) : 0 ≤ e.density A :=
  mul_nonneg e.coreDensity_nonneg
    (Finset.prod_nonneg fun _ _ => div_nonneg (Window.mass_nonneg _) e.R.b_pos.le)

lemma density_eq (A : Aster ℝ Unit) (s q) :
    (e.ribbon s none q A).density e.toContext = e.density A := by
  rw [Ribbon.density_nominal (h := fun _ _ => rfl),density, leaves_ribbon]
  exact congrArg (e.coreDensity * ·) (Finset.prod_congr rfl fun i _ => by
    rw [show (e.ribbon s none q A).star.spoke i = Docking.spoke none A i from rfl,
      Docking.mass,Docking.scale_none,one_mul])

variable {s J : Finset ℝ}

lemma dimB_nonmoving (hs : e.Zone s) (q : ℝ) (A : Short s) (v k l) :
    (e.cable s none q A).wide.dimB v k l = e.density A * max (l-k) 0 := by
  rw [← e.density_eq A s q]
  exact (e.ribbon_valid hs none q A).band_rank (Ribbon.Ranked.prim _ _) v k l

variable {e}

lemma Burst.density {A B : Aster ℝ Unit} {x} (h : e.Burst A B x) :
    e.density B = ((B.wind x ()).mass / e.R.b) * e.density A := by
  rw [Epoch.density, Epoch.density, h.face, Finset.erase_insert_of_ne h.leaf.2,
    ← h.root, Finset.prod_insert (fun m => h.fresh (Finset.mem_of_mem_erase m)), mul_left_comm]
  congr 2
  refine Finset.prod_congr rfl (fun i m => ?_)
  obtain ⟨a,b⟩ := Finset.mem_erase.mp m
  rw [h.wind i ⟨b,a⟩]

variable {c d : ℝ}

open MeasureTheory in
lemma short_mass_le (A : Short s) {i} (hi : A.val.Leaf i)
    (h : Aster.Ctrl c d A.val) :
    (A.val.wind i ()).mass ≤ c := by
  let w := A.val.wind i ()
  obtain ⟨a,b,span,loc⟩ := A.property.2 i hi
  have lim : b ≤ a+1 := by linarith [span.trans horizon_lt_one]
  have outside (t) (ht : t ∉ Set.Icc a (a+1)) : w t = 0 :=
    le_antisymm (le_of_not_gt fun p =>
      ht (Set.Icc_subset_Icc le_rfl lim (loc () t p))) (w.nonneg t)
  rw [Window.mass, ← setIntegral_eq_integral_of_forall_compl_eq_zero outside]
  refine (setIntegral_mono_on w.integrable.integrableOn
    (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
    (fun t _ => (h i hi ()).bound t)).trans ?_
  simp

variable (e)

/-- A bound over controlled short stars. -/
def densityCap (s : Finset ℝ) (c : ℝ) : ℝ :=
  e.coreDensity * max 1 (c / e.R.b) ^ s.card

lemma densityCap_nonneg : 0 ≤ e.densityCap s c :=
  mul_nonneg e.coreDensity_nonneg (by positivity)

lemma density_le (A : Short s) (h : Aster.Ctrl c d A.val) :
    e.density A ≤ e.densityCap s c := by
  rw [density,densityCap]
  apply mul_le_mul_of_nonneg_left _ e.coreDensity_nonneg
  have le := Finset.card_le_card ((Finset.erase_subset A.val.root _).trans A.face_subset)
  apply le_trans _ (pow_le_pow_right₀ (le_max_left ..) le)
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => div_nonneg (Window.mass_nonneg _) e.R.b_pos.le)
    (fun _ hi => (div_le_div_of_nonneg_right
      (short_mass_le A (And.symm (Finset.mem_erase.mp hi)) h) e.R.b_pos.le).trans
        (le_max_right ..))

/-- Constant for residual rank on gap cubes. -/
def eclipse (s : Finset ℝ) (c : ℝ) (p : ℕ) : ℝ :=
  e.densityCap s c * (exp c / e.R.b) ^ p

lemma eclipse_nonneg (p) : 0 ≤ e.eclipse s c p :=
  mul_nonneg e.densityCap_nonneg (pow_nonneg (div_nonneg (exp_pos c).le e.R.b_pos.le) _)

variable {e} {E : Insertion (short s) J}
    (gap : Gap (fun _ => e.R.b) c d E)

include gap

lemma gap_sweet : e.Sweet E :=
  fun i m => sub_pos.mp ((exp_pos _).trans_le (gap.mass i m).1)

/-- Product-of-gaps rank bound, raw band diagram at *any* place with
*any* removals having the given band corners. -/
theorem gap_rank (hs : e.Zone s) (q : ℝ) (v : Place ℚ) (a b : ℝ)
    {X : Subsets J ⥤ Raw e.R.A} (r : Removals X)
    (band : ∀ t, X.obj t = ((e.cable s none q (bud E t)).wide.band v).B a b)
    (l : List ℝ) (nd : l.Nodup) (t : Subsets J) :
    e.R.rankA.raw ((r.residual l).app t) ≤
      e.eclipse s c l.length * exp (-(l.length : ℝ) * d) * max (b-a) 0 := by
  have hb := e.R.b_pos
  let D u := e.density (bud E u) * max (b-a) 0
  let g i := ((E.w i ()).mass - e.R.b) / (E.w i ()).mass
  have hp := gap_sweet gap
  have init u : e.R.rankA.mat (X.obj u).proj = D u := by
    rw [band]
    exact e.dimB_nonmoving hs ..
  have step {i u z} (h : AddsFr i u z) : D u = D z * (1 - g i) := by
    have hm := hp i h.mem_base
    have := hb.trans hm
    unfold D g
    rw [(bud_burst E h hm).density,bud_wind E h.mem]
    field_simp
    ring
  have cost i (hi : i ∈ J) : g i ∈ Set.Icc 0 (exp (c-d) / e.R.b) :=
    ⟨div_nonneg (sub_nonneg.mpr (hp i hi).le) (hb.trans (hp i hi)).le,
     div_le_div₀ (exp_pos _).le (gap.mass i hi).2 hb (hp i hi).le⟩
  refine (r.rank_residual_le D g init @step (by positivity) cost l nd t).trans ?_
  have dt : D t ≤ e.densityCap s c * max (b-a) 0 :=
    mul_le_mul_of_nonneg_right (e.density_le _ (gap.ctrl t)) (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right dt (by positivity))
  rw [eclipse, neg_mul, ← mul_neg, exp_nat_mul, sub_eq_add_neg c, exp_add, mul_div_right_comm,
    mul_pow]
  exact le_of_eq (by ring)

end P6.Epoch
end BSD

/-! ## Marked-band diagram -/

namespace BSD.P6.Epoch

open _root_.CategoryTheory CategoryTheory Log SharedCat P4 Wide P3.Stars

variable {s J : Finset ℝ} (e : Epoch) (hs : e.Zone s) (k : Docking)
    (q : ℝ) (E : Insertion (short s) J)

abbrev insertSpin {r t : Subsets J} (_ : r ⟶ t) :=
  e.spin s k q q (bud E r) (bud E t)

include hs in
lemma insertSpin_fits {r t : Subsets J} (f : r ⟶ t) :
    (e.insertSpin k q E f).Fits 1 := by
  have h : Adm 0 q q (bud E r) (bud E t) :=
    .same (bud_mono E (leOfHom f)) rfl le_rfl
  exact (e.fee_same k (show (bud E r).val.root = (bud E t).val.root from rfl)) ▸
    e.spin_fits hs k h

lemma Burst.unplug_two {e : Epoch} (hs : e.Zone s) (k : Docking) (q : ℝ)
    {A B : Short s} {i} (h : e.Burst A B i) :
    ((e.unplug s k q A B i).localMap .two).Fits 1 := by
  simpa [Place.two_ne_three] using h.unplug_fits hs k q .two

/-- Wide diagram in nominal units. -/
@[instance_reducible]
def insertWire : Subsets J ⥤ Wide (Place ℚ) (Raw e.R.A) where
  obj t := (e.cable s k q (bud E t)).wide
  map f := e.insertSpin k q E f
  map_id t := e.spin_id hs k q (bud E t)
  map_comp {r t u} f g :=
    have h : Adm 0 q q (bud E r) (bud E t) := .same (bud_mono E (leOfHom f)) rfl le_rfl
    have h' : Adm 0 q q (bud E t) (bud E u) := .same (bud_mono E (leOfHom g)) rfl le_rfl
    (e.spin_comp hs k h h').symm

variable {e E} (w : e.Sweet E)

include w in
lemma Sweet.burst {i : ℝ} {r t : Subsets J} (h : AddsFr i r t) :
    e.Burst (bud E r) (bud E t) i :=
  bud_burst E h (w i h.mem_base)

def Sweet.insertRemovals : Removals (e.insertWire hs k q E) where
  r {i r t} _ := e.unplug s k q (bud E r) (bud E t) i
  retract h := (w.burst h).unplug_retract hs k q
  naturality h h' l := (w.burst h).unplug_square hs k q (w.burst h')
    ((bud_wind E h.mem).trans (bud_wind E h'.mem).symm)
    (bud_mono E l) (bud_mono E (h.tgt_le_tgt h' l)) rfl le_rfl

end BSD.P6.Epoch

end OAI.NumberTheory.BirchSwinnertonDyer
