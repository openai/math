module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Rank
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Bound

/-!
# Diagonal bound to basic rank estimate

The diagonal bound in cell form; anchors are available but not used
for the rank estimate. On each box with slope exp use the bound with
a suitable age break. Hence the basic rank estimate by localization
on bands.
-/

noncomputable section
open Set Filter Topology
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Single
open DiagBound

/-- Strong form, packing all allowed rectangle tests into one kernel bound. -/
@[expose] public def Frame.DB {Λ L : Type*} [Lattice L] (F : Frame Λ L) (B : Box)
    (r : L → ℝ) (m a c : ℝ) : Prop :=
  ∀ ⦃A : Box⦄, A ≤ B →
    ∀ ⦃u t : ℝ⦄ ⦃s : Finset Λ⦄ ⦃d : Λ → ℝ⦄, Valid A a c u t s d →
      ∃ x, F.box A ≤ x ∧ x ≤ F.box (A.box u) ∧
        (∀ R, Allowed A (fun _ => True) u t s d R →
          x ≤ F.rect R.g R.y R.z (A.box R.h)) ∧
        r F.hi - r x ≤ m * A.mass * frac A a c u t s d

private def Farea (b t v : ℝ) : ℝ := -(max (t - b*v) 0)^2 / (2*b)

private theorem Farea_diff {b t u v : ℝ} (hb : 0 < b) (hu : u ≤ v) :
    Farea b t v - Farea b t u ≤ (v-u) * max (t - b*u) 0 := by
  let x := max (t - b*u) 0
  let y := max (t - b*v) 0
  have bound : x ≤ y + b*(v-u) :=
    max_le (by linarith only [show t - b*v ≤ y from le_max_left _ _])
      (add_nonneg (le_max_right _ _) (mul_nonneg hb.le (sub_nonneg.mpr hu)))
  change -(y^2) / (2*b) - -(x^2) / (2*b) ≤ _ * x
  rw [← sub_div, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left bound (show 0 ≤ x from le_max_right _ _),
    sq_nonneg (x-y)]

private theorem area_int {b : ℝ} (hb : 0 < b) (t : ℝ) (D : Cell) :
    D.ell * (Farea b t D.h - Farea b t D.u) ≤ D.integral (fun x => max (t - b*x.2) 0) := by
  have con : Continuous (fun x : ℝ × ℝ => -max (t - b*x.2) 0) := by fun_prop
  apply neg_le_neg_iff.mp
  rw [← Cell.integral_neg]
  refine Cell.integral_le_of_local (F := fun D => -(D.ell * (Farea b t D.h - Farea b t D.u)))
    ?_ con.continuousOn ?_
  · rintro E L R _ (s | s) <;> dsimp only
    · rw [s.box.h_left,s.box.h_right,s.u_left,s.u_right]
      unfold Band.ell
      rw [s.box.band.lo,s.box.band.hi,s.box.band.mid]
      exact le_of_eq (by ring)
    · rw [s.band_left,s.u_left,s.u_right,s.top]
      exact le_of_eq (by ring)
  intro x _ k hk
  refine ⟨_, con.continuousAt (x := x) (lt_mem_nhds hk), ?_⟩
  intro E _ xE sub
  have xu : (x.1,E.u) ∈ E.closed := ⟨xE.1,le_rfl,E.u_le⟩
  apply le_trans (mul_le_mul_of_nonneg_left (le_of_lt (sub xu)) E.area_nonneg)
  dsimp
  rw [Cell.area, mul_assoc, mul_neg, mul_neg]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (Farea_diff hb E.u_le) E.ell_pos.le)

private theorem area_eq (A : Box) (T : ℝ) {u : ℝ} (hu : u ≤ A.h) :
    area A u (max (T - A.nuLo*u) 0) = Farea A.nuLo T A.h - Farea A.nuLo T u := by
  have eq : max (max (T - A.nuLo*u) 0 - A.nuLo*(A.h-u)) 0 =
      max (T - A.nuLo*A.h) 0 := by
    rw [← max_sub_sub_right]
    rw [max_assoc, max_eq_right (sub_nonpos.mpr (mul_nonneg A.nuLo_pos.le (sub_nonneg.mpr hu)))]
    ring_nf
  rw [area,eq,Farea,Farea]
  ring

private theorem cap_int (A : Box) (T : ℝ) {k : ℝ} (hk : 0 < k) :
    ∃ u ∈ Icc (0:ℝ) A.h,
      A.ell * (u + k * area A u (max (T-A.nuLo*u) 0)) ≤
        A.cell.integral (fun x => min 1 (k * max (T-A.nuLo*x.2) 0)) := by
  let v := (T - 1/k) / A.nuLo
  let u := min A.h (max 0 v)
  have u₀ : 0 ≤ u := le_min A.h_nonneg (le_max_left _ _)
  have uh : u ≤ A.h := min_le_left _ _
  refine ⟨u,⟨u₀,uh⟩,?_⟩
  let D : Cell := ⟨A,u,u₀,uh⟩
  let C := D.floor.cell
  let val (x : ℝ × ℝ) := k * max (T-A.nuLo*x.2) 0
  have sp : A.cell.VSplit C D := ⟨rfl,rfl,rfl⟩
  have fst : C.integral (fun x => min 1 (val x)) = C.integral (fun _ => 1) := by
    apply MeasureTheory.setIntegral_congr_fun Cell.measurableSet_half
    intro x hx
    have xv : x.2 ≤ v :=
      (le_max_iff.mp (hx.2.2.trans (min_le_right _ _))).resolve_left (not_le.mpr hx.2.1)
    apply min_eq_left
    apply (div_le_iff₀' hk).mp
    exact le_max_of_le_left (by linarith only [(le_div_iff₀ A.nuLo_pos).mp xv])
  have snd : D.integral (fun x => min 1 (val x)) = D.integral val := by
    apply MeasureTheory.setIntegral_congr_fun Cell.measurableSet_half
    intro x hx
    have xv : v ≤ x.2 :=
      (le_max_right _ _).trans (((min_lt_iff.mp hx.2.1).resolve_left (not_lt.mpr hx.2.2)).le)
    apply min_eq_right
    apply (le_div_iff₀' hk).mp
    exact max_le (by linarith only [(div_le_iff₀ A.nuLo_pos).mp xv]) (by positivity)
  change _ ≤ A.cell.integral (fun x => min 1 (val x))
  have cont : Continuous (fun x => min 1 (val x)) := by unfold val; fun_prop
  rw [area_eq A T uh, sp.split.integral_add cont.continuousOn, fst, snd,
    Cell.integral_const, mul_one, mul_add]
  apply add_le_add
  · simp [C, D, Cell.area]
  · rw [mul_left_comm]
    unfold val
    rw [Cell.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (area_int A.nuLo_pos T D) hk.le

private def k (a c l h : ℝ) :=
  (Real.exp h * a + c) / (Real.exp l * a * c)

private def env (a c l h T : ℝ) (x : ℝ × ℝ) :=
  min 1 (k a c l h * max (T-Real.exp l*x.2) 0)

private theorem env_eq {P : Price} (slope : P.slope = Real.exp)
    (a c t u : ℝ) :
    env a c t t (P.level t) (t,u) = P.frac a c (t,u) := by
  unfold env k Price.frac Price.q Price.surplus cap harm
  rw [slope]
  dsimp
  rw [div_div_eq_mul_div]
  congr 1
  ring

private theorem db_frac {Λ : Type*} (A : Box) (a c u t : ℝ) (h : 0 < A.h) :
    A.mass * frac A a c u t (∅ : Finset Λ) 0 =
      A.ell * (u + k a c A.lo A.hi * area A u t) := by
  simp only [frac, Finset.sum_empty, mul_zero, zero_add, sub_zero,
    Box.mass, k, Band.nuLo, Band.nuHi]
  rw [mul_comm A.h, mul_assoc, mul_div_cancel₀ _ h.ne']
  ring

variable {Λ L : Type*} [Lattice L] [SupSet L] [InfSet L]
  {F : Frame Λ L} {r : L → ℝ} {B : Box} {m a c : ℝ}
  (f : F.Regular B r m a c)

namespace Frame.Regular
variable (db : F.DB B r m a c) {A : Box} {P : Price}
include f db

private theorem db_aux (hA : A ≤ B) (h : 0 < A.h) (slope : P.slope = Real.exp)
    {T : ℝ} (lvl : ∀ t ∈ A.cc, P.level t ≤ T) (u : ℝ) (hu : u ∈ Icc (0:ℝ) A.h) :
    r F.hi - r (F.cone P A) ≤
      m * (A.ell * (u + k a c A.lo A.hi * area A u (max (T-A.nuLo*u) 0))) := by
  have v : Valid A a c u (max (T-A.nuLo*u) 0) (∅ : Finset Λ) 0 := by
    refine ⟨h,hu.1,hu.2,le_max_right _ _,by simp,?_⟩
    rw [Finset.sum_empty]
    exact add_nonneg (mul_nonneg A.nuHi_pos.le f.a_pos.le) f.c_pos.le
  obtain ⟨x,xl,xf,xr,rk⟩ := db hA v
  rw [mul_assoc, db_frac _ _ _ _ _ h] at rk
  have ub : A.box u ≤ B :=
    le_trans (show A.box u ≤ A from ⟨le_rfl,max_le hu.2 A.h_nonneg⟩) hA
  have xm : x ∈ Icc F.lo F.hi :=
    ⟨(f.grid.bound hA).1.trans xl, xf.trans (f.grid.bound ub).2⟩
  refine le_trans (sub_le_sub_left
    (f.val.mono xm (f.nested_cone.mem f.grid hA) ?_) _) rk
  refine f.le_span hA xm.2 ?_
  intro g y z _ C le paid
  have cp : C ≤ A.box C.h := ⟨le.1,le_max_left _ _⟩
  have pc : A.box C.h ≤ A := ⟨le_rfl,max_le le.2 A.h_nonneg⟩
  apply le_trans _ (f.nested_rect.anti cp (pc.trans hA))
  refine xr ⟨C.h,g,y,z⟩ ⟨C.h_nonneg,le.2,paid.y_nonneg,paid.z_nonneg, trivial, Or.inl ?_⟩
  dsimp
  apply le_max_of_le_left
  have n : A.nuLo ≤ Real.exp C.lo := Real.exp_le_exp.mpr le.1.1
  have l := lvl _ (Band.cc_mono le.1 Band.lo_mem_cc)
  have e := paid.le _ Band.lo_mem_cc
  rw [Price.surplus,slope] at e
  dsimp at e
  linarith only [e,l,mul_le_mul_of_nonneg_right n (add_nonneg C.h_nonneg paid.y_nonneg)]

private theorem db_env (hA : A ≤ B) (h : 0 < A.h) (slope : P.slope = Real.exp)
    {T : ℝ} (lvl : ∀ t ∈ A.cc, P.level t ≤ T) :
    r F.hi - r (F.cone P A) ≤ m * A.cell.integral (env a c A.lo A.hi T) := by
  have kp : 0 < k a c A.lo A.hi := by
    have := f.a_pos
    have := f.c_pos
    unfold k
    positivity
  obtain ⟨u,hu,bd⟩ := cap_int A T kp
  exact (f.db_aux db hA h slope lvl u hu).trans
    (mul_le_mul_of_nonneg_left bd f.mass.nonneg)

omit db in
private theorem near (hp : P.Valid A.band) (slope : P.slope = Real.exp) (t : ℝ)
    {η : ℝ} (he : 0 < η) :
    ∃ s ∈ 𝓝 t, ∀ l ∈ s, ∀ h ∈ s, ∀ t₀ ∈ s, ∀ x ∈ s ×ˢ Icc (0:ℝ) A.h,
      m * env a c l h (P.level t₀) x ≤ m * P.frac a c x + η := by
  let good : Set (((ℝ × ℝ) × (ℝ × ℝ)) × ℝ) := {p |
    m * env a c p.1.1.1 p.1.1.2 (P.level p.1.2.1) (p.1.2.2,p.2) <
      m * P.frac a c (p.1.2.2,p.2) + η}
  have op : IsOpen good := by
    apply isOpen_lt
    · have hl := hp.level
      have ha := f.a_pos
      have hc := f.c_pos
      unfold env k
      fun_prop (disch := intro; dsimp; positivity)
    · exact (Continuous.const_mul ((hp.frac f.a_pos f.c_pos).comp (by fun_prop)) m).add
        continuous_const
  have sub : {((t,t),(t,t))} ×ˢ Icc (0:ℝ) A.h ⊆ good := by
    rintro ⟨x,u⟩ ⟨(rfl : x = _),_⟩
    simp only [good, mem_ofPred_eq, env_eq slope]
    exact lt_add_of_pos_right _ he
  obtain ⟨s,v,hs,_,hs',hv,inc⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc op sub
  obtain ⟨_,hl,_,hr,j⟩ := mem_nhds_prod_iff.mp (hs.mem_nhds (hs' (mem_singleton _)))
  obtain ⟨_,ha,_,hb,L⟩ := mem_nhds_prod_iff.mp hl
  obtain ⟨_,hc,_,hd,R⟩ := mem_nhds_prod_iff.mp hr
  refine ⟨_, inter_mem (inter_mem ha hb) (inter_mem hc hd), ?_⟩
  rintro l l' h h' t₀ t₀' ⟨x,u⟩ ⟨x',u'⟩
  exact le_of_lt (@inc (((l,h),(t₀,x)),u)
    ⟨j ⟨L ⟨l'.1.1,h'.1.2⟩, R ⟨t₀'.2.1,x'.2.2⟩⟩, hv u'⟩)

public theorem expUpper (split : F.ConeSplit B) : F.ExpUpper B r m a c := by
  intro P A hA hp slope
  rcases A.h_nonneg.eq_or_lt with h|h
  · have empt : A.cell.half = ∅ := by simp [Cell.half, ← h]
    have eq := f.nested_cone (P := P) |>.bound hA
    rw [f.grid.zero hA h.symm] at eq
    rw [eq.2.antisymm eq.1]
    simp [Cell.integral,empt]
  let diff (C : Box) :=
    r F.hi - r (F.cone P C) - m * C.cell.integral (P.frac a c)
  apply sub_nonpos.mp
  change diff (A.withBand A.band) ≤ 0
  refine Cell.nonpos_band (F := fun I => diff (A.withBand I)) ?_ ?_
  · intro I L R le bin
    have sp : (A.withBand I).cell.HSplit (A.withBand L).cell (A.withBand R).cell :=
      ⟨⟨bin,rfl,rfl⟩,rfl,rfl⟩
    have inc : A.withBand I ≤ A := ⟨le,le_rfl⟩
    have rk := f.split_cost split (inc.trans hA) (hp.mono le) sp.box
    unfold diff
    rw [sp.split.integral_add (hp.frac f.a_pos f.c_pos).continuousOn]
    simp only [Box.box_cell] at rk
    linarith only [rk]
  · intro ε he t _
    obtain ⟨s, hs, near⟩ := f.near hp slope t (div_pos he h)
    refine ⟨s,hs,?_⟩
    intro I le _ sub
    obtain ⟨t₀,h₀,top⟩ := Band.compact_cc (I := I) |>.exists_isMaxOn
      ⟨_,Band.lo_mem_cc⟩ hp.level.continuousOn
    have inc : A.withBand I ≤ A := ⟨le,le_rfl⟩
    apply sub_le_iff_le_add'.mpr
    refine (f.db_env db (inc.trans hA) h slope (fun _ hx => top hx)).trans ?_
    let D := (A.withBand I).cell
    have e : D.integral (fun _ => ε / A.h) = ε * I.ell := by
      rw [Cell.integral_const, Cell.area]
      change I.ell * (A.h - 0) * _ = _
      field_simp
      ring
    have con := (hp.frac f.a_pos f.c_pos).const_mul m
    rw [← e, ← Cell.integral_const_mul, ← Cell.integral_const_mul,
      ← Cell.integral_add con.continuousOn continuousOn_const]
    refine Cell.integral_mono ?_ (con.continuousOn.add continuousOn_const) ?_
    · unfold env; fun_prop
    · intro x hx
      exact near _ (sub Band.lo_mem_cc) _ (sub Band.hi_mem_cc) t₀ (sub h₀) x ⟨sub hx.1,hx.2⟩

public theorem rank_of_db [Infinite Λ] (direct : F.Direct B r m a c)
    (split : F.ConeSplit B) : F.Rank B r m a c :=
  f.rank_of_exp direct (f.expUpper db split) split

end Frame.Regular
end OAI.NumberTheory.BSD.RADCOM.Cones.Single
