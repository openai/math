module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Raw.UL
public import OAI.NumberTheory.BirchSwinnertonDyer.Transverse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Splitter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Mix
import OAI.NumberTheory.BirchSwinnertonDyer.Cross


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CAT _root_.Filter Filter Topology CategoryTheory MonoidalCategory

section

variable {X : Type*} [MetricSpace X] (D : Direction X)

/-- Exact trajectory on a tail. -/
def Track (x : ℝ → X) : Prop :=
  ∀ᶠ s in atTop, ∀ t, s ≤ t → D.flow (x s) (t-s) = x t

variable [CAT0 X]

lemma track (a : ℝ) (x : X) : Track D (fun t => D.flow x (t+a)) := by
  filter_upwards [eventually_ge_atTop (-a)] with s hs t ht
  rw [← D.flow_add x (by linarith) (by linarith)]
  congr 1
  abel

omit [CAT0 X] in
lemma region_of_charge (o : X) {z : UL transverseFilter (D.flow o)}
    {x : ℝ → X} (hz : z.Rep x) {E : ℝ → ℝ} (he : ∀ t, 0 ≤ E t)
    (h : ∀ᶠ s in atTop, ∀ t, s ≤ t →
      dist (x t) (D.flow (x s) (t-s)) ^ 2 + E t ≤ E s) :
    z ∈ D.region o := by
  obtain ⟨r,hr⟩ := eventually_atTop.1 h
  let S := E '' Set.Ici r
  have bs : BddBelow S := ⟨0,by rintro _ ⟨t,-,rfl⟩; exact he _⟩
  rw [Direction.region,Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_,⟨s,hs,rfl⟩,lt⟩ := exists_lt_of_csInf_lt
    ((Set.nonempty_Ici (a := r)).image E)
    (show sInf S < sInf S + ε^2 by simp [hε])
  refine ⟨(D.enterBack o (-s) (x s)).val,⟨(-s,x s),rfl⟩,?_⟩
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  refine lt_of_le_of_lt ?_ (show E s - sInf S < ε ^ 2 by linarith)
  apply le_of_tendsto ((hz.dist_lim (D.rep_enterBack o (-s) (x s))).pow 2)
  apply transverse_le
  filter_upwards [eventually_ge_atTop s] with t ht
  exact le_sub_iff_add_le.mpr ((add_le_add (le_refl _) (csInf_le bs ⟨t,le_trans hs ht,rfl⟩)).trans
    (hr s hs t ht))

variable [Lattice X] [Shifted X] [Loose X]

lemma flow_mono (t : ℝ) : Monotone (fun x => D.flow x t) :=
  fun x _ h => D.flow_rel D (r := (· ≤ ·)) (isClosed_le continuous_fst continuous_snd) (fun t => mix_mono t) x x (fun _ _ => le_rfl) h t

/-- Life between spreading paths. -/
structure Spread (x y : ℝ → X) : Prop where
  gap : ∀ t, x t ≤ y t
  run : ∀ᶠ s in atTop, ∀ t, s ≤ t →
    D.flow (x s) (t-s) ≤ x t ∧ y t ≤ D.flow (y s) (t-s)

lemma spread_sort {x y : ℝ → X} (hx : Track D x) (hy : Track D y) :
    Spread D (fun t => x t ⊓ y t) (fun t => x t ⊔ y t) where
  gap _ := inf_le_left.trans le_sup_left
  run := by
    filter_upwards [hx,hy] with s h k t ht
    rw [← h _ ht, ← k _ ht]
    exact ⟨le_inf (flow_mono D _ inf_le_left) (flow_mono D _ inf_le_right),
      sup_le (flow_mono D _ le_sup_left) (flow_mono D _ le_sup_right)⟩

omit [CAT0 X] in
lemma Spread.region {D : Direction X} {x y} (h : Spread D x y)
    {o : X} {z w : UL transverseFilter (D.flow o)} (hx : z.Rep x) (hy : w.Rep y) :
    z ∈ D.region o ∧ w ∈ D.region o := by
  let E t := dist (x t) (y t) ^ 2
  have he t : 0 ≤ E t := sq_nonneg _
  refine ⟨region_of_charge _ _ hx he ?_, region_of_charge _ _ hy he ?_⟩
  · filter_upwards [h.run] with s hs t ht
    rw [dist_comm]
    refine le_trans (dist_sq_add_of_le (hs t ht).1 (h.gap t)) ?_
    refine le_trans ?_ (pow_le_pow_left₀ dist_nonneg (D.short _ _ (t-s)) 2)
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans
      (dist_sq_add_of_le ((hs t ht).1.trans (h.gap t)) (hs t ht).2)
  · filter_upwards [h.run] with s hs t ht
    rw [add_comm]
    refine le_trans (dist_sq_add_of_le (h.gap t) (hs t ht).2) ?_
    refine le_trans ?_ (pow_le_pow_left₀ dist_nonneg (D.short _ _ (t-s)) 2)
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans
      (dist_sq_add_of_le (hs t ht).1 ((h.gap t).trans (hs t ht).2))

lemma flow_shift (x : X) (a s : ℝ) :
    D.flow (shift a x) s = shift a (D.flow x s) := by
  rcases le_total s 0 with hs | hs
  · rw [D.start _ hs,D.start _ hs]
  apply tendsto_nhds_unique (D.project _ x hs)
  have ht : Tendsto (fun t => (1 - s/t)*a) atTop (𝓝 a) := by
    have h : Tendsto (fun t => s/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using (h.const_sub 1).mul_const a
  apply ((D.project x x hs).h2Shift ht).congr'
  filter_upwards [eventually_ge_atTop s] with t h
  rw [mix_shift_left (in_div hs h)]

lemma flow_shift_dir (D' : Direction X) (a : ℝ) (o : X)
    (h : ∀ t ≥ 0, D'.flow o t = shift (t*a) (D.flow o t))
    (x : X) {s : ℝ} (hs : 0 ≤ s) : D'.flow x s = shift (s*a) (D.flow x s) := by
  apply tendsto_nhds_unique (D'.project x o hs)
  apply ((D.project x o hs).h2Shift (tendsto_const_nhds (x := s*a))).congr'
  filter_upwards [eventually_gt_atTop s] with t ht
  rw [h _ (hs.trans ht.le), mix_shift_right (in_div hs ht.le), ← mul_assoc,
    div_mul_cancel₀ _ (hs.trans_lt ht).ne']

end

variable {G : Rig} {X : Raw G} {A B T : G}

section
variable [X.Geo]

lemma flowing_act (e : A ≅ B)
    {D : Direction (X.pt A)} {E : Direction (X.pt B)}
    (h : ∀ t, e ◃ D.flow 0 t = E.flow 0 t) (x : X.pt A) (t) :
    e ◃ D.flow x t = E.flow (e ◃ x) t :=
  Direction.map_flow _ _ _ (X.continuous_act _) (Raw.act_mix _) 0
    (fun _ _ => by rw [h,X.act_zero]) _ _

lemma flowing_ten {D : Direction (X.pt A)} {E : Direction (X.pt B)}
    {F : Direction (X.pt (A ⊗ B))}
    (h : ∀ t, D.flow 0 t ⊗ₛ E.flow 0 t = F.flow 0 t)
    (x : X.pt A) (y : X.pt B) (t) :
    D.flow x t ⊗ₛ E.flow y t = F.flow (x ⊗ₛ y) t :=
  Direction.map₂_flow _ _ _ _ (X.continuous_ten _ _) Raw.ten_mix 0 0
    (fun _ _ => by rw [h,X.ten_zero_zero]) _ _ _

lemma flowing_blk (s : SumFrame A B T)
    {D : Direction (X.pt A)} {E : Direction (X.pt B)}
    {F : Direction (X.pt T)}
    (h : ∀ t, s⟬D.flow 0 t, E.flow 0 t⟭ = F.flow 0 t)
    (x : X.pt A) (y : X.pt B) (t) :
    s⟬D.flow x t, E.flow y t⟭ = F.flow s⟬x,y⟭ t :=
  Direction.map₂_flow _ _ _ _ (X.continuous_blk _) (Raw.blk_mix _) 0 0
    (fun _ _ => by rw [h,X.blk_zero]) _ _ _

end

structure Wind (X : Raw G) where
  dir (A : G) : Direction (X.pt A)
  act {A B : G} (e : A ≅ B) (t : ℝ) : e ◃ (dir A).flow 0 t = (dir B).flow 0 t
  ten (A B : G) (t : ℝ) :
    (dir A).flow 0 t ⊗ₛ (dir B).flow 0 t = (dir (A ⊗ B)).flow 0 t
  blk {A B T : G} (s : SumFrame A B T) (t : ℝ) :
    s⟬(dir A).flow 0 t, (dir B).flow 0 t⟭ = (dir T).flow 0 t
  centered (A : G) (t) : Centered ((dir A).flow 0 t)

namespace Wind
variable (W : Wind X)

abbrev flow (x : X.pt A) (t : ℝ) := (W.dir A).flow x t

@[instance_reducible] def origin (t : ℝ) : X.Origin where
  pt A := (W.dir A).flow 0 t
  act e := W.act e t
  ten A B := W.ten A B t
  blk s := W.blk s t

abbrev wide := Raw.ulAt transverseFilter (fun _ => X) W.origin

variable [X.Geo]

lemma act_flow (e : A ≅ B) (x : X.pt A) (t) :
    e ◃ W.flow x t = W.flow (e ◃ x) t := flowing_act e (W.act e) ..

lemma ten_flow (x : X.pt A) (y : X.pt B) (t) :
    W.flow x t ⊗ₛ W.flow y t = W.flow (x ⊗ₛ y) t :=
  flowing_ten (W.ten A B) ..

lemma blk_flow (s : SumFrame A B T) (x : X.pt A) (y : X.pt B) (t) :
    s⟬W.flow x t, W.flow y t⟭ = W.flow s⟬x,y⟭ t := flowing_blk s (W.blk s) ..

lemma centered_flow {x : X.pt A} (hx : Centered x) (t) :
    Centered (W.flow x t) :=
  Direction.flow_mem _ isClosed_centered (fun t _ _ h k => Centered.mix h k t) 0
    (fun t _ => W.centered _ t) hx t

lemma mono (t) : Monotone (fun x : X.pt A => W.flow x t) := flow_mono _ _

lemma proj_flow (s : SumFrame A B T) (z : X.pt T) (t) :
    prj s (W.flow z t) ≤ W.flow (prj s z) t := by
  have h : W.flow z t ≤ W.flow _ t := W.mono t (X.le_upper s z)
  rw [← W.blk_flow] at h
  exact Raw.proj_le_of s h

lemma restr_flow (s : SumFrame A B T) (z : X.pt T) (t) :
    W.flow (rst s z) t ≤ rst s (W.flow z t) := by
  have h : W.flow _ t ≤ W.flow z t := W.mono t (X.lower_le s z)
  rw [← W.blk_flow] at h
  exact Raw.le_restr_of s h

lemma spread_grade (s : SumFrame A B T) {z} (hz : Track (W.dir T) z) :
    Spread (W.dir B) (fun t => rst s (z t)) (fun t => prj s.swap (z t)) where
  gap _ := Raw.restr_le_proj ..
  run := by
    filter_upwards [hz] with u hu t ht
    rw [← hu _ ht]
    exact ⟨W.restr_flow .., W.proj_flow ..⟩

end Wind
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter
