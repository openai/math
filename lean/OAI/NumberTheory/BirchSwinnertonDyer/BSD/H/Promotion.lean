module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Flow

/-!
# Moving along a ray

After promotion, all future through-costs of the symbol are unaffected
by flying further along the ray (up to the ray fee). This gives readiness.
After a reveal, the residual desk is again ready at reduced fee.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I : Type}

namespace Config

variable [Finite Λ] [Nonempty Λ] {Z : Config F Λ} {f : Λ → A}

lemma price_segment (c : Channel F) (v : Base) (r s : ℝ≥0) (h : Z.Holds 0 f)
    (g : Z.Holds (Base.place ((r+s) • v)) f) :
    price c (.record (Base.place (r • v)) f ::ₘ Z) = price c Z := by
  refine le_antisymm ?_ (price_le_record ..)
  let P : Page := default
  have e (a : ℝ≥0) : P.place (a • Base.plane v) = Base.place (a • v) := by
    rw [NNReal.smul_def, ← map_smul]
    exact P.place_ofBase _
  have d (a : ℝ≥0) : ‖a • Base.plane v‖ = a * ‖v‖ := by
    simp [NNReal.smul_def, norm_smul]
  rw [← e]
  rw [← e] at g
  rw [← sub_nonpos]
  refine (price_triangle c ((show Z.Holds (P.place 0) f by simpa)) g _).trans ?_
  rw [dist_zero_left, dist_zero_left, d, d, dist_eq_norm, add_smul, add_sub_cancel_left, d,
    NNReal.coe_add,add_mul,sub_self,zero_div,zero_mul]

def fly (W : Config F A) (v : Base) : Config F A :=
  .record v.place id ::ₘ W.shift v

lemma Join.fly {U V W : Config F A} (j : Join U V W) (x y : Base) :
    Join (U.fly x) (V.fly y) (W.fly (x+y)) :=
  (j.shift ..).cons (Join.record ..)

omit [Finite Λ] [Nonempty Λ] in
lemma spare_far {v : Base} (h : Z.Holds v.place f) (W : Config F A) :
    Z.Spare (pull f ((W.dilate 0).shift v)) := by
  intro _ ho
  obtain ⟨_,hu,rfl⟩ := Multiset.mem_map.mp ho
  obtain ⟨_,hu',rfl⟩ := Multiset.mem_map.mp hu
  obtain ⟨o,-,rfl⟩ := Multiset.mem_map.mp hu'
  rw [Obs.dilate, Pose.dil_zero]
  have : Space.map (· + v) (0 : Point) = v.place := by
    change Base.place (0 + v) = _; rw [zero_add]
  exact ⟨rfl, show Z.Holds (Space.map (· + v) 0) (o.1.sym ∘ f) by rw [this]; exact h.post _⟩

end Config

namespace Stock.CoreImpl

variable (X : Stock F A)

/-- General form: the forward shift identity with a specified slope. -/
def Axial (v : Base) (E : ℝ) : Prop :=
  ∀ c (W : Config F A) (t : ℝ≥0),
    X.through c (W.fly (t • v)) = X.through c W + t * E

lemma Axial.ent {v E} (h : Axial X v E) : X.entropy v = E := by
  simpa [Config.fly,entropy,through_zero] using h none 0 1

lemma Axial.ready {e : Axis} {E} (h : Axial X e.val E) (hb : X.Also (-e.val)) :
    X.Ready e where
  behind := hb
  free_shift c W t ht := by rw [h.ent]; exact h c W ⟨t,ht⟩

lemma ready_axial {e : Axis} (h : X.Ready e) :
    Axial X e.val (X.entropy e.val) :=
  fun c W t => h.free_shift c W t.coe_nonneg

open Scales

lemma entropy_zero_of_also {v : Base} (h : X.Also v) : X.entropy v = 0 := by
  obtain ⟨i,h⟩ := h
  refine tendsto_nhds_unique (tendsto_through ..) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(lex_atTop i).eventually (eventually_ge_atTop 1)] with s hs
  obtain ⟨t,ht⟩ := exists_add_of_le hs
  have g := h s
  rw [ht, ← map_smul, Base.plane, Pages.place_ofBase] at g
  have eq := Config.price_segment none v 1 t (X.holds s) g
  rw [one_smul] at eq
  rw [Config.pull_singleton,Obs.pull_record,Function.id_comp,Config.plus_singleton,eq,sub_self]

lemma through_fly_zero (c : Channel F) (W : Config F A) :
    X.through c (W.fly 0) = X.through c W := by
  rw [Config.fly,Config.shift_zero]
  exact through_held _ _ (fun s => (X.holds s).up_left _)

lemma through_fly_collapse (c : Channel F) (W : Config F A) (v) :
    X.through c ((W.dilate 0).fly v) = X.through c {Obs.record v.place id} := by
  refine through_eq X c fun s => ?_
  rw [Config.fly, plus_cons, plus, plus, Obs.pull_record, Config.pull_singleton, Obs.pull_record,
    Config.plus_singleton, ← Multiset.cons_add]
  exact (Config.spare_far (Config.holds_rec _ v.place X.sym) W).price_eq _

lemma through_fly_fly (c : Channel F) (W : Config F A) (v : Base) (r t : ℝ≥0) :
    X.through c ((W.fly (t • v)).fly (r • v)) =
      X.through c (W.fly ((r+t) • v)) := by
  rw [Config.fly, Config.fly, Config.shift_cons, Obs.shift_record_base,
    ← Config.shift_add,add_comm (t • v),← add_smul]
  change X.through c (_ ::ₘ W.fly _) = _
  refine through_eq X c fun s => ?_
  rw [plus_cons,Obs.pull_record,Function.id_comp]
  apply Config.price_segment c v r t ((X.holds s).up_left _)
  rw [Config.fly,Config.pull_cons,Multiset.add_cons,Obs.pull_record]
  exact Config.holds_rec _ _ _

lemma through_slope (c : Channel F) (U V : ℝ≥0 → Config F A) (W : Config F A)
    (join : ∀ r t, Config.Join (U r) (V t) (U (r+t)))
    (base : ∀ c t, X.through c (V t) = X.through c (W.dilate t)) :
    Slope (fun r => X.through c (U r)) (X.through none W) where
  upper r t := (through_join X c (join r t)).trans_eq (by rw [base, through_dilate])
  lower := by
    obtain ⟨C,h⟩ := through_dil_lower X c W
    refine ⟨C + (X.plus (U 0) 0).lip, fun t => (h t).trans ?_⟩
    have g := (abs_le.mp (through_move X c (join 0 t).swap)).1
    rw [zero_add, base] at g
    linarith

lemma fly_slope (c : Channel F) (v : Base) (W : Config F A) :
    Slope (fun t : ℝ≥0 => X.through c (W.fly (t • v))) (X.entropy v) := by
  refine through_slope X c _ (fun t => (W.dilate 0).fly (t • v)) _ ?_ ?_
  · intro r t; rw [add_smul]; exact (Config.Join.self W).fly ..
  · intro _ _; rw [through_fly_collapse, Config.dil_singleton, Obs.dil_record_base]

/-! ## Promotion -/

lemma promote_plus (e : Axis) (W : Config F A) (s t) :
    ((X.promote e).plus W (splice X.bound s t)).shift (t X.bound • e.val) =
      X.plus (W.fly (t X.bound • e.val)) s := by
  have copy (v : Base) : Obs.shift v (Obs.record 0 X.sym) =
      (Obs.record v.place X.sym : Obs F X.Label) := by
    change Obs.shift v (Obs.record (Base.place 0) X.sym) = _
    rw [Obs.shift_record_base,zero_add]
  rw [plus, eval_promote, splice_left X.supp.dep, splice_here,
    Config.shift_add_config, Config.shift_add_config, ← Config.shift_add, neg_add_cancel,
    Config.shift_zero, Config.shift_singleton, copy, Config.fly, plus,
    Config.pull_cons,Obs.pull_record,Config.pull_shift, add_assoc,Multiset.singleton_add]
  rfl

lemma tendsto_promote (c : Channel F) (e : Axis) (U V : Config F A) :
    Tendsto (fun t : ℝ≥0 => X.through c (U.fly (t • e.val)) - X.through c (V.fly (t • e.val)))
      high (𝓝 ((X.promote e).through c U - (X.promote e).through c V)) := by
  refine tendsto_fresh X.bound (tendsto_sub ..) _ (fun t => ?_)
  refine (tendsto_sub ..).congr (fun s => ?_)
  rw [← promote_plus, ← promote_plus, price_shift, price_shift]

lemma promote_axial (e : Axis) :
    Axial (X.promote e) e.val (X.entropy e.val) := by
  intro c W r
  rw [add_comm,← sub_eq_iff_eq_add]
  refine tendsto_nhds_unique (tendsto_promote ..)
    ((((fly_slope X c e.val W).add r).mono_left high_le).congr ?_)
  intro t; rw [through_fly_fly]

lemma entropy_promote (e : Axis) : (X.promote e).entropy e.val = X.entropy e.val :=
  (promote_axial X e).ent _

lemma ready_promote (e : Axis) : (X.promote e).Ready e := by
  refine (promote_axial X e).ready _ ⟨X.bound, fun s => ?_⟩
  rw [eval_promote, ← map_smul, smul_neg, Base.plane, Pages.place_ofBase]
  apply Config.Holds.up_left
  have place (v : Base) : Space.map (· + v) (0 : Point) = v.place := by
    change Base.place (0+v) = _; rw [zero_add]
  have h := (X.holds s).shift (-(s X.bound • e.val))
  rw [place] at h
  exact h

lemma through_promote_le (e : Axis) (W : Config F A) :
    (X.promote e).through none W ≤ X.through none W := by
  have l := tendsto_promote X none e W 0
  rw [through_zero, sub_zero] at l
  refine le_of_tendsto l (.of_forall fun t => ?_)
  rw [sub_le_iff_le_add]
  change _ ≤ _ + X.entropy (t • e.val)
  rw [NNReal.smul_def, entropy_smul X t.coe_nonneg]
  simpa only [zero_add, zero_smul, through_fly_zero] using! (fly_slope X none e.val W).upper 0 t

lemma continues_promote (e : Axis) : X.Continues e (X.promote e) where
  le f d := by rw [← through_ent, ← through_ent]; exact through_promote_le ..
  steps := by
    refine .single ⟨0,id,Finsupp.single X.bound e.val, Finsupp.single X.bound (-1),
      Function.surjective_id,rfl,Coeff.supp_single (by simp) _,Coeff.supp_single (by simp) _,
      fun s => ⟨?_,?_⟩⟩
    · rw [eval_promote]
      simp
    · have : Coeff.eval (Finsupp.single X.bound e.val) s +
          (Coeff.eval (Finsupp.single X.bound (-1 : ℝ)) s) • e.val = 0 := by
        simp [NNReal.smul_def]
      rw [this]
      exact (X.promote e).holds s

/-! ## Residual after a reveal -/

private def post (e : Axis) (f : A → B) (W : Config F A) (t : ℝ≥0) : Config F A :=
  Obs.record (Base.place (t • e.val)) f ::ₘ W

private lemma post_slope (c : Channel F) (e : Axis) (f : A → B) (W : Config F A) :
    Slope (fun t => X.through c (post e f W t)) ((X.map f).entropy e.val) := by
  rw [← through_ent]
  refine through_slope X c _ (post e f (W.dilate 0)) _ ?_ ?_
  · intro r t
    simp only [post,add_smul]
    exact (Config.Join.self W).cons (Config.Join.record ..)
  · intro _ _
    rw [post, Config.dil_singleton,Obs.dil_record_base,
      ← Multiset.singleton_add, through_zero_extra]

private lemma tends_post (c : Channel F) (e : Axis) (f : A → B) (U V : Config F A) :
    Tendsto (fun t => X.through c (post e f U t) - X.through c (post e f V t))
      high (𝓝 ((X.adjoin {Obs.record e.val.place f}).through c U -
        (X.adjoin {Obs.record e.val.place f}).through c V)) := by
  simpa only [sub_sub_sub_cancel_right, Config.dil_singleton, Obs.dil_record_base,
    Multiset.singleton_add, post] using
    (tendsto_through_adjoin X {Obs.record e.val.place f} U c).sub
      (tendsto_through_adjoin X {Obs.record e.val.place f} V c)

lemma residual_axial {e : Axis} (he : X.Ready e) (f : A → B) :
    Axial (X.adjoin {Obs.record e.val.place f}) e.val
      (X.entropy e.val - (X.map f).entropy e.val) := by
  intro c W r
  rw [add_comm, ← sub_eq_iff_eq_add, mul_sub]
  refine tendsto_nhds_unique (tends_post ..)
    (((((post_slope X c e f W).sub r).mono_left high_le).const_sub _).congr' ?_)
  filter_upwards [(eventually_ge_atTop r).filter_mono high_le] with t ht
  have commute : post e f (W.fly (r • e.val)) t = (post e f W (t-r)).fly (r • e.val) := by
    simp only [post, Config.fly, Config.shift_cons, Obs.shift_record_base,
      ← add_smul, tsub_add_cancel_of_le ht]
    exact Multiset.cons_swap ..
  rw [commute, ready_axial X he]
  ring

lemma entropy_residual {e : Axis} (he : X.Ready e) (f : A → B) :
    (X.adjoin {Obs.record e.val.place f}).entropy e.val =
      X.entropy e.val - (X.map f).entropy e.val :=
  (residual_axial X he f).ent _

lemma ready_residual {e : Axis} (he : X.Ready e) (f : A → B) :
    (X.adjoin {Obs.record e.val.place f}).Ready e := by
  obtain ⟨i,h⟩ := he.behind
  refine (residual_axial X he f).ready _ ⟨i, fun s => ?_⟩
  rw [eval_adjoin]
  exact (h s).up_left _

/-! ## Full and product stocks -/

lemma eval_full [Finite A] [Nonempty A] (s) :
    (full F A).state.eval s = ({Obs.record 0 id} : Config F A) := by
  simp [full, PState.eval_singleton, DynObs.eval_record]

lemma price_bare_zero [Finite A] [Nonempty A] (c : Channel F) :
    price c ({Obs.record 0 id} : Config F A) = 0 := by
  have h : Config.Holds ({Obs.record 0 id} : Config F A) 0 id :=
    Config.holds_record (by simp)
  rw [← h.price_record, price_wire, dist_self, zero_mul]

lemma entropy_full [Finite A] [Nonempty A] (d : Base) :
    (full F A).entropy d = ‖d‖ * Real.log (Nat.card A) := by
  refine tendsto_nhds_unique (tendsto_through ..)
    (tendsto_const_nhds.congr (fun s => ?_))
  rw [eval_full, show (full F A).sym = id from rfl, Config.pull_id, Config.plus_singleton,
    price_wire, price_bare_zero, sub_zero]

  have : dist d.place 0 = ‖d‖ := by
    change dist (Space.ofBase _ d) (Space.ofBase _ 0) = _
    rw [Space.isometry_ofBase.dist_eq, dist_zero_right]
  rw [this]
  rfl

section
variable (Y : Stock F B)

lemma eval_prod (s) : (X.prod Y).state.eval s =
    (X.state.eval s).pull Prod.fst + (Y.state.eval s).pull Prod.snd := by
  simp [prod,PState.eval_pull]

lemma through_prod (c : Channel F) (U : Config F A) (V : Config F B) :
    (X.prod Y).through c (U.pull Prod.fst + V.pull Prod.snd) =
      X.through c U + Y.through c V := by
  refine tendsto_nhds_unique (tendsto_through ..)
    (((tendsto_through ..).add (tendsto_through ..)).congr ?_)
  intro s
  rw [eval_prod, price_prod, Config.pull_add_config, add_add_add_comm,
    Config.pull_pull, Config.pull_pull,
    show Prod.fst ∘ (X.prod Y).sym = X.sym ∘ Prod.fst from rfl,
    show Prod.snd ∘ (X.prod Y).sym = Y.sym ∘ Prod.snd from rfl,
    ← Config.pull_pull, ← Config.pull_pull, ← Config.pull_add_config,
    ← Config.pull_add_config, price_prod]
  ring

lemma continues_prod_left (e : Axis) :
    X.Continues e ((X.prod Y).map Prod.fst) where
  le f d := by
    rw [← through_ent,← through_ent, through_map]
    apply le_of_eq
    simpa only [Config.pull_zero,add_zero,through_zero] using!
      through_prod X Y none {Obs.record d.place f} 0
  steps := .single (step_zero X (p := Prod.fst) (fun l => ⟨(l,Classical.ofNonempty),rfl⟩) rfl (fun s => by
    change _ ≤ (X.prod Y).state.eval s
    rw [eval_prod]
    exact Multiset.le_add_right ..))

lemma continues_prod_right (e : Axis) :
    Y.Continues e ((X.prod Y).map Prod.snd) where
  le f d := by
    rw [← through_ent,← through_ent, through_map]
    apply le_of_eq
    simpa only [Config.pull_zero,zero_add,through_zero] using!
      through_prod X Y none 0 {Obs.record d.place f}
  steps := .single (step_zero Y (p := Prod.snd) (fun l => ⟨(Classical.ofNonempty,l),rfl⟩) rfl (fun s => by
    change _ ≤ (X.prod Y).state.eval s
    rw [eval_prod]
    exact Multiset.le_add_left ..))

lemma entropy_prod (d : Base) :
    (X.prod Y).entropy d = X.entropy d + Y.entropy d := by
  unfold entropy
  rw [← through_prod]
  refine through_eq _ _ fun s => ?_
  simp only [plus, Config.pull_singleton, Obs.pull_record, Config.pull_add_config,
    Function.id_comp]
  apply Config.price_exchange
  · rw [Config.spare_rec]
    intro l l' h
    exact Prod.ext
      (Config.holds_record (f := Prod.fst ∘ (X.prod Y).sym) (by simp) l l' h)
      (Config.holds_record (f := Prod.snd ∘ (X.prod Y).sym) (by simp) l l' h)
  · rw [Config.spare_add, Config.spare_rec, Config.spare_rec,
      Config.plus_singleton]
    exact ⟨(Config.holds_rec _ _ _).post _, (Config.holds_rec _ _ _).post _⟩

end

section
variable [Fintype I] {D : I → Type} (Y : ∀ i, Stock F (D i))

lemma eval_pi (s) : (pi Y).state.eval s =
    ∑ i, ((Y i).state.eval s).pull (fun l : ∀ i, (Y i).Label => l i) := by
  simp [pi,PState.eval_sum,PState.eval_pull]

lemma through_pi (c : Channel F) (W : ∀ i, Config F (D i)) :
    (pi Y).through c (∑ i, (W i).pull (fun z : ∀ i, D i => z i)) =
      ∑ i, (Y i).through c (W i) := by
  refine tendsto_nhds_unique (tendsto_through ..)
    ((tendsto_finsetSum _ (fun i _ => tendsto_through (Y i) c (W i))).congr ?_)
  intro s
  have re (i) :
      Config.pull (pi Y).sym ((W i).pull (fun z => z i)) =
        ((W i).pull (Y i).sym).pull (fun l : ∀ i, (Y i).Label => l i) := by
    rw [Config.pull_pull,Config.pull_pull]
    rfl
  simp only [eval_pi,Config.pull_sum,re,← Finset.sum_add_distrib,
    ← Config.pull_add_config,Finset.sum_sub_distrib]
  rw [price_pi,price_pi]

lemma through_pi_one (c : Channel F) (i) (U : Config F (D i)) :
    (pi Y).through c (U.pull (fun z : ∀ i, D i => z i)) =
      (Y i).through c U := by
  classical
  have h := through_pi Y c (Pi.single i U)
  rw [Fintype.sum_eq_single i, Fintype.sum_eq_single i, Pi.single_eq_same] at h
  · exact h
  · intro; simp +contextual [through_zero]
  · intro; simp +contextual

lemma continues_pi (i) (e : Axis) :
    (Y i).Continues e ((pi Y).map fun z => z i) where
  le f d := by
    rw [← through_ent,← through_ent, through_map, through_pi_one]
  steps := by
    classical
    refine .single (step_zero (Y i) (p := fun l => l i) ?_ rfl ?_)
    · let l : ∀ i, (Y i).Label := Classical.ofNonempty
      exact fun x => ⟨Function.update l i x, Function.update_self ..⟩
    intro s
    change _ ≤ (pi Y).state.eval s
    rw [eval_pi]
    exact Finset.single_le_sum (f := fun i =>
      ((Y i).state.eval s).pull (fun l : ∀ i, (Y i).Label => l i))
      (fun _ _ => Multiset.zero_le _) (Finset.mem_univ i)

lemma entropy_pi (d : Base) :
    (pi Y).entropy d = ∑ i, (Y i).entropy d := by
  unfold entropy
  rw [← through_pi]
  refine through_eq _ _ fun s => ?_
  simp only [plus, Config.pull_singleton, Obs.pull_record, Config.pull_sum,
    Function.id_comp]
  apply Config.price_exchange
  · rw [Config.spare_rec]
    intro l l' h
    refine funext fun i =>
      Config.holds_record (f := (fun z : ∀ i, D i => z i) ∘ (pi Y).sym) ?_ l l' h
    rw [Multiset.mem_add]
    exact Or.inr (Multiset.mem_sum.mpr ⟨i,Finset.mem_univ _,Multiset.mem_singleton_self _⟩)
  · simp only [Config.spare_sum,Config.spare_rec,Config.plus_singleton]
    exact fun _ _ => (Config.holds_rec _ _ _).post _
end

end Stock.CoreImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
