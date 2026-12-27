module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Fork
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Flow

/-!
# Motion response at fork

`M s a b` is the fork evaluation, in y coordinates, with independent
movement of Y (by a) and Z (by b times the axis).
We show global price responds asymptotically with an additive rate.
The two forward rates sum to the old entropy, and in the reveal case
the Z rate is the entropy of the signal.

Moving a port forward has asymptotically the same cost as copying it,
by straightness. Also copying the signal from either port in its angular
direction is asymptotically free.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I : Type}

open Set Scales

namespace Stock
variable {X : Stock F A} {e : Axis} {f : A → B} {v : Base}

namespace Fork
variable (p : Fork X e f v)


/-! ## Response through X -/

def ends (_p : Fork X e f v) (x : Base × ℝ) : Config F A :=
  .record x.1.place id ::ₘ {Obs.record (Base.place (x.2 • e.val)) f}

def ask (x : Base × ℝ) : ℝ :=
  X.through none (p.ends x)

lemma ask_add (x y) : p.ask (x+y) ≤ p.ask x + p.ask y := by
  apply CoreImpl.through_join
  simp only [ends,Prod.snd_add,add_smul]
  exact .cons (.singleton (Config.Join.record ..)) (Config.Join.record ..)

lemma ask_smul (c : ℝ≥0) (x) : p.ask (c • x) = c * p.ask x := by
  unfold ask
  rw [← X.through_dilate]
  simp [ends,Obs.dil_record_base,NNReal.smul_def,mul_smul]

lemma ask_diag : p.ask (e.val,1) = X.entropy e.val := by
  simp only [ask,ends,one_smul,entropy]
  rw [← Multiset.cons_zero, Multiset.cons_swap]
  exact CoreImpl.through_held X none fun s =>
    Config.Holds.post (Config.holds_record (by simp [plus])) _

lemma ask_ready (h : X.Ready e) (r t : ℝ≥0) :
    p.ask ((r:ℝ) • (e.val,(1:ℝ)) + (t:ℝ) • ((0:Base),(1:ℝ))) =
      r * X.entropy e.val + t * (X.map f).entropy e.val := by
  rw [add_comm (_ * _), ← (X.map f).entropy_smul t.coe_nonneg, ← through_record,
    ← h.free_shift _ _ r.coe_nonneg]
  simp only [ask,ends,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,mul_one,smul_zero,add_zero,Config.shift_singleton,Obs.shift_record_base,
    add_smul]
  rw [add_comm ((r:ℝ) • e.val)]

def rate : Base × ℝ →+ ℝ :=
  (p.joint.motion p.surj _ p.ask_add p.ask_smul).choose

lemma tends_ask (x) : Tendsto (fun s => p.ask (p.joint.eval s + x) - p.ask (p.joint.eval s))
    stream (𝓝 (p.rate x)) :=
  (p.joint.motion p.surj _ p.ask_add p.ask_smul).choose_spec.1 x

lemma rate_first (b) (h : AddFirst (p.ask ∘ p.joint.eval) b) (i) (hi : i < b) :
    p.rate (p.joint i) = p.ask (p.joint i) :=
  (p.joint.motion p.surj _ p.ask_add p.ask_smul).choose_spec.2 b h i hi

lemma rate_sum : p.rate (e.val,0) + p.rate (0,1) = X.entropy e.val := by
  have eq (s) (hs : First (X.bound+1) s) :
      (p.ask ∘ p.joint.eval) s = s X.bound * X.entropy e.val := by
    rw [Function.comp_apply,p.low.eval_two (hs.mono (by omega)),p.here,
      hs _ le_rfl,NNReal.coe_zero,zero_smul,add_zero,← p.ask_diag]
    exact p.ask_smul ..
  rw [← map_add, Prod.mk_add_mk,add_zero,zero_add, ← p.ask_diag, ← p.here]
  apply p.rate_first (X.bound+1) _ _ (Nat.lt_succ_self _)
  intro s t hs ht
  rw [eq _ (hs.add ht),eq _ hs,eq _ ht]
  simp [add_mul]

lemma rate_ready (h : X.Ready e) (hv : v = e.val) :
    p.rate (0,1) = (X.map f).entropy e.val := by
  have eq (s) (hs : First (X.bound+2) s) :
      (p.ask ∘ p.joint.eval) s =
        s X.bound * X.entropy e.val + s (X.bound+1) * (X.map f).entropy e.val := by
    rw [Function.comp_apply,p.low.eval_two hs,p.here,p.next]
    subst v
    rw [sub_self,p.ask_ready h]
  have ha : AddFirst (p.ask ∘ p.joint.eval) (X.bound+2) := by
    intro s t hs ht
    rw [eq _ (hs.add ht),eq _ hs,eq _ ht]
    simp
    ring
  subst v
  have g := p.rate_first _ ha _ (Nat.lt_succ_self _)
  rw [p.next,sub_self] at g
  exact g.trans (by simpa using p.ask_ready h 0 1)

/-! ## The static evaluation -/

def bare (s : Scales) (a : Base) (b : ℝ) : Config F X.Label :=
  .record a.place X.sym ::ₘ
  .record (Base.place (p.delta.eval s + b • e.val)) (f ∘ X.sym) ::ₘ
  (X.state.eval s).shift (-p.y.eval s)

def M (s : Scales) (a : Base) (b : ℝ) : Config F X.Label :=
  .record (p.side.eval s).place X.sym ::ₘ p.bare s a b

lemma M_dep (a b) : DependsOn (fun s => p.M s a b) (Iio p.bound) := by
  intro s t h
  change p.M s a b = p.M t a b
  rw [M,bare,p.high_side.dep h,p.high_y.dep h,p.high_delta.dep h,
    (X.supp.mono (Iio_subset_Iio p.after.le)).dep h]
  rfl

lemma M_join (s t a b c d) :
    Config.Join (p.M s a b) (p.M t c d) (p.M (s+t) (a+c) (b+d)) := by
  simp only [M,bare,Coeff.eval_plus, neg_add, add_smul]
  rw [add_add_add_comm (p.delta.eval s) (p.delta.eval t)]
  exact .cons (.cons (.cons ((X.state.join ..).shift ..) (Config.Join.record ..))
    (Config.Join.record ..)) (Config.Join.record ..)

lemma M_old (s a b) : (X.state.eval s).shift (-p.y.eval s) ≤ p.M s a b := by
  unfold M bare
  exact (Multiset.le_cons_self ..).trans ((Multiset.le_cons_self ..).trans (Multiset.le_cons_self ..))

lemma bare_old (s a b) : (p.bare s a b).Holds (Base.place (-p.y.eval s)) X.sym := by
  have h : ((X.state.eval s).shift (-p.y.eval s)).Holds
      (Base.place (0 + -p.y.eval s)) X.sym := (X.holds s).shift _
  rw [zero_add] at h
  exact h.mono ((Multiset.le_cons_self ..).trans (Multiset.le_cons_self ..))

lemma holds_old (s a b) : (p.M s a b).Holds (Base.place (-p.y.eval s)) X.sym :=
  (p.bare_old s a b).mono (Multiset.le_cons_self ..)

lemma holds_side (s a b) : (p.M s a b).Holds (p.side.eval s).place X.sym :=
  Config.holds_rec _ _ _

lemma holds_y (s a b) : (p.M s a b).Holds a.place X.sym :=
  Config.holds_record (by simp [M,bare])

lemma holds_z (s a b) :
    (p.M s a b).Holds (Base.place (p.delta.eval s + b • e.val)) (f ∘ X.sym) :=
  Config.holds_record (by simp [M,bare])

lemma holds_z_zero (s a) :
    (p.M s a 0).Holds (p.delta.eval s).place (f ∘ X.sym) := by simpa using p.holds_z s a 0

lemma side_zero (a b) :
    Tendsto (fun s => price none (p.M s a b) - price none (p.bare s a b)) stream (𝓝 0) := by
  exact Straight.price none (fun s => p.bare s a b) X.sym
    (fun s => -p.y.eval s) (fun _ => a) _ (fun s => p.bare_old s a b) (fun _ => Config.holds_rec _ _ _)
    (axis_ne e) (by simpa using p.along_side) (p.after_side a)

lemma bare_splice (s t a b) :
    p.bare (splice X.bound s t) a b =
      (X.plus (p.ends (p.joint.eval t + (a,b))) s).shift (-p.y.eval t) := by
  simp only [bare,ends,splice_left X.supp.dep,splice_right p.low_delta.dep,
    splice_right p.low_y.dep, Prod.fst_add, Prod.snd_add,plus,Config.pull_cons,
    Config.pull_singleton,Obs.pull_record, Function.id_comp, Multiset.add_cons,
    Config.plus_singleton, Config.shift_cons, Obs.shift_record_base, add_smul]
  rw [← p.eval_y,← p.eval_l, ← p.eval_z, p.eval_delta,
    show p.y.eval t + a + -p.y.eval t = a by abel,
    show p.z.eval t + b • e.val + -p.y.eval t = _ - p.y.eval t + b • e.val by abel]

lemma rate_bare (a b) :
    Tendsto (fun s => price none (p.bare s a b) - price none (p.bare s 0 0)) stream
      (𝓝 (p.rate (a,b))) := by
  refine (lex_splice X.bound).combine (.of_forall fun t => ?_) (p.tends_ask (a,b))
  simp only [bare_splice,price_shift, Prod.mk_zero_zero, add_zero]
  exact CoreImpl.tendsto_sub ..

lemma rate_M (a b) :
    Tendsto (fun s => price none (p.M s a b) - price none (p.M s 0 0)) stream
      (𝓝 (p.rate (a,b))) := by
  have h := ((p.side_zero a b).add (p.rate_bare a b)).sub (p.side_zero 0 0)
  rw [zero_add,sub_zero] at h
  exact h.congr fun s => by ring

lemma rate_drop (a b m) :
    Tendsto (fun s => price none (p.M (drop m s) a b) - price none (p.M (drop m s) 0 0))
      stream (𝓝 (p.rate (a,b))) :=
  (Short.tendsto_drop
    (Short.map₂ ⟨_,p.M_dep a b⟩ ⟨_,p.M_dep 0 0⟩ (fun w w' => price none w - price none w')) m).mpr
    (p.rate_M a b)

/-! ## Copying the ports -/

lemma pass_y (s) :
    Obs.record e.val.place X.sym ::ₘ p.M s 0 0 =
      Obs.record (Base.place 0) X.sym ::ₘ p.M s e.val 0 := by
  unfold M bare
  rw [Multiset.cons_swap,Multiset.cons_swap (Obs.record (Base.place 0) _)
    (Obs.record (p.side.eval s).place _),Multiset.cons_swap (Obs.record e.val.place _)]

lemma pass_z (s a) :
    Obs.record (Base.place (p.delta.eval s + e.val)) (f ∘ X.sym) ::ₘ p.M s a 0 =
      Obs.record (p.delta.eval s).place (f ∘ X.sym) ::ₘ p.M s a 1 := by
  simp only [M,bare,zero_smul,one_smul,add_zero]
  simp only [← Multiset.singleton_add]
  ac_rfl

lemma copy_y :
    Tendsto (fun s => price none (.record e.val.place X.sym ::ₘ p.M s 0 0) -
        price none (p.M s 0 0)) stream (𝓝 (p.rate (e.val,0))) := by
  have t := Straight.price none (fun s => p.M s e.val 0) X.sym _ _ (fun _ => 0)
    (fun s => p.holds_old s e.val 0) (fun s => p.holds_y s e.val 0) (axis_ne e)
    (by simpa using p.along_y) (by simpa using Straight.self e.val)

  simpa only [pass_y,sub_add_sub_cancel,zero_add] using t.add (p.rate_M e.val 0)

lemma copy_z :
    Tendsto (fun s => price none
        (.record (Base.place (p.delta.eval s + e.val)) (f ∘ X.sym) ::ₘ p.M s 0 0) -
        price none (p.M s 0 0)) stream (𝓝 (p.rate (0,1))) := by
  have t := Straight.price none (fun s => p.M s 0 1) (f ∘ X.sym) _ _ p.delta.eval
    (fun s => (p.holds_old s 0 1).post f) (fun s => p.holds_z s 0 1) (axis_ne e)
    (by simpa [p.eval_delta] using p.along_z) (by simpa using Straight.self e.val)
  simpa only [pass_z,sub_add_sub_cancel,zero_add] using t.add (p.rate_M 0 1)

lemma free_y (hv : v ≠ 0) :
    Tendsto (fun s => price none (.record v.place (f ∘ X.sym) ::ₘ p.M s 0 0) -
        price none (p.M s 0 0)) stream (𝓝 0) :=
  Straight.price none _ _ _ _ _ (fun s => (p.holds_y s 0 0).post f)
    (fun s => p.holds_z_zero s 0) hv (by simpa using Straight.self v) (p.along_gap hv)

lemma free_z (hv : v ≠ 0) :
    Tendsto (fun s => price none
        (.record (Base.place (p.delta.eval s + -v)) (f ∘ X.sym) ::ₘ p.M s 0 0) -
        price none (p.M s 0 0)) stream (𝓝 0) :=
  Straight.price none _ _ _ _ _ (fun s => (p.holds_y s 0 0).post f)
    (fun s => p.holds_z_zero s 0) hv (by simpa [sub_eq_add_neg] using p.along_gap hv) (by simpa using Straight.self v)

end Fork
end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
