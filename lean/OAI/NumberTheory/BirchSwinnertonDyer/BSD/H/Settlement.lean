module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Cut

/-!
# Settlement at a cut

Compute arithmetic potential expenditure through a cut. Old observation
charges are fixed, as old sizes use early scales only. Late additions have
tariffs computable solely from through-costs (`pay`). Hence if comparing
batches where the through-costs differ by only a linear truck motion,
or not at all, potential expenditure agrees.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' A B C I : Type}

open Scales Set

lemma Config.Holds.change_ink {o : Obs F Λ} {W : Config F Λ}
    {x} {f : Λ → A} (h : Config.Holds (o ::ₘ W) x f) (z : Sensor F o.1.A) :
    Config.Holds (o.change (.ink z) ::ₘ W) x f := by
  intro l l' g
  refine h _ _ (fun o' ho recd e => ?_)
  rcases Multiset.mem_cons.mp ho with rfl|m
  · exact g (o'.change (.ink z)) (Multiset.mem_cons_self ..) trivial e
  · exact g _ (Multiset.mem_cons.mpr (.inr m)) recd e

namespace PState
variable {b : ℕ} {S T R : PState F Λ} {f : Λ → A} {o : DynObs F Λ}

lemma Cut.change_ink (h : Cut (o ::ₘ S) b f) (z : Sensor F o.1.A) :
    Cut (o.change (.ink z) ::ₘ S) b f where
  front := by
    intro _ ho
    rcases Multiset.mem_cons.mp ho with rfl|m
    · exact h.front o (by simp)
    · exact h.front _ (by simp [m])
  holds s := by
    have g := h.holds s
    rw [face_cons,eval_cons] at *
    exact g.change_ink z

lemma Later.change (h : Later (o ::ₘ R) b f) (k) :
    Later (o.change k ::ₘ R) b f := by
  rw [← Multiset.singleton_add] at h ⊢
  constructor
  · simpa [DynObs.change,-Multiset.singleton_add] using h.supp
  · simpa [DynObs.change,-Multiset.singleton_add] using h.access

variable [Finite Λ] [Nonempty Λ]

lemma Cut.old_tariff (h : Cut (o ::ₘ S) b f) (r : R.Later b f)
    (sz : o.2.size ≠ 0) (z : Sensor F o.1.A) :
    o.tariff (S+R) (.ink z) =
      (o.face b).tariff (S.face b) (.ink z) := by
  refine tendsto_nhds_unique (o.tends_diff _ _) ?_
  refine (lex_splice b).combine (.of_forall fun t => ?_) tendsto_const_nhds
  have early := h.front o (by simp)
  have wt : (o.face b).2.size = o.2.size := early.face
  let n := o.change (.ink z)
  let p (m : DynObs F Λ) (s : Scales) := price none ((face (m ::ₘ S) b).eval s)
  let q (m : DynObs F Λ) (s : Scales) :=
    price none (shop (m ::ₘ S) b t (R.eval t) s)
  have price_eq (m) (s) :
      price none (eval (m ::ₘ (S+R)) (splice b s t)) = q m s := by
    rw [← Multiset.cons_add,r.splice]
  have last :
      Tendsto (fun s => (q n s - p n s - (q o s - p o s)) / o.2.size.eval s) stream (𝓝 0) :=

    (((h.change_ink z).tends t none (r.access.eval t)).sub
      (h.tends t none (r.access.eval t))).div_atTop
        (NNReal.tendsto_coe_atTop.mpr (o.2.size.tendsto_eval sz))
  have old : Tendsto (fun s => (p n s - p o s) / o.2.size.eval s) stream
      (𝓝 ((o.face b).tariff (S.face b) (.ink z))) := by
    rw [← wt]
    simp only [p,face_cons]
    exact (o.face b).tends_diff (S.face b) (.ink z)
  rw [← add_zero ((o.face b).tariff _ _)]
  refine (old.add last).congr (fun s => ?_)
  rw [DynObs.diff,price_eq,price_eq,splice_left early.dep]
  change _ = (q n s - q o s) / o.2.size.eval s
  ring

lemma Cut.old_charge (h : Cut (o ::ₘ S) b f) (r : R.Later b f) :
    o.charge (S+R) = (o.face b).charge (S.face b) := by
  have wt : (o.face b).2.size = o.2.size := (h.front o (by simp)).face
  rw [DynObs.charge,DynObs.charge,wt]
  split
  · rfl
  · exact Scheme.charge_congr _ (h.old_tariff r ‹_›)

/-- Charges of additions R relative to stratum S. -/
def extra (S R : PState F Λ) :=
  markSum R fun o W => o.charge (S+W)

lemma Cut.charge (h : S.Cut b f) (r : R.Later b f) :
    charge (S+R) = (S.face b).charge + S.extra R := by
  rw [PState.charge,PState.charge,face,markSum_add,markSum_map]
  refine congrArg (· + _) (markSum_congr S ?_)
  rintro o U rfl
  exact h.old_charge r

lemma Cut.potential_le (h : S.Cut b f) (r : R.Later b f) (s : Finset (FPlace F)) :
    potential (S+R) ≤ (S.face b).potential + S.extra R -
      ∑ v ∈ s, wf v * (gap (S+R) (.full v) - (S.face b).gap (.full v)) := by
  let g v := wf v * gap (S+R) (.full v) - wf v * (S.face b).gap (.full v)
  have le : ∑ v ∈ s, g v ≤ ∑' v, g v :=
    ((summable_gap _).sub (summable_gap _)).sum_le_tsum s fun _ _ =>
      sub_nonneg.mpr (mul_le_mul_of_nonneg_left (h.gap_le r _) (wf_pos _).le)
  simp only [g, (summable_gap _).tsum_sub (summable_gap _)] at le
  simp only [potential, h.charge r, mul_sub]
  linarith

lemma Cut.new_tariff (h : S.Cut b f) (r : Later (o ::ₘ R) b f) (k) :
    Tendsto (fun t =>
      (S.pay b t none (eval (o.change k ::ₘ R) t) - S.pay b t none (eval (o ::ₘ R) t)) /
      o.2.size.eval t)
      stream (𝓝 (o.tariff (S+R) k)) := by
  refine (lex_splice b).outer (o.tends_diff _ k) (.of_forall fun t => ?_)
  refine ((h.tends_sub t none ((r.change k).access.eval t)
    (r.access.eval t)).div_const _).congr fun s => ?_
  have late := (r.supp o (by simp)).2
  rw [DynObs.diff, ← Multiset.add_cons,← Multiset.add_cons,
    (r.change k).splice,r.splice,splice_right late.dep]

/-- Settlement. If base potentials (here also charges and gaps)
match and pricing through the cut for all accessible additions is
the same up to a term depending only on the late scales, then the
final potentials match. -/
lemma Cut.settle (h : S.Cut b f) (h' : T.Cut b f) (r : R.Later b f)
    (charge : (S.face b).charge = (T.face b).charge)
    (gap : (S.face b).gap = (T.face b).gap)
    (d : Scales → ℝ)
    (same : ∀ t c (W : Config F Λ), W.Access f →
      S.pay b t c W = T.pay b t c W + d t) :
    potential (S+R) = potential (T+R) := by
  have gaps : PState.gap (S+R) = PState.gap (T+R) := by
    funext u
    refine tendsto_nhds_unique ((h.gap_limit r u).congr ?_) (h'.gap_limit r u)
    intro t
    rw [gap,same _ _ _ (r.access.eval _),same _ _ _ (r.access.eval _),add_sub_add_right_eq_sub]
  have extras : S.extra R = T.extra R := by
    refine markSum_congr R ?_
    rintro o W rfl
    have tau : o.tariff (S+W) = o.tariff (T+W) := by
      funext k
      refine tendsto_nhds_unique ((h.new_tariff r k).congr ?_) (h'.new_tariff r k)
      intro t
      rw [same _ _ _ ((r.change k).access.eval _),same _ _ _ (r.access.eval _),
        add_sub_add_right_eq_sub]
    rw [DynObs.charge,DynObs.charge,tau]
  rw [potential,potential,gaps,h.charge r,h'.charge r,charge,extras]

omit [Finite Λ] [Nonempty Λ] in
/-- No sizes: charge-free addition. -/
def Free (R : PState F Λ) : Prop :=
  ∀ o ∈ R, o.2.size = 0

omit [Finite Λ] [Nonempty Λ] in
@[simp] lemma free_record (u : Coeff Base) (f : Λ → A) :
    Free (F := F) {DynObs.record u f} := by
  simp [Free,DynObs.record,-Prod.forall]

omit [Finite Λ] [Nonempty Λ] in
@[simp] lemma free_add : Free (S+R) ↔ S.Free ∧ R.Free := by
  simp [Free,or_imp,forall_and]

omit [Nonempty Λ] in
lemma Free.extra (g : R.Free) (S : PState F Λ) : S.extra R = 0 := by
  classical
  rw [PState.extra,markSum_eq]
  exact Multiset.sum_eq_zero (by
    intro _ m
    obtain ⟨o,ho,rfl⟩ := Multiset.mem_map.mp m
    rw [DynObs.charge,_root_.ite_eq_left (g _ ho)])

omit [Nonempty Λ] in
lemma Free.charge (g : R.Free) : R.charge = 0 := by
  simpa only [PState.charge,PState.extra, zero_add] using g.extra 0

lemma Free.potential (g : R.Free) : R.potential = 0 :=
  (R.potential_le.trans_eq g.charge).antisymm R.potential_nonneg

lemma Cut.le (h : S.Cut b f) (r : R.Later b f) (g : R.Free) :
    potential (S+R) ≤ (S.face b).potential := by
  simpa [g.extra] using h.potential_le r ∅

end PState

/-! ## Settlement for single fresh ray (`adjoin`) -/

namespace Stock
variable (X : Stock F A)

def shoot (o : Obs F A) : DynObs F X.Label :=
  (o.ray X.bound).pull X.sym

def plant (W : Config F A) : PState F X.Label :=
  (PState.ray X.bound W).pull X.sym

lemma plant_map (W : Config F A) : X.plant W = W.map X.shoot := by
  rw [plant,PState.pull_def,PState.ray_def,Multiset.map_map]
  rfl

lemma plant_eval (W : Config F A) (t) :
    (X.plant W).eval t = (W.dilate (t X.bound)).pull X.sym := by
  rw [plant,PState.eval_pull,PState.eval_ray]

lemma plant_cons (o : Obs F A) (W : Config F A) :
    X.plant (o ::ₘ W) = X.shoot o ::ₘ X.plant W := by simp [plant_map]

lemma plant_later (W : Config F A) : (X.plant W).Later X.bound X.sym :=
  ⟨(PState.supp_ray _ W le_rfl).pull _, PState.access_pull _ _⟩

lemma shoot_size (o : Obs F A) : (X.shoot o).2.size = Finsupp.single X.bound o.2.size := rfl

lemma shoot_change (o : Obs F A) (k) :
    (X.shoot o).change k = X.shoot (o.change k) := rfl

lemma shoot_tariff (o : Obs F A) (W : Config F A) :
    (X.shoot o).tariff (X.state + X.plant W) = X.tariff o W := by
  have r := X.plant_later (o ::ₘ W)
  rw [plant_cons] at r
  funext k
  refine tendsto_nhds_unique (X.state_cut.new_tariff r k) ?_
  refine tendsto_const_nhds.congr' ?_

  filter_upwards [(lex_atTop X.bound).eventually (eventually_gt_atTop 0)] with t ht
  simp only [tariff,shoot_change, ← plant_cons,plant_eval,pay,CoreImpl.through_dilate,
    shoot_size,Coeff.eval_single,smul_eq_mul,NNReal.coe_mul, ← mul_sub]
  exact (mul_div_mul_left _ _ (NNReal.coe_pos.mpr ht).ne').symm

lemma plant_extra (W : Config F A) : X.state.extra (X.plant W) = X.bill W := by
  rw [PState.extra,plant_map,markSum_map]
  refine markSum_congr W (fun o U _ => ?_)
  rw [← plant_map,DynObs.charge,shoot_tariff,shoot_size]
  simp only [Finsupp.single_eq_zero]
  rfl

lemma potential_adjoin (W : Config F A) (s : Finset (FPlace F)) :
    (X.adjoin W).state.potential ≤ X.state.potential + X.bill W -
      ∑ v ∈ s, wf v * ((X.adjoin W).state.gap (.full v) - X.state.gap (.full v)) := by
  have h := X.state_cut.potential_le (X.plant_later W) s
  rw [X.supp.face, plant_extra] at h
  exact h

end Stock
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
