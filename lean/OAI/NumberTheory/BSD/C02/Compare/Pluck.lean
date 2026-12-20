module

public import OAI.NumberTheory.BSD.C02.Compare.WispPrice
public import OAI.NumberTheory.BSD.C02.Compare.Comb
import OAI.NumberTheory.BSD.C02.Spray.Weather
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft

/-!
# Finite lane calculations

Convexity in moving sites and scores.
Prices of column matrices against origin.
Contraction with tests and its bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rehearsal
open HeckeWeil.T Transcendence.Tensor
open scoped Classical SprayWeather

section Straight

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def Straight (f : ℝ → E) : Prop :=
  ∀ ⦃x y a b : ℝ⦄, 0 < x → 0 < y → 0 ≤ a → 0 ≤ b → a+b=1 →
    f (a*x + b*y) = a • f x + b • f y

theorem Straight.const (z : E) : Straight (fun _ => z) :=
  fun _ _ _ _ _ _ _ _ h => by dsimp only; rw [← add_smul, h, one_smul]

theorem Straight.linear (z : E) : Straight (fun d => d • z) :=
  fun _ _ _ _ _ _ _ _ _ => by dsimp only; rw [add_smul, mul_smul, mul_smul]

variable {f g : ℝ → E}

theorem Straight.add (h : Straight f) (k : Straight g) :
    Straight (fun d => f d + g d) :=
  fun _ _ _ _ x y a b e => by dsimp only; rw [h x y a b e, k x y a b e, smul_add, smul_add, add_add_add_comm]

theorem Straight.sub (h : Straight f) (k : Straight g) :
    Straight (fun d => f d - g d) := by
  intro _ _ _ _ x y a b e
  dsimp only
  rw [h x y a b e, k x y a b e, smul_sub, smul_sub]
  abel

theorem Straight.congr (h : Straight f) (e : Set.EqOn f g (Set.Ioi 0)) : Straight g :=
  fun _ _ _ _ x y a b k => by
    refine (e ((convex_Ioi (0:ℝ)) x y a b k)).symm.trans ?_
    rw [← e x, ← e y]
    exact h x y a b k

theorem Straight.sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → E}
    (h : ∀ i, Straight (f i)) :
    Straight (fun d => ∑ i ∈ s, f i d) := by
  intro _ _ _ _ x y a b e
  dsimp only
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => h i x y a b e

theorem Straight.concave {f : ℝ → ℝ} (h : Straight f) : ConcaveOn ℝ (Set.Ioi 0) f :=
  ⟨convex_Ioi _, by intro _ x _ y _ _ a b e; exact (h x y a b e).ge⟩

end Straight

namespace Wisp

section Deform

variable {α β : Type}

abbrev Track := {f : ℝ → Arena2 // Straight f}

def here (d : ℝ) (p : Track) : Arena2 := p.1 d

/-- Affine score and placement dependence for positive parameters. -/
def Deform (x : ℝ → Wisp α) : Prop :=
  ∃ (A : Slot) (L : Layout Track A) (v : A → α) (w : ℝ → A → ℝ)
    (hw : ∀ d, L.IsScore (w d)),
    (∀ i, Straight (fun d => w d i)) ∧
    ∀ d, x d = mk ((Silk.mk A L (w d) (hw d) v).send (here d))

theorem Deform.const (x : Wisp α) : Deform (fun _ => x) := by
  cases x; rename_i x
  let f (p : Arena2) : Track := ⟨_, Straight.const p⟩
  refine ⟨_, x.loc.map f, x.val, fun _ => x.w, fun _ => x.isScore.map f,
    fun _ => .const _, fun d => ?_⟩
  show mk x = mk ((x.send f).send (here d))
  rw [Silk.send_send]
  exact congrArg mk x.send_id.symm

theorem Deform.dilate (x : Wisp α) : Deform (fun d => x.dilate d) := by
  cases x; rename_i x
  let f (p : Arena2) : Track := ⟨_, Straight.linear p⟩
  refine ⟨_, x.loc.map f, x.val, fun d i => d * x.w i,
    fun d => (x.isScore.map f).const_mul d,
    fun i => Straight.linear (x.w i), fun d => ?_⟩
  show (mk x).dilate d = mk (((x.send f).scale d).send (here d))
  rw [dilate_mk, Silk.send_scale, Silk.send_send]
  rfl

theorem Deform.map {x : ℝ → Wisp α} (h : Deform x) (f : α → β) :
    Deform (fun d => (x d).map f) := by
  obtain ⟨A,L,v,w,hw,s,e⟩ := h
  refine ⟨A,L,f ∘ v,w,hw,s, fun d => ?_⟩
  dsimp only
  rw [e, map_mk]; rfl

theorem Deform.bonus {x : ℝ → Wisp α} (h : Deform x) {c} (hc : Straight c) :
    Deform (fun d => (x d).bonus (c d)) := by
  obtain ⟨A,L,v,w,hw,s,e⟩ := h
  refine ⟨A,L,v,fun d i => w d i + c d, fun d => (hw d).add (.const _ _),
    fun i => (s i).add hc, fun d => ?_⟩
  dsimp only
  rw [e, bonus_mk]

theorem Deform.mul [Mul α] {x y : ℝ → Wisp α} (h : Deform x) (k : Deform y) :
    Deform (fun d => x d * y d) := by
  obtain ⟨A,L,v,w,hw,s,e⟩ := h
  obtain ⟨B,M,u,w',hw',s',e'⟩ := k
  refine ⟨A*B,L.prod M, fun i => v i.1 * u i.2, fun d i => w d i.1 + w' d i.2,
    fun d => (hw d).prod (hw' d), fun i => (s i.1).add (s' i.2), fun d => ?_⟩
  dsimp only
  rw [e, e', mul_mk, ← Silk.send_prod]

theorem Deform.prod [CommMonoid α] {ι : Type*} {s : Finset ι} {x : ι → ℝ → Wisp α}
    (h : ∀ i, Deform (x i)) :
    Deform (fun d => ∏ i ∈ s, x i d) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

theorem Deform.pull {K} {x : ℝ → Signal K α} (h : Deform x) (f : β → α) :
    Deform (fun d => (x d).pull f) :=
  h.map (· ∘ f)

theorem Deform.convex {K : Type} [Field K] {c : Tariff K} [Dry c]
    {x : ℝ → Wisp K} (h : Deform x) (P : Price Arena2 c) :
    ConvexOn ℝ (Set.Ioi 0) (fun d => (x d).real P) := by
  obtain ⟨A,L,v,w,hw,s,e⟩ := h
  have eq (d) : (x d).real P = P.scoreReal (L.view.map (here d)) (w d) v := by
    rw [e, real_mk]; rfl
  refine ⟨convex_Ioi _, ?_⟩
  intro u hu v' hv a b ha hb e'
  simp only [eq]
  rw [show here (a • u + b • v') = a • here u + b • here v' from
      funext fun i => i.property hu hv ha hb e',
    show w (a • u + b • v') = a • w u + b • w v' from
      funext fun i => s i hu hv ha hb e']
  exact P.score_joint (dry c) (fun _ _ => L.separate)
    (Silk.score_view (hw u)) (Silk.score_view (hw v')) _ _ v ha hb e'

end Deform

variable {K : Type} [Field K] {A B S : Slot}

def column (b : Comb K A) (s : Arena2) : Signal K A :=
  atom s b.col b.score (fun i a => b.mat a i)

@[simp] theorem send_column (b : Comb K A) (s : Arena2) (f) :
    (column b s).send f = column b (f s) :=
  send_atom ..

@[simp] theorem dilate_column (b : Comb K A) (s : Arena2) (r : ℝ) :
    (column b s).dilate r = column (b.dilate r) (r • s) := by
  rw [dilate, send_column]; exact scale_atom ..

theorem column_reix (b : Comb K A) (e : A ≃ B) (s : Arena2) :
    column (b.reix e) s = (column b s).pull e.symm := by
  rw [pull, column, column, map_atom]; rfl

set_option backward.isDefEq.respectTransparency false in
theorem column_prod (b : Comb K A) (c : Comb K B) (s : Arena2) :
    column (b.prod c) s = (column b s).pull Prod.fst * (column c s).pull Prod.snd := by
  simp only [pull, column, atom, map_mk, mul_mk]
  refine mk_eq (.refl _) (fun t i j => ?_) (fun _ => rfl) (fun _ => rfl)
  change (t=s → @Eq (b.col × c.col) i j) ↔ (t=s → i.1=j.1) ∧ (t=s → i.2=j.2)
  rw [Prod.ext_iff, imp_and]

set_option backward.isDefEq.respectTransparency false in
theorem column_diag (s : Arena2) :
    column (Comb.diag K A 0) s = record K s A := by
  rw [column, record]
  refine congrArg (atom s A 0) ?_
  ext i j
  exact (congrFun (congrFun (Comb.mat_diag _) j) i).trans (by rw [Matrix.one_apply, @eq_comm _ j])

structure Mild (d : Tariff K) (b : Comb K A) : Prop where
  mat : ∀ i j, d.scalar (b.mat i j) ≤ 0
  inv : ∀ i j, d.scalar (b.inv i j) ≤ 0

def pluck (x : Signal K A) (b : Comb K (A*S)) : Signal K S :=
  (x.pull Prod.fst * column b 0).close

@[simp] theorem pluck_bonus (x : Signal K A) (b : Comb K (A*S)) (c : ℝ) :
    (x.bonus c).pluck b = (x.pluck b).bonus c := by
  simp [pluck]

theorem pluck_reix (x : Signal K A) (b : Comb K (A*S)) (e : A ≃ B) :
    (x.pull e.symm).pluck (b.reix (e.prodCongr (.refl _))) = x.pluck b := by
  have h := close_pull (x.pull Prod.fst * column b 0) e.symm.bijective id
  rw [pull_mul, pull_pull, pull_id] at h
  rw [pluck, pluck, pull_pull, column_reix]
  exact h

theorem Deform.pluck {x : ℝ → Signal K A} (h : Deform x) (b : Comb K (A*S)) :
    Deform (fun d => (x d).pluck b) := by
  unfold Wisp.pluck close
  exact ((h.pull Prod.fst).mul (.const _)).map _

theorem close_assoc {α β γ : Type} [Fintype α] [Fintype β] (x : Signal K ((α × β) × γ)) :
    x.close = (x.pull (Equiv.prodAssoc ..).symm).close.close := by
  simp only [close, pull, map_map]
  congr 1
  ext c z
  simp only [Function.comp_apply, finsum_eq_sum_of_fintype]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- Expose a row factor, absorbing its letters into extra letters. -/
theorem pluck_pair (x : Signal K A) (y : Signal K B) (b : Comb K (A*B*S)) :
    pluck (A := A*B) (x.pull Prod.fst * y.pull Prod.snd) b =
      (y.pull Prod.fst * pluck (S := B*S) x (b.reix (.prodAssoc ..))).close := by
  rw [pluck, close_assoc, pluck, ← close_pull_mul, column_reix]
  simp only [pull_mul, pull_pull]
  rw [mul_assoc, mul_left_comm]
  rfl

variable {d : Tariff K} [Dry d] (P : Price Arena2 d)

theorem near_column {b : Comb K A} (hb : Mild d b) {c : ℝ}
    (h : ∀ i, |b.score i| ≤ c) (s : Arena2) :
    Near P c (column b s) (record K s A) := by
  constructor
  · refine cheap_atom P _ _ _ b.mat.transpose (fun i j => ?_) (fun i a => ?_)
    · simpa only [Matrix.transpose_apply, Pi.zero_apply, add_zero] using (hb.mat j i).trans
        (WithBot.coe_nonneg.mpr (sub_nonneg_of_le ((abs_le.mp (h i)).2)))
    · simp
  · refine cheap_atom P _ _ _ b.inv.transpose (fun j i => ?_) (fun j a => ?_)
    · simpa only [Matrix.transpose_apply, Pi.zero_apply, sub_zero] using (hb.inv i j).trans
        (WithBot.coe_nonneg.mpr (neg_le_iff_add_nonneg'.mp (abs_le.mp (h i)).1))
    · have e := congrFun (congrFun b.right a) j
      simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm] using e.symm

theorem near_pluck {b : Comb K (A*S)} (hb : Mild d b) {c : ℝ}
    (h : ∀ i, |b.score i| ≤ c) (x : Signal K A) :
    Near P c (x.pluck b) (x.cap.inflate _ * record K 0 S) := by
  have k := ((near_column P hb h 0).mul_left (x.pull Prod.fst)).close
  rw [record_pair (A := A*S) (B := A) (C := S) (f := Prod.fst) (g := Prod.snd)
      Function.bijective_id,
    ← mul_assoc, ← pull_mul, close_mul_pull, close_fst] at k
  exact k

theorem cost_cap_column {b : Comb K A} (hb : Mild d b) (s : Arena2) :
    (column b s).cap.cost P = ExtendedRiemannHypothesis.soft (‖s‖) (fun i => ↑(b.score i)) := by
  let c := { b.dual with score := 0 }
  have h := near_column P (b := c) (c := 0)
    ⟨fun i j => hb.inv j i, fun j i => hb.mat i j⟩ (by simp [c]) 0
  rw [cap, ← (h.mul_left (column b s)).trace_eq, ← dist_zero_right,
    ← cost_wire P]
  congr 1
  simp only [column, atom, mul_mk, trace, map_mk, wire]
  refine mk_eq (.refl _) (fun _ _ _ => .rfl) (fun _ => rfl) ?_
  change ∀ p : b.col × b.col, (∑ᶠ a, b.mat a p.1 * b.inv p.2 a) = (if p.1 = p.2 then 1 else 0)
  rintro ⟨i,j⟩
  simpa [Matrix.mul_apply, Matrix.one_apply, eq_comm, mul_comm, finsum_eq_sum_of_fintype] using
    congrFun (congrFun b.left j) i

omit [Dry d] in
theorem Mild.dilate {b : Comb K A} (hb : Mild d b) (r : ℝ) : Mild d (b.dilate r) :=
  ⟨hb.mat, hb.inv⟩

theorem cost_matrix {b : Comb K A} (hb : Mild d b) {H : ℝ} (hH : 0 < H) (j : ℝ) :
    (column (b.dilate (H/j)) (wall H)).cap.cost P =
      ↑(H * Real.log (∑ i, Real.exp (b.score i / j))) := by
  rw [cost_cap_column P (hb.dilate _)]
  rw [wall.norm_map, Real.norm_eq_abs, abs_of_pos hH]
  change ExtendedRiemannHypothesis.soft H (fun i => ↑(H / j * b.score i)) = _
  apply ExtendedRiemannHypothesis.scaleBot_injective (inv_ne_zero hH.ne')
  apply ExtendedRiemannHypothesis.expBot_injective
  rw [ExtendedRiemannHypothesis.expBot_soft hH.ne', ExtendedRiemannHypothesis.scaleBot_coe, inv_mul_cancel_left₀ hH.ne',
    ExtendedRiemannHypothesis.expBot_coe, Real.exp_log (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ExtendedRiemannHypothesis.scaleBot_coe, ExtendedRiemannHypothesis.expBot_coe, div_mul_eq_mul_div, mul_div_assoc, inv_mul_cancel_left₀ hH.ne']

end Wisp
end OAI.NumberTheory.BSD.C02.Rehearsal
