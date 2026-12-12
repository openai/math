module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Restriction
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.BaseChange

/-!
# Prices of placements

Building especially on TensorPrice.Labels. Passing through a TensorPrice
price on a larger field gives all its cost laws on arbitrary rates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice
open scoped Classical
variable {K F S T I J X : Type} [Field K] [Field F]

namespace PlacementMetric

variable (p : Price K S)

lemma d_self (a : S) : p.d a a = 0 := by
  apply p.pure_cost
  exact Layout.At.pure (s := a) (fun _ _ e =>
    congrArg (wire _ K) (Prod.ext (e.1 rfl) (e.2 rfl)))

lemma triangle (a b c : S) : p.d a c ≤ p.d a b + p.d b c :=
  (p.res (wiring.join a b c (Fin 2))).trans (p.mul_le _ _)

lemma pair (a b : S) : p.width (cond · a b) = p.d a b := by
  rw [p.d_symm,Price.d,Raw.edge_label,Price.width,
    show (cond · a b) = (fun i : Bool => if i then a else b)
      from funext fun i => by cases i <;> rfl]

lemma width_le [Finite I] [Fintype J]
    (f : I → S) (a b : J → S) (h : Spans f a b) :
    p.width f ≤ ∑ j, p.d (a j) (b j) :=
  (p.res (wiring.tree f a b h (Fin 2))).trans (p.prod_le _ _)

@[implicit_reducible] def pseudo : PseudoMetricSpace S where
  dist := p.d
  dist_self := d_self p
  dist_comm := p.d_symm
  dist_triangle := triangle p

lemma pull_eq (f g : T → S) (h : ∀ i, p.d (f i) (g i) = 0) :
    p.pull f = p.pull g := by
  apply Subtype.ext
  funext x
  obtain ⟨r,rfl⟩ := x.exists_rep
  have h' : ∀ i, p.d (g i) (f i) = 0 := fun i => (p.d_symm ..).trans (h i)
  let b := p.move r r.lay.finite_supp.toFinset (by simp)
  exact le_antisymm (by simpa [h] using b f g) (by simpa [h'] using b g f)

lemma separate :
    ∃ (B : Type) (_ : MetricSpace B) (f : S → B) (q : Price K B),
      q.d = dist ∧ Function.Surjective f ∧ q.pull f = p := by
  let := pseudo p
  let f : S → SeparationQuotient S := SeparationQuotient.mk
  have surj : Function.Surjective f := SeparationQuotient.surjective_mk
  obtain ⟨g,hg⟩ := surj.hasRightInverse
  refine ⟨_,inferInstance,f,p.pull g,?_,surj,?_⟩
  · funext a b
    rw [Price.d_pull]
    exact congrArg₂ dist (hg a) (hg b)
  · apply Subtype.ext
    funext x
    rw [Price.pull_apply,Price.pull_apply,Obj.map_map]
    have eq := pull_eq p (g ∘ f) id (fun i => by
      change dist (f (g (f i))) (f i) = _
      rw [hg,dist_self])
    rw [← Price.pull_apply,eq,Price.pull_apply,Obj.map_id]

section

variable [Fintype I] (A : I → Type) [∀ i, Finite (A i)]
  (t : (∀ i, A i) → K) (f g : I → S)

/-- Varying alphabets (adapted from TensorPrice.relay). -/
lemma relay :
    (deployed A t g * ∏ i, (Raw.edge K (f i) (g i) (A i)).obj).Res
      (deployed A t f) := by
  let := Fintype.ofFinite (∀ i, A i)
  let L := Layout.pi (fun i => Layout.atom (g i) (A i))
  let M := Layout.pi (fun i => Layout.atom (f i) (A i))
  let E := fun i => Raw.edge K (f i) (g i) (A i)
  let q := (Raw.of L t).prod (Raw.pi E)
  unfold deployed
  rw [← Raw.pi_obj E, ← Raw.prod_obj, Obj.res_obj]
  change q.lay.Res q.val M t
  let e : (∀ i, A i) × (∀ i, A i) → q.X := fun p => (p.2,fun i => (p.1 i,p.2 i))
  have he : (M.prod L).Local q.lay e :=
    fun _ _ _ h => ⟨h.2,fun i => ⟨h.1 i,h.2 i⟩⟩
  have k (x y) : q.val (e (x,y)) = t y * (if x = y then 1 else 0) := by
    change t y * ∏ i, wire (A i) K (x i,y i) = _
    simp [wire, Finset.prod_boole, ← funext_iff]
  simpa [k] using Layout.res_pull_contract q.val he ((M.prod L).pure_const 1)


lemma move_le :
    p (deployed A t f) - p (deployed A t g) ≤
      ∑ i, p.d (f i) (g i) * bits (A i) := by
  rw [sub_le_iff_le_add']
  refine (p.res (relay A t f g)).trans ((p.mul_le ..).trans ?_)
  gcongr
  refine (p.prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  cases isEmpty_or_nonempty (A i)
  · have z : (Raw.edge K (f i) (g i) (A i)).obj = 0 :=
      Raw.obj_zero.mpr (funext (fun x => isEmptyElim x.1))
    rw [z,p.zero]
    exact mul_nonneg (p.d_nonneg ..) (bits_nonneg _)
  exact (p.edge ..).le

lemma move :
    |p (deployed A t f) - p (deployed A t g)| ≤
      ∑ i, p.d (f i) (g i) * bits (A i) :=
  abs_sub_le_iff.mpr ⟨move_le p A t f g,(move_le p A t g f).trans_eq
    (Finset.sum_congr rfl (fun _ _ => by rw [p.d_symm]))⟩

end

end PlacementMetric

lemma base_tensor (σ : K →+* F) [Finite X] (L : Layout S X) (t : X → K) :
    Obj.base σ (Raw.of L t).obj = (Raw.of L (σ ∘ t)).obj := rfl

lemma base_sum (σ : K →+* F) [Finite X] [Fintype J] (L : Layout S X) (t : J → X → K) :
    Obj.base σ (Raw.of L (∑ j, t j)).obj = (Raw.of L (∑ j, σ ∘ t j)).obj := by
  rw [base_tensor, show σ ∘ (∑ j, t j) = ∑ j, σ ∘ t j by ext; simp]

lemma Reads.field {L : Layout S X} {t : J → X → K} {s : S}
    (h : Reads L t s) (σ : K →+* F) : Reads L (fun j => σ ∘ t j) s := by
  intro i j x y a b
  exact h i j x y (by simpa using a) (by simpa using b)

lemma rates_rules (p : Rates K S) : PlacementRules p := by
  obtain ⟨E,_,σ,_,_,q,g⟩ := p.big
  have r (x) : q.ρ (Obj.base σ x) = p.ρ x := by
    simp only [Price.ρ,Rates.ρ,Obj.base_eq_zero,g x]
  have D : p.d = q.d := (funext fun a => funext (g.d a)).symm
  have W {I : Type} [Finite I] (f : I → S) : p.width f = q.width f := (g.width f).symm
  refine {
    d_self := D.symm ▸ PlacementMetric.d_self q
    d_comm := D.symm ▸ q.d_symm
    d_nonneg := D.symm ▸ q.d_nonneg
    triangle := D.symm ▸ PlacementMetric.triangle q
    width_mono := fun _ _ h => by rw [W,W]; exact q.width_mono h
    label := fun _ _ _ _ => by rw [W,← g,← Raw.base_obj,Raw.base_label,q.label]
    wire := fun _ _ _ _ _ => by rw [D,← g,← Raw.base_obj,Raw.base_edge,q.edge]
    width_pair := fun _ _ => by rw [D,W,PlacementMetric.pair]
    width_ge := fun _ _ _ => by rw [D,W]; exact q.d_width ..
    width_le := fun _ _ _ h => by rw [D,W]; exact PlacementMetric.width_le _ _ _ _ h
    move := fun A _ t f e => by
      rw [D,← g,← g]; exact PlacementMetric.move q A (σ ∘ t) f e
    sum := ?_
    direct := ?_
  }
  · intro I J X _ _ _ _ f L supp t z
    cases isEmpty_or_nonempty J
    · simp at z
    obtain ⟨j,n,h⟩ := q.sum_hit L (fun j => σ ∘ t j) f supp (by
      rw [← base_sum]; exact base_ne σ (Raw.obj_ne.mpr z))
    rw [← base_tensor,ne_eq,Obj.base_eq_zero] at n
    refine ⟨j,Raw.obj_ne.mp n,?_⟩
    rw [← g,← g,W,base_sum]
    exact h
  · intro I J X _ _ _ _ f L supp t read
    simp_rw [W,← r]
    rw [base_sum]
    exact Full.direct q L _ f supp (fun i => (read i).field σ)

theorem placementRules : Placements where
  finite := finite_rates
  wiring _ _ _ := TensorRate.wiring
  collapsed := scaled_lone
  rules := rates_rules
  separate p := by
    obtain ⟨E,_,σ,_,_,q,g⟩ := p.big
    obtain ⟨T,_,f,q',D,surj,rfl⟩ := PlacementMetric.separate q
    have b : PriceLift σ (fun x => q' (Obj.base σ x)) q' := fun _ => rfl
    refine ⟨T,_,f,⟨_,b.rates⟩, (funext fun a => funext (b.d a)).symm.trans D,
      surj, fun a c => (g.d a c).symm.trans ?_, ?_⟩
    · rw [Price.d_pull,D]
    · intro x; rw [← g,Price.pull_apply,Obj.map_base]

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
