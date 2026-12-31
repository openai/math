module

public import OAI.Combinatorics.Langlands.Crossing.TwoOrders
import OAI.Combinatorics.Langlands.Crossing.Peak

/-!
# Two orders
-/

noncomputable section
namespace OAI.Combinatorics.Langlands.Crossing

open Filter Real Topology Finset

def boundary (x : ℝ) : Fin (volume x) ≃ (bath (cap x)) :=
  (equivFinOfCardEq rfl).symm

def entry (x : ℝ) : Fin (volume x) ↪ World where
  toFun a := (boundary x a,0)
  inj' := fun _ _ h => (boundary x).injective (Subtype.ext (Prod.mk.inj h).1)

theorem middle {x y radius : ℝ} {D : ℤ} {N h : ℕ}
    (hy : x^2 + D*entropy^2 + radius^2 ≤ y^2)
    (hn : N ≤ cap radius) (hh : volume y ≤ h) :
    ∃ v : Fin h ↪ World, ∀ a, Covers v N (entry x a) D := by
  let s : Finset World := bath (cap y) ×ˢ {0}
  obtain ⟨v,hv⟩ := fill_world (Fin h) s (by simpa [s,volume] using hh)
  refine ⟨v, ?_⟩
  intro a c hc
  refine hv _ (mem_product.mpr ⟨mem_bath.mpr ((le_cap y).mpr ?_),mem_singleton.mpr rfl⟩)
  have ha : wt (entry x a).1 ≤ cap x := mem_bath.mp (boundary x a).property
  have nw : (wt c : ℝ) ≤ wt (entry x a).1 + D + N := by
    exact_mod_cast (show (wt c : ℤ) ≤ wt (entry x a).1 + D + N by have := le_of_abs_le hc; omega)
  calc
    _ ≤ (wt (entry x a).1 + D + N : ℝ) * entropy^2 :=
      mul_le_mul_of_nonneg_right nw (sq_nonneg _)
    _ ≤ _ := by
      rw [le_cap] at hn ha
      rw [add_mul,add_mul]
      exact le_trans (add_le_add (add_le_add ha le_rfl) hn) hy

theorem build_factors {R : Type*} [CommRing R] {I : Type*} [DecidableEq I]
    {N : ℕ} (J : Junction R I N) {x y y' radius : ℝ} {D : ℤ} {h k : ℕ}
    (hy : x^2 + D*entropy^2 + radius^2 ≤ y^2)
    (hy' : x^2 - D*entropy^2 + radius^2 ≤ y'^2)
    (hn : N ≤ cap radius) (hh : volume y ≤ h) (hk : volume y' ≤ k) :
    Nonempty (Factors R I (volume x) h k) := by
  obtain ⟨v,hv⟩ := middle hy hn hh
  obtain ⟨w,hw⟩ := middle (D := -D) (x := x)
    (by rwa [Int.cast_neg,neg_mul,←sub_eq_add_neg]) hn hk
  refine ⟨fun i => Matrix.of (fun c a => J.x D i (v c) (entry x a)),
    fun j => Matrix.of (fun a c => J.y j (entry x a) (v c)),
    fun i => Matrix.of (fun a c => J.x' D i (entry x a) (w c)),
    fun j => Matrix.of (fun c a => J.y j (w c) (entry x a)),?_⟩
  intro i j
  ext a d
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [J.iden _ _ _ _ _ _ _ (hv d) (hw a)]
  by_cases e : i = j <;> simp [e,Matrix.one_apply]

def pad (fee t : ℝ) := ⌊exp (t+fee)⌋₊

theorem padding {y t fee : ℝ} (hf : 1 ≤ fee) (h : log (volume y) ≤ t + fee) :
    0 < pad fee t ∧ volume y ≤ pad fee t ∧ log (pad fee t) ∈ Set.Icc t (t+fee) := by
  have h' := (log_le_iff_le_exp (by exact_mod_cast volume_pos y)).mp h
  have hv : volume y ≤ pad fee t := Nat.le_floor h'
  have hp := (volume_pos y).trans_le hv
  have h1 : (1 : ℝ) ≤ pad fee t := by exact_mod_cast hp
  refine ⟨hp,hv,(le_log_iff_exp_le (by positivity)).mpr ?_,
    (log_le_iff_le_exp (by positivity)).mpr (Nat.floor_le (by positivity))⟩
  have hlo : exp t * 2 ≤ exp (t+fee) := by
    rw [exp_add]; gcongr
    linarith [add_one_le_exp fee]
  have hhi : exp (t+fee) < pad fee t + (1:ℝ) := Nat.lt_floor_add_one _
  linarith

public theorem twoOrders : TwoOrders := by
  intro b b' α T hb hbb hT _
  obtain ⟨x,hx,hs⟩ := shifts hT b' α
  refine ⟨fun L => volume (x L),hx,?_⟩
  have hp : 0 < b' := ((abs_nonneg _).trans hb).trans_lt hbb
  have hf : 1 ≤ 1 + (b'^2-α^2)/(2*T) := by
    have : 0 ≤ b'^2-α^2 := sub_nonneg.mpr (sq_le_sq.mpr (by rw [abs_of_pos hp]; exact hb.trans hbb.le))
    exact le_add_of_nonneg_right (by positivity)
  have ht : Tendsto (fun i => b' * i.1) ((atTop : Filter ℝ) ×ˢ 𝓝 α) atTop :=
    tendsto_fst.const_mul_atTop hp
  filter_upwards [hs, ht.eventually (labels_eventually ((div_lt_one hp).mpr hbb))]
    with i hi hi'
  obtain ⟨D,y,y',hy,hy',hly,hly'⟩ := hi
  obtain ⟨N,p,hn,hlab⟩ := hi'
  obtain ⟨ph,vh,lh⟩ := padding hf hly
  obtain ⟨pk,vk,lk⟩ := padding hf hly'
  refine ⟨volume_pos _,_,_,ph,pk,fun hz => ?_,lh,lk,?_⟩
  · rw [hz,add_zero,sub_zero]
  intro R _ I _ _ hI
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne'] at hlab
  obtain ⟨J⟩ := p.junction R I (by exact_mod_cast hI.trans hlab)
  exact build_factors J hy hy' hn vh vk

end OAI.Combinatorics.Langlands.Crossing
