module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Fast
public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Row
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.QSquare
import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Window

/-!
# Matrix estimates

All bounds proved eventually as j/n → ∞. Besides ordinary tail
depth j we will need sloppy depths ⌊3j/4⌋ during construction.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Tail

open OAI.NumberTheory.Transcendence La Depth Crystal _root_.AlgebraicGeometry LaurentSeries ModPower Filter
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] (v : Bool) {I : Type}

lemma matrix_estimate [Fintype I] (M : Matrix I I (GW p))
    (H : Matrix I I (Lf p)) (h : M.map (raw p v).φ = H) :
    ∀ᶠ t in fast, ∀ a b : ℕ, b + t.j/4 ≤ a →
      ∀ x, vmk p t.n x ∈ band (n:=t.n) a → vmk p t.n (H *ᵥ x) ∈ band (n:=t.n) b := by
  obtain ⟨c,hc⟩ := GW.exists_support_matrix M
  filter_upwards [fast_enough 4 c 0] with t e a b le x hx
  rw [band_vmk] at hx ⊢
  intro i
  rw [Matrix.mulVec,dotProduct,map_sum]
  apply hasOrder_sum
  intro k _
  rw [map_mul]
  have o : HasOrder (rLfn p t.n (H i k)) (-(c*t.n:ℤ)) := by
    rw [← h]
    change HasOrder (rLfn p _ (ιf p v (cGW p (M i k)))) _
    rw [rLfn_ιf]
    exact ι_rGn_order p _ _ (hc i k) v
  exact (o.mul (hx k)).mono (by rw [← Nat.cast_mul]; omega)

lemma band_sig {n j : ℕ} (x : I → Lf p) (hx : vmk p n x ∈ band j) :
    vmk p n (σLf p ∘ x) ∈ band (2*j) := by
  rw [band_vmk] at *
  intro i
  rw [Function.comp_apply,rLfn_σ]
  exact (Lσ_order p _ (hx i)).mono (by exact_mod_cast Nat.mul_le_mul_right j (Fact.out (p:=p.Prime)).two_le)

lemma matrix_gain [Fintype I] (M : Matrix I I (GW p))
    (H : Matrix I I (Lf p)) (h : M.map (raw p v).φ = H) :
    ∀ᶠ t in fast, ∀ x,
      vmk p t.n x ∈ band (n:=t.n) (3*t.j/4) →
      vmk p t.n (H *ᵥ (σLf p ∘ x)) ∈ band (n:=t.n) (t.j+1) := by
  filter_upwards [matrix_estimate v _ _ h,fast_min 16] with t m e x hx
  exact m (2*(3*t.j/4)) _ (by omega) _ (band_sig x hx)

lemma row_D [Fintype I] [DecidableEq I] (n : ℕ) (x : I ⊕ I → Lf p) (j : ℤ) :
    row j (vmk p n (D p *ᵥ x)) = D p *ᵥ row j (vmk p n x) := by
  funext i
  cases i with
  | inl i => rw [D_mulVec_inl,row_vmk,row_vmk,D_mulVec_inl,map_mul,map_natCast,coeff_natMul_L]
  | inr i => rw [D_mulVec_inr,row_vmk,row_vmk,D_mulVec_inr]

variable {A : AGp (Sp (G p))} {U : A.UVE} {m : Model p (rGW p) U}
  (c : Package m)

def Insertion (n j : ℕ) : Prop :=
  ∀ x ∈ band (n:=n) (3*j/4), ∀ a : ℤ, a ≤ j →
    row a (c.dbar (sea p v) n (c.insBar (sea p v) n x)) = D p *ᵥ row a x

lemma insertion : ∀ᶠ t in fast, Insertion v c t.n t.j := by
  filter_upwards [matrix_gain v _ _ (c.P_map (raw p v))] with t h x hx a le
  obtain ⟨x,rfl⟩ := vmk_surjective p t.n x
  rw [← c.square_top,c.square_top_vmk,map_sub,map_sub,row_D]
  exact sub_eq_self.mpr (band_iff.mp (h _ hx) _ (by omega))

variable {v c} {n j : ℕ}

lemma Insertion.eq (h : Insertion v c n j) {x} (hx : x ∈ band j)
    {a : ℤ} (le : a ≤ j) :
    row a (c.dbar (sea p v) n (c.insBar (sea p v) n x)) = D p *ᵥ row a x :=
  h _ (band_le (by omega) hx) a le

lemma Insertion.mem (h : Insertion v c n j) {x} (hx : x ∈ band j) :
    c.dbar (sea p v) n (c.insBar (sea p v) n x) ∈ band j := by
  refine band_iff.mpr fun a ha => ?_
  rw [h.eq hx ha.le,band_iff.mp hx _ ha,Matrix.mulVec_zero]

lemma Insertion.correct (h : Insertion v c (n+1) j)
    {x} (hx : x ∈ band (3*j/4))
    {k : ℕ} (le : k ≤ j+1)
    (hy : c.dbar (sea p v) (n+1) (c.insBar (sea p v) (n+1) x) ∈ band k) :
    vdown p n.le_succ x ∈ band k := by
  refine band_iff.mpr fun a ha => ?_
  have z := band_iff.mp hy _ ha
  rw [h _ hx a (by omega)] at z
  rw [row_down]
  funext i
  rw [Function.comp_apply, Pi.zero_apply, drop_zero]
  have zi := congrFun z i
  cases i with
  | inl => simpa using zi
  | inr => simp at zi; simp [zi]

variable (v c)

abbrev beach (m : Model p (rGW p) U) (n : ℕ) :
    ℕ → AddSubgroup (Bank p m.Idx n) := band

lemma θ_insert : ∀ᶠ t : Tick in fast, ∀ x ∈ beach m t.n t.j,
    c.θbar (sea p v) t.n (c.insBar (sea p v) t.n x) ∈ beach m t.n (t.j/2) := by
  filter_upwards [matrix_estimate v _ _ (c.G_map (raw p v))] with t h x hx
  obtain ⟨x,rfl⟩ := vmk_surjective p t.n x
  have hy : vmk p t.n (D p *ᵥ x) ∈ band (n:=t.n) t.j :=
    band_iff.mpr fun i hi => by rw [row_D,band_iff.mp hx _ hi,Matrix.mulVec_zero]
  rw [← c.square_left,c.square_left_vmk,QCData.nabla,map_add]
  apply add_mem _ (h _ _ (by omega) _ hy)
  rw [band_vmk] at hy ⊢
  intro i
  change HasOrder (rLfn _ _ (δLf _ _ _)) _
  rw [rLfn_δ]
  exact (Lδ_order _ (hy i)).mono (by omega)

lemma bot_gain : ∀ᶠ t : Tick in fast, ∀ x ∈ beach m t.n t.j,
    x - c.botBar (sea p v) t.n x ∈ beach m t.n (t.j+1) := by
  filter_upwards [matrix_gain v _ _ (c.V_map (raw p v))] with t h x hx
  obtain ⟨x,rfl⟩ := vmk_surjective p t.n x
  rw [c.botBar_vmk,map_sub,sub_sub_cancel]
  exact h x (band_le (by omega) hx)

lemma bot_bij : ∀ᶠ t : Tick in fast,
    Set.BijOn (c.botBar (sea p v) t.n) (beach m t.n t.j) (beach m t.n t.j) := by
  filter_upwards [fast_later (bot_gain v c)] with t h
  have e := band_complete p m.Idx t.n t.j
  have mem b (hb : t.j ≤ b) (x) (hx : x ∈ beach m t.n b) :
      c.botBar (sea p v) t.n x ∈ beach m t.n b := by
    have : x - c.botBar (sea p v) t.n x ∈ beach m t.n b :=
      e.dec hb (h b hb _ hx)
    simpa using sub_mem hx this
  refine ⟨fun _ hx => mem _ le_rfl _ hx, fun x hx y hy hxy => ?_, ?_⟩
  · rw [← sub_eq_zero,← map_sub] at hxy
    apply sub_eq_zero.mp
    refine e.sep _ fun b hb => ?_
    induction b,hb using Nat.le_induction with
    | base => exact sub_mem hx hy
    | succ b hb ih =>
      have : x-y - c.botBar (sea p v) t.n (x-y) ∈ beach m t.n (b+1) :=
        h b hb _ ih
      rwa [hxy,sub_zero] at this
  · intro y hy
    exact e.onto e _ mem (fun b hb x hx => ⟨x,hx,h b hb _ hx⟩) y hy

end OAI.AlgebraicGeometry.FunctionFieldBSD.Tail
