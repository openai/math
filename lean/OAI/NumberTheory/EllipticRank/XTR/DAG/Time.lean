module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Writes

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth

variable {G H : Scale} {n : ℕˢ} {I : NSA.Obj} [Testable I]

theorem stamp_test (m : G.Mod n) : Testable (HFin (n+1)) := by
  have := Scale.small_hFin (show G.Mod ((n+1:ℕˢ) : ℝˢ) by push_cast; trop)
  exact Scale.Small.testable G _

theorem time_max [Nonempty I] (m : G.Mod n)
    {f : ℕˢ → I → H.R} (lf : Legal f) :
    ∃ i : ℕˢ → I, Legal i ∧ ∀ t ≤ n, ∀ j, f t j ≤ f t (i t) := by
  have := stamp_test m
  obtain ⟨j,lj,k⟩ := Legal.choose_max (f := fun t : HFin (n+1) => f (hval t))
    (by legal) (by legal)
  exact ⟨fun t => j (stamp n t), by legal, fun t l i => by
    simpa [min_eq_left l] using k (stamp n t) i⟩

theorem descend_max (gh : G ≤ H) (m : G.Mod n) {f : ℕˢ → I → H.R}
    (h0 : ∀ i, f 0 i ≤ₐ[H.res G.v] 0)
    (step : ∀ t < n, ∀ i p, (∀ j, f t j ≤ p) → f (t+1) i ≤ₐ[H.res G.v] p)
    (t) (k : t ≤ n) (i)
    (lf : Legal f := by legal) :
    f t i ≤ₐ[H.res G.v] 0 := by
  have : Nonempty I := ⟨i⟩
  have p : 0 ≤ (t:ℝˢ) ∧ (t:ℝˢ) ≤ n := by standardize with k; simp [k]
  obtain ⟨x,lx,max⟩ := time_max m lf
  have e := descendNat gh (show G.Mod t by trop) (fun a => f a (x a))
    (fun a l => step a (l.trans_le k) _ _ (max _ (l.le.trans k)))
  trop only [max t k i,e,h0 (x 0)]

theorem propagate (m : G.Mod n) {f : ℕˢ → I → G.R} {a r : G.R}
    (h0 : ∀ i, f 0 i ≤ a)
    (step : ∀ t < n, ∀ i p, (∀ j, f t j ≤ p) → f (t+1) i ≤ p + r)
    (t) (k : t ≤ n) (i)
    (lf : Legal f := by legal) :
    f t i ≤ a + G.res t * r := by
  -- legal cost via clamping n
  let c (z : ℕˢ) := (min z n : ℕˢ)
  have b z : 0 ≤ (c z:ℝˢ) ∧ (c z:ℝˢ) ≤ n := by unfold c; standardize; simp
  have cm z : G.Mod (c z) := by trop [b z]
  have lc : Legal (fun z => G.res (c z)) := Scale.legal_res_of_mod (by legal) cm
  have e := descend_max (le_refl G) m (f := fun z j => f z j - (a + G.res (c z)*r)) ?_ ?_ t k i
  · rw [show c t = t from min_eq_left k] at e
    rtrop only [e]
  · intro j
    rw [show c 0 = 0 by unfold c; standardize; simp]
    simp; trop only [h0 j]
  · intro z l j p hp
    have h := step z l j _ (fun k => sub_le_iff_le_add.mp (hp k))
    have cc : c (z+1) = c z + 1 := by unfold c; standardize with l; omega
    rw [cc, hnatCast_add, hnatCast_one, Scale.res_add (cm z) G.mod_one, Scale.res_one, add_mul, one_mul]
    trop only [h]

end OAI.NumberTheory.RankCircuits.XTR
