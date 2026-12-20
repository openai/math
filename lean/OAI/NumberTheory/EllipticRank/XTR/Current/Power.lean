module
public import OAI.NumberTheory.EllipticRank.XTR.Current.Fall

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

variable {n : ℕˢ} {I J : NSA.Obj.{0}} [Nonempty I] [Nonempty J]
variable [Testable I] [Testable J] [Testable (Draw n J)] [Testable (Toss n)]

theorem edge_nonneg (g : Net I J) {Y : I → V.Flag} (ly : Legal Y) :
    0 ≤ edge g Y := by
  unfold edge; focus_sum; intro; focus_sum; intro; positivity

theorem power_law (c : Clock G) (fail : ¬ Port c V)
    (dim : V.dim = 1) (go : Gossip V)
    (r : Room c I (Route n J)) (p : (1:ℝˢ) ≤ n)
    (m : G.Mod n) (hn : n ≤ iterCap)
    (g : Net I J) :
    ∃ X : I → V.Flag, Legal X ∧ (∀ i, (X i).Within 0 1) ∧
      (¬ variance X ≤ₐ[c.d] 0) ∧
      G.res n * edge g X ≤ 100 * variance X := by
  let q := power (n := n) g
  obtain ⟨X,lx,wx,v⟩ := r.witness fail q
  have nn := edge_nonneg q lx
  let N := G.res n
  let W := variance X
  have w : ¬ W ≤ₐ[c.d] 0 := by unfold W; trop only [nn,v]
  have wp : 0 < W := by trop
  have np : 0 < N := by unfold N; rtrop
  let ε := W / (10000*N)
  have eq : 10000 * N * ε = W := by unfold ε; field_simp
  have ep : 0 < ε := by unfold ε; positivity
  obtain ⟨Y,h⟩ := Trail.install dim go hn g lx wx ep
  have ly : Legal Y := h.ly
  by_contra! bad
  have price t x : variance (Y t x) ≤ N * edge g (Y t x)/100 + W/1000 := by
    by_cases a : variance (Y t x) ≤ₐ[c.d] 0
    · have b := mul_nonneg np.le (edge_nonneg g (Y := Y t x) (by legal))
      trop only [a,b,w]
    specialize bad (Y t x) (by legal) (h.unit t x) a
    unfold N; linarith only [bad,wp]
  let T t := ravg fun x => variance (Y t x)
  have lt : Legal T := by legal
  let c' t := (min t n : ℕˢ)
  have b t : 0 ≤ (c' t:ℝˢ) ∧ (c' t:ℝˢ) ≤ n := by unfold c'; standardize; simp
  have mc t : G.Mod (c' t) := by trop [b t]
  have lc : Legal (fun t => G.res (c' t)) := Scale.legal_res_of_mod (by legal) mc
  let u t := N + 20 * G.res (c' t)
  have lu : Legal u := by legal
  have e := propagate m (f := fun t (_ : I) => u t * T t) (a := N * W) (r := W)
    ?_ ?_ n le_rfl (Classical.ofNonempty)
  · have a : u n = 21 * N := by unfold u c' N; rw [min_self]; ring
    rw [a, mul_comm 21, mul_assoc] at e
    have z : 21 * T n ≤ W + W := by
      rw [← mul_le_mul_iff_of_pos_left np, mul_add]
      exact e
    have j := h.lag m
    unfold q N W T at *
    have vv : 50 * edge (power (n := n) g) X < variance X := by trop only [v]
    linarith only [eq,z,j,vv,wp]
  · intro
    have : c' 0 = 0 := by unfold c'; standardize; simp
    simp [u,T,W,h.start,this]
  · intro t l i z hz
    refine le_trans ?_ (add_le_add_left (hz i) _)
    have ub : N ≤ u (t+1) ∧ u (t+1) ≤ 21*N := by
      unfold u N; rtrop only [b (t+1),mc (t+1),m]
    have eq' : u t = u (t+1) - 20 := by
      have cc : c' (t+1) = c' t + 1 := by unfold c'; standardize with l; omega
      unfold u
      rw [cc, hnatCast_add, hnatCast_one, Scale.res_add (mc t) G.mod_one, Scale.res_one]
      ring
    unfold T
    refine (mul_le_mul_of_nonneg_left (h.fall t l) (np.le.trans ub.1)).trans ?_
    rw [eq']
    focus_sum; intro x
    have g0 := edge_nonneg g (Y := Y t x) (by legal)
    linarith only [mul_le_mul_of_nonneg_right ub.1 g0,
      mul_le_mul_of_nonneg_right ub.2 ep.le, price t x, eq, wp, mul_nonneg np.le g0]
