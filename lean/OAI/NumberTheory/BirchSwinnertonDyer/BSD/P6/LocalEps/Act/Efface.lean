module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Inflate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter
open scoped Topology

/-!
## Vanishing in degree 2 with soft coefficients

Dimension shift using the module of continuous functions with diagonal
action, then inflation in degree 1 as in Inflate. Includes tight norm
control. This keeps the cochain comparison elementary.
-/

namespace Act

variable {E : Type} [NormedAddCommGroup E]

-- The diagonal action.
def co (A : Act (Gp p) E) : Act (Gp p) C(Gp p,E) where
  a g := {
    toFun f := ⟨fun k => A.a g (f (g⁻¹*k)), by fun_prop⟩
    map_add' := fun _ _ => ContinuousMap.ext fun _ => map_add (A.a g) _ _
    map_zero' := ContinuousMap.ext fun _ => map_zero (A.a g)
  }
  one f := ContinuousMap.ext fun k => by
    change A.a _ (f _) = _
    rw [inv_one, one_mul, A.one]
  mul g h f := ContinuousMap.ext fun k => by
    change A.a _ (f _) = A.a _ (A.a _ (f _))
    rw [A.mul, mul_inv_rev, mul_assoc]
  continuous := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun v : (Gp p × C(Gp p,E)) × Gp p =>
      A.a v.1.1 (v.1.2 (v.1.1⁻¹ * v.2))
    fun_prop

lemma co_app (A : Act (Gp p) E) (g f k) :
    A.co.a g f k = A.a g (f (g⁻¹*k)) := rfl

lemma tight_co {A : Act (Gp p) E} (ht : A.Tight) : A.co.Tight := by
  intro g f
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  exact fun _ => (ht _ _).trans (f.norm_coe_le_norm _)

-- The quotient by constant functions, plus a copy of E. This device
-- keeps all spaces concrete.
def remd : C(Gp p,E) →+ C(Gp p,E) where
  toFun f := ⟨fun k => f k - f 1, by fun_prop⟩
  map_zero' := ContinuousMap.ext fun _ => sub_self _
  map_add' f d := ContinuousMap.ext fun k => by
    change (f+d : C(Gp p,E)) k - _ = (f k - _) + (d k - _)
    simp only [ContinuousMap.add_apply]; abel

lemma remd_app (f : C(Gp p,E)) (k) : remd f k = f k - f 1 := rfl

@[simp]
lemma remd_twice (f : C(Gp p,E)) : remd (remd f) = remd f :=
  ContinuousMap.ext fun k => by simp [remd_app]

@[fun_prop]
lemma continuous_remd : Continuous (remd (p:=p) (E:=E)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [remd_app]
  fun_prop

lemma norm_remd [IsUltrametricDist E] (f : C(Gp p,E)) :
    ‖remd f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ =>
    cap_sub (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)

def tailMap (A : Act (Gp p) E) (g : Gp p) : C(Gp p,E) →+ C(Gp p,E) :=
  remd.comp (A.co.a g) +
  { toFun := fun f => .const _ (A.a g (f 1))
    map_add' := fun _ _ => ContinuousMap.ext fun _ => map_add (A.a g) _ _
    map_zero' := ContinuousMap.ext fun _ => map_zero (A.a g) }

lemma tailMap_app (A : Act (Gp p) E) (g f k) :
    A.tailMap g f k = (A.a g (f (g⁻¹*k)) - A.a g (f (g⁻¹*1))) + A.a g (f 1) :=
  rfl

def tailAct (A : Act (Gp p) E) : Act (Gp p) C(Gp p,E) where
  a := A.tailMap
  one f := ContinuousMap.ext fun k => by simp [tailMap_app,A.one]
  mul g h f := ContinuousMap.ext fun k => by
    simp only [tailMap_app,map_sub,map_add,mul_inv_rev,mul_assoc,A.mul]
    abel
  continuous := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    simp only [tailMap_app]
    fun_prop

lemma tail_app (A : Act (Gp p) E) (g f k) :
    A.tailAct.a g f k = (A.a g (f (g⁻¹*k)) - A.a g (f (g⁻¹*1))) + A.a g (f 1) :=
  rfl

lemma remd_co (A : Act (Gp p) E) (g f) :
    remd (A.co.a g f) = A.tailAct.a g (remd f) :=
  ContinuousMap.ext fun k => by
    simp only [remd_app, co_app, tail_app, map_sub]; abel

lemma remd_tail (A : Act (Gp p) E) (g f) :
    remd (A.tailAct.a g f) = remd (A.co.a g f) :=
  ContinuousMap.ext fun k => by
    simp only [remd_app, tail_app, co_app]; abel

namespace Soft

variable {A : Act (Gp p) E} {J : Band} (S : (A.sub (H' p)).Soft J 1)

def funcOp (S : (A.sub (H' p)).Soft J 1) :
    B p J →+ C(Gp p,E) →+ C(Gp p,E) where
  toFun z := {
    toFun f := ⟨fun k => S.w z (f k),
      (AddMonoidHomClass.continuous_of_bound _ _ (S.norm z)).comp f.continuous⟩
    map_add' _ _ := ContinuousMap.ext fun _ => map_add (S.w z) _ _
    map_zero' := ContinuousMap.ext fun _ => map_zero (S.w z)
  }
  map_add' x y := AddMonoidHom.ext fun f => ContinuousMap.ext fun k =>
    DFunLike.congr_fun (map_add S.w x y) (f k)
  map_zero' := AddMonoidHom.ext fun f => ContinuousMap.ext fun k =>
    DFunLike.congr_fun (map_zero S.w) (f k)

lemma funcOp_app (z f k) : S.funcOp z f k = S.w z (f k) := rfl

def tail (S : (A.sub (H' p)).Soft J 1) :
    (A.tailAct.sub (H' p)).Soft J 1 where
  w := S.funcOp
  one _ := ContinuousMap.ext fun _ => S.one _
  action g z f := ContinuousMap.ext fun k => by
    change A.tailAct.a g _ k = S.w _ (A.tailAct.a g f k)
    have h (x) : A.a g (S.w z x) = S.w (g • z) (A.a g x) := S.action g z x
    simp only [tail_app,funcOp_app,h,map_sub,map_add]
  nonneg := zero_le_one
  norm z f := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro k
    exact (S.norm ..).trans (mul_le_mul_of_nonneg_left
      (f.norm_coe_le_norm k) (by positivity))

variable [IsUltrametricDist E] [CompleteSpace E]
include S

-- A function whose class modulo constants is fixed lifts to a fixed function.
lemma lift_fixed (f : C(Gp p,E)) (hf : A.tailAct.Fixed (remd f))
    (η : ℝ) (hη : 1 < η) :
    ∃ d : C(Gp p,E), A.co.Fixed d ∧ remd d = remd f ∧
      (A.Tight → ‖d‖ ≤ η * ‖f‖) := by
  have : CompactSpace (H' p) := compact_low
  let t : C(H' p,E) := ⟨fun k => A.co.δ f k 1, by fun_prop⟩
  have const (k : H' p) (i) : A.co.δ f k i = t k := by
    rw [← sub_eq_zero]
    change remd (A.co.δ f k) i = 0
    rw [δ_apply, map_sub, remd_co, hf k k.2, sub_self]
    rfl
  have hc : (A.sub (H' p)).Cross t := by
    intro g h
    change A.co.δ f (g.1*h.1) 1 = _
    rw [A.co.cross_delta, ContinuousMap.add_apply, co_app, const h]
    rfl
  obtain ⟨y, hy, ny⟩ := S.solve le_rfl η hη t hc
  refine ⟨f - .const _ y, ?_, ?_, ?_⟩
  · intro k hk
    refine sub_eq_zero.mp ?_
    change A.co.δ (f - .const _ y) k = 0
    rw [map_sub, ContinuousMap.sub_apply, sub_eq_zero]
    exact ContinuousMap.ext fun i =>
      (const ⟨k,hk⟩ i).trans (DFunLike.congr_fun hy.symm ⟨k,hk⟩)
  · exact ContinuousMap.ext fun i => by simp [remd_app]
  · intro ht
    have nt : ‖t‖ ≤ ‖f‖ := by
      rw [t.norm_le (norm_nonneg _)]
      intro k
      exact le_trans ((A.co.δ f k).norm_coe_le_norm 1)
        (le_trans ((A.co.δ f).norm_coe_le_norm k) (norm_delta (tight_co ht) f))
    apply cap_sub (le_mul_of_one_le_left (norm_nonneg _) hη.le)
    rw [one_mul] at ny
    have e := ny.trans (mul_le_mul_of_nonneg_left nt (zero_lt_one.trans hη).le)
    exact (ContinuousMap.norm_le _ ((norm_nonneg _).trans e)).mpr fun _ => e

variable [NormedSpace ℚ_[p] E]

-- Any cochain that's a cocycle modulo constants can be changed by a
-- constant-valued cochain to become a cocycle.
lemma lift_cross (n : C(Gp p,C(Gp p,E)))
    (hn : A.tailAct.Cross (fun g => remd (n g)))
    (η : ℝ) (hη : 1 < η) :
    ∃ m : C(Gp p,C(Gp p,E)), A.co.Cross m ∧
      (∀ g, remd (m g) = remd (n g)) ∧
      (A.Tight → ‖m‖ ≤ η * (η * ‖n‖)) := by
  let qn : C(Gp p,C(Gp p,E)) := ⟨fun g => remd (n g), by fun_prop⟩
  obtain ⟨y, x, hi, ny⟩ := S.tail.split (f:=qn) hn η hη
  let r := n - A.co.δ y
  let qr : C(Gp p,C(Gp p,E)) := ⟨fun g => remd (r g), by fun_prop⟩
  have ir' : A.tailAct.Infl (remd x) qr := by
    apply hi.map remd
    · intro g f; rw [remd_tail, remd_co]
    · intro g
      change remd (n g - A.co.δ y g) = remd (remd (n g) - A.tailAct.δ y g)
      simp only [δ_apply, map_sub, remd_twice, remd_tail]
  have ir : A.tailAct.Infl (remd (r (gamma p))) qr := by
    change A.tailAct.Infl (qr (gamma p)) qr
    rwa [ir'.val]
  obtain ⟨d, hd, qd, nd⟩ := S.lift_fixed _ ir.fixed η hη
  obtain ⟨f, hf⟩ := hd.exists_infl
  let qf : C(Gp p,C(Gp p,E)) := ⟨fun g => remd (f g), by fun_prop⟩
  rw [← qd] at ir
  have same : qf = qr :=
    (hf.map remd A.remd_co qf (fun _ => rfl)).unique ir
  refine ⟨f + A.co.δ y, ?_, ?_, ?_⟩
  · intro g h
    simp only [ContinuousMap.add_apply,map_add]
    rw [hf.cross, A.co.cross_delta]
    abel
  · intro g
    have h : remd (f g) = remd (n g - A.co.δ y g) := DFunLike.congr_fun same g
    rw [ContinuousMap.add_apply,map_add,h,map_sub,sub_add_cancel]
  · intro ht
    have hp := (zero_lt_one.trans hη).le
    rw [one_mul] at ny
    have nq : ‖qn‖ ≤ ‖n‖ := (qn.norm_le (norm_nonneg _)).mpr fun g =>
      (norm_remd _).trans (n.norm_coe_le_norm g)
    have nδ : ‖A.co.δ y‖ ≤ η * ‖n‖ :=
      (norm_delta (tight_co ht) y).trans (ny.trans (mul_le_mul_of_nonneg_left nq hp))
    have nr : ‖r‖ ≤ η * ‖n‖ :=
      cap_sub (le_mul_of_one_le_left (norm_nonneg _) hη.le) nδ
    refine cap_add (x:=f) (y:=A.co.δ y) ?_ ?_
    · exact (hf.bound (tight_co ht)).trans <| (nd ht).trans <|
        mul_le_mul_of_nonneg_left ((r.norm_coe_le_norm _).trans nr) hp
    · exact nδ.trans (le_mul_of_one_le_left (by positivity) hη.le)

/-- A 2-cocycle with soft coefficients is a coboundary. -/
lemma vanishing (z : C(Gp p × Gp p,E))
    (hz : ∀ g h k, A.a g (z (h,k)) - z (g*h,k) + z (g,h*k) - z (g,h) = 0)
    (η : ℝ) (hη : 1 < η) :
    ∃ f : C(Gp p,E), (∀ g h, A.a g (f h) - f (g*h) + f g = z (g,h)) ∧
      (A.Tight → ‖f‖ ≤ η * ‖z‖) := by
  let n : C(Gp p,C(Gp p,E)) := ⟨fun g => ⟨fun i => z (g,g⁻¹*i), by fun_prop⟩, by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun w : Gp p × Gp p => z (w.1,w.1⁻¹*w.2)
    fun_prop⟩
  have eff (g h) : A.co.a g (n h) - n (g*h) + n g = .const _ (z (g,h)) := by
    exact ContinuousMap.ext fun i => by
      change A.a g (z _) - z _ + z _ = z _
      rw [mul_inv_rev,mul_assoc]
      have e := hz g h (h⁻¹*(g⁻¹*i))
      rw [mul_inv_cancel_left, sub_eq_zero] at e
      exact e
  have hn : A.tailAct.Cross (fun g => remd (n g)) := by
    intro g h
    have e := congrArg remd (eff g h)
    have v : remd (ContinuousMap.const _ (z (g,h))) = (0 : C(Gp p,E)) :=
      ContinuousMap.ext fun _ => sub_self _
    rw [v,map_add,map_sub,remd_co] at e
    linear_combination (norm := abel) -e
  obtain ⟨m,hm,same,nm⟩ := S.lift_cross n hn (Real.sqrt η) (by simpa using Real.sqrt_lt_sqrt zero_le_one hη)
  let d := n - m
  have const (g i) : d g i = d g 1 := by
    apply sub_eq_zero.mp
    change remd (n g - m g) i = _
    rw [map_sub,same,sub_self]
    rfl
  let f : C(Gp p,E) := ⟨fun g => d g 1, by fun_prop⟩
  refine ⟨f, ?_, ?_⟩
  · intro g h
    have e : A.co.a g (d h) - d (g*h) + d g = .const _ (z (g,h)) := by
      rw [← eff]
      simp only [d,ContinuousMap.sub_apply,map_sub]
      rw [hm]
      abel
    have v := DFunLike.congr_fun e 1
    rw [ContinuousMap.add_apply,ContinuousMap.sub_apply,co_app,const h] at v
    exact v
  · intro ht
    have hp := (zero_lt_one.trans hη).le
    have nn : ‖n‖ ≤ ‖z‖ := (n.norm_le (norm_nonneg _)).mpr fun _ =>
      (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => z.norm_coe_le_norm _
    specialize nm ht
    rw [← mul_assoc, Real.mul_self_sqrt hp] at nm
    have nd : ‖d‖ ≤ η * ‖z‖ :=
      cap_sub (x:=n) (y:=m) (nn.trans (le_mul_of_one_le_left (norm_nonneg _) hη.le))
        (nm.trans (mul_le_mul_of_nonneg_left nn hp))
    rw [f.norm_le (by positivity)]
    exact fun g => ((d g).norm_coe_le_norm 1).trans ((d.norm_coe_le_norm g).trans nd)

end Soft
end Act
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
