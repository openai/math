module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness.Action
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness.Correction
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# Calibrating discrepancy

Here we assume all required scalar discrepancy properties on
irreducible types, and deduce alignment, using the prepared weight
basis. The input `Rates` does not mention weights, and summarizes
what we will obtain using twisted trace comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {G P : Roof Γ}

/-- Laws on discrepancy d(f,x), relevant for x fixed by f.
The last law will place the chosen subgroup on the class relation.
The pair and cycle laws come from multiplicity one in tensor traces. -/
structure Rates (D : Frame G P) (d : D.F → UDual G.ker → Circle) : Prop where
  cont (x : UDual G.ker) : ContinuousOn (fun f => d f x) {f | act (D.L f) x = x}
  mul (f b : D.F) (x : UDual G.ker) : act (D.L f) x = x → act (D.L b) x = x →
    d (f*b) x = d f x * d b x
  conj (f b : D.F) (x : UDual G.ker) : act (D.L f) x = x →
    d (b*f*b⁻¹) (act (D.L b) x) = d f x
  diag (y : G.ker) (x : UDual G.ker) : d (D.diag y) x = 1
  right (z : G.ker) (hz : z ∈ Subgroup.center _) (x : UDual G.ker) :
    x.char z = (d (D.right z hz) x : ℂ) * x.char 1
  pair (f : D.F) (x y z : UDual G.ker) :
    act (D.L f) x = x → act (D.L f) y = y → act (D.L f) z = z →
    Once z (fun h => x.char h * y.char h) →
    d f z = d f x * d f y
  cycle (f : D.F) (x z : UDual G.ker) (n : ℕ) : 0 < n →
    act ((D.L f)^n) x = x → act (D.L f) z = z →
    Once z (fun h => ∏ i : Fin n, (act ((D.L f)^i.val) x).char h) →
    d f z = d (f^n) x
  pin (f : D.F) : (∀ x, act (D.L f) x = x → d f x = 1) →
    ∀ p : P, D.r (D.L f) p → ∃ c : P, P.π c = 1 ∧ p = c * D.R f * c⁻¹

namespace Rates

variable {I : Type} [Fintype I] (M : MapSheet G I)

private def rep (v : I → ℤ) : UDual G.ker := by
  classical
  exact if h : Dom M.r v then ((M.dom v).mpr h).choose else
    ((M.dom 0).mpr (fun _ _ => le_rfl)).choose

private lemma weight {v} (hv : Dom M.r v) : M.wt (rep M v) = v := by
  rw [rep, dite_eq_left hv]
  exact ((M.dom v).mpr hv).choose_spec

private def fundamental (i : I) := rep M (basisWt i)

private lemma fund (i : I) : M.wt (fundamental M i) = basisWt i :=
  weight M (fun _ _ => bw_nonneg ..)

private def perm (g : G) := (M.perm g).choose

private lemma transport (g : G) x i :
    M.wt (act g x) (perm M g i) = M.wt x i :=
  (M.perm g).choose_spec.2.2 x _ (conjTo_act g x) i

private lemma move (g : G) (i : I) :
    act g (fundamental M i) = fundamental M (perm M g i) := by
  apply M.inj; ext j
  obtain ⟨j, rfl⟩ := (perm M g).surjective j
  rw [transport, fund, fund, bw_perm]

private lemma fund_inj : Function.Injective (fundamental M) := by
  classical
  intro i j e
  have k := congrArg M.wt e
  rw [fund, fund] at k
  simpa [bw_apply] using congrFun k i

private def perms : G →* Equiv.Perm I where
  toFun := perm M
  map_one' := by
    ext i
    apply fund_inj M
    rw [← move, act_one, Equiv.Perm.one_apply]
  map_mul' g h := by
    ext i
    apply fund_inj M
    rw [← move, act_mul, move _ h, move, Equiv.Perm.mul_apply]

variable {D : Frame G P} {d : D.F → UDual G.ker → Circle} (hd : Rates D d)

private lemma fixed (g : G) (x) :
    Fixed (perms M g) (M.wt x) ↔ act g x = x := by
  constructor
  · intro h
    apply M.inj; ext j
    obtain ⟨j, rfl⟩ := (perm M g).surjective j
    exact (transport M g x j).trans (h j).symm
  · intro h i
    simpa only [h] using! transport M g x i

private lemma fixed_rep (g : G) {v} (hv : Dom M.r v) (fv : Fixed (perms M g) v) :
    act g (rep M v) = rep M v := by
  rwa [← fixed M, weight M hv]

private lemma fixed_fund (g : G) (i : I) (h : perms M g i = i) :
    act g (fundamental M i) = fundamental M i :=
  (move M g i).trans (congrArg _ h)

private lemma cartan_pair (x y z : UDual G.ker) (e : M.wt z = M.wt x + M.wt y) :
    Once z (fun h => x.char h * y.char h) := by
  have := M.cartan (J := Fin 2) z ![x, y] (by simpa [Fin.sum_univ_two] using e)
  simpa [Fin.prod_univ_two] using this

variable [IsTopologicalGroup Γ] [T2Space Γ] [CompactSpace Γ]
    [TotallyDisconnectedSpace Γ] [IsLie G.ker]

include hd

private lemma discipline :
    Disciplined ((perms M).comp D.L.toMonoidHom) M.r M.α (fun f v => d f (rep M v)) where
  local_perm := by
    have : IsLocallyConstant (perms M : G → _) := by
      intro S
      convert local_act (G := G) (act '' ((perms M) ⁻¹' S)) using 1
      ext g
      constructor
      · exact fun h => ⟨g, h, rfl⟩
      · rintro ⟨g', h, e⟩
        have k : perms M g' = perms M g := by
          change perm M g' = perm M g
          ext i
          apply fund_inj M
          rw [← move, ← move, e]
        exact show perms M g ∈ S from k ▸ (show perms M g' ∈ S from h)
    exact fun S => (this S).preimage D.L.continuous
  preserve f := (M.perm (D.L f)).choose_spec.1
  compat f := (M.perm (D.L f)).choose_spec.2.1
  independent := M.independent
  cont i := (hd.cont (fundamental M i)).mono (fun _ h => fixed_fund M _ i h)
  mult f b i hf hb := hd.mul _ _ _ (fixed_fund M _ i hf) (fixed_fund M _ i hb)
  conj f b i h := by
    simpa only [move] using! hd.conj f b (fundamental M i) (fixed_fund M _ i h)
  add f u v hu hv fu fv := by
    have h : Dom M.r (u+v) := fun i hi => add_nonneg (hu _ hi) (hv _ hi)
    have fg : Fixed (perms M (D.L f)) (u+v) :=
      fun i => congrArg₂ (· + ·) (fu i) (fv i)
    apply hd.pair _ _ _ _ (fixed_rep M _ hu fu) (fixed_rep M _ hv fv) (fixed_rep M _ h fg)
    apply cartan_pair M
    rw [weight M h, weight M hu, weight M hv]
  cycle f i n hn hi := by
    let g := D.L f
    let s := perms M g
    let v := turn s i n
    have h : Dom M.r v := fun j _ => turn_nonneg ..
    have fg : Fixed s v := turn_fixed _ _ _ hi
    have mi (k : ℕ) : act (g^k) (fundamental M i) = fundamental M ((s^k) i) := by
      dsimp only [s]
      rw [← map_pow (perms M)]
      exact move ..
    change (s^n) i = i at hi
    have e := mi n
    rw [hi] at e
    refine hd.cycle f _ (rep M v) n hn e (fixed_rep M _ h fg) ?_
    apply M.cartan
    rw [weight M h]
    change v = ∑ j : Fin n, M.wt (act (g^j.val) (fundamental M i))
    simp_rw [mi, fund]
    exact (Fin.sum_univ_eq_sum_range ..).symm
  second f i hi hh := by
    obtain ⟨y, e, u⟩ := M.second i hi _ (fund M i)
    rw [fund] at e
    have dom : Dom M.r (basisWt i + basisWt i - M.α i) :=
      (M.dom _).mp ⟨y, e⟩
    have pa := (M.perm (D.L f)).choose_spec.2.1 _ hi
    change ∀ j, M.α (perm M _ i) (perm M _ j) = M.α i j at pa
    change perm M (D.L f) i = i at hh
    rw [hh] at pa
    have fy : act (D.L f) y = y := by
      rw [← fixed M, e]
      intro j
      have bj := bw_perm (perm M (D.L f)) i j
      rw [hh] at bj
      exact congrArg₂ (· - ·) (congrArg₂ (· + ·) bj bj) (pa j)
    refine ⟨dom, ?_⟩
    rw [M.inj ((weight M dom).trans e.symm)]
    exact hd.pair _ _ _ _ (fixed_fund M _ i hh) (fixed_fund M _ i hh) fy u

theorem align (h : Prepared G) : Aligned G P D.r := by
  obtain ⟨I, hI, ⟨M⟩⟩ := h
  obtain ⟨c, hc⟩ := (discipline M hd).calibrate
  have hmul (f b : D.F) (i : I) :
      c (f*b) i = c f (perms M (D.L b) i) * c b i := hc.mul ..
  have one : c 1 = 1 := by
    funext i
    simpa using hmul 1 1 i
  -- Candidate graph: all phases trivial
  let B : Subgroup D.F := {
    carrier := {f | c f = 1}
    one_mem' := one
    mul_mem' := by
      intro f b hf hb
      simp only [Set.mem_ofPred_eq] at *
      funext i
      simp [hmul, hf, hb]
    inv_mem' := by
      intro f hf
      simp only [Set.mem_ofPred_eq] at *
      funext i
      simpa [one, hf] using (hmul f f⁻¹ i).symm
  }
  have render (f : D.F) (x : UDual G.ker) (hx : act (D.L f) x = x) :
      phase (c f) (M.wt x) = d f x := by
    have dom : Dom M.r (M.wt x) := (M.dom _).mp ⟨x, rfl⟩
    have k := hc.render f _ dom ((fixed M _ _).mpr hx)
    simpa only [M.inj (weight M dom)] using k
  have read f i (h : act (D.L f) (fundamental M i) = fundamental M i) :
      c f i = d f (fundamental M i) := by
    simpa only [fund, phase_bw] using render f _ h
  have pinned (f : D.F) (hf : f ∈ B) := hd.pin f (by
    intro x hx
    rw [← render f x hx, show c f = 1 from hf]
    simp [phase])
  have diag (x : G.ker) : D.diag x ∈ B :=
    show c (D.diag x) = 1 from funext fun i =>
      (read (D.diag x) i (act_ker x _)).trans (hd.diag ..)
  -- For vertical kernel, matching unit class suffices
  have trivial (f : D.F) (hf : f ∈ B) (hf' : D.L f = 1) : D.R f = 1 := by
    obtain ⟨p, k⟩ := D.pair.left 1
    obtain ⟨z, _, e⟩ := pinned f hf 1 (by rw [hf']; simpa using D.pair.pow k 0)
    simpa [mul_assoc] using congrArg (fun x => z⁻¹*x*z) e.symm
  apply D.finish B (isClosed_eq hc.cont continuous_const) _ diag trivial pinned
  intro g
  obtain ⟨f, hf⟩ := D.onto g
  -- Correct f by a central element realizing its phases
  obtain ⟨z, hz, zz⟩ := M.center (c f) (hc.clear f)
  let b := D.right z hz
  have eq : c b = c f := by
    funext i
    rw [read b i (act_one _)]
    let x := fundamental M i
    have hdim : 0 < x.dim := by
      simpa only [x.urep.dim_rep] using! (show 0 < x.urep.rep.dim from x.simple.dim_pos)
    have hn : x.char 1 ≠ 0 := by
      change x.urep.char 1 ≠ 0; rw [x.urep.char_one]; exact_mod_cast hdim.ne'
    have k := zz (fundamental M i)
    rw [hd.right z hz, fund, phase_bw] at k
    exact Subtype.ext (mul_right_cancel₀ hn k)
  refine ⟨f * b⁻¹, ?_, by simp [hf, show D.L b = 1 from rfl]⟩
  change c _ = 1
  funext i
  rw [hmul, ← eq, ← hmul, mul_inv_cancel, one]

end Rates
end OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness
