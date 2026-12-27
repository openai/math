module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Gleam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Oculus

/-!
# A denominator for all clearances

On the oculus, a shift with cost k can be cancelled at the expense
of a denominator of exponent k(i): the spectator shifts are regular.
Hence we can find a single denominator working through all clearance
changes and widths.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] {S : Sense R p I}
variable {x y : Wrd I} {ps : List (Cut (STw p I))}
variable {f : S.slot x ps ⟶ S.slot y ps}
variable {i : I} {k l : I → ℕ}
variable {hx : (S.basis x).Clears k}
variable {hy : (S.basis y).Clears k}
variable {A : Matrix y.ι x.ι S.per.A} {a : S.per.A}
variable {M : Matrix y.ι x.ι (Brume p)}

open scoped SharedCat.Cut

variable {d : ℕ}
variable {μ : S.Moored (S.oculus i d) i}
variable {F : S.slot x (S.oculus i d) ⟶ S.slot y (S.oculus i d)}

private lemma cutback {u v : Sat (S.slot x ps) (S.slot y (S.oculus i d)) (S.net.cost l).val}
    (μ : S.Moored (S.oculus i d) i)
    (h : u.relax (S.net.cost_mono (show l ≤ l+k from le_self_add)) =
      v.relax (S.net.cost_mono (show l ≤ l+k from le_self_add))) :
    u.append (lam μ y (S.per.z^k i)) = v.append (lam μ y (S.per.z^k i)) := by
  apply Sat.ext
  intro s t le
  obtain ⟨e,he⟩ := lam_trailing μ y (k i) t
  rw [Sat.append_app, Sat.append_app, he, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ e.hom) ?_
  let a := k i • S.net.c i
  let b := S.net.off {i} k
  let z := t + a.val + b.val
  let w := homOfLE (show t+a.val ≤ z from le_add_of_nonneg_right b.2)
  have : Mono ((S.slot y (S.oculus i d)).map w) := (S.reg_off_oculus i d y k).mono_map w le_rfl
  rw [← cancel_mono ((S.slot y (S.oculus i d)).map w), u.post, v.post, u.post, v.post]
  have le' : s + (S.net.cost (l+k)).val ≤ z := by
    rw [S.net.cost_add, ← S.net.one_add_off i k]
    change s + ((S.net.cost l).val + (a.val+b.val)) ≤ t+a.val+b.val
    rw [← add_assoc, add_assoc t]
    gcongr
  exact congrArg (fun f => f.app s z le') h

lemma Glint.trim (hf : Glint F hx hy μ A a)
    (lx : (S.basis x).Clears l) (ly : (S.basis y).Clears l) :
    Glint F lx ly μ (S.per.z^k i • A) (S.per.z^k i * a) := by
  intro j
  have eq := hf.grow (show k ≤ l+k from le_add_self) j
  have el : l ≤ l+k := le_self_add
  simp only [← S.relax_η x (S.oculus i d) l _ lx _ el, ← S.relax_η y _ l _ ly _ el,
    Sat.relax_prepend, Sat.relax_append, ← Sat.relax_sum] at eq
  rw [lam_mul, ← Sat.append_append, cutback μ eq, Sat.sum_append]
  exact Finset.sum_congr rfl fun u _ => by
    rw [Matrix.smul_apply, smul_eq_mul, lam_mul, Sat.append_append]

/-- Arbitrary sufficiently large denominator and arbitrary clearance:
glint lifts to each oculus. -/
lemma Tints.glimpse (hf : S.Tints i f M) (hx : (S.basis x).Clears k)
    (hy : (S.basis y).Clears k) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ A, S.Glimmer i M A (S.per.z^n) ∧
      ∀ d, ∀ h : S.Restr (S.oculus i d) ps,
        ∃ F, S.res x h ≫ f = F ≫ S.res y h ∧
          Glint F hx hy (S.moored_oculus i d) A (S.per.z^n) := by
  obtain ⟨m,A,ha,l,lx,ly,r⟩ := hf.gleam
  filter_upwards [Filter.eventually_ge_atTop (l i + m)] with n hn
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm _ c, pow_add, pow_add]
  refine ⟨_, (ha.scale _).scale _, fun d h => ?_⟩
  obtain ⟨F,e,t⟩ := r _ (S.moored_oculus i d) h
  exact ⟨F,e,(t.trim hx hy).scale _⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
