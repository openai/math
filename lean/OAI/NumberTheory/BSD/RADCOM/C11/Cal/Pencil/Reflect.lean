module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Beam
import OAI.NumberTheory.HeckeWeil.AR.Bary

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL.Pencil

open Sheet OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

section Pair

variable {k : Type*} [Field k]

/-- Reflection by kernel parity at two bits. -/
def BitFrame.refl (f : BitFrame k) (a b : Bool) : M₂ k :=
  if a = b then 1 else 1 - 2 * f.proj

lemma BitFrame.refl_sq (f : BitFrame k) (a b) : f.refl a b * f.refl a b = 1 := by
  unfold refl
  split
  · simp
  · simp [two_mul, sub_mul, mul_sub, add_mul, mul_add, BitFrame.proj_sq]
    abel

lemma BitFrame.refl_mul (f : BitFrame k) (a b c d) :
    f.refl a b * f.refl c d = f.refl (a ^^ c) (b ^^ d) := by
  have h := f.refl_sq false true
  simp [refl] at h
  cases a <;> cases b <;> cases c <;> cases d <;> simp [refl, h]

variable {L R L' R' : Type*}

namespace Separated

variable {f g : L → R → k}

theorem congr (hf : Separated f) (e : ∀ l r, f l r = g l r) : Separated g :=
  (funext fun l => funext (e l)) ▸ hf

theorem comp (hf : Separated f) (l : L' → L) (r : R' → R) :
    Separated (fun a b => f (l a) (r b)) := by
  induction hf with
  | prod x y => exact prod (fun a => x (l a)) (fun b => y (r b))
  | add _ _ h k => exact h.add k

theorem ite_left (p : L → Prop) [DecidablePred p] (hf : Separated f) (hg : Separated g) :
    Separated fun l r => if p l then f l r else g l r :=
  (((left fun l => if p l then 1 else 0).mul (hf.sub hg)).add hg).congr fun l r => by
    split <;> simp

theorem ite_right (p : R → Prop) [DecidablePred p] (hf : Separated f) (hg : Separated g) :
    Separated fun l r => if p r then f l r else g l r :=
  (((right fun r => if p r then 1 else 0).mul (hf.sub hg)).add hg).congr fun l r => by
    split <;> simp

end Separated

private lemma sep_refl (F : L → R → BitFrame k) (i j : Bool)
    (hs : Separated fun l r => (F l r).proj i j) :
    Separated fun l : L × Bool => fun r : R × Bool =>
      (F l.1 r.1).refl l.2 r.2 i j := by
  have a := Separated.left (R := R × Bool) fun _ : L × Bool => (1 : M₂ k) i j
  have b := a.sub ((hs.add hs).comp Prod.fst Prod.fst)
  refine (Separated.ite_left (fun l => l.2) (Separated.ite_right (fun r => r.2) a b)
    (Separated.ite_right (fun r => r.2) b a)).congr ?_
  rintro ⟨l, _|_⟩ ⟨r, _|_⟩ <;> simp [BitFrame.refl, two_mul]

end Pair

def Bits.toggle {I : Type*} (a : Bits I) : Bits I ≃ Bits I where
  toFun b := (fun i => a.1 i ^^ b.1 i, fun j => a.2 j ^^ b.2 j)
  invFun b := (fun i => a.1 i ^^ b.1 i, fun j => a.2 j ^^ b.2 j)
  left_inv b := by ext <;> simp
  right_inv b := by ext <;> simp

namespace Beam

variable {C : Sheet} {V : C.Ob} {I Λ Ξ k : Type} [Fintype I] [DecidableEq I]
  [Field k] [Algebra k V.End] {P : Probe V I Λ Ξ k} {π : Λ → Equiv.Perm I}
variable (D : Beam P π)

def reflection (a : Bits I) (w : Λ × Ξ) : BitMat I k :=
  leftTensor fun i => (D.f i w).refl (a.1 i) (a.2 (π w.1 i))

def LowCost (n : ℕ) : Prop :=
  ∀ a, Cost π n (D.reflection a)

lemma reflection_mul (a b) :
    D.reflection a * D.reflection b = D.reflection (Bits.toggle a b) := by
  funext w
  simp only [Pi.mul_apply, reflection, ← leftTensor_mul, BitFrame.refl_mul]
  rfl

lemma reflection_unit (a) : IsUnit (P.lift (D.reflection a)) := by
  have e : D.reflection a * D.reflection a = 1 := by
    funext w
    simp only [Pi.mul_apply, reflection, ← leftTensor_mul, BitFrame.refl_sq, leftTensor_one]
    rfl
  exact (isUnit_iff_exists.mpr ⟨_, e, e⟩).map _

lemma reflection_left (i) :
    ∃ a, P.lift (D.reflection a) = 1 - 2 * (D.mask i).p := by
  use (fun j => decide (j = i), fun _ => false)
  rw [mask_p, ← map_ofNat P.lift, ← map_one P.lift, ← map_mul, ← map_sub]
  refine congrArg P.lift (funext fun w => ?_)
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.ofNat_apply, proj]
  rw [← map_ofNat (wire i), ← map_one (wire i), ← map_mul, ← map_sub, wire_eq]
  refine congrArg leftTensor (funext fun j => ?_)
  by_cases h : j = i <;> simp [BitFrame.refl, h]

lemma reflection_right (t : I → Bool) (j) :
    ∃ a, P.lift (D.reflection a) = 1 - 2 * P.lift (D.rightMask Finset.univ t j) := by
  use (fun _ => false, fun i => decide (i = j))
  rw [← map_ofNat P.lift, ← map_one P.lift, ← map_mul, ← map_sub]
  refine congrArg P.lift (funext fun w => ?_)
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.ofNat_apply, rightMask_univ, proj]
  rw [← map_ofNat (wire ((π w.1).symm j)), ← map_one (wire ((π w.1).symm j)),
    ← map_mul, ← map_sub, wire_eq]
  refine congrArg leftTensor (funext fun i => ?_)
  simp only [BitFrame.refl, ← Equiv.eq_symm_apply]
  by_cases h : i = (π w.1).symm j <;> simp [h]

open scoped BigOperators
variable [C.Length] [C.Complete]

private def orbit (x : V.Flag) (a : Bits I) : V.Flag :=
  actF (P.lift (D.reflection a)) x

private def auxiliary (x : V.Flag) : V.Flag := bar (D.orbit x)

private lemma auxiliary_stable (x : V.Flag) (a) :
    StableF (P.lift (D.reflection a)) (D.auxiliary x) := by
  have ht (b) :
      D.orbit x (Bits.toggle a b) = actF (P.lift (D.reflection a)) (D.orbit x b) := by
    rw [orbit, ← D.reflection_mul, map_mul]
    exact actF_mul (D.reflection_unit a) (D.reflection_unit b) _
  let y := actF (P.lift (D.reflection a)) (D.auxiliary x)
  have eq : D.auxiliary x = y := by
    apply bar_eq
    calc
      barCost (D.orbit x) y = 𝔼 b, dist (D.orbit x (Bits.toggle a b)) y ^ 2 := by
        rw [barCost, Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
        rw [(Bits.toggle a).sum_comp (fun b => dist (D.orbit x b) y ^ 2)]
      _ ≤ barCost _ _ := by
        refine Finset.expect_le_expect fun b _ => ?_
        rw [ht]
        exact (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (dist_actF_le (D.reflection_unit a) ..)
  intro t
  have he := congrArg (fun z => cut z t) eq
  simp only [y, cut_actF (D.reflection_unit a)] at he
  exact he.ge

variable [CharZero k]

private lemma sync_of_sign (x : V.Flag) (p : V.End)
    (h : ∃ a, P.lift (D.reflection a) = 1 - 2 * p) : StableF p (D.auxiliary x) := by
  obtain ⟨a, ha⟩ := h
  intro t
  have hs := D.auxiliary_stable x a t
  rw [ha] at hs
  have k' := Stable.sub (act_one _).le hs
  rw [sub_sub_cancel] at k'
  have h2 : IsUnit (2 : V.End) := by
    rw [← map_ofNat (algebraMap k V.End)]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : k) ≠ 0)).map _
  have fix (U : Lat V) : act 2 U = U :=
    eq_of_len_eq (by rw [← one_add_one_eq_two]; exact Stable.add (act_one U).le (act_one U).le) (len_act_unit h2 U)
  rwa [Stable, act_mul, fix] at k'

theorem exists_sync {n} (h : D.LowCost n) {x : V.Flag} (hx : P.Seed x) :
    ∃ y, (∀ t, D.Sync Finset.univ t y) ∧ dist x y ≤ n * Real.sqrt (P.disp π x) := by
  refine ⟨D.auxiliary x, fun t => ⟨fun i _ => ?_, fun j => ?_⟩, ?_⟩
  · exact D.sync_of_sign x _ (D.reflection_left i)
  · exact D.sync_of_sign x _ (D.reflection_right t j)
  have ht := bar_dist (fun _ => x) (D.orbit x)
  rw [bar_const] at ht
  refine ht.trans ?_
  conv_rhs => rw [← Fintype.expect_const (ι := Bits I) ((n:ℝ) * _)]
  exact Finset.expect_le_expect fun a _ => P.dist_le π hx (h a)

end Beam

/-- Uniform bound on the cost for any beam implementing
the given two-input kernel projector. -/
theorem exists_cost {L R : Type*} {k : Type} [Field k] [CharZero k]
    (F : L → R → BitFrame k) (hs : ∀ i j, Separated fun l r => (F l r).proj i j) :
    ∃ n, ∀ {I Λ Ξ : Type} [Fintype I] [DecidableEq I] {C : Sheet} {V : C.Ob}
      [Algebra k V.End] {P : Probe V I Λ Ξ k} {π : Λ → Equiv.Perm I}
      (D : Beam P π) (l : Ξ → I → L) (r : Ξ → I → R),
      (∀ i w, (D.f i w).proj = (F (l w.2 i) (r w.2 (π w.1 i))).proj) →
      D.LowCost n := by
  obtain ⟨n, hn⟩ := involution_cost
    (fun (l : L × Bool) (r : R × Bool) => (F l.1 r.1).refl l.2 r.2)
    (fun i j => sep_refl F i j (hs i j))
    (fun _ _ => BitFrame.refl_sq ..)
  use n
  intro I Λ Ξ _ _ C V _ P π D l r he a
  unfold Beam.reflection BitFrame.refl
  simp_rw [he]
  exact hn π (fun x i => (l x i, a.1 i)) (fun x j => (r x j, a.2 j))

end OAI.NumberTheory.BSD.RADCOM.C11.CAL.Pencil
