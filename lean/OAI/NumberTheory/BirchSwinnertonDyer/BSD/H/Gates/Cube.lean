module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Deposit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Cubic.CubicVote
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.DepositRun

noncomputable section

/-!
# Cubic power

With selector threshold 1/3, take the total of deposits minus three
times the deposits voting 0. Outside balance this subtraction restores
exactly the total discrepancy, because any vote slice contributes
equally there (by symmetry of the residual's low cutoffs).
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates

namespace Cubic

variable {R : Type} [CommRing R] [Spectra R] {k : Knob} {I J : Band}
variable {α ι : Type} [Fintype ι] {x : α → R} {frac : ι → Frac} {out}
variable (L : Law k I x frac out)

lemma low_same (k : Knob) (I c) (x : R) (i j : Slot) :
    k.residual I c (fun a => low k.h I i a x) =
      k.residual I c (fun a => low k.h I j a x) := by
  rw [k.residual_eval,k.residual_eval,prod_slot i,prod_slot j,sum_slot i,sum_slot j]
  have e (a : Slot) :
      a+1+1=a+2 ∧ a+1+2=a ∧ a+2+1=a ∧ a+2+2=a+1 :=
    by fin_cases a <;> decide
  simp [e,low]

lemma sum_delta (q : Triple α) (ops : Triple (R →+ R)) (J : Band) :
    ∑ d, delta L d q J ops =
      listen I (k.residual I L.cue (fun j => ops j (x (q j)))) -
      listen I (k.residual I L.cue (fun j => ops j (listen J (x (q j))))) := by
  simp only [delta,Finset.sum_sub_distrib]
  rw [L.sum ops q]
  exact congrArg (_ - ·) (L.sum (fun j => (ops j).comp (listen J)) q)

variable [Spectral R]

def winners {ι : Type} [Fintype ι] (f : ι → Frac) (i : Slot) : Finset ι :=
  Finset.univ.filter (fun d => vote (f d) = i)

lemma triple_vote (ht : k.t = 1/3) (w : Spans 3 k.h I J) (a : α) :
    ∑ d, delta L d (fun _ => a) J (fun _ => .id R) =
    3 * ∑ d ∈ winners frac 0, delta L d (fun _ => a) J (fun _ => .id R) := by
  let g := fun d => delta L d (fun _ => a) J (fun _ => .id R)
  have eq (i) : ∑ d ∈ winners frac i, g d = ∑ d ∈ winners frac 0, g d := by
    simp only [g,winners,Finset.sum_filter,vote_rule L _ _ ht w,sum_delta]
    rw [low_same _ _ _ _ i 0,low_same _ _ _ _ i 0]
  change ∑ d, g d = 3 * ∑ d ∈ winners frac 0, g d
  calc
    _ = ∑ i : Slot, ∑ d ∈ winners frac i, g d := by
      simp only [winners,Finset.sum_filter]
      rw [Finset.sum_comm]
      simp
    _ = ∑ _ : Slot, ∑ d ∈ winners frac 0, g d :=
      Finset.sum_congr rfl (fun i _ => eq i)
    _ = _ := by simp [Slot]

def recipe {ι R : Type} [Fintype ι] [CommRing R]
    (f : ι → Frac) (y : ι → R) :=
  (∑ d, y d) - 3 * (∑ d ∈ winners f 0, y d)

lemma cut_formula (ht : k.t = 1/3) (w : Spans 3 k.h I J) (a : α) :
    listen I (recipe frac (fun d => out d (fun _ => a))) =
    listen I (k.residual I L.cue (fun _ => listen J (x a))) -
      3 * ∑ d ∈ winners frac 0, L.form d (fun i => listen J (L.part d i a)) := by
  have m (v : R) : listen I (3*v) = 3*listen I v := by
    rw [show (3:R)=1+1+1 by ring]
    simp [add_mul]
  rw [recipe,map_sub,L.sum_pay (fun _ => a),m,map_sum]
  simp only [L.pay]
  have eq := triple_vote L ht w a
  rw [sum_delta] at eq
  simp only [AddMonoidHom.id_apply,delta,Finset.sum_sub_distrib,mul_sub] at eq
  exact sub_eq_sub_iff_sub_eq_sub.mpr eq

include L in
lemma cube_ink (ht : k.t = 1/3) (w : Spans 3 k.h I J)
    (a : α) (g : ScaleInk R) (hx : g 1 (listen J (x a))) :
    ∃ z, g 3 z ∧
      listen I (recipe frac (fun d => out d (fun _ => a))) =
        listen I ((listen J (x a))^3 + 3*z) := by
  let b := listen J (x a)
  let u := k.kernel I L.cue b (b*b)
  let v := ∑ d ∈ winners frac 0, L.form d (fun i => listen J (L.part d i a))
  have r : k.residual I L.cue (fun _ => b) = b^3 - 3*u := by
    simp [k.residual_eval,u,Slot]
  have hu : g 3 u :=
    (k.lace _ _).mix (g.mix 1 (1+1)) hx (g.mix 1 1 hx hx)
  have hv : g 3 v := by
    refine (g 3).sum fun d _ => ?_
    rw [show 3 = ∑ _ : Slot, (1:ℕ) by simp [Slot]]
    exact L.color d g _ _ (fun _ => L.part_ink hx _ _)
  refine ⟨-u-v,(g 3).sub ((g 3).neg hu) hv,?_⟩
  rw [show (listen J (x a))^3 + 3*(-u-v) = (b^3 - 3*u)-3*v by unfold b; ring,
    ← listen_idem I (recipe ..),cut_formula L ht w,r,map_sub,listen_idem,
    ← map_sub]

end Cubic

variable {W : Type} [CommRing W] [Shop W]

namespace Cubic

lemma width {M : Clock W} {d} {ι} [Fintype ι] (f : ι → Frac)
    {y : ι → W} {A} (h : ∀ i, M.Fits d (y i) A)
    (hc : Fintype.card ι ≤ M d) (ha : 0 ≤ A) :
    Small (recipe f y) (A*M (d+1)) := by
  have sum (s : Finset ι) : Small (∑ i ∈ s, y i) (A*(M d)^2) := by
    refine (Shop.Small.sum (fun i (_ : i ∈ s) => (h i).small)).mono ?_
    rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm,sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (Finset.card_le_univ _)).trans hc) (M.nn _)) ha
  have v := (sum Finset.univ).sub ((sum (winners f 0)).natCast_mul 3)
  norm_num only [Nat.cast_ofNat] at v
  refine v.mono ?_
  calc
    _ = A*(4*M d ^ 2) := by ring
    _ ≤ A*(M d)^3 := by
      rw [pow_succ' _ 2]; gcongr; linarith [M.huge d]
    _ ≤ _ := mul_le_mul_of_nonneg_left (M.step (by omega) (by decide)) ha

end Cubic

public theorem cube_run {M : Clock W} {d} {x : W} {B}
    (hx : M.Fits d x B) {h} (hf : Fine h) (hh : 1 / M d ≤ h) :
    M.Run d (d+153) (fun u =>
      ∃ y, Small y (B^3*M (d+154)) ∧ ∀ t ∈ u, Power 3 h (t x) (t y)) := by
  let k : Knob := ⟨1/3,h,le_rfl,by norm_num,hf.1,hf.2.trans (by norm_num)⟩
  refine (run_deposits k hh (by simpa using M.one d) (fun _ : Unit => hx)).map ?_
  rintro u ⟨H,c,f,hv⟩
  let q : Triple Unit := fun _ => ()
  refine ⟨Cubic.recipe H.frac (fun i => H.out i q), ?_, ?_⟩
  · have w (i) : M.Fits (d+153) (H.out i q) (B^3) := by simpa [Slot] using f i q
    exact Cubic.width _ w c (pow_nonneg hx.nom.nn _)
  · intro t ht I hi J w g hg
    obtain ⟨L⟩ := hv t ht I hi
    obtain ⟨z,hz,e⟩ := Cubic.cube_ink L rfl w () g hg
    exact ⟨z,hz,by simpa [q,Cubic.recipe,map_ofNat] using e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
