module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Coord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PrefixBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Grading
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.System
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMWeight.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Composition and propagation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol

universe w w' v u₀

namespace BSD.P6

variable {I : Type*} {x y z : I → RList} {u : I → ℝ}

def PFormat.grading (h : PFormat u x) : Grading u (fun i => (x i).ι) where
  deg i := (x i).d
  finite i n := inferInstanceAs (Finite ((x i).cut n))
  moderate := Moderate.congr h (fun p => congrArg Nat.cast
    (Nat.card_eq_fintype_card (α := (x p.1).cut p.2)).symm)

namespace PCoord

abbrev src (e : PCoord z x) (m : y e.i) : PCoord y x := ⟨e.i, m, e.col⟩

abbrev tgt (e : PCoord z x) (m : y e.i) : PCoord z y := ⟨e.i, e.row, m⟩

end PCoord

namespace PMatrix


lemma column_grade (hx : PFormat u x) (d : ∀ i, x i → ℝ) (hd : ∀ i m, 0 ≤ d i m)
    {R p : I → ℝ} (hR : Moderate u R) (hR0 : ∀ i, 0 < R i) (hp : Moderate u p)
    (hg : ∀ i m, (x i).d m ≤ d i m + p i) :
    ∃ G : Grading u (fun i => (x i).ι),
      (∀ i m, G.deg i m ≤ d i m / R i) ∧
      Moderate G.param (fun a => (x a.1).d a.2) := by
  let n i m := ⌊d i m / R i⌋₊
  have hm : Moderate (fun a : Σ i, (x i).ι => |u a.1| + ell (n a.1 a.2))
      (fun a => (x a.1).d a.2) := by
    refine Moderate.of_le' (f := fun a => (n a.1 a.2 + 1) * R a.1 + p a.1)
      (by growth_bound) ?_
    rintro ⟨i,m⟩
    rw [Nat.abs_cast]
    exact (hg i m).trans (add_le_add (((div_lt_iff₀ (hR0 i)).mp
      (Nat.lt_floor_add_one _)).le) le_rfl)
  exact ⟨hx.grading.regrade n hm,
    fun i m => Nat.floor_le (div_nonneg (hd ..) (hR0 _).le), hm⟩


private lemma slack {A K R f g h m : ℝ} (hA : 0 < A) (hK : 0 < K) (hR : 0 < R)
    (hf : 0 ≤ f) (hh : h ≤ A * (f + g)) (hm : m ≤ g / (2*K*R)) :
    -f / (K*R) + -g / (K*R) ≤ -h / (2*A*K*R) - m := by
  calc
    _ ≤ -(A * (f + g)) / (2*A*K*R) - g / (2*K*R) := by field_simp; linarith
    _ ≤ _ := by gcongr

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]
variable {W : C} {b : PBase W I} {a s A K : ℝ}
  {F : PMatrix (End (Formal.of W)) y x} {G : PMatrix (End (Formal.of W)) z y}
  {f : PCoord y x → ℝ} {g : PCoord z y → ℝ} {h : PCoord z x → ℝ}

section
variable [CostLinear ℝ C]


/-- Composition estimate for decay profiles `f,g,h`, assuming the profile on
the second arrow is strong enough to sum over the middle index. -/
lemma Bound.mul (hG : G.Bound b s g K) (hF : F.Bound b a f K) (hy : PFormat b.u y)
    (hK : 0 < K) (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, drop s t ≤ g t) (hA : 1 ≤ A)
    (hh : ∀ e m, h e ≤ A * (f (e.src m) + g (e.tgt m))) :
    (G * F).Bound b (a+s) h (2*A*K) := by
  have hR : Moderate (PCoord.param b.u) (fun e : PCoord z x => 2*K*b.rate e.i) :=
    (Moderate.const ..).mul ((b.moderate_rate.comp PCoord.i).mono (PCoord.poly_i _))
  have hp : Moderate (PCoord.param b.u) (fun e : PCoord z x => Real.exp (-s) * e.dy) :=
    (Moderate.const ..).mul (PCoord.moderate_dy _)
  obtain ⟨D,hD,hm⟩ := column_grade
    (hy.reindex (fun e : PCoord z x => e.i) (PCoord.poly_i b.u))
    (fun e m => g (e.tgt m)) (fun _ _ => (drop_nonneg ..).trans (hg _)) hR
    (fun e => by have := b.rate_pos e.i; positivity) hp
    (fun e m => sub_le_iff_le_add.mp ((le_max_left _ 0).trans (hg (e.tgt m))))
  have hi := ((PCoord.poly_i b.u).comp Sigma.fst).mono D.poly_base
  have hx := ((PCoord.moderate_dx b.u).comp Sigma.fst).mono D.poly_base
  have hz := ((PCoord.moderate_dy b.u).comp Sigma.fst).mono D.poly_base

  let r (p : Σ e : PCoord z x, (y e.i).ι) := p.1.src (y := y) p.2
  let t (p : Σ e : PCoord z x, (y e.i).ι) := p.1.tgt (y := y) p.2
  have hf' := (hF.pm.reindex r).mono (PCoord.of_poly r hi hx hm)
  have hg' := (hG.pm.reindex t).mono (PCoord.of_poly t hi hm hz)
  unfold Bound
  refine PMWeight.tsum (F := fun (e : PCoord z x) m =>
    (G e.i e.row m * F e.i m e.col : End (Formal.of W))) D ?_
  refine ((hf'.comp hg').of_le ?_).relax (fun _ => le_rfl) ?_
  · exact fun p => slack (by positivity) hK (b.rate_pos _) (hf _)
      (hh p.1 p.2) (hD p.1 p.2)
  · intro p
    change K * b.roof p.1.i + K * b.roof p.1.i ≤ _
    rw [← add_mul, ← two_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by norm_num) hA) hK.le) (b.roof_pos _).le


lemma Decay.mul (hG : G.Decay b s g) (hF : F.Decay b a f) (hy : PFormat b.u y)
    (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, drop s t ≤ g t) (hA : 1 ≤ A)
    (hh : ∀ e m, h e ≤ A * (f (e.src m) + g (e.tgt m))) :
    (G * F).Decay b (a+s) h := by
  obtain ⟨L,hL,hs,hG⟩ := hG
  obtain ⟨K,hK,ha,hF⟩ := hF
  have hg₀ t := (drop_nonneg ..).trans (hg t)
  have ho : K+L ≤ 2*A*max K L := calc
    _ ≤ 2 * max K L := by rw [two_mul]; gcongr <;> simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hA)
      (by positivity)
  exact ⟨_, (by linarith : 1 ≤ K+L).trans ho, (add_le_add ha hs).trans ho,
    (hG.mono hg₀ (by positivity) (le_max_right _ _)).mul
      (hF.mono hf (by positivity) (le_max_left _ _)) hy (by positivity) hf hg hA hh⟩

end


lemma drop_triangle (a s : ℝ) (e : PCoord z x) (m : y e.i) :
    drop (a+s) e ≤ max 1 (Real.exp (-a)) *
      (drop a (e.src m) + drop s (e.tgt m)) := by
  calc
    _ ≤ drop a (e.src m) + Real.exp (-a) * drop s (e.tgt m) := by
      apply max_le
      · rw [neg_add, Real.exp_add]
        calc
          _ = e.dx - Real.exp (-a) * (y e.i).d m +
              Real.exp (-a) * ((y e.i).d m - Real.exp (-s) * e.dy) := by ring
          _ ≤ _ := add_le_add (le_max_left ..)
            (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity))
      · exact add_nonneg (drop_nonneg ..) (mul_nonneg (by positivity) (drop_nonneg ..))
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left (drop_nonneg ..) (le_max_left ..))
        (mul_le_mul_of_nonneg_right (le_max_right ..) (drop_nonneg ..))

lemma dropF_triangle (e : PCoord z x) (m : y e.i) :
    dropF e ≤ dropF (e.src m) + dropF (e.tgt m) := by
  by_cases h : e.dy < e.dx
  · rw [dropF, _root_.ite_eq_left h]
    by_cases hm : (y e.i).d m < e.dx
    · rw [dropF, _root_.ite_eq_left hm]
      exact le_add_of_nonneg_right (dropF_nonneg _)
    · have hd := le_of_not_gt hm
      rw [dropF.eq_def (e.tgt m), _root_.ite_eq_left (h.trans_le hd)]
      exact (Nat.cast_le.mpr hd).trans (le_add_of_nonneg_left (dropF_nonneg _))
  · rw [dropF, _root_.ite_eq_right h]; exact add_nonneg (dropF_nonneg _) (dropF_nonneg _)


lemma Decay.scale (hF : F.Decay b a f) {f' : PCoord y x → ℝ} (hs : s ≤ a)
    (hA : 1 ≤ A) (hh : ∀ e, f' e ≤ A * f e) :
    F.Decay b s f' := by
  obtain ⟨K,hK,ha,hF⟩ := hF
  have hL := le_mul_of_one_le_left (show 0 ≤ K by positivity) hA
  refine ⟨_, hK.trans hL, (hs.trans ha).trans hL, ?_⟩
  refine (hF.pm.relax (fun _ => hs)
    (fun e => mul_le_mul_of_nonneg_right hL (b.roof_pos e.i).le)).of_le fun e => ?_
  have := b.rate_pos e.i
  field_simp
  linarith [hh e]

lemma Delay.decay_dropF_impl (hf : F.Delay b a) (ha : 0 < a) :
    F.Decay b 0 dropF := by
  have hp : 0 < 1 - Real.exp (-a) := sub_pos.mpr (by simpa using ha)
  refine hf.decay.scale ha.le
    ((one_le_inv₀ hp).mpr (sub_le_self _ (by positivity))) ?_
  intro e
  rw [← div_eq_inv_mul, le_div_iff₀ hp, dropF]
  split
  · next h =>
      refine le_trans ?_ (le_max_left ..)
      rw [mul_comm, sub_mul, one_mul]
      gcongr
  · simpa using drop_nonneg a e


variable [CostLinear ℝ C]

lemma Delay.mul_impl (hg : G.Delay b s) (hf : F.Delay b a) (hy : PFormat b.u y) :
    (G * F).Delay b (a+s) :=
  hg.decay.mul hf.decay hy (drop_nonneg _) (fun _ => le_rfl)
    (le_max_left ..) (drop_triangle a s)

lemma Decay.mul_dropF_impl (hg : G.Decay b 0 dropF) (hf : F.Decay b 0 dropF)
    (hy : PFormat b.u y) : (G * F).Decay b 0 dropF := by
  simpa only [add_zero] using hg.mul (h := dropF) hf hy dropF_nonneg
    drop_zero_le_dropF le_rfl (fun e m => by simpa using dropF_triangle e m)

end PMatrix
end BSD.P6

end OAI.NumberTheory.BirchSwinnertonDyer
