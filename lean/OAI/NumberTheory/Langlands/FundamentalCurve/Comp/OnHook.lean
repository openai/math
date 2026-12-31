module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Hook
public import OAI.NumberTheory.Langlands.Shutter.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic

/-!
# Promoting thin splitting to exact splitting

A primal tape carries a family of shutter cuts and some cuts X on the slots.
Both follow restrictions and crossings (shutter index may vary). If X
approximately splits by any shutter on thin boxes, we deduce it exactly
splits by any shutter on any box. The main ingredient is the generic
colength estimate through high slots, applied to two joins of cuts.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith JetLaw Shutter Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}

section
variable {D : R.G} (s : Shutter D)

def both (X) := gap ⊤ (X ⊔ s.lit) + gap ⊤ (X ⊔ s.dim)

lemma both_eq (X) :
    both s X = gap ⊤ ((X ⊔ s.lit) ⊓ (X ⊔ s.dim)) := by
  have e : X ⊔ s.lit ⊔ (X ⊔ s.dim) = ⊤ := by
    rw [sup_sup_sup_comm, s.lit_sup_dim,sup_top_eq]
  rw [both,gap,gap,gap,top_inf_eq,top_inf_eq,top_inf_eq]
  have h := rk_sup_add_rk_inf (X ⊔ s.lit) (X ⊔ s.dim)
  rw [e] at h
  linarith

lemma mask_eq (X) : ((X ⊔ s.lit) ⊓ (X ⊔ s.dim)) = X ⊔ s.castOn X := by
  rw [s.cast_eq, sup_inf_assoc_of_le _ (show X ≤ X ⊔ s.dim from le_sup_left)]

lemma keeps {X} : s.Keeps X ↔ gap ⊤ X ≤ both s X := by
  rw [both_eq,mask_eq,gap,gap,top_inf_eq,top_inf_eq,sub_le_sub_iff_left]
  constructor
  · intro h
    rw [sup_eq_left.mpr h]
  intro h
  exact sup_eq_left.mp (eq_of_le_of_rk_ge le_sup_left h).symm

lemma almost_keeps (X) {Y} (h : s.Keeps Y) :
    gap ⊤ X - rdist X Y ≤ both s X := by
  rw [both_eq,mask_eq,gap,top_inf_eq,gap,top_inf_eq]
  have g : gap (s.castOn X) X ≤ rdist X Y :=
    (gap_triangle _ (s.castOn Y) _).trans
      (add_le_add (Mor.gap_push ..) (gap_mono_left h X))
  rw [gap_eq, sup_comm] at g
  linarith

private lemma joint_gaps {ι : Type} {F : ι → R.G} {f : (i : ι) → Mor D (F i)}
    {p : Finset ι} (h : Joint p f)
    {U : Sb D} {V : (i : ι) → Sb (F i)}
    (g : ∀ i ∈ p, (f i).push U ≤ V i) :
    ∑ i ∈ p, gap ⊤ (V i) ≤ gap ⊤ U := by
  classical
  induction p using Finset.induction_on generalizing U with
  | empty => simpa using gap_nonneg ⊤ U
  | insert i p hi ih =>
    have k := Finset.mem_insert_self i p
    obtain ⟨A,a,e⟩ := h i k
    have r : gap ⊤ (V i) ≤ gap A U := by
      calc
        _ ≤ gap ((f i).push A) ((f i).push U) := by rw [a]; exact gap_anti_right (g i k) _
        _ ≤ _ := Mor.gap_push ..
    rw [Finset.sum_insert hi]
    refine le_trans (add_le_add r
      (ih (U := A ⊔ U) (h.subset (Finset.subset_insert ..)) ?_)) ?_
    · intro j hj
      have m : j ∈ insert i p := Finset.mem_insert_of_mem hj
      rw [Mor.push_sup]
      refine sup_le (le_trans (b := ⊥) ?_ bot_le) (g j m)
      rw [Mor.push_le_iff,Mor.pull_bot]
      exact e j m (by rintro rfl; exact hi hj)
    · rw [gap_eq,gap,top_inf_eq,gap,top_inf_eq]
      linarith

end

structure OnHook {Z : Type} (t : Tape P L) (w m : ℝ)
    (X : ∀ I, (t.S I w).Cut) (s : ∀ I, Z → Shutter (t.S I w).gen) : Prop where
  size (I) : gap ⊤ (X I) = m * I.mass
  slot {I J} : J ≤ I → (t.resG I J w).push (X I) ≤ X J
  lit {I J} (z) : J ≤ I → (t.resG I J w).push (s I z).lit ≤ (s J z).lit
  dim {I J} (z) : J ≤ I → (t.resG I J w).push (s I z).dim ≤ (s J z).dim
  jump (e : LowBox L) : ∀ᶠ p in cofinite, Hooks e w (X e.B) p (X (e.C p))
  track (e : LowBox L) (z) : ∀ᶠ p in cofinite, ∃ z',
    Hooks e w (s e.B z).lit p (s (e.C p) z').lit ∧
    Hooks e w (s e.B z).dim p (s (e.C p) z').dim
  thin (ε : ℝ) : 0 < ε →
    ∃ δ > (0 : ℝ), ∀ I z, I.band.len ≤ δ → I.age ≤ δ →
      ∃ Y, (s I z).Keeps Y ∧ rdist (X I) Y ≤ ε * I.mass

namespace OnHook

variable {Z : Type} {w m : ℝ} {X : ∀ I, (t.S I w).Cut} {s : ∀ I, Z → Shutter (t.S I w).gen}
  (h : OnHook t w m X s) (v : t.Valid)

variable [EvalRank] [Ambient R] [IsDense R] [GermExactAPI] [HighAPI] {γ : ReturnGerm P}

include h v

lemma high (g : γ.Good) (e : LowBox L) (z : Z) (r : ℝ)
    (low : ∀ p z, r * (e.C p).mass ≤ both (s (e.C p) z) (X (e.C p))) :
    e.d * (r * (e.h * e.B.band.len)) ≤
      e.h * e.B.band.upper * both (s e.B z) (X e.B) := by
  have : Nonempty Z := ⟨z⟩
  obtain ⟨u,hu,ku⟩ := eventually_iff_exists_mem.mp (h.track e z)
  choose! d kd using ku
  have m := γ.tendsto_prime.eventually ((h.jump e).and (show ∀ᶠ p in cofinite, p ∈ u from hu))
  obtain ⟨a,A,al⟩ := hook e w v g (X _) (s _ z).lit (fun p => X _) (fun p => (s _ (d p)).lit)
    (m.mono fun _ k => ⟨k.1,(kd _ k.2).1⟩)
  obtain ⟨b,B,bl⟩ := hook e w v g (X _) (s _ z).dim (fun p => X _) (fun p => (s _ (d p)).dim)
    (m.mono fun _ k => ⟨k.1,(kd _ k.2).2⟩)
  rw [both,mul_add]
  refine le_trans (ge_of_tendsto (al.add bl) (Eventually.of_forall fun i => ?_))
    (add_le_add A B)
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ e.nonneg
  simpa [both,Box.mass,LowBox.C] using low i.2.1 (d i.2.1)

lemma narrow (g : γ.Good) {r} (k : r < m) :
    ∃ δ > (0 : ℝ), ∀ I z, I.band.len ≤ δ →
      r * I.mass * I.band.lower ≤ I.band.upper * both (s I z) (X I) := by
  obtain ⟨δ,d,th⟩ := h.thin _ (sub_pos.mpr k)
  refine ⟨δ,d,fun I z l => ?_⟩
  have lim : Tendsto (fun x => (I.age - x) * I.band.lower * (r * I.band.len))
      (𝓝[>] 0) (𝓝 (r * I.mass * I.band.lower)) := by
    rw [show r * I.mass * I.band.lower = (I.age - 0) * I.band.lower * (r * I.band.len) by
      unfold Box.mass; ring]
    apply Continuous.continuousWithinAt
    fun_prop
  apply le_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsGT I.pos,Ioo_mem_nhdsGT d] with x i xd
  let e : LowBox L := ⟨I,x,i.1,i.2,_,mul_nonneg (sub_nonneg.mpr i.2.le)
    I.band.lower_pos.le, le_rfl⟩
  have q := h.high v g e z r (fun p z => by
    obtain ⟨Y,n,f⟩ := th (e.C p) z (by simpa [LowBox.C,e]) xd.2.le
    refine le_trans ?_ (almost_keeps _ _ n)
    rw [h.size]
    linarith)
  apply le_of_mul_le_mul_left _ i.1
  rw [←mul_assoc]
  refine le_trans (b := e.d * (r * (x * I.band.len))) (le_of_eq ?_) ?_
  · change x * e.d * _ = _
    ring
  · rw [←mul_assoc x]
    exact q

lemma short (g : γ.Good) {r} (k : r < m) :
    ∃ δ > (0 : ℝ), ∀ I z, I.band.len ≤ δ →
      r * I.mass ≤ both (s I z) (X I) := by
  obtain ⟨x,l,u⟩ := exists_between k
  obtain ⟨d,p,e⟩ := h.narrow v g u
  have ev : ∀ᶠ y in 𝓝 (0 : ℝ), Real.exp y * r < x :=
    (Real.continuous_exp.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa))
  obtain ⟨b,j,t⟩ := Metric.eventually_nhds_iff_ball.mp ev
  refine ⟨min d (b/2), lt_min p (by positivity), fun I z a => ?_⟩
  apply le_of_mul_le_mul_left _ I.band.upper_pos
  refine le_trans ?_ (e I z (le_min_iff.mp a).1)
  have q := t I.band.len (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos I.band.len_pos]
    exact (le_min_iff.mp a).2.trans_lt (by linarith))
  have : I.band.upper = Real.exp I.band.len * I.band.lower := by
    simp [FBand.upper,FBand.len,FBand.lower,←Real.exp_add]
  rw [this, mul_right_comm, ←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right q.le I.mass_pos.le) I.band.lower_pos.le

theorem split (g : γ.Good) (I z) : (s I z).Keeps (X I) := by
  rw [keeps,h.size, ←le_div_iff₀ I.mass_pos]
  apply le_of_forall_lt_imp_le_of_dense
  intro r k
  rw [le_div_iff₀ I.mass_pos]
  obtain ⟨d,p,e⟩ := h.short v g k
  obtain ⟨q,a,b⟩ := FBand.exists_partition_small I.band.lt.le v.pos p
  let J : FBand L → Box L := fun i => ⟨i,I.age,I.pos⟩
  have sub (i) (u : i ∈ q) : J i ≤ I := ⟨a.bound u,le_rfl⟩
  have j := v.resG_joint (B := I) a.disjoint (fun _ => a.bound) I.pos le_rfl w
  calc
    _ = ∑ i ∈ q, r * (J i).mass := by
      simp only [J,Box.mass,←Finset.mul_sum,a.sum_len]; rfl
    _ ≤ ∑ i ∈ q, both (s (J i) z) (X (J i)) :=
      Finset.sum_le_sum fun i u => e _ _ (b i u)
    _ ≤ _ := by
      unfold both
      rw [Finset.sum_add_distrib]
      apply add_le_add
      · apply joint_gaps j
        intro i u
        rw [Mor.push_sup]
        exact sup_le_sup (h.slot (sub i u)) (h.lit _ (sub i u))
      · apply joint_gaps j
        intro i u
        rw [Mor.push_sup]
        exact sup_le_sup (h.slot (sub i u)) (h.dim _ (sub i u))

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.OnHook
