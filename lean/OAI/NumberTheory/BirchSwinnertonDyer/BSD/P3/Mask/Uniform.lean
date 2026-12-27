module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Active

/-!
# Quantitative simultaneous refinement

Uniform bound constant C, unchanged for all refinement pieces. Re-realize
on matching boxes via `Active`. Thus a decomposition serves simultaneously
for real and integral sections; see `traces_sum`. One parameter t:
request loss ≤ exp(−t), thinness at exp(−t), expect ≤ exp(C(1+t))
pieces. Additionally ask same-slice qualitative refinability (`Good`)
for each piece. We also require the refinement pullback to be an
iso over quiet probes, thus recovering the local property.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
open _root_.CategoryTheory CategoryTheory P2 Probe Vol Real

variable {R : Realization} {U V : R.sat.C} {X Y N : R.Rect}
  {A : Finset ℝ} {B B' : Band} {C C' : ℝ}

abbrev Family (R : Realization) (A : Finset ℝ) (X Y : R.Rect) :=
  ∀ U, Band → Op R A U X Y → Prop

structure QStep (p : Family R A X Y) (C : ℝ) (B : Band) (g : Op R A U X Y) : Prop where
  active : Active C B g
  res : ∀ {V} (a : V ⟶ U), p V B ((overMap a).map g)
  refine : ∀ t : ℝ, 0 ≤ t →
    ∃ V, ∃ a : V ⟶ U, R.sat.loss a ≤ decay t ∧ (R.sat.k.quiet U → IsIso a) ∧
      ∃ (ι : Type) (_ : Fintype ι) (b : ι → Band) (f : ι → Op R A V X Y),
        (overMap a).map g = ∑ i, f i ∧
        (Fintype.card ι : ℝ) ≤ exp (C*(1+t)) ∧
        ∀ i, p V (b i) (f i) ∧ Good (b i) (f i) ∧ (b i).Sub B ∧ (b i).Thin (exp (-t))

def Uniform (C : ℝ) (B : Band) (g : Op R A U X Y) : Prop :=
  ∃ p : Family R A X Y, (∀ V b f, p V b f → QStep p C b f) ∧ p U B g

variable {g : Op R A U X Y}

theorem Uniform.step (h : Uniform C B g) : QStep (fun _ => Uniform C) C B g := by
  obtain ⟨p,j,h⟩ := h
  have s := j _ _ _ h
  refine ⟨s.active,fun a => ⟨p,j,s.res a⟩,fun t ht => ?_⟩
  obtain ⟨V,a,l,u,ι,_,b,f,e,c,r⟩ := s.refine t ht
  exact ⟨V,a,l,u,ι,_,b,f,e,c,fun i => ⟨⟨p,j,(r i).1⟩,(r i).2⟩⟩

theorem uniform_one (h : Active C 1 g) (c : 0 ≤ C) : Uniform C 1 g := by
  refine ⟨fun _ b f => b = 1 ∧ Active C b f,?_,rfl,h⟩
  rintro U _ f ⟨rfl,h⟩
  refine ⟨h, fun a => ⟨rfl,h.res a⟩,fun t ht =>
    ⟨U, 𝟙 _, by simp, fun _ => inferInstance, Unit, inferInstance, fun _ => 1,
      fun _ => (overMap (𝟙 U)).map f, by simp, ?_,
      fun _ => ⟨⟨rfl,h.res _⟩, good_one (h.res _).carries, .refl _, Band.thin_one (exp_pos _).le⟩⟩⟩
  simpa using one_le_exp (by positivity : 0 ≤ C*(1+t))

theorem decay_anti : Antitone decay :=
  fun _ _ h => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg h))

theorem Uniform.comp (h : Uniform C B g) {g' : Op R A U Y N}
    (j : Uniform C' B' g') (p : 0 ≤ C) (q : 0 ≤ C') :
    Uniform (4*(C+C')) (B.comp B') (g ≫ g') := by
  refine ⟨fun U a k => ∃ b b', ∃ (f : Op R A U X Y) (f' : Op R A U Y N),
    Uniform C b f ∧ Uniform C' b' f' ∧ a = b.comp b' ∧ k = f ≫ f',
    ?_,_,_,_,_,h,j,rfl,rfl⟩
  rintro U _ _ ⟨_,_,_,_,h,j,rfl,rfl⟩
  refine ⟨h.step.active.comp j.step.active p q,fun a =>
    ⟨_,_,_,_,h.step.res a,j.step.res a,rfl,rfl⟩,fun t ht => ?_⟩
  obtain ⟨V,a,l,uj,ι,_,b,f,e,c,r⟩ := h.step.refine (t+3) (by positivity)
  obtain ⟨W,d,k,vj,κ,_,b',f',e',c',r'⟩ := (j.step.res a).step.refine (t+3) (by positivity)
  have m : decay (t+3) ≤ decay (t+1) := decay_anti (by linarith)
  refine ⟨W,d ≫ a,(R.sat.loss_comp ..).trans
    ((add_le_add (k.trans m) (l.trans m)).trans (decay_twice t)),
    fun hu => by
      have := uj hu
      have hv : R.sat.k.quiet V := by
        unfold Kit.quiet
        rw [← IsIso.hom_inv_id a]
        exact R.sat.k.silent_post _ (R.sat.k.silent_tgt a hu)
      have := vj hv
      infer_instance,
    ι × κ,inferInstance,fun i => (b i.1).comp (b' i.2),
    fun i => (overMap d).map (f i.1) ≫ f' i.2,
    ?_,?_,fun ⟨u,v⟩ => ?_⟩
  · rw [overMap_comp_map,Functor.map_comp,e,Functor.map_comp,e',Functor.map_sum,
      Preadditive.sum_comp,Fintype.sum_prod_type]
    simp_rw [Preadditive.comp_sum]
  · rw [Fintype.card_prod,Nat.cast_mul]
    refine (mul_le_mul c c' (by positivity) (by positivity)).trans ?_
    rw [← exp_add,exp_le_exp]
    apply sub_nonneg.mp; ring_nf; positivity
  · obtain ⟨s,w,z,t₁⟩ := r u
    obtain ⟨s',w',z',t₂⟩ := r' v
    refine ⟨⟨_,_,_,_,s.step.res d,s',rfl,rfl⟩,(w.res d).comp w',z.comp z',
      (t₁.comp t₂).mono ?_⟩
    rw [show -(t+3)= -t-3 by ring,exp_sub,mul_div_assoc',div_le_iff₀ (exp_pos _),mul_comm]
    gcongr
    linarith [add_one_le_exp 3]

open Filter Topology

private theorem quick {p : {V : R.sat.C} → (V ⟶ U) → Prop}
    (h : ∀ᶠ t in atTop, ∀ {V} (a : V ⟶ U), ∃ W, ∃ b : W ⟶ V, R.sat.loss b ≤ decay t ∧
      (R.sat.k.quiet V → IsIso b) ∧ Persistent p (b ≫ a)) :
    Loc p where
  silent a ha := by
    obtain ⟨Q,hQ,b,c,e⟩ := R.sat.k.silent_factors ha
    obtain ⟨t,ht⟩ := h.exists
    obtain ⟨_,d,_,i,k⟩ := ht c
    have := i hQ
    simpa [e] using k (b ≫ inv d)
  zero a := by
    have lim : Tendsto decay atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal Real.tendsto_exp_neg_atTop_nhds_zero
    apply nonpos_iff_eq_zero.mp
    apply ge_of_tendsto lim
    filter_upwards [h] with t ht
    obtain ⟨_,b,l,_,k⟩ := ht a
    exact (cost_le b @k).trans l

theorem Uniform.loc_refine (h : Uniform C B g) {δ : ℝ} (hδ : 0 < δ) :
    Loc fun {V} a =>
      ∃ (ι : Type) (_ : Fintype ι) (b : ι → Band) (f : ι → Op R A V X Y),
        (overMap a).map g = ∑ i, f i ∧
        ∀ i, Uniform C (b i) (f i) ∧ Good (b i) (f i) ∧ (b i).Sub B ∧ (b i).Thin δ := by
  apply quick
  filter_upwards [eventually_ge_atTop 0, Real.tendsto_exp_neg_atTop_nhds_zero.eventually
    (ge_mem_nhds hδ)] with t ht ht'
  intro V a
  obtain ⟨W,d,l,u,ι,_,b,f,e,_,k⟩ := (h.step.res a).step.refine t ht
  refine ⟨W,d,l,u,fun c => ⟨ι,inferInstance,b,fun i => (overMap c).map (f i), ?_, fun i => ?_⟩⟩
  · rw [overMap_comp_map,overMap_comp_map,e,Functor.map_sum]
  · obtain ⟨w,g,s,r⟩ := k i
    exact ⟨w.step.res c,g.res c,s,r.mono ht'⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
