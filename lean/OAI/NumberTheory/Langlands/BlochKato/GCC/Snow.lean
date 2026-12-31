module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.PALift
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.FRep.Schur
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.FRepHom
import OAI.NumberTheory.Langlands.WedgeByVector
import OAI.NumberTheory.Langlands.FRep.Det
import OAI.NumberTheory.Langlands.FRep.TensorGeneratedBasic
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.ExteriorBasic
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import OAI.NumberTheory.Langlands.RootsExact

/-!
Scalar-fixed endomorphism algebra implies simplicity and weight zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

namespace Snow

open Extensions

open FRep

section
variable {k : Type} [Field k] {G : Type} [Group G] {X : FRep k G}

lemma simple (d : 0 < X.dim) (ss : (X.linHom X).Semisimple)
    (h : EndFixed (X.linHom X).ρ) : X.Simple := by
  obtain ⟨S, s⟩ := X.exists_simple_sub d
  let Y := X.sub S
  have y : Y.IsSubquotient X := (X.embeds_sub S).isSubquotient
  have ss' : (X.dual.tensor Y).Semisimple :=
    (IsSubquotient.tensor (.refl _) y).semisimple ((dual_tensor_hom X X).semisimple.mpr ss)
  obtain ⟨f, n⟩ : ∃ f : X.Hom Y, f ≠ 0 := by
    rw [← homDim_pos, homDim_eq_invariant, ← simple_one.embeds_iff]
    apply Embeds.trans _ ((y.dual.tensor (.refl Y)).embeds ss')
    rw [simple_one.embeds_iff, ← homDim_eq_invariant]
    exact s.homDim_self_pos
  let g : X.Hom X := (X.subtype S).comp f
  obtain ⟨c, q⟩ := h.2 g.toLinearMap (fun a => LinearMap.ext (fun x => by
    change X.ρ a (g (X.ρ a⁻¹ x)) = g x
    rw [← g.comm, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl))
  have inS x : c • x ∈ S := by
    change (c • (1 : Module.End k X)) x ∈ _
    rw [← q]
    exact (f x).property
  have ne : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at q
    exact n (DFunLike.ext _ _ fun x => Subtype.ext (DFunLike.congr_fun q x))
  have eq : S = ⊤ := top_unique fun x _ => by
    rw [← smul_inv_smul₀ ne x]
    exact inS _
  subst S
  exact X.sub_top.simple.mp s

lemma generated (det : X.det = 1) : (X.linHom X).TensorGenerated (X.tensorPower X.dim) := by
  have e : (X.dual.exterior X.dim).Iso 1 := by
    have a : X.dual.det = 1 := MonoidHom.ext fun _ => by rw [det_dual, det]; rfl
    simpa only [dim_dual, a, line_one] using X.dual.exterior_dim
  suffices ∀ n, (X.linHom X).TensorGenerated ((X.dual.exterior n).tensor (X.tensorPower n)) from
    (this X.dim).iso ((e.tensor (.refl _)).trans (one_tensor _))
  intro n
  induction n with
  | zero =>
    refine TensorGenerated.one.iso (Iso.symm ?_)
    exact ((exterior_zero _).tensor (tensorPower_zero _)).trans (one_tensor _)
  | succ n ih =>
    refine TensorGenerated.isSubquotient ?_
      (((X.dual.wedge n).isSubquotient (X.dual.wedge_surjective n)).tensor (.refl _))
    apply (ih.tensor TensorGenerated.self).iso
    rw [← cl_eq_iff]
    simp only [cl_tensor, cl_tensorPower, cl_linHom, cl_dual, pow_succ]
    ac_rfl

lemma acts {Y : FRep k G} (s : X.Simple) (t : Y.Simple) (e : Y.Embeds (X.linHom X)) :
    X.IsSubquotient (Y.tensor X) := by
  have h : 0 < (Y.tensor X).homDim X := by rw [homDim_curry]; exact t.embeds_iff.mp e
  obtain ⟨f, n⟩ := (homDim_pos _ _).mp h
  exact f.isSubquotient (s.surjective n)

end

lemma scale_one {I : Type} (f : I → ℝ) {s : Multiset I} (ne : 0 < s.card)
    (pos : ∀ i ∈ s, 0 < f i) {a : ℝ} (surj : ∀ i ∈ s, ∃ j ∈ s, f i = a * f j) : a = 1 := by
  classical
  have h : s.toFinset.Nonempty := by
    simpa [Finset.Nonempty] using Multiset.card_pos_iff_exists_mem.mp ne
  apply le_antisymm
  · obtain ⟨i, m, b⟩ := Finset.exists_min_image _ f h
    obtain ⟨j, n, e⟩ := surj i (Multiset.mem_toFinset.mp m)
    exact le_of_mul_le_mul_right
      (by rw [← e, one_mul]; exact b j (Multiset.mem_toFinset.mpr n)) (pos j n)
  · obtain ⟨i, m, b⟩ := Finset.exists_max_image _ f h
    obtain ⟨j, n, e⟩ := surj i (Multiset.mem_toFinset.mp m)
    exact le_of_mul_le_mul_right
      (by rw [← e, one_mul]; exact b j (Multiset.mem_toFinset.mpr n)) (pos j n)

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
variable {X Y : FRep (QpBar p) (AbsGal F)}
variable {ι : QpBar p ≃+* ℂ}

lemma weight_zero (d : 0 < X.dim) (sub : X.IsSubquotient (Y.tensor X)) {j : ℤ}
    (w : Y.HasWeight ι j) : Y.HasWeight ι 0 := by
  filter_upwards [w] with v h z mz
  rw [h z mz, Int.cast_zero, zero_div, Real.rpow_zero]
  refine scale_one (s := X.gFrobRoots v) (fun i => ‖ι i‖) (by rwa [gFrobRoots, card_roots]) ?_ ?_
  · intro i m
    exact norm_pos_iff.mpr ((map_ne_zero_iff ι ι.injective).mpr
      (fun e => X.zero_notMem_roots _ (e ▸ m)))
  · intro i m
    have hm : i ∈ (Y.tensor X).roots v.gFrob := by
      obtain ⟨_, _, _, e, f⟩ := sub.exists_ses
      rw [e.roots, f.roots]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr m)))
    rw [roots_tensor, Multiset.mem_tensor] at hm
    obtain ⟨a, ha, b, hb, rfl⟩ := hm
    exact ⟨b, hb, by rw [map_mul, norm_mul, h a ha]⟩

lemma generated_weight (w : X.HasWeight ι 0) (g : X.TensorGenerated Y) : Y.HasWeight ι 0 := by
  induction g with
  | self => exact w
  | one => exact hasWeight_one
  | tensor _ _ a b => simpa only [add_zero] using a.tensor b
  | prod _ _ a b => exact a.prod b
  | dual _ a => simpa only [neg_zero] using a.dual
  | sub _ e a => exact a.of_embeds e

variable [PeriodRings] [GeoAPI] [GeoWeightPurity]
variable (ι)

lemma end_weight (s : X.Simple) (h : Eligible (X.linHom X)) :
    (X.linHom X).HasWeight ι 0 := by
  refine (h.1.hasWeight_iff ι _).mpr (fun Y t sub => ?_)
  have y := h.1.of_subquotient sub
  obtain ⟨j, w⟩ := y.simple_weight t ι
  exact y.arithWeight_eq (weight_zero s.dim_pos (acts s t (sub.embeds h.2)) w) t.dim_pos

lemma zero (d : 0 < X.dim) (det : X.det = 1) (h : Eligible (X.linHom X))
    (fixed : EndFixed (X.linHom X).ρ) :
    (X.tensorPower X.dim).Geometric ∧ (X.tensorPower X.dim).HasWeight ι 0 ∧
      0 < (X.tensorPower X.dim).dim := by
  have g := generated det
  refine ⟨h.1.tensorGenerated g, generated_weight (end_weight ι (simple d h.2 fixed) h) g, ?_⟩
  rw [← Class.dim_cl, cl_tensorPower, Class.dim_pow, Class.dim_cl]
  exact pow_pos d _

end Snow
end OAI.NumberTheory.Langlands.BlochKato.GCC
