module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Curtain.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Curtain.Ensemble
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Into
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraDefs
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraComplete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Linear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.GaussianUL
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Pieces

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter BSD.SharedCat
open scoped Topology

/-!
# Testing the encoding

The numerical data on each arrow: kernel size and error ranks.
-/

namespace BSD.P2.Ops.Curtain

universe u

variable {C : Type u} [SmallCategory C] [Abelian C] [Length C]
variable [Linear ℚ C] {V S : C}

-- An additive code is automatically rational-linear.
lemma as_linear {M N : Type u} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (f : M → N) (h : ∀ x y, f (x+y) = f x + f y) :
    ∃ g : M →ₗ[ℚ] N, ∀ x, g x = f x := by
  have h0 : f 0 = 0 := by
    have := h 0 0
    rw [add_zero] at this
    exact add_left_cancel (this.symm.trans (add_zero _).symm)
  exact ⟨(⟨⟨f,h0⟩, h⟩ : M →+ N).toRatLinearMap, fun _ => rfl⟩

namespace Encoding

variable (a : Encoding V)

def nullity (f : S ⟶ V) := len V - rk (a.code S f)

def leak (f : S ⟶ V) (B X : Subobject V) :=
  rk (a.F.map B.arrow ≫ a.code S f ≫ a.F.map X.proj)

lemma unit_of_full (f : S ⟶ V) (h : a.nullity f ≤ 0) : IsUnit (a.code S f) := by
  have : Mono (a.code S f) :=
    mono_of_len_le_rk ((a.lenPres V).trans_le (sub_nonpos.mp h))
  exact (isUnit_iff_isIso _).mpr (isIso_of_mono_of_len_le _ le_rfl)

lemma shift_of_leak (f : S ⟶ V) (B X : Subobject V) (h : a.leak f B X ≤ 0) :
    (B.fmap a.F).push (a.code S f) ≤ X.fmap a.F := by
  have k := Subobject.fmap_kernel a.F X.proj
  rw [X.kernel_proj] at k
  change (imageSubobject (a.F.map B.arrow)).push _ ≤ _
  rw [k, ← Subobject.image_comp, Subobject.image_le_kernel_iff, Category.assoc]
  exact (rk_eq_zero _).mp (le_antisymm h (rk_nonneg _))

/-- Both kinds of measurements packaged together for convergence arguments. -/
def read (S : C) (f : S ⟶ V) : Option (Subobject V × Subobject V) → ℝ
  | none => a.nullity f
  | some (B,X) => a.leak f B X

end Encoding
end BSD.P2.Ops.Curtain


namespace BSD.P2.Ops.Curtain

universe u

variable {C : Type u} [SmallCategory C] [Abelian C] [Length C]
open Gauss
open scoped NNReal

variable [Linear ℚ C] [MonoidalCategory C] [SymmetricCategory C]
variable [TensorExact C] [Length.Multiplicative C] [Length.Complete C]
variable {V : C} (s : Sample V) (n : ℕ)

set_option backward.isDefEq.respectTransparency false

lemma encode (J : Finset C) :
    ∃ a : Encoding V,
      (∀ S (f : S ⟶ V) B X, S ∈ J → a.leak f B X ≤ price s B X n f) ∧
      ∀ S (f : S ⟶ V), S ∈ J → ∀ ε > 0,
        (∀ i, threshold ε ≤ n * chance (f ≫ s.e i)) →
        a.nullity f ≤ len V * ε := by
  obtain ⟨b⟩ := assemble s n J
  obtain ⟨w,hw⟩ : ∃ w : Multiplicative ℤ →* ℝ≥0ˣ,
      len b.Y * Pieces.weight w 1 = 1 := by
    let r : ℝ≥0 := ⟨(len b.Y)⁻¹, (inv_pos.mpr b.pos).le⟩
    have hr : 0 < r := inv_pos.mpr b.pos
    refine ⟨zpowersHom _ (Units.mk0 r hr.ne'), ?_⟩
    simp [Pieces.weight, zpowersHom_apply]
    exact mul_inv_cancel₀ b.pos.ne'
  let G := Pieces.single w C 1
  have scale {X Y} (f : X ⟶ Y) : len b.Y * rk (G.map f) = rk f := by
    have h : size ((imageSubobject f).fmap G) = Pieces.weight w 1 * size (imageSubobject f) :=
      Slices.size_single (.char w) (fun _ => C) 1 _
    rw [← size_imageSubobject, ← Subobject.fmap_image, h,
      ← mul_assoc, hw, one_mul, size_imageSubobject]
  let F := tensorLeft b.Y ⋙ G
  choose code hc using fun S => as_linear (M := S ⟶ V) (N := End (F.obj V))
    (fun f => G.map (gate s (b.op S f))) (fun f z => by
      rw [funext (b.plus S f z), gate_add, G.map_add])
  have comm S T f z : Commute (code S f) (code T z) := by
    rw [hc,hc]
    unfold Commute SemiconjBy
    rw [End.mul_def, End.mul_def, ← G.map_comp, ← G.map_comp, gate_comp, gate_comp,
      funext (b.commute T S z f)]
  let a : Encoding V := {
    D := TensorCat.of (Pieces w C)
    gaussian := fun h => h.pieces w
    F := F
    lim := comp_preservesFiniteLimits _ _
    colim := comp_preservesFiniteColimits _ _
    lenPres := by
      intro X
      change len ((Pieces.single w C 1).obj (b.Y ⊗ X)) = _
      rw [Pieces.len_single, len_tensor_obj, ← mul_assoc, mul_comm _ (len b.Y), hw, one_mul]
    code := code
    comm := comm
  }
  refine ⟨a, ?_, ?_⟩
  · intro S f B X hS
    apply le_of_mul_le_mul_left _ b.pos
    change len b.Y * rk (G.map (b.Y ◁ B.arrow) ≫ code S f ≫ G.map (b.Y ◁ X.proj)) ≤ _
    rw [hc, ← G.map_comp, ← G.map_comp, scale]
    rw [show X.proj = cokernel.π X.arrow from rfl, cost_gate]
    exact b.cost_op _ _ _ _ hS
  · intro S f hS ε hε big
    apply le_of_mul_le_mul_left _ b.pos
    change len b.Y * (len V - rk (code S f)) ≤ _
    rw [hc, mul_sub, scale, ← len_tensor_obj, mul_comm (len V),
      ← eq_sub_iff_add_eq.mpr (len_kernel_add_rk _), ← mul_assoc]
    exact gate_bound _ _ _ (fun i => b.full _ _ _ hS hε (big i))

end BSD.P2.Ops.Curtain

/-!
# Rank ultralimits of encodings

The tracked quantities (kernel and error) pass to the limit.
-/

namespace BSD.P2.Ops.Curtain

universe u

variable {C : Type u} [SmallCategory C] [Abelian C] [Length C]
variable [Linear ℚ C] {V : C}

set_option backward.isDefEq.respectTransparency false

namespace Encoding

lemma rank_limit {I : Type u} (v : Ultrafilter I) [CountablyIncomplete v]
    (a : I → Encoding V) :
    ∃ b : Encoding V, ∀ S f t, Tendsto (fun i => (a i).read S f t) v (𝓝 (b.read S f t)) := by
  let U := Ultra.std (fun i => (a i).D) v
  have ha : U.Approaches (fun i => (a i).F) :=
    Ultra.std_approaches (.of_forall fun i => (a i).lenPres)
  let D := Gauss.TensorCat.of U.UL
  let F : C ⥤ U.UL := U.into _ ha.lands
  let X : U.UL := F.obj V
  choose code hc using fun S => as_linear (M := S ⟶ V) (N := End X)
    (fun f => U.arrow X X (fun i => (a i).code S f)) (fun f g => by
      simp_rw [map_add]
      exact U.arrow_add ..)
  have comm S T f g : Commute (code S f) (code T g) := by
    rw [hc,hc]
    unfold Commute SemiconjBy
    rw [End.mul_def, End.mul_def, U.arrow_comp_arrow, U.arrow_comp_arrow]
    exact congrArg _ (funext fun i => (a i).comm S T f g)
  let b : Encoding V := {
    D := D
    gaussian := fun h => Gauss.Gaussian.ul_std v (fun i => (a i).gaussian h)
    F := F
    lenPres := ha.lenPres
    code := code
    comm := comm
  }
  refine ⟨b, ?_⟩
  rintro S f (_|⟨B,T⟩)
  · change Tendsto (fun i => len V - rk ((a i).code S f)) v
      (𝓝 (len V - rk (code S f)))
    rw [hc]
    exact tendsto_const_nhds.sub (Ultra.std_tendsto_rk X X (fun i => (a i).code S f))
  · change Tendsto (fun i => (a i).leak f B T) v (𝓝 (b.leak f B T))
    change Tendsto _ _ (𝓝 (rk (F.map B.arrow ≫ code S f ≫ F.map T.proj)))
    rw [hc, U.into_map, U.into_map, U.arrow_comp_arrow, U.arrow_comp_arrow]
    exact Ultra.std_tendsto_rk (F.obj B) (F.obj T.quot)
      (fun i => (a i).F.map B.arrow ≫ (a i).code S f ≫ (a i).F.map T.proj)

/-- Inner rank limits for many systems with the same ultrafilter.
Allow the original ultrafilter to run on a larger index; shrink by
joint data. More precisely, push it down along
the profile map and take any lift of each profile point. -/
lemma parallel_limit {I : Type*} {J : Type u} (v : Ultrafilter I) [CountablyIncomplete v]
    (a : J → I → Encoding V) {M : Type u} (mark : I → M) :
    ∃ b : J → Encoding V, ∀ j S f t,
      Tendsto (fun i => (a j i).read S f t) v (𝓝 ((b j).read S f t)) := by
  obtain ⟨n,hn⟩ := CountablyIncomplete.exists_tendsto (u := v)
  let joint (i : I) := (n i, mark i, fun j => (a j i).read)
  let I' : Type u := Set.range joint
  let p : I → I' := fun i => ⟨joint i, i,rfl⟩
  choose lift hl using fun x : I' => x.property
  let v' := v.map p
  have : CountablyIncomplete v' :=
    ⟨fun x => x.val.1, tendsto_map'_iff.mpr hn⟩
  choose b hb using fun j => rank_limit v' (a j ∘ lift)
  refine ⟨b,fun j S f t => (tendsto_map'_iff.mp (hb j S f t)).congr ?_⟩
  intro i
  exact congrArg (fun x => x.2.2 j S f t) (hl (p i))

end Encoding
end BSD.P2.Ops.Curtain

/-!
# Samples to operators: the two limits
-/

namespace BSD.P2.Ops.Curtain

universe u

variable {C : Type u} [SmallCategory C] [Abelian C] [Length C]
variable {V S : C} (p : Sampled V)

/-- Amplification count. -/
private def count (s : Sample V) (L : ℕ) := ⌈L / len s.D⌉₊

private lemma count_lower (s : Sample V) (L : ℕ) :
    (L:ℝ) ≤ count s L * len s.D :=
  (div_le_iff₀ s.pos).mp (Nat.le_ceil _)

private lemma fixed_scale (L : ℕ) :
    Tendsto (fun s => count s L * len s.D) p.filter (𝓝 (L:ℝ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun s => L + len s.D) p.filter _ by
      simpa using p.small.const_add (L:ℝ))
    (fun s => count_lower s L) (fun s => ?_)
  refine le_trans (mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg _) s.pos.le)).le s.pos.le) ?_
  rw [add_mul, div_mul_cancel₀ _ s.pos.ne', one_mul]

private lemma incomplete (v : Ultrafilter (Sample V)) (hv : (v : Filter _) ≤ p.filter) :
    CountablyIncomplete v := by
  constructor
  refine ⟨fun s => count s 1, tendsto_atTop.mpr fun n => ?_⟩
  filter_upwards [((p.small.const_mul (n:ℝ)).mono_left hv).eventually
    (ge_mem_nhds (by simp : (n:ℝ) * 0 < 1))] with s h
  have : (n:ℝ) ≤ count s 1 :=
    le_of_mul_le_mul_right (h.trans (by simpa using count_lower s 1)) s.pos
  exact_mod_cast this

private lemma big {f : S ⟶ V} (hf : Eligible p f) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ L in atTop, ∀ᶠ s in p.filter, ∀ i,
      t ≤ count s L * chance (f ≫ s.e i) := by
  obtain ⟨c,hc,hs⟩ := hf
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (t * (len S + 1) / (2*c)))] with L hL
  filter_upwards [hs, p.small.eventually (ge_mem_nhds zero_lt_one)] with s h hm i
  rw [chance, ← mul_div_assoc, le_div_iff₀ (add_pos_of_nonneg_of_pos (len_nonneg _) s.pos)]
  calc
    _ ≤ t * (len S + 1) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hm) ht.le
    _ ≤ L * (2*c) := (div_le_iff₀ (by positivity)).mp hL
    _ ≤ count s L * len s.D * (2*c) :=
      mul_le_mul_of_nonneg_right (count_lower ..) (by positivity)
    _ = count s L * (2 * (len s.D * c)) := by ring
    _ ≤ _ := by gcongr; exact h i

variable [MonoidalCategory C]

private lemma price_limit {f : S ⟶ V} (hf : f ≠ 0) {B X} (h : Passes p f B X) (L : ℕ) :
    Tendsto (fun s => price s B X (count s L) f) p.filter (𝓝 0) := by
  have hp : 0 < len S := ((rk_pos f).mpr hf).trans_le (rk_le_len_source _)
  unfold Passes at h
  have a := ((fixed_scale p L).mul h).div (p.small.const_add (len S)) (by positivity)
  rw [mul_zero, zero_div] at a
  refine a.congr fun s => ?_
  have := s.pos
  rw [Pi.div_apply, price]
  field_simp

variable [Linear ℚ C] [SymmetricCategory C] [TensorExact C]
variable [Length.Multiplicative C] [Length.Complete C]

theorem finish : Nonempty (Session p) := by
  classical
  let J := ℕ × Finset C
  let v := Ultrafilter.of p.filter
  have hv : (v : Filter _) ≤ p.filter := Ultrafilter.of_le _
  have : CountablyIncomplete v := incomplete p v hv
  let w := Ultrafilter.of (atTop : Filter J)
  have hw : (w : Filter J) ≤ atTop := Ultrafilter.of_le _
  have high : Tendsto (Prod.fst : J → ℕ) w atTop :=
    tendsto_atTop.mpr fun n =>
      ((eventually_ge_atTop (n,∅)).filter_mono hw).mono fun _ h => h.1
  have mem S : ∀ᶠ (j : J) in w, S ∈ j.2 :=
    ((eventually_ge_atTop (0,{S})).filter_mono hw).mono fun _ h => h.2 (Finset.mem_singleton_self _)
  have : CountablyIncomplete w := ⟨_,high⟩
  choose a leak nullity using fun (j : J) (s : Sample V) =>
    encode s (count s j.1) j.2
  -- Keep the sample too (up to enumeration) in the shrinking step.
  let mark (s : Sample V) : Σ D : C, Σ n : ℕ, Fin n → (V ⟶ D) × (V ⟶ V) :=
    ⟨s.D, _, (fun i => (s.e i, s.proj i)) ∘ (Fintype.equivFin _).symm⟩
  obtain ⟨b,hb⟩ := Encoding.parallel_limit v a mark
  obtain ⟨d,hd⟩ := Encoding.rank_limit w b
  refine ⟨⟨d, ?_, ?_⟩⟩
  · intro S f hf
    apply d.unit_of_full
    have e : Tendsto (fun ε => len V * ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
      simpa using ht.const_mul (len V)
    refine ge_of_tendsto e ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    refine le_of_tendsto (hd S f none) ?_
    filter_upwards [mem S, high.eventually (big p hf (threshold_pos hε))] with j hj he
    refine le_of_tendsto (hb j S f none) ?_
    filter_upwards [he.filter_mono hv] with s hs
    exact nullity j s S f hj ε hε hs
  · intro S f B X pass
    apply d.shift_of_leak
    by_cases hf : f = 0
    · subst f
      rw [Encoding.leak, map_zero]
      erw [zero_comp, comp_zero, rk_zero]
    refine le_of_tendsto (hd S f (some (B,X))) ?_
    filter_upwards [mem S] with j hj
    exact le_of_tendsto_of_tendsto' (hb j S f (some (B,X)))
      ((price_limit p hf pass j.1).mono_left hv) (fun s => leak j s _ _ _ _ hj)

end BSD.P2.Ops.Curtain

end OAI.NumberTheory.BirchSwinnertonDyer
