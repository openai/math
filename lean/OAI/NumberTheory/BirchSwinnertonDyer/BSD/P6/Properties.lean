module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.Support


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] [Linear ℝ C] {W : C}

variable {X Y Z U : RList}

namespace RMat

lemma gain_le_right (i : Z) (j : Y) (k : X) :
    gain X Z i k ≤ band Y Z i j + gain X Y j k := by
  unfold gain band
  rw [← add_assoc]
  gcongr
  exact sub_le_iff_le_add.mp (le_abs_self _)

lemma gain_le_left (i : Z) (j : Y) (k : X) :
    gain X Z i k ≤ gain Y Z i j + band X Y j k := by
  rw [gain_symm, add_comm, gain_symm i j, band_symm]
  exact gain_le_right ..

namespace Decay

variable {f : RMat W Y Z} {g : RMat W X Y} {a : ℝ} [CostLinear ℝ C]

lemma mul_left (hg : Decay a (gain X Y) g) (hf : Regular f) :
    Decay a (gain X Z) (f * g) :=
  (hf.decay.mul hg (fun _ _ => le_rfl) gain_le_right).relax (zero_add _).ge

lemma mul_right (hf : Decay a (gain Y Z) f) (hg : Regular g) :
    Decay a (gain X Z) (f * g) :=
  (hf.mul hg.decay band_le gain_le_left).relax (add_zero _).ge

end Decay
end RMat

namespace RM

namespace Rapid

variable {f g : RM W X Y}

lemma decay (hf : Rapid f) : f.mat.Decay 0 (RMat.gain X Y) := hf

lemma zero : Rapid (0 : RM W X Y) := RMat.Decay.zero

lemma neg (hf : Rapid f) : Rapid (-f) := hf.decay.neg

lemma add (hf : Rapid f) (hg : Rapid g) : Rapid (f + g) :=
  hf.decay.add hg

lemma sub (hf : Rapid f) (hg : Rapid g) : Rapid (f - g) :=
  hf.decay.sub hg

lemma t (hf : Rapid f) : Rapid f.t := hf.decay.t_gain

variable [CostLinear ℝ C]

lemma mul_left (hf : Rapid f) (g : RM W Y Z) : Rapid (g * f) :=
  hf.decay.mul_left g.regular

lemma mul_right (hf : Rapid f) (g : RM W Z X) : Rapid (f * g) :=
  hf.decay.mul_right g.regular

end Rapid

lemma rapid_column (f : RM W 1 X) : Rapid f :=
  f.regular.decay.of_le fun i j => by simp [RMat.band, RMat.gain]

lemma rapid_row (f : RM W X 1) : Rapid f :=
  f.regular.decay.of_le fun i j => by simp [RMat.band, RMat.gain]

namespace Flat

variable {f g : RM W X Y}

lemma rapid (hf : Flat f) : Rapid f := by
  obtain ⟨_, h, k⟩ := hf
  exact k.relax h.le

lemma zero : Flat (0 : RM W X Y) := ⟨1, zero_lt_one, .zero⟩

lemma neg (hf : Flat f) : Flat (-f) := by
  obtain ⟨a, h, k⟩ := hf
  exact ⟨a, h, k.neg⟩

lemma add (hf : Flat f) (hg : Flat g) : Flat (f + g) := by
  obtain ⟨a, h, k⟩ := hf
  obtain ⟨b, h', k'⟩ := hg
  exact ⟨min a b, lt_min h h', (k.relax (min_le_left ..)).add (k'.relax (min_le_right ..))⟩

lemma sub (hf : Flat f) (hg : Flat g) : Flat (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma t (hf : Flat f) : Flat f.t := by
  obtain ⟨a, h, k⟩ := hf
  exact ⟨a, h, k.t_gain⟩

variable [CostLinear ℝ C]

lemma mul_left (hf : Flat f) (g : RM W Y Z) : Flat (g * f) := by
  obtain ⟨a, h, k⟩ := hf
  exact ⟨a, h, k.mul_left g.regular⟩

lemma mul_right (hf : Flat f) (g : RM W Z X) : Flat (f * g) := by
  obtain ⟨a, h, k⟩ := hf
  exact ⟨a, h, k.mul_right g.regular⟩

end Flat

lemma Rapid.sum {ι : Type*} {s : Finset ι} {f : ι → RM W X Y} (h : ∀ i ∈ s, Rapid (f i)) :
    Rapid (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Rapid.zero
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

lemma Flat.sum {ι : Type*} {s : Finset ι} {f : ι → RM W X Y} (h : ∀ i ∈ s, Flat (f i)) :
    Flat (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Flat.zero
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end RM

namespace Grid

lemma gain_le_stepGain (G : Grid X) (i j : X) :
    RMat.gain X X i j ≤ G.stepGain i j :=
  le_add_of_nonneg_right (Nat.cast_nonneg _)

lemma gain_le_colGain (G : Grid X) (i : X) (j : (1 : RList)) :
    RMat.gain 1 X i j ≤ G.colGain i j :=
  le_add_of_nonneg_right (Nat.cast_nonneg _)

lemma stepGain_nonneg (G : Grid X) (i j : X) : 0 ≤ G.stepGain i j :=
  (RMat.gain_nonneg ..).trans (G.gain_le_stepGain ..)

lemma colGain_nonneg (G : Grid X) (i : X) (j : (1 : RList)) : 0 ≤ G.colGain i j :=
  (RMat.gain_nonneg ..).trans (G.gain_le_colGain ..)

lemma Step.flat {G : Grid X} {T : RM W X X} (h : G.Step T) : T.Flat := by
  obtain ⟨a, ha, k⟩ := h
  exact ⟨a, ha, k.of_le G.gain_le_stepGain⟩

lemma Col.decay {G : Grid X} {f : RM W 1 X} (h : G.Col f) :
    f.mat.Decay 0 G.colGain := h

end Grid

namespace RM

/-- Entrywise commuting operators. -/
def Comm (f : RM W X Y) (g : RM W Z U) : Prop :=
  ∀ i j k l, Commute (f i j) (g k l)

lemma Comm.symm {f : RM W X Y} {g : RM W Z U} (h : f.Comm g) : g.Comm f :=
  fun _ _ _ _ => (h ..).symm

lemma Comm.t_left {f : RM W X Y} {g : RM W Z U} (h : f.Comm g) : f.t.Comm g :=
  fun _ _ => h _ _

lemma Comm.t_right {f : RM W X Y} {g : RM W Z U} (h : f.Comm g) : f.Comm g.t :=
  h.symm.t_left.symm

namespace Supported

variable {S₀ S₁ : Set (End W)} {f g : RM W X Y}

lemma coeff_mem (hf : f.Supported S₀) (i : Y) (j : X) (n : ℕ) :
    Formal.coeff (f i j) n ∈ S₀ :=
  hf i j n

lemma mono (hf : f.Supported S₀) (h : S₀ ⊆ S₁) : f.Supported S₁ :=
  fun i j n => h (hf i j n)

lemma comm {g : RM W Z U} (hf : f.Supported S₀) (hg : g.Supported S₁)
    (h : ∀ x ∈ S₀, ∀ y ∈ S₁, Commute x y) :
    f.Comm g :=
  fun _ _ _ _ => Formal.commute_of_coeff fun _ _ => h _ (hf ..) _ (hg ..)

lemma t (hf : f.Supported S₀) : f.t.Supported S₀ :=
  fun _ _ => hf _ _

variable {S : Subalgebra ℝ (End W)}

lemma mem (hf : f.Supported S) (i : Y) (j : X) :
    f i j ∈ Formal.support S :=
  hf i j

lemma zero : (0 : RM W X Y).Supported S :=
  fun _ _ _ => S.zero_mem

lemma neg (hf : f.Supported S) : (-f).Supported S :=
  fun _ _ _ => S.neg_mem (hf ..)

lemma add (hf : f.Supported S) (hg : g.Supported S) : (f + g).Supported S :=
  fun _ _ _ => S.add_mem (hf ..) (hg ..)

lemma sub (hf : f.Supported S) (hg : g.Supported S) : (f - g).Supported S :=
  fun _ _ _ => S.sub_mem (hf ..) (hg ..)

lemma sum {ι : Type*} {s : Finset ι} {f : ι → RM W X Y}
    (h : ∀ i ∈ s, (f i).Supported S) :
    (∑ i ∈ s, f i).Supported S := by
  intro i j
  change (∑ i ∈ s, f i) i j ∈ Formal.support S
  rw [sum_apply]
  exact (Formal.support S).sum_mem fun k hk => (h k hk).mem _ _

lemma of_mem (h : ∀ i j, f i j ∈ Formal.support S) : f.Supported S :=
  h

lemma of_mem_nz (h : ∀ i j, f i j ≠ 0 → f i j ∈ Formal.support S) :
    f.Supported S := by
  apply of_mem
  intro i j
  by_cases he : f i j = 0
  · rw [he]; exact (Formal.support S).zero_mem
  · exact h i j he

lemma bit (h : ∀ i j, f i j = 0 ∨ f i j = 1) : f.Supported S := by
  apply of_mem_nz
  intro i j he
  rw [(h i j).resolve_left he]
  exact (Formal.support S).one_mem

lemma L (hf : f.Supported S) (Z : RList) : (f.L Z).Supported S := by
  classical
  apply of_mem
  intro i j
  rw [L_apply]
  split
  · exact hf.mem _ _
  · exact (Formal.support S).zero_mem

lemma R (hf : f.Supported S) (Z : RList) : (f.R Z).Supported S := by
  classical
  apply of_mem
  intro i j
  rw [R_apply]
  split
  · exact hf.mem _ _
  · exact (Formal.support S).zero_mem

lemma LUnit {f : RM W 1 Y} (hf : f.Supported S) (Z : RList) : (f.LUnit Z).Supported S := by
  classical
  apply of_mem
  intro i j
  rw [LUnit_apply]
  split
  · exact hf.mem _ _
  · exact (Formal.support S).zero_mem

lemma closed (h : IsClosed (S : Set (End W))) :
    IsClosed (Formal.support S : Set (End (Formal.of W))) := by
  change IsClosed {f : End (Formal.of W) | ∀ n, Formal.coeff f n ∈ S}
  rw [_root_.Set.ofPred_forall]
  exact isClosed_iInter fun n => h.preimage (Formal.continuous_coeff n)

variable [CostLinear ℝ C]

lemma mul {f : RM W Y Z} (hf : f.Supported S) (hg : g.Supported S)
    (h : IsClosed (S : Set (End W))) :
    (f * g).Supported S := by
  apply of_mem
  intro i k
  refine (closed h).mem_of_tendsto (f.hasSum g i k) (Filter.Eventually.of_forall fun s => ?_)
  exact (Formal.support S).sum_mem fun j _ => (Formal.support S).mul_mem (hf.mem _ _) (hg.mem _ _)

lemma diag {a : End W} (ha : Tame a) (h : a ∈ S) :
    (diag X a ha).Supported S := by
  classical
  apply of_mem
  intro i j
  rw [diag_apply]
  split
  · exact (Formal.const_mem_support _).mpr h
  · exact (Formal.support S).zero_mem

lemma one : (1 : RM W X X).Supported S :=
  diag Tame.one S.one_mem

end Supported
end RM
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
