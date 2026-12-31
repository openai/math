module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Carpet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.SbSize
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Plots

A plot is the image of a subobject of a finite biproduct, illustrated
in external coordinates (via any additive inclusion of elements).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike

open scoped Ac
open bipro

variable {C : Ac.{0}} [Abel C] {X Y : C} {I J : Type} [Finite I] [Finite J]
variable {A : Type} [AddCommGroup A]

abbrev Tape (I : Type) [Finite I] (X : C) := bipro (fun _ : I => X)
abbrev Dot (I : Type) [Finite I] (X : C) := Sb (Tape I X)

variable (j : El X →+ A)

def showAt (j : El X →+ A) (x : El (Tape I X)) (i : I) : A :=
  j (proj (fun _ : I => X) i x)

def plot (j : El X →+ A) (S : Dot I X) : Set (I → A) :=
  {x | ∃ t : El (Tape I X), t ∈ S ∧ showAt j t = x}

namespace plot

variable {j}

@[simp] lemma show_zero : showAt j (0 : El (Tape I X)) = 0 := by
  funext i
  simp [showAt]

@[simp] lemma show_tuple (x : I → El X) : showAt j (tuple x) = j ∘ x := by
  funext i
  simp [showAt]

lemma show_inj (hj : Function.Injective j) :
    Function.Injective (showAt (I := I) j) :=
  fun _ _ h => el_ext fun i => hj (congrFun h i)

variable {S T : Dot I X}

lemma mem (hj : Function.Injective j) (x : El (Tape I X)) :
    showAt j x ∈ plot j S ↔ x ∈ S :=
  ⟨by rintro ⟨y, hy, e⟩; exact show_inj hj e ▸ hy, fun h => ⟨_, h, rfl⟩⟩

lemma id_mem (x : I → El X) : x ∈ plot (.id _) S ↔ tuple x ∈ S := by
  rw [← mem (j := .id _) Function.injective_id, show_tuple]
  rfl

lemma le (hj : Function.Injective j) :
    plot j S ⊆ plot j T ↔ S ≤ T := by
  constructor
  · intro h x hx; exact (mem hj x).mp (h ((mem hj x).mpr hx))
  · rintro h _ ⟨x, hx, rfl⟩; exact ⟨_, h hx, rfl⟩

lemma injective (hj : Function.Injective j) :
    Function.Injective (plot (I := I) j) :=
  fun _ _ h => le_antisymm ((le hj).mp h.le) ((le hj).mp h.ge)

lemma zero : 0 ∈ plot j S := ⟨_, S.zero_mem, show_zero⟩

lemma sub {x y} : x ∈ plot j S → y ∈ plot j S → x - y ∈ plot j S := by
  rintro ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  exact ⟨_, S.sub_mem hx hy, by funext i; simp [showAt]⟩

lemma bot : plot (I := I) j ⊥ = {0} := by ext; simp [plot]

lemma inf (hj : Function.Injective j) :
    plot j (S ⊓ T) = plot j S ∩ plot j T := by
  apply Set.Subset.antisymm
  · exact Set.subset_inter ((le hj).mpr inf_le_left) ((le hj).mpr inf_le_right)
  · rintro _ ⟨⟨x, hx, rfl⟩, ht⟩
    exact ⟨_, ⟨hx, (mem hj _).mp ht⟩, rfl⟩

end plot

def dotMap (I : Type) [Finite I] (f : Mor X Y) : Mor (Tape I X) (Tape I Y) :=
  bipro.map (fun _ : I => f)

variable {j}

lemma dotMap_monic {f : Mor X Y} (hf : f.Monic) :
    (dotMap I f).Monic :=
  (monic_map_iff _).mpr fun _ => hf

lemma plot.map (f : Mor X Y) {k : El Y →+ A} (h : ∀ x, k (f x) = j x) (S : Dot I X) :
    plot k ((dotMap I f).push S) = plot j S := by
  have he x : showAt k (dotMap I f x) = showAt j x := by
    funext i; simp [showAt, dotMap, h]
  ext x
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (he _).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, he _⟩

def dotSolo (S : Sb X) : Dot Unit X := Sb.prodPi (fun _ => S)

def soloAt (j : El X →+ A) (S : Sb X) : AddSubgroup A where
  carrier := {a | ∃ x : El X, x ∈ S ∧ j x = a}
  zero_mem' := ⟨_, S.zero_mem, map_zero _⟩
  add_mem' := by rintro _ _ ⟨_, h, rfl⟩ ⟨_, g, rfl⟩; exact ⟨_, S.add_mem h g, map_add ..⟩
  neg_mem' := by rintro _ ⟨_, h, rfl⟩; exact ⟨_, S.neg_mem h, map_neg ..⟩

lemma plot.solo_eq (S : Sb X) :
    plot j (dotSolo S) = solo (soloAt j S : Set A) := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ht (), rfl⟩
  · rintro ⟨t, ht, hx⟩
    exact ⟨tuple (fun _ => t), Sb.tuple_mem_prodPi.mpr fun _ => ht,
      by rw [plot.show_tuple]; funext ⟨⟩; exact hx⟩

lemma rk_dotSolo [Measured C] (S : Sb X) : rk (dotSolo S) = rk S := by
  simp [Sb.rk_eq, dotSolo, Length.sb_prodPi]

section Bundle
variable {T : I → Type} [∀ i, Finite (T i)]

def dotPart (X : C) (i : I) : Mor (Tape (Σ i, T i) X) (Tape (T i) X) :=
  (flatten (fun _ : Σ i, T i => X)).inv ≫ₐ proj _ i

lemma dotPart_proj (x : El (Tape (Σ i, T i) X)) (i : I) (k : T i) :
    proj (fun _ => X) k (dotPart (T := T) X i x) = proj (fun _ : Σ i, T i => X) ⟨i, k⟩ x := by
  simpa [dotPart] using proj_flatten_inv (fun _ : Σ i, T i => X) x i k

variable (S : (i : I) → Dot (T i) X)

def dotBundle : Dot (Σ i, T i) X :=
  (flatten (fun _ : Σ i, T i => X)).hom.push (Sb.prodPi S)

lemma mem_dotBundle (x : El (Tape (Σ i, T i) X)) :
    x ∈ dotBundle S ↔ ∀ i, dotPart (T := T) X i x ∈ S i := by
  constructor
  · rintro ⟨z, hz, rfl⟩ i
    simpa [dotPart] using (hz i)
  · intro h
    exact ⟨(flatten (fun _ : Σ i, T i => X)).inv x,
      Sb.mem_prodPi.mpr (by simpa [dotPart] using h), by simp⟩

lemma plot.bundle :
    plot j (dotBundle S) = bundleSet (fun i => plot j (S i)) := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩ i
    exact ⟨_, (mem_dotBundle _ _).mp ht i, by funext k; simp [showAt, dotPart_proj]⟩
  · intro h
    choose y hy he using h
    refine ⟨_, ⟨tuple y, Sb.tuple_mem_prodPi.mpr hy, rfl⟩, ?_⟩
    funext ⟨i, k⟩
    simpa [showAt] using congrFun (he i) k

end Bundle

lemma rk_dotBundle [Measured C] {ι : Type} [Fintype ι]
    {T : ι → Type} [∀ i, Finite (T i)] (S : (i : ι) → Dot (T i) X) :
    rk (dotBundle S) = ∑ i, rk (S i) := by
  simp_rw [Sb.rk_eq]
  rw [dotBundle, Length.sb_push_monic _ (IsoA.hom_monic _), Length.sb_prodPi]

variable {K : Type} [CommRing K] [Module K A]

/-- Realize scalar operations (on A) via endomorphisms. -/
def Hands (j : El X →+ A) (v : K → Mor X X) : Prop :=
  ∀ a x, j (v a x) = a • j x

def Pen.dot (p : Pen K I J) (v : K → Mor X X) : Mor (Tape I X) (Tape J X) :=
  bipro.matrix (fun t i => v (p.coeff t i))

namespace Hands
variable {v : K → Mor X X} (h : Hands j v)
include h

lemma show_dot (p : Pen K I J) (x : El (Tape I X)) :
    showAt j (p.dot v x) = p.write (showAt j x) := by
  funext t
  let := Fintype.ofFinite I
  unfold Hands at h
  simp [showAt, Pen.dot, Pen.write_sum, matrix_apply, h]

lemma push (p : Pen K I J) (S : Dot I X) :
    plot j ((p.dot v).push S) = p.write '' (plot j S) := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (h.show_dot p x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, h.show_dot p x⟩

lemma kernel (hj : Function.Injective j) (p : Pen K I J) (S : Dot I X) :
    plot j (S ⊓ (p.dot v).ker) = p.kernel (plot j S) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, by rw [← h.show_dot, Mor.mem_ker.mp h0, plot.show_zero]⟩
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    exact ⟨x, ⟨hx, plot.show_inj hj (by rw [h.show_dot, h0, plot.show_zero])⟩, rfl⟩

end Hands

lemma hands_int : Hands j (fun a : ℤ => a • aid X) := by
  intro a x
  induction a using Int.induction_on with
  | zero => simp
  | succ n ih => simpa [add_smul] using ih
  | pred n ih => simpa [sub_smul] using ih

end OAI.NumberTheory.Langlands.BlochKato.TP.Spike
