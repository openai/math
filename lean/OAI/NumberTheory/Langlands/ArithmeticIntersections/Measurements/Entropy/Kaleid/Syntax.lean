module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Chord

/-!
# Kernels

Definition `Kernel`: expression in products, cuts, and integer sums.
`Clean.close_kernel`: indeed a clean lens gives a global kernel, by
assembling along all the micros. On each `pick` sees exactly
that individual lens (even in negative frequencies).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

open Air Mesh

variable {D : Tube}

/-- On raw (non-micro) test ring: expression of depth ≤ d,
counting products and cuts. Multidegree m (slots plus extra
variable `none`). -/
inductive Shape (D : Tube) :
    ℕ → Multiset (Option ℕ) → ((ℕ → D.R) → D.R → D.R) → Prop
  | zero d m : Shape D d m 0
  | one : Shape D 0 0 1
  | arg (i) : Shape D 0 {some i} (fun x _ => x i)
  | extra : Shape D 0 {none} (fun _ z => z)
  | mono {d e m f} (le : d ≤ e) : Shape D d m f → Shape D e m f
  | add {d m f g} : Shape D d m f → Shape D d m g → Shape D d m (f+g)
  | neg {d m f} : Shape D d m f → Shape D d m (-f)
  | mul {d m n f g} : Shape D d m f → Shape D d n g → Shape D (d+1) (m+n) (f*g)
  | cut {d m f} (i c) : Shape D d m f →
      Shape D (d+1) m (fun x z => (D.cuts i).proj c (f x z))

/-- Internal expression of bounded depth, in the variables from
`s` and one extra. -/
def Kernel (s : Finset ℕ) (F : (ℕ → Air D) → Air D → Air D) : Prop :=
  ∃ (d : ℕ) (f : ℕ → (ℕ → D.R) → D.R → D.R),
    (∀ n, Shape D d ((∑ i ∈ s, {some i}) + {none}) (f n)) ∧
    ∀ (x : ℕ → ℕ → D.R) z, F (fun i => feed (x i)) (feed z) = feed (fun n => f n (fun i => x i n) (z n))

/-- Attempt to reassemble across the micros. -/
def close (k : Lamp D) (x : ℕ → Air D) (z : Air D) : Air D :=
  Classical.epsilon fun r => ∀ w, pick D w r = pick D w (k w x z)

namespace Clean

private structure Frame (D : Tube) where
  w : Shard
  x : ℕ → ℕ → D.R
  z : ℕ → D.R

private def code : Chord D (Frame D) Frame.w (Multiset (Option ℕ)) where
  ok m := {
    carrier := {b | ∃ (d : ℕ) (f : ∀ n, Partn n → (ℕ → D.R) → D.R → D.R),
      (∀ n i, Shape D d m (f n i)) ∧
      ∀ t, b t = feed (fun n => f n (t.w n) (fun j => t.x j n) (t.z n))}
    zero_mem' := ⟨0,fun _ _ => 0, fun _ _ => .zero .., fun _ => rfl⟩
    neg_mem' := by
      rintro b ⟨d,f,s,t⟩
      refine ⟨d,-f, fun n i => (s n i).neg, fun _ => ?_⟩
      rw [Pi.neg_apply,t]; rfl
    add_mem' := by
      rintro b b' ⟨d,f,s,t⟩ ⟨e,g,s',t'⟩
      refine ⟨max d e,f+g, fun n i =>
        ((s n i).mono (le_max_left ..)).add ((s' n i).mono (le_max_right ..)), fun _ => ?_⟩
      rw [Pi.add_apply,t,t']; rfl
  }
  one := ⟨0,fun _ _ => 1,fun _ _ => .one, fun _ => rfl⟩
  mul := by
    rintro m m' b b' ⟨d,f,s,t⟩ ⟨e,g,s',t'⟩
    refine ⟨max d e + 1, f*g, fun n i =>
      ((s n i).mono (le_max_left ..)).mul ((s' n i).mono (le_max_right ..)), fun _ => ?_⟩
    rw [Pi.mul_apply,t,t']; rfl
  cut := by
    rintro m b ⟨d,f,s,t⟩ i c
    refine ⟨d+1, fun n j x z => (D.cuts i).proj (c n j) (f n j x z),
      fun n j => (s n j).cut .., fun _ => ?_⟩
    dsimp; rw [t]; rfl


private lemma sum_shape {α} {d m}
    {f : α → (ℕ → D.R) → D.R → D.R} (h : ∀ i, Shape D d m (f i)) (s : Finset α) :
    Shape D d m (fun x z => ∑ i ∈ s, f i x z) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero ..
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

variable {s : Finset ℕ} {k : Lamp D}

private lemma close_spec (hk : Clean s k) :
    Kernel s (close k) ∧ ∀ w x z, pick D w (close k x z) = pick D w (k w x z) := by
  obtain ⟨d,f,sf,e⟩ := hk.preserve code (a := fun i => {some i}) (b := {none})
    (x := fun t i => feed (t.x i)) (z := fun t => feed t.z)
    (fun i _ => ⟨0,fun _ _ x _ => x i, fun _ _ => .arg i,fun _ => rfl⟩)
    ⟨0,fun _ _ _ z => z, fun _ _ => .extra,fun _ => rfl⟩
  let r n (x : ℕ → D.R) (z : D.R) :=
    ∑ i : Partn n, D.ax.proj (cell D _ i) (f n i x z)
  have eq (x : ℕ → ℕ → D.R) (z : ℕ → D.R) (w : Shard) :
      pick D w (feed fun n => r n (fun i => x i n) (z n)) =
        pick D w (k w (fun i => feed (x i)) (feed z)) := by

    specialize e ⟨w,x,z⟩
    dsimp at e
    rw [e]
    exact mosaic_pick D w (fun n i => f n i (fun j => x j n) (z n))
  have e' (x z) : ∀ w, pick D w (close k x z) = pick D w (k w x z) := by
    induction z using hence with | _ z =>
    have these (i) : ∃ t, x i = feed t := hence (p := fun x => ∃ t, x = feed t) (fun _ => ⟨_,rfl⟩) _
    choose x₀ hx using these
    rw [funext hx]
    exact Classical.epsilon_spec (⟨_,eq x₀ z⟩ : ∃ b, ∀ w,
      pick D w b = pick D w (k w (fun i => feed (x₀ i)) (feed z)))
  refine ⟨⟨d+1,r,
    fun n => sum_shape (fun i : Partn n => (sf n i).cut .ab (cell D _ i)) Finset.univ,
    fun x z => separate D (fun w => (e' _ _ w).trans (eq _ _ _).symm)⟩,
    fun w x z => e' x z w⟩

lemma close_kernel (hk : Clean s k) : Kernel s (close k) := hk.close_spec.1

lemma close_pick (hk : Clean s k) (w x z) :
    pick D w (close k x z) = pick D w (k w x z) := hk.close_spec.2 w x z

end Clean

end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
