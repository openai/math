module

public import OAI.AlgebraicGeometry.Langlands.RegularDisk
public import OAI.AlgebraicGeometry.Langlands.FiniteFlatHomotopies
public import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
public import OAI.AlgebraicGeometry.Langlands.AffinoidNoetherNormalization
import OAI.Algebra.Langlands.Miracle.Global

/-!
# Degree on regular affinoids via miracle flatness
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open Algebra.Langlands

open TateAlg

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]

lemma Parameters.flat {d} (a : Parameters A d) (b : Parameters B d)
    {f : A →ₐ[K] B} (hf : f.Finite) : f.Flat := by
  have : IsNoetherianRing A := Affinoid.isNoetherianRing K _
  have : IsNoetherianRing B := Affinoid.isNoetherianRing K _
  let := f.toAlgebra
  have : Module.Finite A B := hf
  change Module.Flat A B
  apply Miracle.flat_integral' d
  · rintro P hP
    obtain ⟨l,h,e,_⟩ := a P hP
    exact ⟨_,h.le,e⟩
  · rintro P hP
    obtain ⟨l,h,rfl,hr⟩ := b P hP
    exact ⟨_,h.ge,hr,fun y hy => Ideal.subset_span hy⟩

lemma degree_exists {d} (a : Parameters A d) (b : Parameters B d) [IsDomain A]
    {f : A →ₐ[K] B} (hf : f.Finite) : ∃ n, Degree f n :=
  Degree.exists_of_domain hf (a.flat b hf)

variable {ι : Type} [Finite ι]

lemma pt_bound {a : A} {c : ℝ} (h : ∀ x : A →ₐ[K] K, ‖x a‖ ≤ c)
    (x : Berk A) : x a ≤ c :=
  Berk.denseRange_pt.induction_on x (isClosed_le (Berk.continuous_eval _) continuous_const) h

lemma IsRegion.exists_pt {U : Set (Berk A)} (h : IsRegion K U) (hne : U.Nonempty) :
    ∃ z : A →ₐ[K] K, Berk.pt z ∈ U := by
  rw [← h.isDom.range] at hne ⊢
  obtain ⟨_,x,-⟩ := hne
  have := x.nontrivial
  obtain ⟨z⟩ := nonempty_pt (A := h.alg.carrier) K
  exact ⟨z.comp _,Berk.pt z,rfl⟩

lemma pt_lt {a b : A} (h : ∀ x : A →ₐ[K] K, ‖x a‖ < ‖x b‖)
    (x : Berk A) : x a < x b := by
  have hb : IsUnit b := (isUnit_iff K _).mpr fun y =>
    norm_pos_iff.mp <| (norm_nonneg _).trans_lt (h y)
  have reg := isRegion_rat K (fun _ : Unit => b) (fun _ => a) (fun y hy _ =>
    (((apply_nonneg y b).lt_of_ne' (hb.map y).ne_zero).trans_le (hy ())).ne')
  by_contra! hx
  obtain ⟨z,hz⟩ := reg.exists_pt ⟨x,fun _ => hx⟩
  exact (h z).not_ge (hz ())

lemma pt_small {a : A} (h : ∀ x : A →ₐ[K] K, ‖x a‖ < 1)
    (x : Berk A) : x a < 1 := by
  simpa only [map_one] using pt_lt (K := K) (a := a) (b := 1)
    (fun y => by simpa only [map_one, norm_one] using h y) x

lemma Degree.perturb_disk {f : TateAlg ι K →ₐ[K] A} {n} (h : Degree f n)
    (a : Parameters A (Nat.card ι)) (g : TateAlg ι K →ₐ[K] A)
    (hc : ∀ (z : A →ₐ[K] K) i, ‖z (f (X i)) - z (g (X i))‖ < 1) :
    Degree g n := by
  refine h.perturb_disk_of_flat ?_ g (fun x i =>
    pt_small (K := K) (fun z => by simpa only [map_sub] using hc z i) x)
  intro F
  exact ((Parameters.disk K ι).tate K Unit).flat (a.tate K _)

variable {P : Polybox K ι}

lemma _root_.OAI.AlgebraicGeometry.Langlands.Polybox.fits_pt {x : ι → A}
    (h : ∀ z : A →ₐ[K] K, P.Mem (z ∘ x)) : P.Fits x := by
  intro y i
  constructor
  · exact Berk.denseRange_pt.induction_on y
      (isClosed_le continuous_const (Berk.continuous_eval _)) (fun z => (h z i).1)
  · exact pt_bound (fun z => (h z i).2) y

lemma _root_.OAI.AlgebraicGeometry.Langlands.Polybox.close_pt {x y : ι → A}
    (h : ∀ (z : A →ₐ[K] K) i, ‖z (x i) - z (y i)‖ < ‖P.upper i‖ ∧
      (P.lower i ≠ 0 → ‖z (x i) - z (y i)‖ < ‖z (x i)‖)) :
    P.Close x y := by
  intro a i
  constructor
  · rw [← a.apply_algebraMap K (P.upper i)]
    apply pt_lt (K := K)
    intro z
    simpa only [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply] using (h z i).1
  intro hi
  apply pt_lt (K := K)
  intro z
  simpa only [map_sub] using (h z i).2 hi

lemma Degree.perturb_box {f : P.A →ₐ[K] A} {n} (h : Degree f n)
    (a : Parameters A (Nat.card ι)) (g : P.A →ₐ[K] A)
    (hc : P.Close (f ∘ P.X) (g ∘ P.X)) : Degree g n :=
  h.perturb_box_of_flat (fun _ => ((Parameters.box P).tate K Unit).flat (a.tate K _)) g hc

end OAI.AlgebraicGeometry.Langlands.Affinoid
