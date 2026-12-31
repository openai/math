module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Test
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe.Exhibit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Output
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Universal
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Transfer
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
import Mathlib.Basic.ENNReal.Operations

/-!
# From tests to packet output

Collect tests, get a palette and apply entropy machinery.
Each label gives full entropy on its positive packet:
the upper projection contributes its entire price.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec

open Probe Filter

/-- Saturation via shear inequality. -/
private theorem full {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
    (hs : E.Stone X) (G : AddSubgroup X) (hg : E.Stable (G : Set X))
    {A : Set X} (ha : E.Compact A) (ne : A.Nonempty) (sub : A ⊆ G)
    (eq : E.h A {0} = E.h (G : Set X) {0}) (fin : E.h (G : Set X) {0} ≠ ⊤) :
    (G : Set X) ⊆ A := by
  apply hs.reflect ha
  apply nonpos_iff_eq_zero.mp
  apply ENNReal.le_of_add_le_add_right fin
  rw [zero_add]
  conv_lhs => rw [← eq]
  exact hg.le_h_diff ha.stable ⟨_,G.zero_mem⟩ ne fin
    (fun _ hx _ hy => G.sub_mem hx (sub hy))

variable {ι C T : Type} [AddCommGroup C] [Lattice C] [Module ℝ C] [Fintype ι]
    {F : Frame ι C} {charge : T → C} {eqs : Set (Word T)} {bits : Prop}

variable {X : Type} [CommRing X] {M : Model C T X} {E : Point} [Module E.R X]

/-- Final entropy argument, assuming compact witness sets for each kind. -/
private theorem finish
    (v : M.Valid F charge eqs bits)
    (stone : E.Stone X)
    (one : ∀ m : E.M, m • (1 : X) = 1)
    (mul : ∀ (m : E.M) (x y : X), m • (x*y) = (m • x) * (m • y))
    (cut : ∀ b, E.Equivar (M.B.cut b))
    (actor : ∀ (m : E.M) t, m • M.actor t = M.actor t)
    (box : ∀ p, E.Compact (M.B.box p : Set X))
    (A : Kind ι bits → Set X)
    (compact : ∀ k, E.Compact (A k))
    (ne : ∀ k, (A k).Nonempty)
    (sub : ∀ k, A k ⊆ M.domain F k)
    (rect : ∀ P, (M.packet F P : Set X) ⊆ A (.rect P))
    (price : ∀ k, E.h (A k) (M.B.slice k.P.band ⁻¹' {0}) = ENNReal.ofReal k.P.mass) :
    Nonempty (Output F charge eqs bits) := by
  have slice (I) : E.Equivar (M.B.slice I) := by
    intro m x
    rw [Spectrum.slice_apply, Spectrum.slice_apply, cut, cut, smul_sub]
  let D (k : Kind ι bits) := M.B.slice k.P.band '' A k
  have pd (k) : E.h (D k) {0} = ENNReal.ofReal k.P.mass :=
    ((slice _).h_preimage _ _).symm.trans (price k)
  have into (k) : D k ⊆ M.packet F k.P := by
    rintro _ ⟨x,hx,rfl⟩
    exact M.slice_mem (sub k hx)
  have cd (k) : E.Compact (D k) := (compact k).image (slice _)
  have rd (P) : (M.packet F P : Set X) = D (.rect P) :=
    Set.Subset.antisymm (fun _ hx => ⟨_,rect _ hx,M.slice_eq hx⟩) (into (.rect P))
  have pp (P) : E.h (M.packet F P : Set X) {0} = ENNReal.ofReal P.mass := by
    rw [rd]; exact pd _
  have onto (k) : (M.packet F k.P : Set X) ⊆ D k :=
    full stone _ (by rw [rd]; exact (cd _).stable)
      (cd k) ((ne k).image _) (into k)
      ((pd k).trans (pp _).symm)
      (by rw [pp]; exact ENNReal.ofReal_ne_top)
  refine ⟨⟨E,X,M,v,stone,one,mul,cut,actor,box,?_,?_⟩⟩
  · intro I h p
    rw [mul_comm]
    simp only [Frame.vol,F.width_j]
    exact pp ⟨I.lo,I.hi,h,I.lo_le_hi,p⟩
  · intro hb p q hq hp x hx
    let b : Bit ι := ⟨p,q,hq,hp⟩
    obtain ⟨e,he,eq⟩ := onto (.bit hb b) hx
    have he' : M.BitCondition F b e := sub _ he
    exact ⟨e,he'.below,he'.eqn,eq,he'.cone⟩

/-- Engine pass (shared by spectral extension and bit enhancement). -/
theorem pass (hm : Museum) (h : CanTest F charge eqs bits) :
    Nonempty (Output F charge eqs bits) := by
  obtain ⟨Y,_,N,v,w⟩ := h.universal
  obtain ⟨Z⟩ := hm v.palette (v.tested w)
  have r := Z.pho.represents_rep
  obtain ⟨S,t⟩ := Transfer.exists_model (P := Z.pho) (N := fun _ => N)
    (fun _ => ⟨_,Z.atom_rep _⟩) (fun b x => ⟨_,Z.cut_rep b (r x)⟩)
  let A (k : Kind ι bits) := Z.pho.pull fun _ => N.domain F k
  have c (k) : Z.E.Compact (A k) := Z.compact _
  have valid : S.Valid F charge eqs bits :=
    t.valid (fun _ => v) (fun _ hw => Eventually.of_forall fun _ => hw)
  refine finish valid Z.stone Z.one Z.mul ?_ ?_ ?_ A c ?_ ?_ ?_ ?_
  · intro b
    have e : ⇑(S.B.cut b) = Z.cut b := funext fun x =>
      ((t.cut b (r x)).eq (Z.cut_rep b (r x))).mpr (Eventually.of_forall fun _ => rfl)
    rw [e]
    exact Z.cut_equivar b
  · intro m a
    have e := ((t.actor a).eq (Z.atom_rep a)).mpr (Eventually.of_forall fun _ => rfl)
    rw [e]
    exact Z.atom_fixed m a
  · intro p
    have e : (S.B.box p : Set Z.X) = Z.pho.pull fun _ => N.B.box p :=
      Set.ext fun x => (t.box p (r x)).trans ((r x).mem _).symm
    rw [e]
    exact Z.compact _
  · exact fun k => ⟨0,(Z.pho.zero.mem _).mpr (Eventually.of_forall fun _ => N.zero_mem F k)⟩
  · exact fun _ x hx => t.domain (r x) (((r x).mem _).mp hx)
  · exact fun P x hx => ((r x).mem _).mpr ((t.packet F P (r x)).mp hx)
  · intro k
    let B := Z.pho.pull fun _ => {y | N.quiet y}
    have e : A k ∩ (S.B.slice k.P.band ⁻¹' {0}) = A k ∩ B := by
      ext x
      simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff]
      refine and_congr_right fun hx => ?_
      unfold B
      rw [(t.slice _ (r x)).eq Z.pho.zero, (r x).mem]
      apply eventually_congr
      exact (((r x).mem _).mp hx).mono fun _ hi => (v.quiet_iff hi).symm
    rw [← (c k).stable.h_local, e, (c k).stable.h_local]
    exact Z.price k

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec
