module

public import OAI.NumberTheory.Langlands.AG.Bend.Twin
public import OAI.NumberTheory.Langlands.AG.Bend.Quad
public import OAI.NumberTheory.Langlands.AG.Bend.Clean
public import OAI.NumberTheory.Langlands.AG.QC.Line.IsFrame
public import OAI.NumberTheory.Langlands.AG.GD.CanNet

/-!
# Sharpness on the deformation
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Bend

open Space

variable {k : Type} [Field k]
variable {X Y : Space k} {A B : CommAlgCat.{0} k}

variable {G : GD X} {H : GD Y} (s : EStamp G)

private abbrev Frames (p : X A) := s.stamp.L.Frame p

private lemma frames (p : X A) :
    FLocal A fun φ => Nonempty (Frames s (X.map φ p)) := by
  apply ZLocal.fpqc
  intro q
  obtain ⟨m, d, h⟩ := s.stamp.L.exists_pair_notMem p _ q.isPrime.ne_top
  exact ⟨_, h, fun _ φ u => ⟨(s.stamp.L.isFrame_map_of_pair m d φ rfl u).frame⟩⟩

private def prepared (p : X A) :=
  ∃ B, ∃ q : X B, s.SharpAt q ∧ Nonempty (Frames s q) ∧ ∃ φ, X.map φ q = p

private lemma prepare (net : G.CanNet) (h : s.Sharp) (p : X A) :
    FLocal A fun φ => prepared s (X.map φ p) := by
  obtain ⟨R, q, fq, cq⟩ := net.atlas
  have l : FLocal R fun ψ => prepared s (X.map ψ q) := by
    obtain ⟨c, hc⟩ := (frames s q).exists_cover
    exact ⟨c, fun i _ ψ => ⟨_, _, CArt.sharp_flat (h q fq) (c.flat i), hc i, ψ,
      (X.map_comp ..).symm⟩⟩
  refine (cq p).bind ?_
  rintro B φ ⟨g, hg⟩
  exact (l.base g).mono fun ψ => by
    erw [X.map_comp, X.map_comp, show X.map g q = _ from hg]; exact id

private lemma lin_ext {p : X A} (e : Frames s p)
    (f g : s.stamp.L.sheaf.obj p →ₗ[A] A) (h : f e.vec = g e.vec) : f = g :=
  LinearMap.ext fun m => by rw [← e.coeff_smul_vec m, map_smul, map_smul, h]

private lemma realize (v : V s A) (p : X B) (e : Frames s p)
    (j : B ⟶ A) (ex : X.map j p = x _ v)
    (a b : B) (h : a * b = atForm s.stamp p e.vec)
    (ha : j a = t _ v) (hb : j b = form _ v (e.map j ex).vec)
    (hs : s.SharpAt p ∨ IsRegular b) :
    ∃ u : V s B, t _ u = a ∧ (pole s).SharpAt u ∧ (V s).map j u = v := by
  let f := b • e.coeffL.toLinearMap
  have hf (m) : f m = b * e.coeff m := rfl
  have fb : f e.vec = b := by simp [hf]
  have l : a • f = atForm s.stamp p :=
    lin_ext s e _ _ (by rw [LinearMap.smul_apply, fb]; exact h)
  refine ⟨mk _ p a f l, rfl, ?_, map_eq s j _ _ ex ha ?_⟩
  · change Function.Injective f
    rcases hs with k | k
    · rw [EStamp.SharpAt] at k
      change Function.Injective (atForm s.stamp p) at k
      rw [← l] at k
      exact fun _ _ g => k (congrArg (a • ·) g)
    · exact k.1.comp e.coeff_injective
  · apply lin_ext s (e.map j ex)
    rw [show w _ v = form _ v from rfl, ← hb, e.vec_map, ← fb]
    exact QC.happ_map (E := s.stamp.L.bund) (N := QC.unit X) j ex f e.vec

private lemma base_coord (p : X A) (e : Frames s p) (i : A ⟶ B) {q} (hx : X.map i p = q) :
    i (atForm s.stamp p e.vec) = atForm s.stamp q (e.map i hx).vec := by
  rw [e.vec_map]
  exact (s.e.hom.naturality i hx e.vec).symm

private lemma pole_factors (v : V s A) (h : prepared s (x _ v)) :
    Factors (pole s) v := by
  obtain ⟨R, p, hp, ⟨e⟩, φ, ex⟩ := h
  obtain ⟨B, i, j, a, b, fi, rfl, ha, hb, l⟩ :=
    flexible φ (t _ v) (form _ v (e.map φ ex).vec) (atForm s.stamp p e.vec)
      (by rw [base_coord _ _ _ _ ex, ← law _ v]; rfl)
  rw [X.map_comp] at ex
  obtain ⟨u, -, hu, eu⟩ := realize s v _ (e.map i rfl) j ex a b
    (l.trans (base_coord s p e i rfl)) ha (by rw [e.map_map]; exact hb)
    (.inl (CArt.sharp_flat hp fi))
  exact ⟨B, u, hu, j, eu⟩

lemma pole_sharp (net : G.CanNet) (h : s.Sharp) : (pole s).Sharp :=
  sharp _ fun v => (prepare s net h (x _ v)).mono fun _ hv => pole_factors s _ hv

private lemma initial_factors (v : V s A) (z : t _ v = 0)
    (h : Nonempty (Frames s (x _ v))) : Factors (initial s) ⟨v, z⟩ := by
  obtain ⟨e⟩ := h
  obtain ⟨B, i, j, b, -, r, k, hb⟩ := flex (𝟙 A) (form _ v e.vec)
  have ex : X.map j (X.map i (x _ v)) = x _ v := by rw [← X.map_comp, r, X.map_id]
  have g : (e.map i rfl).map j ex = e := by
    rw [e.map_map]
    generalize_proofs hh
    revert hh
    rw [r]
    exact fun _ => e.map_id
  have l : atForm s.stamp (x _ v) = 0 := by rw [← law _ v, z, zero_smul]
  obtain ⟨u, tu, hu, eu⟩ := realize s v _ (e.map i rfl) j ex 0 b
    (by rw [zero_mul, ← base_coord, l, LinearMap.zero_apply]; exact (map_zero i.hom).symm)
    ((map_zero j.hom).trans z.symm) (by rwa [g]) (.inr k)
  exact ⟨B, ⟨u, tu⟩, hu, j, Subtype.ext eu⟩

lemma initial_sharp : (initial s).Sharp :=
  sharp _ fun v => (frames s (x _ v.val)).mono fun φ =>
    initial_factors s _ ((W s).map φ v).property

end Bend
end OAI.NumberTheory.Langlands.AG
