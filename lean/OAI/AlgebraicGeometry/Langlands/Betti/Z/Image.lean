module

public import OAI.AlgebraicGeometry.Langlands.Betti.Z.Data
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Residue

/-! # Image of a residue, tested on- and off-diagonal -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Z
open EtaleTheory HTheory CategoryTheory NumberTheory.Langlands.AG Space

variable {T B : HTheory ℂ ℂ} {f : Map T B}
variable {X : Over (spec ℂ)} {d : ℕ} {S : Square X d} {ρ : Resolution d S.diag}

structure ProperSquare (S : Square X d) (ρ : Resolution d S.diag) : Prop where
  slices : Slices S ρ
  off {U : Over (spec ℂ)} (j : U ⟶ S.Y) (ho : OpenImm j.left)
    (hd : Disjoint (Set.range (ptMap j.left)) (Set.range (ptMap S.diag.left))) :
    ∃ i : U ⟶ ρ.B, j = i ≫ ρ.π ∧ OpenImm i.left ∧ Pic.pull i.left ρ.s.L.cls = 0

variable (hT : T.Basic) (h : T.Residue ρ)
variable (hs : ProperSquare S ρ) (hf : Natural f) (hc : Sharp (via f))

include hT hs hf hc in
lemma point_ne : f S.spX _ (T.pointClass S h.z) ≠ 0 := by
  obtain ⟨U, q, v, I, hu, he⟩ := hs.slices
  have first : v ≫ (ρ.π ≫ S.l) = toBase U ≫ S.pt := by
    rw [← Category.assoc, ← he, Category.assoc, Square.slice, Square.pair_l,
      ← Category.assoc, comp_toBase]
  have corr (w : T.H ρ.E (2*d)) : T.pull v _ (h.corr w) = 0 := by
    induction w using ρ.induction h.basis with
    | zero => simp
    | add _ _ a b => simp [a, b]
    | slot s x =>
      rw [h.corr_slot]; split
      · simp
      have hpos : s.j ≠ 0 := by
        have : s.j + 2 * s.i.val = 2*d := s.eq
        omega
      rw [ρ.term_apply, GAlg.Hom.map_cup, ← pull_comp_apply, first,
        pull_comp_apply, (hT.point.2 s.j hpos).allEq (T.pull _ _ x) 0]
      simp
  intro hz
  have sp := hu.cspU.toSP
  have := congrArg (B.pull q _) hz
  rw [← hf sp S.spX, pointClass, ← pull_comp_apply, he, pull_comp_apply,
    h.pull_z, map_sub (T.pull v _), corr, sub_zero, GAlg.Hom.map_pow, Resolution.e,
    hT.pull_c sp ρ.spB, GAlg.Hom.map_pow, map_zero] at this
  exact hc.point hu this

include hs hf hc in
lemma image_support : DiagSupport B S (f S.spY _ h.z) := by
  intro U j ho hd
  obtain ⟨i, rfl, hi, hl⟩ := hs.off j ho hd
  rw [pull_comp_apply, ← hf ρ.spB S.spY, h.pull_z, map_sub, map_sub]
  have he : B.pull i 2 (f ρ.spB 2 (ρ.e T)) = 0 := hc.support _ i hi _ hl
  have he' (k : ℕ) (hk : k ≠ 0) :
      B.pull i _ (f ρ.spB _ ((T.H _).pow (ρ.e T) k)) = 0 := by
    rw [GAlg.Hom.map_pow, GAlg.Hom.map_pow, he]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [GAlg.pow_succ]
    exact map_zero _
  have corr (w : T.H ρ.E (2*d)) : B.pull i _ (f ρ.spB _ (h.corr w)) = 0 := by
    induction w using ρ.induction h.basis with
    | zero => simp
    | add _ _ a b => simp [a, b]
    | slot s x =>
      rw [h.corr_slot]; split
      · simp
      rename_i hpos
      rw [ρ.term_apply, GAlg.Hom.map_cup, GAlg.Hom.map_cup, he' _ hpos, map_zero]
  rw [he' _ h.pos.ne', corr, sub_zero]

variable (hB : Sink B)

structure Sealed (f : Map T B) (S : Square X d) (z : T.H S.Y (2*d)) : Prop where
  pd : T.PD S z
  sealedBy : GAlg.Seal pd (f S.spX) (f S.spY) (B.pull S.l) (B.pull S.r)

include hT hf hB in
lemma sealed {z : T.H S.Y (2*d)} (central : T.Central S z)
    (central' : B.Central S (f S.spY _ z))
    (ne : f S.spX _ (T.pointClass S z) ≠ 0) : Sealed f S z where
  pd := hT.pd S central fun e => ne (by rw [e, map_zero])
  sealedBy := {
    kunneth := hB.kunneth S
    coords := fun e x y => by
      rw [GAlg.cross_apply, GAlg.Hom.map_cup, GAlg.cross_apply, hf S.spY S.spX, hf S.spY S.spX]
    ne := ne
    central := fun x => central' x }

include hT hs hf hc hB in
lemma sealed_residue : Sealed f S h.z :=
  sealed hT hf hB h.central
    (hB.central S _ (image_support h hs hf hc)) (point_ne hT h hs hf hc)

include hT hf hB in
lemma sealed_zero (S : Square X 0) : Sealed f S (T.H S.Y).one := by
  apply sealed hT hf hB (S := S) (fun _ x => (hT.pd_zero S).central x)
  · rw [GAlg.Hom.map_one]
    intro i x
    have := S.zero rfl
    have : S.r = S.l := (cancel_mono (toBase X)).mp (by simp)
    change (B.H S.Y).cup _ (B.H _).one _ = _
    rw [this, GAlg.one_cup, GAlg.cup_one]
  · unfold pointClass
    intro h
    have := congrArg (B.pull S.pt _) h
    simp only [Nat.mul_zero, GAlg.Hom.map_one, map_zero] at this
    exact (one_ne_zero (α := ℂ)) (hB.point.1.1 (by simp [this]))

end OAI.AlgebraicGeometry.Langlands.Betti.Z
