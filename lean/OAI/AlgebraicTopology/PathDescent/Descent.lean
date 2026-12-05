module

public import OAI.AlgebraicTopology.PathDescent.Development

namespace OAI

@[expose] public section

/-! # A van Kampen theorem via subdivision of the square

For **group-valued** transports, we prove unrestricted descent over an open cover.
We use this to justify that the bar passages contribute *free group* generators,
and to justify some of our fundamental group presentations.
-/
set_option autoImplicit false

namespace AlgebraicTopology.PathDescent
open Set unitInterval
variable {X G ι : Type*} [TopologicalSpace X] [Group G]
namespace LocalTransports
noncomputable section
variable (D : LocalTransports X ι G) (F : ParamSquare X)

lemma global_read_of_patch (i : ι) (c : Curve (D.chart i)) :
    D.readGlobal ((D.incl i).comp c) = (D.read i).read c := by
  have H := D.inChart_of_eq c rfl
  rw [D.global_of_inChart i H]
  exact D.locallyRead_eq _ _ H _ rfl

lemma rect_square (i : ι) (a b c d : I) (hab : a ≤ b) (hcd : c ≤ d)
    (h : ∀ p ∈ Icc a b ×ˢ Icc c d, F p ∈ D.chart i) :
    D.readGlobal (part (row F a) c d) * D.readGlobal (part (col F d) a b) =
      D.readGlobal (part (col F c) a b) * D.readGlobal (part (row F b) c d) := by
  have h' (z : I × I) : rect F a b c d z ∈ D.chart i :=
    h (Icc.convexComb a b z.1, Icc.convexComb c d z.2)
      ⟨⟨Icc.le_convexComb hab _, Icc.convexComb_le hab _⟩,
       ⟨Icc.le_convexComb hcd _, Icc.convexComb_le hcd _⟩⟩
  let K : ParamSquare (D.chart i) := ⟨fun z => ⟨rect F a b c d z, h' z⟩, by fun_prop⟩
  let J := rect F a b c d
  suffices D.readGlobal (row J 0) * D.readGlobal (col J 1) =
      D.readGlobal (col J 0) * D.readGlobal (row J 1) by simpa [J, row_rect, col_rect] using this
  have hj : J = (D.incl i).comp K := rfl
  rw [hj]; simp only [row_map, col_map, D.global_read_of_patch]
  exact (D.read i).square _

lemma squares_trans (A B C U V W D : G) (h : A * U = V * B)
    (h' : C * W = U * D) : A * C * W = V * (B * D) := by
  rw [mul_assoc, h', ←mul_assoc, h, mul_assoc]

lemma squares_trans' (A B C U V W D : G) (h : A * U = V * B)
    (h' : B * W = C * D) : A * (U * W) = V * C * D := by
  rw [←mul_assoc, h, mul_assoc, h', mul_assoc]

theorem global_square : D.readGlobal (row F 0) * D.readGlobal (col F 1) =
    D.readGlobal (col F 0) * D.readGlobal (row F 1) := by
  obtain ⟨t, ht, mon, ⟨n, hn⟩, H⟩ := exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
    (fun i ↦ (D.opens i).preimage F.continuous) (fun u _ ↦ Set.mem_iUnion.2 (D.cover (F u)))
  let R (t c d : I) := D.readGlobal (part (row F t) c d)
  let C (t a b : I) := D.readGlobal (part (col F t) a b)
  have strip (m j : ℕ) :
      R (t m) (t 0) (t j) * C (t j) (t m) (t (m+1)) =
        C (t 0) (t m) (t (m+1)) * R (t (m+1)) (t 0) (t j) := by
    induction j with
    | zero => simp [R, D.global_const]
    | succ j ih =>
      have split (x : I) : R x (t 0) (t (j+1)) = R x (t 0) (t j) * R x (t j) (t (j+1)) :=
        (D.readGlobal_consecutive (mon j.zero_le) (mon j.le_succ)).symm
      rw [split, split]
      apply squares_trans _ _ _ _ _ _ _ ih
      obtain ⟨i, hi⟩ := H m j
      exact D.rect_square F i _ _ _ _ (mon m.le_succ) (mon j.le_succ) (fun _ h => hi h)
  have full (m : ℕ) : R (t 0) (t 0) (t n) * C (t n) (t 0) (t m) =
      C (t 0) (t 0) (t m) * R (t m) (t 0) (t n) := by
    induction m with
    | zero => simp [C, D.global_const]
    | succ m ih =>
      have split (x : I) : C x (t 0) (t (m+1)) = C x (t 0) (t m) * C x (t m) (t (m+1)) :=
        (D.readGlobal_consecutive (mon m.zero_le) (mon m.le_succ)).symm
      rw [split, split]
      exact squares_trans' _ _ _ _ _ _ _ ih (strip m n)
  simpa [C, R, ht, hn n le_rfl] using full n

/-- Apply van Kampen to glue the compatible transports over the open cover. -/
def glued : Transport X G where
  read := D.readGlobal
  const := D.global_const
  split _ := D.global_split
  square := D.global_square

theorem glued_patch (i : ι) : D.glued.pull (D.incl i) = D.read i :=
  Transport.ext (funext fun c => D.global_read_of_patch i c)

theorem glued_of_inChart {i : ι} {c : Curve X} (h : D.InChart i c) : D.glued.read c =
    D.locallyRead i c := D.global_of_inChart i h

theorem glued_unique (T : Transport X G) (h : ∀ i, T.pull (D.incl i) = D.read i) :
    T = D.glued := by
  apply Transport.ext
  funext γ
  let v := fun a => T.read (part γ 0 a)
  have hv : D.IsPartialTransport γ v 1 := by
    refine ⟨by simp [v, T.const], ?_⟩
    intro s t i hst _ fit
    dsimp [v]
    rw [T.sub_split _ (show (0 : I) ≤ s from bot_le) hst]
    let c : Curve (D.chart i) := ⟨fun u => ⟨part γ s t u, fit u⟩, by fun_prop⟩
    have he : part γ s t = (D.incl i).comp c := rfl
    rw [D.locallyRead_eq i i fit c he, he, ← h]
    rfl
  change _ = D.readGlobal γ
  rw [readGlobal, D.solution_end_unique (D.solution_spec γ) hv]; simp [v]

end
end LocalTransports

/-- Restriction along an open cover detects equality of path transports. -/
theorem Transport.ext_of_cover (T T' : Transport X G) (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (cover : ∀ x : X, ∃ i, x ∈ U i)
    (incl : (i : ι) → C(U i, X)) (hi : ∀ i (x : U i), incl i x = x)
    (h : ∀ i, T.pull (incl i) = T'.pull (incl i)) : T = T' := by
  let D : LocalTransports X ι G := {
    chart := U
    opens := ho
    cover := cover
    read := fun i => T.pull (incl i)
    agree i j c d H := by
      change T.read _ = T.read _
      apply congrArg T.read
      ext
      simp only [ContinuousMap.comp_apply, hi, H] }
  have eq (i) : D.incl i = incl i := by
    apply ContinuousMap.ext; exact fun x => (hi i x).symm
  exact (D.glued_unique T fun i => by rw [eq]).trans
    (D.glued_unique T' fun i => by rw [eq, ← h]).symm

end AlgebraicTopology.PathDescent

end

end OAI
