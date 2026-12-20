module
public import OAI.NumberTheory.HeckeWeil.AR.Height
public import OAI.NumberTheory.HeckeWeil.G.DupWeb
public import OAI.NumberTheory.HeckeWeil.G.Center
public import OAI.NumberTheory.HeckeWeil.G.Spectator

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-!
# Splitting via spectator tapes

Working with a complete CAT web on a rich frame.
Given centered x on A ▣ B, we start with x itself as both factors, regarded
as points with extra spectator tapes. Precisely: we have taped factors
y and z, such that their product is near a product of x with a
"garbage" point on the tapes. ("Near" at the swap-defect threshold.)

For fixed z with its tape, this condition on y is closed, convex, and
preserved by padding to larger tapes. Such solvable criteria always
have mobile solutions, by minimizing the norm over all tapes and exploiting the
uniqueness of the minimizer on each tape. We can also add in other
constraints: centering and possibly a height bound.

Hence we can replace y by a mobile factor (possibly changing its
tape), and then do the same for z. In the spectator extension we
have idempotence so these factors are now bona fide points without
tapes. Orthogonality lets us ignore the garbage and conclude x is
approximately split.
-/

namespace Dup
open OAI.NumberTheory.HeckeWeil.AR Web Filter
open scoped Topology

variable {F : Frame} {A B S T U : F} {W : Web F}

open OAI.NumberTheory.Transcendence.Schanuel.CAT

variable [CompleteCat W]

theorem mobile_solution [Rich F] (crit : ∀ T, Set (W (A ▣ T)))
    (cl : ∀ T, IsClosed (crit T)) (cv : ∀ T, Geoconvex (crit T))
    (pad : ∀ {S T} (p : Pad S T), Set.MapsTo p.run (crit S) (crit T))
    (start : ∃ S, (crit S).Nonempty) :
    ∃ T, ∃ x ∈ crit T, Mobile x := by
  let sizes := {r | ∃ S, ∃ x ∈ crit S, size x = r}
  have ne : sizes.Nonempty := by
    obtain ⟨S, x, h⟩ := start
    exact ⟨_, S, x, h, rfl⟩
  have bd : BddBelow sizes := ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact size_nonneg _⟩
  obtain ⟨r, -, l, h⟩ := exists_seq_tendsto_sInf ne bd
  change ∀ n, ∃ S, ∃ x ∈ crit S, _ at h
  choose S x mem val using h
  obtain ⟨T, t⟩ := Rich.bound S
  let a := project (crit T) 0
  obtain ⟨g⟩ := t 0
  have ha : Projects (crit T) 0 a :=
    (cv T).projects (cl T).isComplete ⟨_, pad g (mem 0)⟩ 0
  have lo : size a ≤ sInf sizes := by
    apply ge_of_tendsto' l
    intro n
    obtain ⟨p⟩ := t n
    have e := ha.dist_le (pad p (mem n))
    simpa [dist_origin_left, Pad.run, val] using e
  refine ⟨T, a, ha.mem, ?_⟩
  intro U p q
  let b := project (crit U) 0
  have hb : Projects (crit U) 0 b :=
    (cv U).projects (cl U).isComplete ⟨_, pad p ha.mem⟩ 0
  have le : size a ≤ size b := lo.trans (csInf_le bd ⟨U, b, hb.mem, rfl⟩)
  have eq (p : Pad T U) : p.run a = b :=
    hb.unique (pad p ha.mem) (by simpa [dist_origin_left, Pad.run] using le)
  exact (eq p).trans (eq q).symm

def tube (x : W A) (T : F) (r : ℝ) : Set (W (A ▣ T)) :=
  {y | ∃ w, dist y (x ⊗ᵍ w) ≤ r}

lemma closed_tube (x : W A) (T : F) (r : ℝ) : IsClosed (tube x T r) := by
  let s := Set.range (fun w : W T => x ⊗ᵍ w)
  have cv : Geoconvex s := by
    rintro _ ⟨w, rfl⟩ _ ⟨z, rfl⟩ t
    exact ⟨_, (isometry_ten_l x).map_chord w z t⟩
  have cp : IsComplete s := (isometry_ten_l x).isClosedEmbedding.isClosed_range.isComplete
  have ne : s.Nonempty := ⟨_, 0, rfl⟩
  have eq : tube x T r = {y | dist y (project s y) ≤ r} := by
    ext y
    have p := cv.projects cp ne y
    constructor
    · rintro ⟨w, h⟩
      exact (p.dist_le ⟨w, rfl⟩).trans h
    · intro h
      obtain ⟨w, e⟩ := p.mem
      exact ⟨w, by dsimp at e; rw [e]; exact h⟩
  rw [eq]
  exact isClosed_le (continuous_id.dist (cv.lipschitz_project cp ne).continuous)
    continuous_const

lemma convex_tube (x : W A) (T : F) (r : ℝ) : Geoconvex (tube x T r) := by
  rintro y ⟨w, h⟩ z ⟨v, k⟩ t
  refine ⟨chord w v t, ?_⟩
  calc
    _ = dist (chord y z t) (chord (x ⊗ᵍ w) (x ⊗ᵍ v) t) :=
      congrArg _ ((isometry_ten_l x).map_chord w v t)
    _ ≤ _ := dist_chord_le ..
    _ ≤ (1 - t) * r + t * r := add_le_add
      (mul_le_mul_of_nonneg_left h (unitInterval.one_minus_nonneg t))
      (mul_le_mul_of_nonneg_left k (unitInterval.nonneg t))
    _ = r := by ring

omit [CompleteCat W] in
lemma tube_pad (p : Pad S T) {x : W A} {r} :
    Set.MapsTo p.run (tube x S r) (tube x T r) := by
  rintro y ⟨w, h⟩
  exact ⟨_, by rw [← p.run_ten x w]; exact ((p.after A).dist_flow ..).le.trans h⟩

variable [Rich F]

lemma mobile_tube (c : ∀ A, Set (W A)) (cl : ∀ A, IsClosed (c A)) (cv : ∀ A, Geoconvex (c A))
    (grow : ∀ {A B} (p : Pad A B) (x : W A), p.flow x ∈ c B ↔ x ∈ c A)
    (x : W B) (r : ℝ)
    (tape : F → F)
    (f : ∀ T, W (A ▣ T) → W (B ▣ tape T))
    (iso : ∀ T, Isometry (f T))
    (pad : ∀ {S T} (p : Pad S T),
      ∃ p' : Pad (tape S) (tape T), ∀ y, p'.run (f S y) = f T (p.run y))
    (y : W (A ▣ U)) (hy : y ∈ c _) (ok : f U y ∈ tube x (tape U) r) :
    ∃ T, ∃ z ∈ c (A ▣ T), Mobile z ∧ f T z ∈ tube x (tape T) r := by
  obtain ⟨T, z, ⟨hz, h⟩, m⟩ := mobile_solution
    (fun T => c _ ∩ f T ⁻¹' tube x _ r)
    (fun T => (cl _).inter ((closed_tube ..).preimage (iso T).continuous))
    (by
      rintro T y ⟨hy, h⟩ z ⟨hz, k⟩ t
      refine ⟨cv _ hy hz t, ?_⟩
      rw [Set.mem_preimage, (iso T).map_chord]
      exact convex_tube _ _ _ h k t)
    (by
      rintro S T p y ⟨hy, h⟩
      obtain ⟨q, e⟩ := pad p
      refine ⟨(grow (p.after _) y).mpr hy, ?_⟩
      rw [Set.mem_preimage, ← e]
      exact tube_pad q h)
    ⟨U, y, hy, ok⟩
  exact ⟨T, z, hz, m, h⟩

lemma split [Idempotent W]
    (c : ∀ A, Set (W A)) (cl : ∀ A, IsClosed (c A)) (cv : ∀ A, Geoconvex (c A))
    (grow : ∀ {A B} (p : Pad A B) (x : W A), p.flow x ∈ c B ↔ x ∈ c A)
    (cen : ∀ A, ∀ x ∈ c A, Center x)
    (x : W (A ▣ B)) (hx : x ∈ c _) :
    ∃ a ∈ c A, ∃ b ∈ c B, dist x (a ⊗ᵍ b) ≤ swapDefect x := by
  let z := F.swap A B ▷ᵍ x
  have start : weave x z ∈ tube x _ (swapDefect x) := by
    refine ⟨z, ?_⟩
    unfold swapDefect
    rw [← W.dist_act (F.id _ ⊠ᵍ F.swap B A)]
    rw [act_par, act_id, show F.swap B A ▷ᵍ z = x from by unfold z; route_via]
    rw [dist_comm]
    apply le_of_eq
    congr 1
    unfold weave z Frame.swapRight
    route_via
  have hz : z ∈ c _ := by
    have e := (grow (Pad.iso (F.swap A B)) x).mpr hx
    unfold Pad.iso at e
    simpa [Pad.flow, z] using e
  -- Replace the first factor by a mobile solution.
  obtain ⟨S, y, hy, my, h⟩ := mobile_tube c cl cv grow x (swapDefect x)
    (fun S => S ▣ A) (fun _ y => weave y z)
    (fun _ => (W.act_isometry _).comp (isometry_ten_r z))
    (fun p => ⟨p.par (Pad.iso (F.id _)), fun y => by rw [Pad.run_weave]; simp⟩)
    x hx start
  -- And now the second.
  obtain ⟨T, u, hu, mu, w, h⟩ := mobile_tube c cl cv grow x (swapDefect x)
    (fun T => S ▣ T) (fun _ u => weave y u)
    (fun _ => (W.act_isometry _).comp (isometry_ten_l y))
    (fun p => ⟨(Pad.iso (F.id _)).par p, fun u => by rw [Pad.run_weave]; simp⟩)
    z hz h
  obtain ⟨a, rfl⟩ := Idempotent.pure y my
  obtain ⟨b, rfl⟩ := Idempotent.pure u mu
  have ha := (grow (Pad.left A S) a).mp (by unfold Pad.left; simpa [Pad.flow] using hy)
  have hb := (grow (Pad.left B T) b).mp (by unfold Pad.left; simpa [Pad.flow] using hu)
  refine ⟨a, ha, b, hb, le_trans ?_ h⟩
  rw [weave, act_shuffle, ten_zero, dist_comm x]
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [((cen _ _ ha).ten (cen _ _ hb)).dist_sq_ten (cen _ _ hx)]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma factor [Idempotent W] : Factor W := by
  intro A B x hx
  obtain ⟨a, ha, b, hb, h⟩ := split (fun _ => {y | Center y})
    (fun _ => isClosed_center)
    (fun _ _ ha _ hb => Center.chord ha hb)
    (fun p => p.center_flow)
    (fun _ _ => id)
    x hx
  exact ⟨a, b, ha, hb, h⟩

lemma height_factor {P : Type} {ν : P → ℝ} (D : Stage ν) [Rich D.F] [Idempotent D.X] :
    HeightFactor D := by
  intro A B x hx
  obtain ⟨a, ⟨ha, ga⟩, b, ⟨hb, gb⟩, h⟩ := split (fun _ => {y | Center y ∧ D.h y ≤ D.h x})
    (fun _ => isClosed_center.inter (D.arith.lsc.isClosed_preimage _))
    (by
      rintro _ _ ⟨ha, ga⟩ _ ⟨hb, gb⟩ t
      exact ⟨ha.chord hb t, D.arith.convex.level _ ga gb t⟩)
    (by
      intro _ _ p y
      simp only [Set.mem_ofPred, Pad.center_flow]
      rw [Pad.flow, D.isHeight.h_act, D.isHeight.h_ten, D.arith.zero, add_zero])
    (fun _ _ => And.left)
    x ⟨hx, le_rfl⟩
  exact ⟨a, b, ha, hb, h, ga, gb⟩

end OAI.NumberTheory.HeckeWeil.G.Dup
