module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.IIDW
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Fixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Flip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CAT Set

variable {S : World} {X Y X' Y' : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  [Finite X'] [Nonempty X'] [Finite Y'] [Nonempty Y']

@[expose] public section

/-! ## Nearest products -/

variable (S X Y)

/-- The product region. -/
def products : Set (S.Sky (X × Y)) := {z | ∃ (x : S.Sky X) (y : S.Sky Y), x ⊗ₛ y = z}

theorem region_products : Region (S.products X Y) := by
  have i : Isometry (fun p : WithLp 2 (S.Sky X × S.Sky Y) => p.fst ⊗ₛ p.snd) :=
    Sky.isTensor.isometry
  have e : S.products X Y = range (fun p : WithLp 2 (S.Sky X × S.Sky Y) => p.fst ⊗ₛ p.snd) := by
    apply Set.ext; intro z
    exact ⟨fun ⟨x,y,h⟩ => ⟨WithLp.toLp 2 (x,y),h⟩,fun ⟨_,h⟩ => ⟨_,_,h⟩⟩
  rw [e]
  exact ⟨i.isClosedEmbedding.isClosed_range,i.catRange,range_nonempty _⟩

variable {S X Y}

namespace Sky

/-- Nearest product. -/
def project (z : S.Sky (X × Y)) : S.Sky (X × Y) :=
  CAT.project (S.products X Y) z

variable (z w : S.Sky (X × Y)) (x : S.Sky X) (y : S.Sky Y)

theorem nearest_project : Nearest (S.products X Y) z z.project :=
  (S.region_products X Y).nearest_project z

theorem dist_project : dist z.project w.project ≤ dist z w :=
  z.nearest_project.short w.nearest_project

@[simp] theorem project_ten : (x ⊗ₛ y).project = x ⊗ₛ y :=
  project_eq_self ⟨x,y,rfl⟩

theorem project_beacon (t : ℝ) :
    (S.beacon (X × Y) t).project = S.beacon (X × Y) t := by
  rw [← ten_beacon, project_ten]

opaque partsKit : {p : S.Sky X × S.Sky Y // p.1 ⊗ₛ p.2 = z.project} :=
  Classical.indefiniteDescription _ (by obtain ⟨x,y,h⟩ := z.nearest_project.mem; exact ⟨(x,y),h⟩)

/-- X-component of nearest product. -/
def part₁ := z.partsKit.val.1

/-- Y-component of nearest product. -/
def part₂ := z.partsKit.val.2

theorem ten_parts : z.part₁ ⊗ₛ z.part₂ = z.project := z.partsKit.property

theorem parts_eq_iff :
    z.part₁ = x ∧ z.part₂ = y ↔ z.project = x ⊗ₛ y := by
  rw [← ten_parts, ten_eq_ten]

@[simp] theorem part₁_ten : (x ⊗ₛ y).part₁ = x :=
  ((parts_eq_iff _ _ _).mpr (project_ten x y)).1

@[simp] theorem part₂_ten : (x ⊗ₛ y).part₂ = y :=
  ((parts_eq_iff _ _ _).mpr (project_ten x y)).2

theorem dist_sq_parts :
    dist z.part₁ w.part₁ ^ 2 + dist z.part₂ w.part₂ ^ 2 ≤ dist z w ^ 2 := by
  rw [← dist_sq_ten, ten_parts, ten_parts]
  gcongr
  exact dist_project ..

theorem dist_part₁ : dist z.part₁ w.part₁ ≤ dist z w :=
  le_of_sq_le_sq (le_of_add_le_of_nonneg_left (z.dist_sq_parts w) (sq_nonneg _)) dist_nonneg

theorem dist_part₂ : dist z.part₂ w.part₂ ≤ dist z w :=
  le_of_sq_le_sq (le_of_add_le_of_nonneg_right (z.dist_sq_parts w) (sq_nonneg _)) dist_nonneg

@[fun_prop] theorem continuous_project : Continuous (project (S := S) (X := X) (Y := Y)) :=
  (LipschitzWith.mk_one dist_project).continuous

@[fun_prop] theorem continuous_part₁ : Continuous (part₁ (S := S) (X := X) (Y := Y)) :=
  (LipschitzWith.mk_one dist_part₁).continuous

@[fun_prop] theorem continuous_part₂ : Continuous (part₂ (S := S) (X := X) (Y := Y)) :=
  (LipschitzWith.mk_one dist_part₂).continuous

theorem sends_project :
    (S.beacon (X × Y)).Sends (S.beacon (X × Y)) project :=
  ⟨dist_project,project_beacon,rfl⟩

@[simp] theorem len_project : z.project.len = z.len := by
  rw [len_pos_bus, sends_project.pos_eq (S.beacon_par _ z), ← len_pos_bus]

theorem len_parts : z.part₁.len + z.part₂.len = z.len := by
  rw [← len_ten, ten_parts, len_project]

theorem project_shift (t : ℝ) :
    (z.shift t).project = z.project.shift t := by
  rw [shift_eq, shift_eq]
  exact sends_project.shift (S.beacon_par _ z) t

theorem parts_shift (t : ℝ) :
    (z.shift t).part₁ = z.part₁.shift t ∧ (z.shift t).part₂ = z.part₂.shift t := by
  rw [parts_eq_iff, project_shift, ← ten_parts z, shift_ten]

theorem project_perm {r : X × Y ≃ X' × Y'}
    (h : perm (S := S) r '' S.products X Y = S.products X' Y') :
    (r ◂ₛ z).project = r ◂ₛ z.project := by
  rw [project, ← h]
  exact (S.region_products X Y).project_image (isometry_perm r) z

theorem project_swap :
    (Equiv.prodComm X Y ◂ₛ z).project = Equiv.prodComm X Y ◂ₛ z.project := by
  apply project_perm
  apply Set.ext; intro w
  constructor
  · rintro ⟨_,⟨x,y,rfl⟩,rfl⟩
    exact ⟨_,_,(ten_swap x y).symm⟩
  · rintro ⟨y,x,rfl⟩
    exact ⟨_,⟨x,y,rfl⟩,ten_swap x y⟩

theorem parts_swap :
    (Equiv.prodComm X Y ◂ₛ z).part₁ = z.part₂ ∧
      (Equiv.prodComm X Y ◂ₛ z).part₂ = z.part₁ := by
  rw [parts_eq_iff, project_swap, ← ten_parts z, ten_swap]

theorem project_prodCongr (e : X ≃ X') (f : Y ≃ Y') :
    (e.prodCongr f ◂ₛ z).project = e.prodCongr f ◂ₛ z.project := by
  apply project_perm
  apply Set.ext; intro w
  constructor
  · rintro ⟨_,⟨x,y,rfl⟩,rfl⟩
    exact ⟨_,_,(perm_prodCongr e f x y).symm⟩
  · rintro ⟨x,y,rfl⟩
    refine ⟨_,⟨e.symm ◂ₛ x, f.symm ◂ₛ y,rfl⟩, ?_⟩
    rw [perm_prodCongr, perm_perm_symm, perm_perm_symm]

theorem parts_prodCongr (e : X ≃ X') (f : Y ≃ Y') :
    (e.prodCongr f ◂ₛ z).part₁ = e ◂ₛ z.part₁ ∧
      (e.prodCongr f ◂ₛ z).part₂ = f ◂ₛ z.part₂ := by
  rw [parts_eq_iff, project_prodCongr, ← ten_parts z, perm_prodCongr]

end Sky
end

/-! ## Replica projection in the ambient -/

namespace ReplicaProject

open Neb Block _root_.Filter Filter

variable (S X Y)

/-- Points eventually fixed on their squares by twin swaps. -/
def tailSet : Set (S.Basin X) := {x | ∀ᶠ k in atTop, x.TwinAt k}

theorem tail_mixClosed : MixClosed (tailSet S X) := by
  refine ⟨?_⟩
  unfold tailSet
  simp only [_root_.Set.mem_ofPred_eq]
  intro t _ x y hx hy
  filter_upwards [hx,hy] with k hx hy using hx.mix hy _

variable {S X Y}

/-- In the closure of the tail set, being fixed by all sufficiently late
flips on X suffices to split. -/
theorem split_tail {z : S.Basin (X × Y)}
    (ht : z ∈ closure (tailSet S (X × Y)))
    (hf : ∀ᶠ k in atTop, z.spin (S.flipLeft X Y k) = z) :
    ∃ (x : S.Basin X) (y : S.Basin Y), z = x.pairUp y := by
  have h : closure (tailSet S (X × Y)) ⊆
      {w | dist (z.mirror.spin (S.hop X Y)) z.mirror ≤ 4 * dist z.mirror w.mirror} := by
    apply closure_minimal
    · intro w hw
      obtain ⟨_,h,g⟩ := (hf.and hw).exists
      exact dist_hop_le h g
    · exact isClosed_le continuous_const
        (continuous_const.mul (continuous_const.dist lipschitz_mirror.continuous))
  apply split_pair
  simpa using h ht

variable (S X Y)

def flips (k : ℕ) : S.Basin (X × Y) → S.Basin (X × Y) :=
  spin (S.flipLeft X Y k)

theorem flock : Flocks (flips S X Y) :=
  ⟨fun _ => isometry_spin _, S.anchor (X × Y) 0, fun _ => spin_pole ..⟩

theorem flips_tail (k : ℕ) :
    MapsTo (flips S X Y k) (closure (tailSet S (X × Y))) (closure (tailSet S (X × Y))) := by
  refine MapsTo.closure ?_ ((flock S X Y).iso k).continuous
  intro w hw
  change ∀ᶠ n in atTop, w.TwinAt n at hw
  change ∀ᶠ n in atTop, (flips S X Y k w).TwinAt n
  filter_upwards [hw,eventually_gt_atTop k] with n h g using h.flipLeft_ne g.ne'

variable {S X Y}

/-- Project away from column k to retain replica exactly there. This
actually gives the same point as full projection. -/
theorem twin_and_split (z : S.Sky (X × Y)) (k : ℕ) :
    (perch (flips S X Y) z.neb).TwinAt k ∧
      ∃ (x : S.Basin X) (y : S.Basin Y), perch (flips S X Y) z.neb = x.pairUp y := by
  let f := fun n : {n : ℕ // k ≠ n} => flips S X Y n
  have hf : Flocks f :=
    ⟨fun _ => isometry_spin _, S.anchor (X × Y) 0, fun _ => spin_pole ..⟩
  let w := perch f z.neb
  -- Still replica at k, since others commute.
  have ht : w.TwinAt k :=
    hf.perch_mem (closed_twinAt k) ⟨fun t _ _ _ a b => TwinAt.mix a b t⟩
      (fun n _ => TwinAt.flipLeft_ne n.property) (z.twinAt k)
  -- Also in the tail closure.
  have hc : w ∈ closure (tailSet S (X × Y)) :=
    hf.perch_mem isClosed_closure (tail_mixClosed ..).closure
      (fun n => flips_tail S X Y n) (subset_closure (Eventually.of_forall z.twinAt))
  -- Split using late columns.
  obtain ⟨x,y,e⟩ := split_tail hc
    ((eventually_gt_atTop k).mono fun n hn => hf.fixes _ ⟨n,hn.ne⟩)
  -- Therefore even fixed at k.
  have g : flips S X Y k w = w := by
    have h := ht.flip
    rw [e, flipBit_pairUp] at h
    rw [flips, e, flipLeft_pairUp, (isTensor_pairUp.injective h).1]
  have hn : Nearest (fixedSet (flips S X Y)) z.neb w :=
    ⟨fun n => if h : k = n then by rw [← h]; exact g else hf.fixes _ ⟨n,h⟩,
      fun {_} hh => (hf.nearest z.neb).pyth (fun n => hh n)⟩
  rw [perch, hn.project_eq]
  exact ⟨ht,x,y,e⟩

/-- D5 identification. -/
theorem neb_project (z : S.Sky (X × Y)) :
    z.project.neb = perch (flips S X Y) z.neb := by
  let w := perch (flips S X Y) z.neb
  have hw : w ∈ S.firmament (X × Y) := by
    rw [mem_firmament, iid_iff]
    refine ⟨?_,fun k => (twin_and_split z k).1⟩
    exact (flock S X Y).perch_mem (s := (S.anchor _).par)
      inferInstance inferInstance (fun _ _ => (spin_par _ _).mpr) z.parallel
  let p : S.Sky (X × Y) := ⟨w,hw⟩
  obtain ⟨x,y,h⟩ := (twin_and_split z 0).2
  obtain ⟨a,b,e⟩ := p.split_of_neb x y h
  have n : Nearest (S.products X Y) z p := by
    refine ⟨⟨a,b,e.symm⟩, ?_⟩
    rintro _ ⟨u,v,rfl⟩
    apply ((flock S X Y).nearest z.neb).pyth (y := (u ⊗ₛ v).neb)
    intro k
    rw [flips, Sky.neb_ten, flipLeft_pairUp, (u.twinAt k).flip]
  rw [z.nearest_project.unique n]; rfl

end ReplicaProject

namespace Sky

open ReplicaProject

public section

/-- D5: projection tensorizes. -/
theorem project_braid (z : S.Sky (X × Y)) (w : S.Sky (X' × Y')) :
    (Equiv.prodProdProdComm .. ◂ₛ (z ⊗ₛ w)).project =
      Equiv.prodProdProdComm .. ◂ₛ (z.project ⊗ₛ w.project) := by
  apply ext_neb
  rw [neb_project, neb_perm, neb_ten, neb_perm, neb_ten, neb_project, neb_project]
  have t : IsTensor (fun (x : S.Basin (X × Y)) (y : S.Basin (X' × Y')) =>
      (x.pairUp y).spin (Block.letters S.a.lam (Equiv.prodProdProdComm ..))) :=
    ⟨fun _ _ _ _ => by rw [Neb.dist_spin, Neb.isTensor_pairUp.dist_sq]⟩
  apply t.map_perch (flock ..) (flock ..) (flock ..)
  intro k x y
  apply Neb.ext
  simp only [flips, Neb.val_spin, Neb.val_pairUp]
  dance
  intros; rfl

theorem parts_braid (z : S.Sky (X × Y)) (w : S.Sky (X' × Y')) :
    (Equiv.prodProdProdComm .. ◂ₛ (z ⊗ₛ w)).part₁ = z.part₁ ⊗ₛ w.part₁ ∧
      (Equiv.prodProdProdComm .. ◂ₛ (z ⊗ₛ w)).part₂ = z.part₂ ⊗ₛ w.part₂ := by
  rw [parts_eq_iff, project_braid, ← ten_parts z, ← ten_parts w]
  dance
  intros; rfl

end
end Sky

public section
open RS

variable {R : Type} [MetricSpace R] [Surface R] [GoodMetric R] [CompactSpace R] [ConnectedSpace R]
  {ι : Type} [Finite ι] [Nonempty ι] (H : Config R ι)

/-- Fixed-point projection jointly preserves j sublevel sets. -/
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.j_perch_le {Z : Type*} [MetricSpace Z] [CAT0 Z] [CompleteSpace Z] [WSpace Z]
    {I : Sort*} {f : I → Z → Z} (hf : Flocks f)
    (h : ∀ i (x : ι → Z), W.j H (fun n => f i (x n)) ≤ W.j H x) (x : ι → Z) :
    W.j H (fun n => perch f (x n)) ≤ W.j H x := by
  refine hf.perch_pi_mem (s := {y | W.j H y ≤ W.j H x})
    (isClosed_le (W.j_continuous H) continuous_const) ?_
    (fun i y hy => (h i y).trans hy) (le_refl (W.j H x))
  simp only [_root_.Set.mem_ofPred_eq]
  intro t ht y hy z hz
  apply (W.j_mix H ht y z).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hz ht.1)).trans (le_of_eq (by ring))

namespace Sky

open ReplicaProject

/-- D5: projection does not increase j. -/
theorem j_project_le (x : ι → S.Sky (X × Y)) :
    W.j H (fun i => (x i).project) ≤ W.j H x := by
  rw [← j_neb, ← j_neb H x]
  simp only [neb_project]
  exact W.j_perch_le H (flock ..) (fun _ _ => (Neb.j_spin ..).le) _

theorem j_parts_le (x : ι → S.Sky (X × Y)) :
    W.j H (fun i => (x i).part₁) + W.j H (fun i => (x i).part₂) ≤ W.j H x := by
  rw [← j_ten]
  simp only [ten_parts]
  exact j_project_le H x

end Sky

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
