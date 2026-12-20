module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Residue
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.MerTilt
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.PanelCorner
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Tilt

/-!
# Boundaries from the marking divisor

Laws for boundaries with varying denominators: linearity, change of level,
maps of sheaves, and tilt transport. We always evaluate the boundary
on raw entries of the original sheaf (twisting preserves stalks).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Surf BFlag

variable {k : Type} [Field k]  {d : ℕ} (P : Panel k d) {n : ℕ}


open Scheme ModSh Filter

/-- Numerator line for allowing poles of order j. -/
abbrev poleLine (n j : ℕ) := P.HD n ^ (2*j)

/-- Canonical denominator. -/
abbrev denom (n j : ℕ) : (P.D n).𝒪.Raw := P.pole n ^ j

lemma pos_of_D (x : P.D n) : 0 < n := by
  rcases n.eq_zero_or_pos with rfl | h
  · exact False.elim ((P.F.reg_x.thick 0).nonunit x (by rw [Pi.pow_apply,pow_zero]; exact isUnit_one))
  · exact h

lemma closed_pointD (hn : 0 < n) (s : Mark d) : IsClosed ({P.pointD hn s} : Set (P.D n)) := by
  have : IsClosedImmersion (P.split.σD hn s ≫ P.baseD n) := by
    rw [baseD, ← Category.assoc, Split.σD_ι, Split.σ_comp]; infer_instance
  have := IsClosedImmersion.of_comp (P.split.σD hn s) (P.baseD n)
  let x : Sp k := IsLocalRing.closedPoint k
  have h := (P.split.σD hn s).isClosedMap ({x} : Set (Sp k))
    (IsLocalRing.isClosed_singleton_closedPoint k)
  rwa [Set.image_singleton] at h

lemma reg_denom (n j) : (P.poleLine n j).Reg (P.denom n j) := by
  exact P.reg_pole_pow _

lemma denom_regular (n j) (x) : IsRegular (P.denom n j x) :=
  ((P.surface.axisD_regular _ _ _).mul (P.surface.axisD_regular _ _ _)).pow _

lemma unit_denom (hn : 0 < n) (j) (x : P.D n) (hx : ∀ s, x ≠ P.pointD hn s) :
    IsUnit (P.denom n j x) :=
  have hu (b) : IsUnit (P.F.axisD b n x) := by
    by_contra h
    obtain ⟨_,e⟩ := P.exists_pointD hn h
    exact hx _ e.symm
  ((hu _).mul (hu _)).pow _

abbrev poleMap (M : (P.D n).Mod) (j) :=
  M.smulMap _ (P.reg_denom n j)

variable {M : (P.D n).Mod}

lemma poleMap_thin (hm : M.VB) (j) : Thin (P.poleMap M j) where
  inj x := by
    have := (hm x).free
    exact (P.denom_regular n j x).smul_right_injective (M x)
  near x := by
    have hn := P.pos_of_D x
    have near : ∀ᶠ y in nhds x, ∀ s, y ≠ x → y ≠ P.pointD hn s := by
      rw [eventually_all]
      intro s
      by_cases e : x = P.pointD hn s
      · subst x
        exact Eventually.of_forall fun _ ↦ id
      filter_upwards [(P.closed_pointD hn s).isOpen_compl.mem_nhds e] with y hy
      exact fun _ ↦ hy
    filter_upwards [near] with y hy
    intro ne
    exact (P.unit_denom hn j y (fun s ↦ hy s ne)).smul_bijective (β := M y) |>.surjective

/-- Residue of a numerator at a given pole level. -/
abbrev residue (hm : M.VB) (j : ℕ) : M.Raw →+ M.H 1 :=
  (P.poleMap_thin hm j).res

lemma residue_hom (hm : M.VB) {N : (P.D n).Mod} (hn : N.VB) (u : M.Hom N) (j s) :
    u.H 1 (P.residue hm j s) = P.residue hn j (u.rawMap s) :=
  Thin.res_hom _ _ u (u.twist _) (fun x v ↦ ((u x).map_smul _ v).symm) _

lemma residue_raise (hm : M.VB) (j i : ℕ) (s : M.Raw) :
    P.residue hm (i+j) (P.denom n i • s) = P.residue hm j s := by
  let v : (M.twist (P.poleLine n j)).Hom (M.twist (P.poleLine n (i+j))) :=
    { stalk := fun x ↦ P.denom n i x • (LinearMap.id : M x →ₗ[_] M x)
      good := Sheets.map_of_regAt (fun x s hs ↦ by
        change M.TwRegAt (P.poleLine n (i+j)) x (P.denom n i • (s : M.Raw))
        rw [poleLine,mul_add,pow_add]
        exact TwRegAt.smul hs (P.reg_denom n i x)) }
  have w (x t) : P.poleMap M (i+j) x t = v x (P.poleMap M j x t) := by
    change P.denom n (i+j) x • t =
      P.denom n i x • P.denom n j x • t
    rw [denom,pow_add,Pi.mul_apply,mul_smul]
  have e := Thin.res_hom (P.poleMap_thin hm j) (P.poleMap_thin hm (i+j))
    (Hom.id M) v w s
  rw [Hom.id_H] at e
  exact e.symm

variable {q m : ℕ}

lemma poleLine_tilt (T : P.Tilt q) (h : m ≤ q*n) (j) :
    (T.onD h).lineMap (P.poleLine n j) = P.poleLine m (q*j) := by
  unfold poleLine
  rw [map_pow,T.onD_line,← pow_mul,mul_left_comm]

lemma residue_tilt (hm : M.VB) {N : (P.D m).Mod} (hn : N.VB)
    (T : P.Tilt q) (h : m ≤ q*n) (u : Map (T.onD h).map𝒪 M N) (j s) :
    u.H 1 (P.residue hm j s) = P.residue hn (q*j) (u.rawMap s) := by
  have eq : (T.onD h).rawMap (P.denom n j) = P.denom m (q*j) := by
    apply (P.D m).rawR0_injective
    rw [denom,denom,map_pow,map_pow,map_pow,← Scheme.Hom.r0_rawR0,T.pole_map,← pow_mul]
  let v : Map (T.onD h).map𝒪 (M.twist (P.poleLine n j)) (N.twist (P.poleLine m (q*j))) :=
    { stalk := u.stalk
      good := by
        rw [← P.poleLine_tilt T h]
        exact (u.twist _).good }
  refine Thin.res_map (P.poleMap_thin hm j) (P.poleMap_thin hn (q*j)) u v ?_ s
  intro y t
  change P.denom m (q*j) y • u y t = u y (P.denom n j (T.onD h y) • t)
  rw [← eq]
  exact ((u y).map_smulₛₗ _ t).symm

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
