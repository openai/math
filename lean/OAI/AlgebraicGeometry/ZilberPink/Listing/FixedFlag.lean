module

public import OAI.AlgebraicGeometry.ZilberPink.Listing.HorizontalSections
public import OAI.AlgebraicGeometry.ZilberPink.Listing.Formula
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TemperedBases
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.Groups.Root.Descent
import OAI.NumberTheory.Transcendence.Groups.RSys.SubGroup
import OAI.AlgebraicGeometry.ZilberPink.AG.GroupsCompat
import OAI.AlgebraicGeometry.ZilberPink.AG.GroupsTwist
import OAI.NumberTheory.Transcendence.Groups.Torus.Conjugate

/-!
# Fixing a flag

At a CM point (here commutative MT suffices), we can hardwire
the condition that an unknown period matrix give the true flag.

For algebraicity this adapts code from this project
`Pink.ToricFlags`, `Pink.RationalFiltration` to `Groups.MHS`
and commuting (rather than assuming toric), using `Root`
cocharacter descent as there.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open Set Classical

open Period Groups PeriodBounds Matrix
open Filter _root_.Topology

variable {i : FI} (X : AffineSystem i)

attribute [local instance] TorusTheory.assemblyStep

variable {n : FI} (M : MHS n)

lemma cm_action (ab : IsMulCommutative M.mt) : EquivariantOver qbar M.action := by
  have e (f : ℂˣ →* HT) (r : Regular f) : EquivariantOver qbar (M.action.comp f) := by
    obtain ⟨g,hg,E⟩ := Root.conj_cochar_descent M.zClosed_mt (M.definedOver_mt.of_rat qbar)
      (M.action.comp f) (M.regular_action.comp r) (fun _ => M.action_mem_mt _)
    convert E using 1
    funext t
    symm
    refine mul_inv_eq_of_eq_mul ?_
    exact congrArg Subtype.val (ab.is_comm.comm ⟨_,hg⟩ ⟨_,M.action_mem_mt _⟩)
  intro σ h t
  have : t = MonoidHom.inl _ _ t.1 * MonoidHom.inr _ _ t.2 := by simp
  rw [this, map_mul, twist_mul, twist_mul, map_mul]
  have l := e (MonoidHom.inl _ _) (regular_id.prodMk regular_const) σ h t.1
  have r := e (MonoidHom.inr _ _) (regular_const.prodMk regular_id) σ h t.2
  simp at l r ⊢
  rw [l,r]

lemma cm_defined (ab : IsMulCommutative M.mt) (k) :
    DefinedOver qbar (SetLike.coe (M.F k)) := by
  rw [M.F_eq]
  refine DefinedOver.sub_iSup fun i => DefinedOver.sub_iSup fun _ => ?_
  intro σ h x hx
  refine M.mem_piece.mpr fun t => ?_
  obtain ⟨t,rfl⟩ := twist_surjective σ t
  rw [← cm_action M ab σ h t]
  change twist σ (M.action t).val *ᵥ _ = _
  rw [← twist_matrix_mulVec, M.mem_piece.mp hx,twist_smul]
  simp [hodgeChar_apply]
  rfl

abbrev Tape (X : AffineSystem i) := FlagInterpolation.Tape ℂ X.n

def flag (g : GroupGL X) : Tape X := FlagInterpolation.push g.val (FlagInterpolation.std X.grade)

lemma flag_le {g h : GroupGL X} (l : flag X g ≤ flag X h) : flag X g = flag X h := by
  funext k
  refine Submodule.eq_of_le_of_finrank_eq (l k) ?_
  rw [flag, flag, FlagInterpolation.finrank_push g.isUnit, FlagInterpolation.finrank_push h.isUnit]

lemma flag_mul (g h : GroupGL X) :
    flag X (g * h) = FlagInterpolation.push g.val (flag X h) := FlagInterpolation.push_mul ..

lemma flag_anti (g : GroupGL X) : Antitone (flag X g) :=
  fun _ _ h => Submodule.map_mono (FlagInterpolation.anti_std h)

lemma flag_test (g h : GroupGL X) :
    flag X g = flag X h ↔ ∀ k, g.val.col k ∈ flag X h (X.grade k) := by
  rw [← FlagInterpolation.maps_std_left (flag_anti X h), ← FlagInterpolation.push_le]
  exact ⟨le_of_eq, flag_le X⟩

lemma flag_closed (h : GroupGL X) :
    IsClosed {g | flag X g = flag X h} := by
  simp only [flag_test, ofPred_forall]
  exact isClosed_iInter fun k =>
    (flag X h (X.grade k)).closed_of_finiteDimensional.preimage
      (show Continuous (fun g : GroupGL X => g.val.col k) from
        continuous_pi (fun j => Units.continuous_val.matrix_elem j k))

lemma can_flag [ERep X.n] [Easy X.n] (h : GroupGL X)
    (d : ∀ k, DefinedOver qbar (SetLike.coe (flag X h k))) :
    Can (esa (fun g => flag X g = flag X h)) := by
  have : Can (INPUT k, esa (fun v => v ∈ flag X h (X.grade k))) := by
    refine (can_input_finite (by eff)).mpr fun k =>
      Coded.can (s := SetLike.coe (flag X h _)) ⟨?_,AG.defined_iff_definedOver.mpr (d _)⟩
    exact (AG.zc_iff_zClosed.mpr (zClosed_vec_subspace _)).zk
  simp only [flag_test]
  change Can (esa (fun g : GroupGL X => ∀ k, (fun l => g.val l k) ∈ flag X h (X.grade k)))
  esa_eff

end OAI.AlgebraicGeometry.ZilberPink.Listing
