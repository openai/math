module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Amplify
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Correct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Set
open scoped BigOperators

variable {R : Type*} [Ring R] [Lab R]

/-- Two-core-overlap test layout: common center spectrum A, private
wing with projector r away from designated color y. Second wing is
by rename σ. -/
structure Star (core side : Set ℕ) (A r : R) (y : ℕ) (d : R)
    (σ : Equiv.Perm ℕ) (η : ℝ) : Prop where
  finite : side.Finite
  apart : Disjoint core side
  has : y ∈ side
  locA : On core A
  locR : On (side \ {y}) r
  locD : On (core ∪ side) d
  idemA : IsIdempotentElem A
  idemR : IsIdempotentElem r
  posA : 0 < rk A
  posR : 0 < rk r
  preserve : Cut.map d (im A ⊓ im r) ≤ im A ⊓ im r
  fixed : EqOn σ id core
  fresh : Disjoint (core ∪ side) (σ '' side)
  comm : out (cm d (ren σ d)) (im A ⊓ im r ⊓ im (ren σ r))
    ≤ η * mass (im A ⊓ im r ⊓ im (ren σ r))

namespace Frame

variable {I : Type} [Fintype I] {F : Frame R I} {s : Set ℕ} {u v e : R}

def side (F : Frame R I) (s : Set ℕ) := F.wing ∪ s

theorem Zone.apart (z : F.Zone s) : Disjoint F.core (F.side s) := by
  rw [side, disjoint_union_right]
  exact ⟨F.apart, z.core⟩

theorem zone_subset (F : Frame R I) (s) : s ⊆ F.field s :=
  subset_union_right.trans subset_union_right

theorem center_subset (F : Frame R I) (s) : F.core ∪ F.wing ⊆ F.field s :=
  union_subset_union Subset.rfl subset_union_left

theorem J_eq (F : Frame R I) : F.J = im F.A ⊓ im F.B :=
  Cut.im_mul F.cutA (F.locA.comm F.locB F.apart)

theorem Block.sound (h : F.Block s u v e) :
    Sound F.J s e u v F.κ := by
  refine ⟨h.idem, h.loc, F.locJ.mono h.away, h.kernel, ?_⟩
  rw [F.J_eq]
  apply Cut.map_inf_le (F.locA.im.preserved h.loc_v h.apart.symm)
  exact (Cut.map_le_im ..).trans (im_le.mpr (mem_im.mpr ⟨_, h.wing_v⟩))

theorem Block.repaired (h : F.Block s u v e) :
    ∃ d, On (F.field s) d ∧ Correct F.J s e u v d F.κ :=
  h.sound.correct h.loc_u (h.loc_v.mono (F.wing_subset _))
    (F.locJ.mono (F.center_subset _)) (F.zone_subset _)
    (h.live.mono (F.zone_subset _)) (h.rank.symm ▸ h.high)

structure Twin (F : Frame R I) (s : Set ℕ) (σ : Equiv.Perm ℕ) : Prop
    extends F.Zone s where
  fixed : EqOn σ id F.core
  disj : Disjoint (F.field s) (σ '' F.side s)

theorem Zone.twin (z : F.Zone s) : ∃ σ, F.Twin s σ := by
  obtain ⟨σ, fix, dis, _⟩ := Colors.copies F.core_fin (F.wing_fin.union z.finite)
    z.apart Unit
  exact ⟨σ (), z, fix (), dis ()⟩

variable {σ : Equiv.Perm ℕ}

def domain (F : Frame R I) (σ : Equiv.Perm ℕ) := F.J ⊓ im (ren σ F.B)

namespace Twin

theorem maps_core (h : F.Twin s σ) {t : Set ℕ} (ht : t ⊆ F.core) :
    MapsTo σ t t := fun _ hx => by rw [h.fixed (ht hx)]; exact hx

theorem disj' (h : F.Twin s σ) : Disjoint (σ '' F.field s) (F.side s) := by
  rw [field, image_union, disjoint_union_left]
  exact ⟨h.apart.mono_left (h.maps_core Subset.rfl).image_subset,
    h.disj.symm.mono_right (F.wing_subset _)⟩

theorem sep (h : F.Twin s σ) : F.field s ⊆ (σ '' s)ᶜ :=
  fun _ hx hσ => disjoint_left.mp h.disj hx (image_mono subset_union_right hσ)

theorem sep' (h : F.Twin s σ) : σ '' F.field s ⊆ sᶜ :=
  fun _ hx hx' => disjoint_left.mp h.disj' hx (.inr hx')


theorem domain_eq (h : F.Twin s σ) : F.domain σ = F.J.move σ ⊓ im F.B := by
  rw [domain, F.J_eq, Cut.move_inf, Cut.move_im, Cut.move_im, F.locA.fixed h.fixed]
  ac_rfl

theorem pass (h : F.Twin s σ) (b : F.Block s u v e)
    {d : R} (loc : On (F.field s) d) (c : Correct F.J s e u v d F.κ) :
    Correct (F.domain σ) s e u v d F.κ ∧
    Correct (F.domain σ) (σ '' s) (ren σ e) (ren σ u) (ren σ v) (ren σ d) F.κ := by
  have lv := b.loc_v.mono (F.wing_subset _)
  have lj := F.locJ.mono (F.center_subset s)
  constructor
  · exact c.extend b.loc_u lv loc lj (F.zone_subset _)
      ((F.locB.rename σ).mono
        (fun _ hx hh => disjoint_left.mp h.disj hh (image_mono subset_union_left hx)))
      (F.cutB.map _)
  · rw [h.domain_eq]
    exact (c.move σ).extend (b.loc_u.rename _) (lv.rename _) (loc.rename _)
      (lj.move (mapsTo_image ..)) (image_mono (F.zone_subset _))
      (F.locB.mono (fun _ hx hh => disjoint_left.mp h.disj' hh (.inl hx))) F.cutB

end Twin

open Classical in
def congestion (F : Frame R I) : ℝ :=
  𝔼 i, 𝔼 j, if Disjoint (F.patch i) (F.patch j) then (0:ℝ) else 1

theorem Twin.u_comm (h : F.Twin s σ) (b : F.Block s u v e)
    {T : Cut R} (hT : T.Local sᶜ) (hT' : T.Local (σ '' s)ᶜ) :
    out (cm (ren σ u) u) T ≤ F.congestion * mass T := by
  classical
  rw [out.cm_symm]
  let reg := fun j => F.patch j ∪ σ '' F.side s
  have m : Mix reg (σ '' s) (ren σ u) :=
    b.mix.move (fun j => (h.maps_core (F.patch_core j)).union_union
      (mapsTo_image ..)) (mapsTo_image ..)
  refine (Mix.cross b.mix m hT hT' ((b.loc_u.rename _).mono h.sep')
    (fun i => (F.region_subset s i).trans h.sep)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (mass_nn T)
  apply Finset.expect_le_expect
  intro i _
  apply Finset.expect_le_expect
  intro j _
  have he : Disjoint (F.region s i) (reg j) ↔ Disjoint (F.patch i) (F.patch j) := by
    unfold reg
    rw [disjoint_union_right, and_iff_left (h.disj.mono_left (F.region_subset s i)),
      region, disjoint_union_left, ← side,
      and_iff_left (h.apart.symm.mono_right (F.patch_core j))]
  simp only [he, le_refl]

theorem Twin.d_comm (h : F.Twin s σ) (b : F.Block s u v e)
    {d : R} (loc : On (F.field s) d) (c : Correct F.J s e u v d F.κ)
    {η : ℝ} (sat : F.congestion + 6*F.κ ≤ η * F.rate^2) :
    out (cm d (ren σ d)) (F.domain σ ⊓ im e ⊓ im (ren σ e))
      ≤ η * mass (F.domain σ ⊓ im e ⊓ im (ren σ e)) := by
  obtain ⟨c1,c2⟩ := h.pass b loc c
  have test := c1.comm c2 (loc.mono h.sep) ((loc.rename σ).mono h.sep')
    (b.loc_u.mono h.sep)
    (b.loc_v.comm (loc.rename _) h.disj'.symm)
    (loc.comm (b.loc_v.rename _) h.disj)
    ((b.loc_v.mono (F.wing_subset _)).comm (b.loc_v.rename _) h.disj) F.κ_pos.le
  have le : (F.domain σ ⊓ im e).Local (σ '' s)ᶜ :=
    c2.away.inf_idem_local
      (b.loc.mono ((F.zone_subset _).trans h.sep))
      (c1.away.preserved b.loc disjoint_compl_right) b.idem
  rw [le.mass_inf_idem c2.loc disjoint_compl_left c2.idem,
      c1.away.mass_inf_idem b.loc disjoint_compl_left b.idem, Lab.rk_ren, b.rank]
  refine (out.mono _ (inf_le_left.trans inf_le_left)).trans (test.trans ?_)
  linarith only [h.u_comm b c1.away c2.away,
    mul_le_mul_of_nonneg_right sat (mass_nn (F.domain σ))]

/-- Repair theorem: from a row prototype, obtain arbitrarily good
commutation (provided collision and interpolation errors appropriately
small), while staying close to model on shared wedge. -/
theorem Seed.star [HasCodes R] [Nonempty I] {u v : I → R} (h : F.Seed s u v)
    {n k : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (large : 1 ≤ F.κ ^ 2 * n) (rate : k / (n : ℝ) = F.rate)
    (posA : 0 < rk F.A) (posB : 0 < rk F.B)
    {y : ℕ} (hy : y ∈ F.wing) (away : On (F.wing \ {y}) F.B)
    {η μ : ℝ}
    (sat : F.congestion + 6*F.κ ≤ η * F.rate^2)
    (ok : F.ζ + 3*F.κ ≤ μ * F.rate) :
    ∃ side r d σ, Star F.core side F.A r y d σ η ∧
      out (d - F.m) (im F.A ⊓ im r) ≤ μ * mass (im F.A ⊓ im r) := by
  have hn' := hk.trans_le hn
  obtain ⟨t,_,_,e,b⟩ := h.amplify hn' hn large rate
  obtain ⟨σ,hσ⟩ := b.twin
  obtain ⟨d,loc,c⟩ := b.repaired
  have comm := F.locB.comm b.loc b.wing
  have hi : im (F.B*e) = im F.B ⊓ im e := Cut.im_mul F.cutB comm
  have hp : im F.A ⊓ im (F.B*e) = F.J ⊓ im e := by rw [hi, F.J_eq, inf_assoc]
  refine ⟨F.side t, F.B*e, d, σ,
    ⟨F.wing_fin.union b.finite, b.apart, .inl hy, F.locA, ?_, loc, F.cutA, commute_idem F.cutB b.idem comm,
      posA, ?_, ?_, hσ.fixed, hσ.disj, ?_⟩, ?_⟩
  · apply Lab.On.mul
    · exact away.mono fun _ hx => ⟨.inl hx.1, hx.2⟩
    · exact b.loc.mono fun _ hx => ⟨.inr hx,
        fun he => disjoint_left.mp b.wing ((mem_singleton_iff.mp he).symm ▸ hy) hx⟩
  · rw [F.locB.rk_mul b.loc b.wing, b.rank, ← rate]
    exact mul_pos posB (div_pos (by exact_mod_cast hk) (by exact_mod_cast hn'))
  · rw [hp]
    exact (Cut.map_mono _ inf_le_left).trans c.into_d
  · have eqn : im F.A ⊓ im (F.B*e) ⊓ im (ren σ (F.B*e)) =
        F.domain σ ⊓ im e ⊓ im (ren σ e) := by
      rw [hp, ← Cut.move_im, hi, Cut.move_inf, Cut.move_im, Cut.move_im, domain]
      ac_rfl
    rw [eqn]
    exact hσ.d_comm b loc c sat
  · rw [hp, c.away.mass_inf_idem b.loc disjoint_compl_left b.idem, b.rank]
    linarith only [c.approx F.m (F.locM.mono b.away) F.preserveM, b.err,
      mul_le_mul_of_nonneg_right ok (mass_nn F.J)]

end Frame
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
