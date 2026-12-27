module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Spice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tilt.Issue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tilt.Roving
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Echo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum.Note
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reflex.Billow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Apex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reflex.Load
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.OnCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Gravel.Roll
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnTransport

/-!
# Soundings relative to amplified probes and high grid cutoffs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Subobject
open BSD.SharedCat

namespace BSD.P4.Tilt

open CategoryTheory Limits Preadditive Filter
open Common Graph Rec Strict Reflex Log P3.Raw Landing Filling Basin Soundings

variable {Y : Primary} {ι : Type} [Fintype ι] {B : Basin}
  {Q : Quorum B Y ι} {p : Nat.Primes}
  {b : (p : Nat.Primes) → Module.Basis ι ℚ_[p] (Y.tangent p)}
  {g : B.Gravel} {s : Soundings}

variable {r : Radius p}

def Loaded (ice : Iceberg Y p (b p)) (g : B.Gravel) (r : Radius p) : Prop :=
  ∀ i, Loadable B Y (ice.sp i) (g.seats _) r.q

structure High (ice : Iceberg Y p (b p)) (g : B.Gravel) (r : Radius p)
    (s : Soundings) : Prop where
  loaded : Loaded ice g r
  broad : Broad r
  tall : Y.height ≤ r.q
  fast : B.Fast Y s
  spicy : B.Spicy Y p s
  large : 1001 ≤ r.Q

lemma high (ice : ∀ p, Iceberg Y p (b p)) (g : B.Gravel) :
    ∃ r : ∀ p, Radius p, ∀ᶠ s in atTop, ∀ p, High (ice p) g (r p) s := by
  have pre (p) : ∃ r, Loaded (ice p) g r ∧ Broad r ∧ Y.height ≤ r.q ∧ 1001 ≤ r.Q := by
    have loaded : ∀ᶠ q in atTop, Loaded (ice p) g ⟨q⟩ :=
      eventually_all.mpr fun i => load B Y _ _ (g.east _) ((ice p).weights i)
    have q : ∀ᶠ q : ℕ in atTop, 1001 ≤ (Radius.mk q : Radius p).Q :=
      ((tendsto_pow_atTop_atTop_of_one_lt p.prop.one_lt).comp
        (tendsto_add_atTop_nat 1)).eventually (eventually_ge_atTop 1001)
    obtain ⟨q, h⟩ :=
      (loaded.and ((eventually_broad p).and ((eventually_ge_atTop Y.height).and q))).exists
    exact ⟨_, h⟩
  choose r loaded broad tall large using pre
  refine ⟨r, ?_⟩
  filter_upwards [show ∀ᶠ s in atTop, B.Fast Y s from B.eventually_spot Y _,
    B.eventually_spicy Y]
    with s f k p
  exact ⟨loaded p, broad p, tall p, f, k p, large p⟩

private lemma glow_scale (t : Q.Tuned b) (i : ι)
    (x : Y.dR p) (hit : Y.tan p x = b p i) (m : ℕ) :
    B.glow Y p (m • x) = m • Q.z p i := by
  have e : B.blaze Y p (m • x) = m • (Q.apiece p).col i := by
    rw [blaze]
    have v : (B.pool.jetJ Y p).col (Y.tan p (m • x)) =
        m • (B.pool.jetJ Y p).col (b p i) := by
      rw [map_nsmul, hit]
      exact map_nsmul (B.pool.jetJ Y p).colLinear _ _
    rw [v, t p i, comp_nsmul]
    rfl
  rw [glow, e, bridgeF_nsmul, comp_nsmul, Quorum.z, Q.present_col]

variable {ice : Iceberg Y p (b p)} {S Ω : Finset Nat.Primes} {d : ℤ → ℝ}
  {H : B.Harbor Y s S Ω r d}
lemma High.harbor (hi : High ice g r s) (h : Q.Call s S)
    (l : ∀ i, d i = s.depth S i p) :
    B.Harbor Y s S (insert p S) r d :=
  ⟨h.guard, h.entry, h.brisk, h.high, hi.fast, hi.broad, hi.tall,
    Finset.mem_insert_self .., Finset.subset_insert .., l⟩

open _root_.CochainComplex CochainComplex Rect

private lemma watched (M : Maritime H g) (x : Y.dR p) {δ}
    (pitch : Pitch (airInf B Y p) (g.raft Y p d).slot.term r
      (sight B Y p (g.seats _) r.q x) δ) :
    Watched M.wharf r (B.glow Y p x) δ := by
  have apos : 0 ≤ r₀.a := by radii₀
  have ac := M.wharf.al.trans M.bench.lc
  refine ⟨apos, _, pitch, ?_⟩
  rintro n u ⟨v, hv, hu⟩
  let m := p.val^n
  let I : Slab := ⟨r₀.a, r.cut⟩
  have a : Amber Y p r.q v (-(m • x)) := hv
  have l : I.lo ≤ I.hi := ac
  rw [M.read _ _ ac]
  exact spy_mark (g.chant_crest Y p d le_rfl ac 1)
    (v:=B.snow Y p g r.q v) ((assoc ..).trans hu).symm (B.sun Y l).bulb _ _ rfl
    (fun _ => B.singer_snow Y p g r.q v a I apos le_rfl l ((H.chart g).nonneg 1))
    (B.sun_crest Y (by change r₀.ν ≤ r₀.a; radii₀) l) _ m (B.glow_shift x m)

lemma High.knows (hi : High ice g r s) (t : Q.Tuned b) (M : Maritime H g)
    {δ} (sprays : Sprays B H.sup_guard H.hp H.sup_entry ice δ) (i) :
    Watched M.wharf r (p.val ^ ice.n • Q.z p i) (δ i) := by
  obtain ⟨v, rays, hit⟩ := ice.ray i
  obtain ⟨w, sprink, rep⟩ := sprays i
  rw [← glow_scale t i v hit]
  exact watched M _ (hi.loaded i _ rays (g.raft Y p d) (g.lane_roll Y p Rope.first) _ sprink _ rep)

open Canister

lemma High.recipe (hi : High ice g r s) (M : Maritime H g)
    (Q : Quorum B Y ι) :
    ∃ T : Canister.Plan r (jump p) (g.raft Y p d).slot,
      Recipe T M.bench.mooring (slipper M.wharf.ref r.cut) ∧
      (p ∈ S → T.e = 1) := by
  obtain ⟨T, mem⟩ := spicy_plan hi.spicy (H.chart g) (hi.broad.shift B Y) (g.film Y p d)
    (fun _ => hi.tall)
  refine ⟨T, Treasury.recipe (Q.z p) M.bench (treasury M Q) T
    (depth_speed B Y p (g.lane Y p) d _) (fun i h => ?_) hi.large, mem⟩
  exact (Shore.reefswell B.R p p).map_isZero ((B.song Y).motif.neg h)

end BSD.P4.Tilt

end OAI.NumberTheory.BirchSwinnertonDyer
