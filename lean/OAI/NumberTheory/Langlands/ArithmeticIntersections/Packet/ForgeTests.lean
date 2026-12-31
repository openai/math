module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forge.ForgeSynthesis
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Port
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Trim
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.MDS.HorizontalReflect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleBasic

/-!
# Tests and links for synthesis
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open _root_.Filter
open scoped Topology

namespace Forge

variable {S : Space} {k l : ℕ} {E R : Type}

/-- A linked seam. Large tests in one argument occur there paired
with tiny tests in the other argument. Together the latter span. -/
structure Link (T : Target S k E)
    (J : Ivl S) (r : Set Wire) (D : ZIdx → Cut S) : Prop where
  loc : Local r
  support : Supports r J
  bare : J.Bare
  disj : Disjoint T.s r
  has (i) : (T.I ⊗ᵥ J).Has (D i)
  tile : ∀ᶠ i in thinU.f, ∃ Y : E → Cut S,
    (∀ e, J.Has (Y e) ∧ Supports r (Y e) ∧ T.I.rect J (T.X i e) (Y e) ≤ D i) ∧
    ∀ t, T.pat.Enough i t → J.hi ≤ J.lo ⊔ t.sup Y

def Pattern.prod (P : Pattern E) (Q : Pattern R) : Pattern (E × R) where
  f := P.f.curry Q.f
  ne := by
    constructor
    rw [Ne,← empty_mem_iff_bot]
    intro h
    change ∀ᶠ _ in P.f, ∀ᶠ _ in Q.f, False at h
    obtain ⟨_,hx⟩ := h.exists
    exact hx.exists.choose_spec
  Enough i u := ∃ s, P.Enough i s ∧ ∀ e ∈ s, ∃ t, Q.Enough i t ∧ ∀ r ∈ t, (e,r) ∈ u
  exists_set := by
    classical
    intro i p hp
    rw [frequently_curry_iff] at hp
    obtain ⟨s,hs,sn,sp⟩ := P.exists_set i _ hp
    choose! t ht tn tp using (fun e he => Q.exists_set i _ (sp e he))
    let u := s.biUnion fun e => (t e).image (Prod.mk e)
    have mem e (he : e ∈ s) r (hr : r ∈ t e) : (e,r) ∈ u :=
      Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_image_of_mem _ hr⟩
    refine ⟨u,⟨_,hs,fun e he => ⟨_,ht e he,mem e he⟩⟩,?_,?_⟩
    · obtain ⟨e,he⟩ := sn
      obtain ⟨r,hr⟩ := tn e he
      exact ⟨_,mem e he r hr⟩
    · intro z hz
      obtain ⟨e,he,hm⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hm
      exact tp e he r hr

def Target.prod (T : Target S k E) (U : Target S l R) : Target S (k+l) (E × R) where
  pat := T.pat.prod U.pat
  I := T.I ⊗ᵥ U.I
  s := T.s ∪ U.s
  B i := T.B i ⊗ᵥ U.B i
  X i e := T.I.rect U.I (T.X i e.1) (U.X i e.2)

end Forge

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}

lemma MDS.batch_span (h : A.MDS)
    {P : Chart G ι} (t : Finset ι) (s : Profile G)
    (big : P.width ≤ t.card * s.mass) :
    (A.obj P).hi ≤ (A.obj P).lo ⊔ t.sup (fun e => A.slot P (Finsupp.single e s)) := by
  classical
  have eq (u : Finset ι) : A.slot P (∑ e ∈ u, Finsupp.single e s) =
      (A.obj P).lo ⊔ u.sup (fun e => A.slot P (Finsupp.single e s)) := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert i u hi ih =>
      have m : i ∉ (∑ e ∈ u, Finsupp.single e s).support := by
        rw [Finsupp.notMem_support_iff,Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun e he => Finsupp.single_eq_of_ne' (by rintro rfl; contradiction)
      rw [Finset.sum_insert hi,h.slot_add P (MP.disjoint_single m s).symm,Finset.sup_insert,
          ih,sup_left_comm]
  rw [← eq]
  exact ((h.slot_full P).mpr (by simpa using big)).ge

open Forge

variable [T2Space G] [SecondCountableTopology G] [ZoomGeometry] [Infinite ι]

variable (G ι) in
def testPattern : Pattern ι where
  f := cofinite
  Enough i t := zCount i ≤ (t.card : ℝ) * ((lens G).tiny i).mass
  exists_set := by
    intro i p hp
    have hi : {e | p e}.Infinite := by
      intro hf
      apply hp
      change {e | ¬p e}ᶜ.Finite
      exact hf.subset (fun _ he => not_not.mp he)
    obtain ⟨n,hn⟩ := exists_nat_gt ((zCount i : ℝ) / ((lens G).tiny i).mass)
    obtain ⟨t,ht,tc⟩ := hi.exists_subset_card_eq (n+1)
    refine ⟨t,(div_le_iff₀ (Strip.mass_pos _)).mp ?_,Finset.card_pos.mp (by omega),ht⟩
    exact hn.le.trans (by gcongr; omega)

def forge (A : Slots G ι S) (P : Chart G ι) (F : MP G ι) : Target S 1 ι where
  pat := testPattern G ι
  I := A.obj P
  s := {P.wire}
  B := A.tab P F
  X i e := A.slot P (Finsupp.single e ((lens G).big i).profile)

namespace Stations

open Langlands

variable (h : A.Stations)
variable {P Q : Chart G ι} {F : MP G ι}
include h

lemma ready (hp : 0 < P.width) (hf : F.mass = P.width) :
    Ready (A.forge P F) where
  foil := h.foils hp hf
  quot := .of_forall fun _ => h.mds.isQuot ..
  bare := A.bare_obj P
  supports := h.mobile.supports_obj P
  test _ _ := ⟨h.mds.has_slot ..,h.mobile.supports_slot _ _⟩
  inj := by
    filter_upwards [ev_mass_trim (by rw [hf]; exact hp)] with i hi
    have : ∀ᶠ e in (A.forge P F).pat.f, e ∉ (trim F i).support :=
      (Finset.finite_toSet _).subset (fun _ he => not_not.mp he)
    filter_upwards [this] with e he
    refine h.mds.slot_disjoint (MP.disjoint_single he _) ?_
    rw [hi,hf,MP.mass_single,Strip.mass_profile]
    linarith only [(lens G).big_le i]
  large := by
    intro ε he
    filter_upwards [(lens G).big_lim.eventually (lt_mem_nhds (sub_lt_self 1 he)),
      tendsto_zMass.eventually (gt_mem_nhds hp)] with i hi (small : zMass i < _) e
    dsimp only [forge]
    rw [h.mds.size_slot,MP.mass_single,Strip.mass_profile,min_eq_right,pow_one]
    · exact ((lt_div_iff₀ (zMass_pos i)).mp hi).le
    · exact ((lens G).big_le i).trans (small.le.trans (le_max_left ..))

lemma link (hne : P.wire ≠ Q.wire) (F : MP G ι) :
    Link (A.forge P F) (A.obj Q) {Q.wire} (fun i => A.tri P Q ((lens G).f i)) where
  loc := .singleton _
  support := h.mobile.supports_obj Q
  bare := A.bare_obj Q
  disj := Set.disjoint_singleton.mpr hne
  has _ := A.has_tri ..
  tile := by
    filter_upwards [(tendsto_natCast_atTop_atTop.comp tendsto_zCount).eventually
      (eventually_ge_atTop Q.width)] with i hi
    exact ⟨(fun e => A.slot Q (Finsupp.single e ((lens G).tiny i).profile)),
      (fun e => ⟨h.mds.has_slot .., h.mobile.supports_slot _ _, A.tile_le_tri P Q e ((lens G).test i)⟩),
      (fun _ ht => h.mds.batch_span _ _ (hi.trans ht))⟩

end Stations

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
