module

public import OAI.NumberTheory.Langlands.BlochKato.TriangleTinder
public import OAI.NumberTheory.Langlands.RankPP.RankComplete

/-!
# Active crest of a possibly unbounded triangle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Inset

open Analysis.Langlands

open ArithmeticIntersections.Packet _root_.Filter
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {J : Type} {S : Space} (A : Slots G J S) (k : J) (Q : Pack)

open Topology

def crest (f : Age G) : Cut S :=
  Cut.span fun n : ℕ => unit A Q (.single k (f.trunc n).toProfile)

variable (f : Age G)

theorem crest_le : crest A k Q f ≤ Cut.unit := Cut.span_le fun _ => unit_le ..

theorem le_crest (n : ℕ) :
    unit A Q (.single k (f.trunc n).toProfile) ≤ crest A k Q f :=
  by
    unfold crest
    refine Cut.le_span (f:=fun n : ℕ => unit A Q (.single k (f.trunc n).toProfile)) ?_ n
    exact ⟨_, Set.forall_mem_range.mpr fun _ => unit_le ..⟩

theorem crest_eq :
    crest A k Q f = Cut.place (.single 0)
      (⨆ n : ℕ, A.core Q (.single k (f.trunc n).toProfile)) := by
  have e := Cut.place_shadow (X := crest A k Q f) (e := .single 0)
    (by simpa using Cut.le_unit.mp (crest_le A k Q f))
  apply le_antisymm
  · exact Cut.span_le fun n => Cut.place_le_place.mpr (le_iSup_of_le n le_rfl)
  · conv_rhs => rw [← e]
    exact Cut.place_le_place.mpr (iSup_le fun n => Cut.place_le_place.mp
      (by rw [e]; exact le_crest A k Q f n))

theorem supportsSpan {ι : Type*} {u : Set Wire} {g : ι → Cut S} (b : BddAbove (Set.range g))
    (h : ∀ i, Supports u (g i)) : Supports u (Cut.span g) := by
  intro σ fix
  exact Cut.span_induction (P:=fun x => σ • x = x) b
    (by simp) (fun _ _ x y => by rw [Cut.smul_sup, x,y])
    (isClosed_eq (continuous_const_smul _) continuous_id') (fun i => h i σ fix)

variable {A}

theorem supports_crest (m : A.Mobile) : Supports {Q.wire} (crest A k Q f) :=
  supportsSpan ⟨_, Set.forall_mem_range.mpr fun _ => unit_le ..⟩ fun _ => supports_unit Q m _

variable (h : A.MDS)
include h

theorem tendsto_crest :
    Tendsto (fun n : ℕ => unit A Q (.single k (f.trunc n).toProfile))
      atTop (𝓝 (crest A k Q f)) := by
  refine Cut.tendsto_span_mono ⟨_, Set.forall_mem_range.mpr fun _ => unit_le ..⟩ ?_
  intro n m e
  simp only [unit_eq]
  refine (h.unitSlot_interp _).mono ?_
  exact Finsupp.single_le_single.mpr (Square.trunc_profile_mono f (by exact_mod_cast e))


theorem rk_crest {w : ℝ}
    (t : Tendsto (fun n : ℕ => (f.trunc n).toProfile.mass) atTop (𝓝 w)) :
    Q.size * (crest A k Q f).rk = min Q.size w := by
  have e := (Cut.continuous_rk.tendsto _).comp (tendsto_crest k Q f h)
  apply tendsto_nhds_unique (tendsto_const_nhds.mul e)
  simpa [Function.comp, rk_unit Q h] using (tendsto_const_nhds (x := Q.size)).min t

theorem tinder_crest [T2Space G] [SecondCountableTopology G]
    (m : A.Mobile) (P : Pack) (d : P.wire ≠ Q.wire) :
    Descent.Tinder A k P (triangle A P.chart Q f) (crest A k Q f) := by
  have e := (Cut.continuous_rk.tendsto _).comp (tendsto_crest k Q f h)
  refine .lower ((apart_singleton.mpr (apart_wire_wire.mpr d)).of_support
    (Local.singleton _) (supports_crest k Q f m)).symm (fun ε pos => ?_)
  obtain ⟨n,z⟩ := (e.eventually (lt_mem_nhds (sub_lt_self _ pos))).exists
  refine ⟨_, le_crest _ _ _ _ n, (sub_le_iff_le_add.mp z.le),
    (tinder_tri k P Q h m d (f.compact_trunc n)).mono ?_⟩
  exact Cut.le_span (f:=fun n : ℕ => tri A P.chart Q (f.trunc n).toProfile)
    ⟨_, Set.forall_mem_range.mpr fun _ => (has_tri _ _ h _).2⟩ n

theorem supports_triangle (m : A.Mobile) (P : Chart G J) {u}
    (p : P.wire ∈ u) (q : Q.wire ∈ u) :
    Supports u (triangle A P Q f) := by
  have j := (m.supports_obj P).mono (Set.singleton_subset_iff.mpr p)
  refine supportsSpan ⟨_, Set.forall_mem_range.mpr fun _ => (has_tri _ _ h _).2⟩ fun n =>
    j.loK.supK (supportsSpan ⟨_,Set.forall_mem_range.mpr
      fun _ => (has_tile _ _ h ..).2⟩ fun _ => ?_)
  exact ((m.supports_slot P _).mono (Set.singleton_subset_iff.mpr p)).badge j
    ((supports_unit Q m _).mono (Set.singleton_subset_iff.mpr q))

end Inset
end OAI.NumberTheory.Langlands.BlochKato
