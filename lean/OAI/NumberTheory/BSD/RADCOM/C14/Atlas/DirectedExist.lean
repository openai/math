module

public import OAI.NumberTheory.BSD.RADCOM.C14.Atlas.Directed
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.RankConeExist
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.RankConeAPI

/-! Constructing the completed limit via ultraproduct. -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.RankDir
open Filter OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped Topology

universe u v
variable {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  {L : ι → Type v} [∀ i, RankLat (L i)] (D : RankDir L)

theorem exists_scene :
    ∃ (M : Type (max u v)) (_ : RankLat M), Nonempty (D.Scene M) := by
  let l : Filter (ι × ℕ) := atTop ×ˢ atTop
  let U := Ultrafilter.of l
  have ult : (↑U : Filter _) ≤ l := Ultrafilter.of_le _
  have : FreeUl U := ⟨_, tendsto_snd.mono_left ult⟩
  have late (i : ι) : ∀ᶠ (k : ι × ℕ) in U, i ≤ k.1 :=
    (tendsto_fst.mono_left ult).eventually (eventually_ge_atTop i)
  let L' (k : ι × ℕ) := L k.1
  have hb : ∃ C, ∀ᶠ (k : ι × ℕ) in U, total (L' k) ≤ C := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨total (L i), (late i).mono fun k hk => ?_⟩
    change len (⊤ : L k.1) ≤ len (⊤ : L i)
    rw [← (D.embed hk).top, (D.embed hk).len_eq, one_mul]
  obtain ⟨M, _, c, -⟩ := RankCone.exists_surjective' hb
  refine ⟨M, _, ⟨⟨fun i x => c.lim (fun k => D.up i _ x), ?_, ?_⟩⟩⟩
  · intro i
    refine {
      nonneg := zero_le_one
      top := ?_
      mono := fun _ _ h => c.mono ((late i).mono fun _ hk => (D.embed hk).mono h)
      len_eq := ?_
      inf := ?_
    }
    · exact (c.congr ((late i).mono fun _ hk => (D.embed hk).top)).trans c.lim_top
    · intro x
      exact tendsto_nhds_unique (c.tendsto_len' _)
        (tendsto_const_nhds.congr' ((late i).mono fun _ hk => ((D.embed hk).len_eq x).symm))
    · intro x y
      rw [← c.lim_inf]
      exact c.congr ((late i).mono fun _ hk => (D.embed hk).inf x y)
  · exact fun {i j} h x => c.congr ((late j).mono fun _ hk => D.trans h hk x)

public theorem exists_horizon :
    ∃ (M : Type (max u v)) (_ : RankLat M), Nonempty (D.Horizon M) := by
  obtain ⟨M, _, H⟩ := D.exists_scene
  obtain ⟨H⟩ := H
  let K := H.closed Set.univ Set.univ_nonempty directedOn_univ
  let inc (i) (x) : K := ⟨H.inc i x, subset_closure ⟨i, Set.mem_univ _, x, rfl⟩⟩
  refine ⟨K, inferInstance, ⟨{
    inc := inc
    embed := fun i => {
      nonneg := zero_le_one
      top := Subtype.ext (H.embed i).top
      mono := (H.embed i).mono
      len_eq := (H.embed i).len_eq
      inf := fun x y => Subtype.ext ((H.embed i).inf x y)
    }
    up := fun h x => Subtype.ext (H.up h x)
    dense := ?_
  }⟩⟩
  intro x
  refine closure_subtype.mpr (closure_mono ?_ (show x.1 ∈ closure (H.region Set.univ) from x.2))
  rintro _ ⟨i, -, y, rfl⟩
  exact ⟨inc i y, ⟨i, y, rfl⟩, rfl⟩

end OAI.NumberTheory.BSD.RADCOM.RankDir
