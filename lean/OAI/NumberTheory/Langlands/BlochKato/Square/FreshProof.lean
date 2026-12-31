module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Fresh
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SatTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Detection
import OAI.NumberTheory.Langlands.BlochKato.Square.Transport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams.SlotConst
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb.CutNomEmb
import Mathlib.Analysis.Real.Cardinality

/-!
# Fresh geometry via constant subsystem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

open Set Cardinal

section
variable {G : Type} [TopologicalSpace G] [MeasurableSpace G]

private theorem desc {j : ℝ} {P : Post G ℝ} (hx : P.Fresh j) :
    ∃ R : Post G (Iio j), R.reindex Subtype.val = P := by
  have t (i) := Chart.exists_reindex (P := P.get i)
    (σ := fun x : Iio j => x.val) Subtype.val_injective
    (fun k hk => ⟨⟨k,hx i k hk⟩,rfl⟩)
  choose u hu using t
  have d : (u false).wire ≠ (u true).wire := by
    have d := P.ne
    rw [← hu false,← hu true] at d
    exact d
  exact ⟨⟨u,d⟩,Post.ext (funext hu)⟩

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G]
variable {S : Space}
variable {T : Stage G ℝ S} {M : Age.Score G} {P Q : Post G ℝ}

variable [GeometryTheory] [Detection] [SatTheory]

private theorem deliver (h : Payload T.slots M) {j : ℝ}
    (hs : GaugeSat S {T.gauge j}) (hp : P.Fresh j) (hq : Q.Fresh j) :
    (P.w = Q.w → ∃ a, Twin T.slots P Q a ∧ (T.gauge j).Flat a) ∧
    (∀ f, 0 ≤ f → M.Null f → Q.w = P.w - Surface.moment f → Q.Pos →
      ∃ a, Cutter T.slots f P Q a ∧ (T.gauge j).Flat a) := by
  have : Uncountable (Iio j) := aleph0_lt_mk_iff.mp (by
    rw [mk_Iio_real]; exact aleph0_lt_continuum)
  obtain ⟨P',rfl⟩ := desc hp
  obtain ⟨Q',rfl⟩ := desc hq
  obtain ⟨B,b,e,n⟩ := h.toSeams.exists_const {T.gauge j}
      (σ := fun x : Iio j => x.val) Subtype.val_injective (by
        intro g hg p k f
        obtain rfl := mem_singleton_iff.mp hg
        exact T.fresh p f k.property)
  have pb : Payload B M :=
    ⟨⟨b,hs.const (countable_singleton _)⟩,by rw [n]; exact h.tallies,h.sound⟩
  let L := S.const {T.gauge j}
  have flat (a : Cut L.space) : (T.gauge j).Flat (a.map L.emb.toHom) := by
    obtain ⟨_,_,p,rfl⟩ := a.exists_place
    rw [Cut.map_place,RawPP.Height.flat_place]
    exact Space.const_zero (mem_singleton _) p
  simp only [Post.Pos, Post.w_reindex]
  constructor
  · intro hw
    obtain ⟨a,t⟩ := pb.geometry.exists_twin hw
    refine ⟨_,Twin.reindex Subtype.val_injective h.toSeams ?_,flat a⟩
    rw [← e]
    exact t.map _
  · intro f hf hn hw q
    obtain ⟨a,t⟩ := pb.geometry.exists_cutter hf hn hw q
    refine ⟨_,Cutter.reindex Subtype.val_injective h.toSeams ?_,flat a⟩
    rw [← e]
    exact t.map L.emb.cut_isometry.continuous

theorem freshProof (h : Payload T.slots M) (hs : GaugeSat S (Set.range T.gauge)) :
    FreshGeometry T M where
  exists_twin hw hp hq :=
    (deliver h (hs.mono (singleton_subset_iff.mpr (mem_range_self _))) hp hq).1 hw
  exists_cutter hf hn _ _ _ hw q hp hq :=
    (deliver h (hs.mono (singleton_subset_iff.mpr (mem_range_self _))) hp hq).2 _ hf hn hw q

end

theorem freshTheory [GeometryTheory] [Detection] [SatTheory] : FreshTheory where
  fresh h hs := freshProof h hs

end OAI.NumberTheory.Langlands.BlochKato.Square
