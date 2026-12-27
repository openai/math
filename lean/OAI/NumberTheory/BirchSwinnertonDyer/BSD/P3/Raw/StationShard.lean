module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Insert

/-!
Station is a single shard.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw


open _root_.CategoryTheory CategoryTheory Limits Stars SharedCat

variable {n : Node}

lemma hue_subgroup (K : Subgroup G) (o : IsOpen (K : Set G)) (h : n.ker ≤ K) :
    n.Hue (· ∈ K) := by
  have e (x y : G) (hxy : x⁻¹ * y ∈ K) : (x ∈ K) = (y ∈ K) := by
    simpa using propext (K.mul_mem_cancel_right hxy (y := x)).symm
  refine ⟨?_, fun a => e _ _ (h a)⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have this : ∀ᶠ y in nhds x, x⁻¹ * y ∈ K :=
    (continuous_const.mul continuous_id).continuousAt (o.mem_nhds (by simp))
  exact this.mono fun y hy => (e x y hy).symm

namespace Seat
variable {H Q : Type} [Group H] [TopologicalSpace H] [Group Q] [TopologicalSpace Q]
  {ι : H →ₜ* Q}
  (s : Seat n ι)

def tint : ShardTint n :=
  ⟨(· ∈ s.K), hue_subgroup s.K s.isOpen s.ker_le⟩

lemma hit_union {B : Finset ℝ} {r} (hr : r ∈ B) (F) (x : Paint) :
    s.Hit (B ∪ F) x ↔ s.Hit B x ∧ ∀ i ∈ F, s.tint.ok (x i * (x r)⁻¹) := by
  constructor
  · intro h
    refine ⟨h.mono Finset.subset_union_left, ?_⟩
    obtain ⟨u,_,k⟩ := hit_iff.mp h
    intro i hi
    change _ ∈ s.K
    simpa using s.K.mul_mem (k i (Finset.mem_union_right _ hi))
      (s.K.inv_mem (k r (Finset.mem_union_left _ hr)))
  · rintro ⟨h,f⟩
    obtain ⟨u,hu,k⟩ := hit_iff.mp h
    refine hit_iff.mpr ⟨u,hu,fun i hi => ?_⟩
    rcases Finset.mem_union.mp hi with hb|hf
    · exact k i hb
    simpa using s.K.mul_mem (f i hf) (k r hr)

end Seat

namespace Station
variable (X : Station n)

def shard {B : Finset ℝ} {r} (hr : r ∈ B) : X.transport.Shard B r where
  d := X.transport.turn B r r
  label := X.transport.label hr hr
  idem := X.transport.idem hr
  t _ := X.seat.tint
  lives F _ x h := by
    rw [X.transport_turn hr, X.transport_turn (Finset.mem_union_left F hr)]
    by_cases hb : X.seat.Hit B x
    · rw [Seat.marker_hit _ ((X.seat.hit_union hr F x).mpr ⟨hb,h⟩), Category.id_comp]
    · rw [Seat.marker_miss _ hb, comp_zero]
  dies F _ x ne := by
    have : X.seat.Hit (B ∪ F) x := by
      by_contra hz
      apply ne
      rw [X.transport_turn (Finset.mem_union_left F hr), Seat.marker_miss _ hz, comp_zero]
    exact ((X.seat.hit_union hr F x).mp this).2

lemma exactAt_of_trim {C : Type*} [Category* C] [Abelian C]
    {live : Set ℝ} (P : Venue live C n) (hp : Subdivision (P.plain X.A))
    {J : Finset ℝ} (e : Insertion (n.Ok live) J) (m : ℤ)
    (h : ((cubeFr J).cochain
      ((trimInsertion e (fun _ => X.seat.tint)).diagram (P.plain X.A))).ExactAt m) :
    ((cubeFr J).cochain (e.diagram (X.transport.system P))).ExactAt m :=
  X.transport.exactAt_of_shards P e (fun _ : Unit => X.shard e.base.root_mem)
    (fun _ => by simp [shard]) m hp fun _ => h

end Station

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
