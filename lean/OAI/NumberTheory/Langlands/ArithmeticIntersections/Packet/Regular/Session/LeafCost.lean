module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Session
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Compatible
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.ErrorProduct

/-!
# Compatibility of leaf mirrors

Negligible toll on slots via the kernel gap law. Negligible loss via
the size laws. Thus full compatibility if extras are compatible.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

open _root_.Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {S : Space} {ι α : Type} {A : Slots G ι S}

namespace Session

open Langlands

variable {h : A.Seams} {p : Leaf A} {g : Sym} {l : Filter α} {b : α → Strip G}
variable (s : Session h p g l b)

lemma tiny {f} (hf : Tendsto (fun i => f i / (b i).mass) l (𝓝 0)) :
    Tiny l (fun i => (s.mirror i).mass) f := by
  intro ε e
  filter_upwards [s.mass, hf.eventually (ge_mem_nhds e)] with i m u
  rw [m]
  exact (div_le_iff₀ (b i).mass_pos).mp u

private lemma pos' (p : Leaf A) (g : Sym) : 0 < (g • p.P).width := by simpa using p.pos

lemma tiny_toll_slot (F) :
    Tiny l (fun i => (s.mirror i).mass)
      (fun i => (s.mirror i).toll .one (A.slot p.P F)) := by
  rcases le_or_gt p.P.width F.mass with full|small
  · rw [(h.mds.slot_full _).mpr full]
    change Tiny _ _ (fun i => (s.mirror i).toll .one ((p.palette h).arr .one).hi)
    simp only [Mirror.toll_hi]
    exact tiny_zero fun _ => Mirror.mass_nonneg _
  apply s.tiny
  simp only [s.toll_slot]
  apply h.kernel_gap (X := fun _ => F) (Y := s.W) (X' := s.W) (Y' := fun _ => F)
    (X₀ := F) (Y₀ := s.U) (X₁ := s.U) (Y₁ := F)
    (band_thin s.fine) s.twin.ne_chart p.pos (pos' p g)
  · simpa using s.gauge.knee s.fine small
  · simpa using s.gauge.knee' s.fine small
  · simp [add_comm]



private lemma short {X Y : α → MP G ι} {X₀ Y₀ : MP G ι} {I : α → Ivl S}
    (k : Knee l 1 (fun i => (b i).mass) p.P.width p.P.width X Y X₀ Y₀)
    (sum : X₀.mass + Y₀.mass = p.P.width)
    (eq : ∀ i, I i = A.box (p.P.cut (X i)) ((g • p.P).cut (Y i)))
    (rk : ∀ i, (I i).rk = (s.mirror i).cap) :
    Tiny l (fun i => (s.mirror i).mass) (fun i => shortfall (I i) (s.mirror i).D) := by
  have a := h.band_size (band_thin s.fine) s.twin.ne_chart p.pos (pos' p g)
  have c := h.kernel_size (X := X) (Y := Y) (X₀ := X₀) (Y₀ := Y₀)
    (band_thin s.fine) s.twin.ne_chart p.pos (pos' p g) (by simpa using k)
  have w := a.sub c
  simp only [Chart.width_smul,TimeGroup.scale_one,one_mul,sum,add_sub_cancel_right] at w

  apply s.tiny
  rw [← sub_self p.P.width]
  refine (w.const_sub p.P.width).congr' ?_
  filter_upwards [s.mass] with i e
  have cost : (I i).rk / (b i).mass = p.P.width := by
    rw [rk]
    change ((A.obj p.P).rk * _) / _ = _
    rw [e,mul_div_cancel_right₀ _ (b i).mass_pos.ne',h.mds.rk_obj,
      max_eq_left p.pos.le]
  have hi : A.tri p.P (g • p.P) (b i).profile ≤ (I i).hi := by
    rw [eq]; exact (A.has_tri ..).2
  change p.P.width - _ = _
  rw [← sub_div, Slots.kernel, ← Ivl.gap_eq_size_sub_size, ← eq,
    ← cost, ← sub_div, ← shortfall_add hi, add_sub_cancel_right]
  rfl

lemma tiny_loss :
    Tiny l (fun i => (s.mirror i).mass) (fun i => (s.mirror i).loss .one) := by
  apply s.short (I := fun i => (s.mirror i).left .one)
    (s.gauge.knee s.fine (F := 0) (by simpa using p.pos))
  · simp [s.gauge.total]
  · intro i; rw [s.left,Chart.cut_zero]
  · exact fun i => Mirror.rank_left _

lemma tiny_loss_right :
    Tiny l (fun i => (s.mirror i).mass)
      (fun i => shortfall (g • (s.mirror i).left .one) (s.mirror i).D) := by
  apply s.short
    (s.gauge.knee' s.fine (F := 0) (by simpa using p.pos))
  · simp [s.gauge.total]
  · intro i
    rw [Mirror.right_eq,Chart.cut_zero,Slots.box,← h.mobile.smul_obj]
    rfl
  · intro i; rw [Ivl.rk_smul,Mirror.rank_left]

theorem compatible (extra : ∀ x, p.extra x →
    Tendsto (fun t =>
      discrepancy A p.P (g • p.P) (b t) (s.W t) x (g • x) / (b t).mass)
      l (𝓝 0)) :
    Compatible l s.mirror where
  loss_one := s.tiny_loss
  lo_one := by
    change Tiny _ _ (fun i => (s.mirror i).toll .one (A.obj p.P).lo)
    simpa only [Slots.slot_zero] using s.tiny_toll_slot 0
  seed := by
    rintro x (⟨F,_,rfl⟩|e)
    · exact s.tiny_toll_slot F
    · apply s.tiny
      simpa only [s.toll] using extra x e

end Session
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
