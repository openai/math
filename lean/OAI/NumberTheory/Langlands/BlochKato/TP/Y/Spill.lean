module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Rect
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Trestle

/-!
# Replies at points read modulo divisors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED Slot Filter
open scoped NNReal

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [AddCommGroup V]
variable [Division] [TorsionData] [Code.Phases]
variable {h : V → ℝ} {w : Widths} {W : World (Chart.little K) w h}
variable {S : Type} [SMul ℝ≥0 S] {c : Catalog S (Pole K)} {μ : Mix S V}

variable {m n r M : ℕ}

abbrev spill (W : World (Chart.little K) w h) (e : m ∣ n) :=
  Color.mapLinear W.E W.B.quiet (bellPair e)

abbrev drip (W : World (Chart.little K) w h) (e : m ∣ n) :=
  Color.mapLinear W.E W.B.quiet (bellCast e)

omit [Code.Phases] in
theorem spill_offer (e : m ∣ n) (η : J n) (x : Pulse W.B (ZMod n)) :
    spill W e (offer W.B W.E η x) =
      offer W.B W.E (bellPair e η) (drip W e x) := by
  have he : (bellPair e).comp (post η) = (post (bellPair e η)).comp (bellCast e) := by
    refine AddMonoidHom.ext fun t => ?_
    ext <;> exact map_mul (ZMod.castHom e (ZMod m)) t _
  change Color.map _ _ (Color.map _ _ x) = Color.map _ _ (Color.map _ _ x)
  rw [← AddMonoidHom.comp_apply, ← Color.map_comp, he, Color.map_comp]
  rfl

omit [Division] [TorsionData] [Code.Phases] in
theorem bellPair_apply {l} (e : m ∣ n) (e' : n ∣ l) (x) :
    bellPair e (bellPair e' x) = bellPair (e.trans e') x := by
  rw [← AddMonoidHom.comp_apply, bellPair_comp]

abbrev Cue.tip (C : Cue V r M) (d : m ∣ M) :=
  fun i => bellPair d (C.f.point i)

omit [AddCommGroup V] [Division] [TorsionData] [Code.Phases] in
@[simp] theorem Cue.tip_self (C : Cue V r M) (i) :
    C.tip (dvd_refl M) i = C.f.point i := by simp [tip]

namespace Trestle

variable (T : Trestle W) (C : Cue V r M)

def Responds (d : m ∣ M) (x : Pulse W.B (ZMod m)) (y : Pulse W.B (J m)) :=
  y ∈ T.spot m ∧ Answers (T.row C m) (fun i => offer W.B W.E (C.tip d i) x) y

variable {T C}

theorem Firm.responds [RadAPI] [NeZero r] [NeZero m]
    (o : T.Firm) (yard : Yard W c μ) (pr : T.Primed C)
    (d : m ∣ M) {x : Pulse W.B (ZMod m)} (hx : x ∈ W.B.slot W.E _ T.base) :
    ∃ y, T.Responds C d x y := by
  refine o.get yard pr ((eventually_ge_atTop (0:ℝ)).mono fun t ht i => ?_)
  have cl := W.excellent.radial.closed
  exact Budget.slot_mono cl (le_add_of_nonneg_right (smul_nonneg ht o.nn)) (offer_mem W.E cl _ hx)

omit [Code.Phases] in
theorem spill_core (e : m ∣ n) {D y} (hy : y ∈ T.core n D) :
    spill W e y ∈ T.core m D := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,Shape.map_mem_slot _ ha, _,Shape.map_mem_slot _ hb,rfl⟩

theorem Responds.spill {d : n ∣ M} {x y} (h : T.Responds C d x y) (e : m ∣ n) :
    T.Responds C (e.trans d) (drip W e x) (spill W e y) := by
  refine ⟨Shape.map_mem_slot _ h.1, ?_⟩
  filter_upwards [h.2] with t ht i
  rw [row_k, show C.tip (e.trans d) i = bellPair e (C.tip d i) from
    (bellPair_apply ..).symm, ← spill_offer, ← map_sub]
  obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp <| (T.row_k ..) ▸ ht i
  rw [← eq, map_add]
  exact Submodule.mem_sup.mpr ⟨_,spill_core _ ha, _,Shape.map_mem_slot _ hb,rfl⟩

end Trestle

variable {s N : ℕ}

/-- Each fine branch has a coarse match: coarse vanishing implies
fine vanishing, and phases are compatible. -/
def Finer (W : World (Chart.little K) w h) (C : Cue V r M) (F : Cue V s N)
    (d : M ∣ N) : Prop :=
  ∀ i, ∃ j,
    C.f.point j = F.tip d i ∧
    ∀ (m : ℕ) (D), (flute W C.g C.f j).slot W.E (J m) D 1 ≤
      (flute W F.g F.f i).slot W.E (J m) D 1

namespace Trestle

variable {T : Trestle W} {C : Cue V r M} {F : Cue V s N}

theorem Responds.refine {d : m ∣ M} {x y} (h : T.Responds C d x y)
    {e : M ∣ N} (fine : Finer W C F e) :
    T.Responds F (d.trans e) x y := by
  refine ⟨h.1,?_⟩
  filter_upwards [h.2] with t ht i
  obtain ⟨j,eq,le⟩ := fine i
  have same : C.tip d j = F.tip (d.trans e) i := by
    unfold Cue.tip at *
    rw [eq, bellPair_apply]
  specialize ht j
  rw [row_k, same] at ht
  rw [row_k]
  exact SetLike.le_def.mp (sup_le_sup_left (le m _) _) ht

theorem Firm.compare [RadAPI] [NeZero s] [NeZero m]
    (o : T.Firm) (yard : Yard W c μ) (pr : T.Primed F)
    {d : m ∣ M} {d' : n ∣ N} (e : m ∣ n) {E : M ∣ N} (fine : Finer W C F E)
    {x y y'} (hc : T.Responds C d (drip W e x) y) (hf : T.Responds F d' x y') :
    spill W e y' - y ∈ T.plug m :=
  o.unique yard pr (hf.spill e).1 (hf.spill e).2 hc.1 (hc.refine fine).2

end Trestle

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
