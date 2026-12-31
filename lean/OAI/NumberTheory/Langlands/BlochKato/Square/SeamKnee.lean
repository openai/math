module

public import OAI.NumberTheory.Langlands.BlochKato.Square.SeamKneeGap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Trim
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomRepRank

/-!
# Binary knee formulas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

open Filter
open scoped Topology

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

/-- Paired half-knee at a width. -/
def KneePair (w : Width) (X : ZIdx → Packets G ι) (X₀ : Packets G ι) : Prop :=
  ∀ i, HalfKnee (w i) (fun j => X j i) (X₀ i)

theorem KneePair.const {w} {X : Packets G ι} (hx : ∀ i, weight X i < w i) :
    KneePair w (fun _ => X) X :=
  fun i => .const (hx i)

theorem KneePair.zero {P : Post G ι} (hp : P.Pos) :
    KneePair P.w (fun _ => (0 : Packets G ι)) 0 :=
  fun i => .zero (hp i)

theorem KneePair.snipped {P : Post G ι} (hp : P.Pos) {X : Packets G ι} (hx : weight X = P.w) :
    KneePair P.w (snip X) X :=
  fun i => .trimmed (hp i) (congrFun hx i)

variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]

def Cusp (A : Slots G ι S) (P Q : Post G ι) (F : Packets G ι)
    (x : Cut (zoom S 2)) : Prop :=
  ∃ X Y X₀ Y₀, KneePair P.w X X₀ ∧ KneePair Q.w Y Y₀ ∧ F = X₀ + Y₀ ∧
    x.ZRep (fun j => chief A P Q j (X j) (Y j))

variable {A : Slots G ι S} {P Q : Post G ι}
variable {F F' : Packets G ι} {x y : Cut (zoom S 2)}

theorem Cusp.symm (hx : Cusp A P Q F x) : Cusp A Q P F x := by
  obtain ⟨X,Y,X₀,Y₀,hX,hY,rfl,hx⟩ := hx
  refine ⟨_,_,_,_,hY,hX,add_comm ..,hx.congr (.of_forall fun j => ?_)⟩
  unfold chief
  dsimp only
  rw [band_comm,Ivl.tensor_comm]

variable (h : A.Seams) (d : Apart P Q) (hp : P.Pos) (hq : Q.Pos)
include h d hp hq

local notation "bx" i:arg => A.box (P.get i) (Q.get i)
local notation "tri" i:arg j:arg => A.tri (P.get i) (Q.get i) (Lens.f (lens G) j)
local notation "ker" i:arg j:arg X:arg Y:arg => A.kernel (P.get i) (Q.get i) (Lens.f (lens G) j) (X j i) (Y j i)

omit [Zoom] in
private theorem lim_axis (i) :
    Tendsto (fun j => (bx i).size (tri i j) / zMass j)
      thinU.f (𝓝 ((P.w + Q.w) i)) := by
  simpa using! h.band_size (lens G).band (axes_wire_ne d i) (hp i) (hq i)

theorem rk_delta :
    (delta A P Q).rk = ZRank.lead 2 (vol (P.w + Q.w)) := by
  have r := zRep_delta h d
  have pos (i) : 0 ≤ (P.w + Q.w) i := add_nonneg (hp i).le (hq i).le
  rw [r.rk,ZRank.cls_eq_lead_iff r.bdd_rk,vol,max_eq_left (pos false),max_eq_left (pos true)]
  refine ((lim_axis h d hp hq false).mul (lim_axis h d hp hq true)).congr
    (fun j => ?_)
  rw [bandObj,(has_band h d j).rk_sub,size_band h d,div_mul_div_comm,sq]

theorem Cusp.gap (hx : Cusp A P Q F x) (hf : weight F ≤ P.w + Q.w) :
    (delta A P Q).hi.gap x = ZRank.lead 2 (vol (P.w + Q.w - weight F)) := by
  obtain ⟨X,Y,X₀,Y₀,hX,hY,rfl,hx⟩ := hx
  have pos (i) : 0 ≤ (P.w + Q.w - weight (X₀ + Y₀)) i := sub_nonneg.mpr (hf i)
  have r := zRep_hi_delta h d
  rw [r.gap hx,ZRank.cls_eq_lead_iff (r.bdd_gap hx),vol,
    max_eq_left (pos false),max_eq_left (pos true)]
  have t (i) : Tendsto (fun j => (tri i j).gap (ker i j X Y) / zMass j) thinU.f
      (𝓝 ((P.w + Q.w - weight (X₀ + Y₀)) i)) := by
    have k : Tendsto (fun j => (bx i).size (ker i j X Y) / zMass j) thinU.f
        (𝓝 (weight (X₀ + Y₀) i)) := by
      simpa [weight_add] using! h.kernel_size (lens G).band (axes_wire_ne d i)
        (hp i) (hq i) ((hX i).knee (hY i))
    refine ((lim_axis h d hp hq i).sub k).congr (fun j => ?_)
    rw [Ivl.gap_eq_size_sub_size (bx i), Slots.kernel, ← inf_assoc, inf_idem, sub_div]
  refine ((t false).mul (t true)).congr (fun j => ?_)
  rw [gap_to_chief h d,div_mul_div_comm,sq]

theorem Cusp.mono (hx : Cusp A P Q F x) (hy : Cusp A P Q F' y) (hf : F ≤ F') : x ≤ y := by
  obtain ⟨X,Y,X₀,Y₀,hX,hY,rfl,hx⟩ := hx
  obtain ⟨X',Y',X₁,Y₁,hX',hY',rfl,hy⟩ := hy
  rw [← Cut.gap_eq_zero,hx.gap hy,ZRank.cls_eq_zero_iff (hx.bdd_gap hy)]
  have t (i l) : Tendsto (fun j =>
      (ker i j X Y).gap (ker i j X' Y') * (bx l).size (tri l j) / zMass j ^ 2) thinU.f (𝓝 0) := by
    have hfg : X₀ i + Y₀ i ≤ X₁ i + Y₁ i := hf i
    have k : Tendsto (fun j => (ker i j X Y).gap (ker i j X' Y') / zMass j) thinU.f (𝓝 0) :=
      h.kernel_gap (lens G).band (axes_wire_ne d i) (hp i) (hq i)
        ((hX i).knee (hY i)) ((hX' i).knee (hY' i))
        (by simp [tsub_eq_zero_of_le hfg])
    have k' := k.mul (lim_axis h d hp hq l)
    rw [zero_mul] at k'
    exact k'.congr (fun j => by rw [div_mul_div_comm,sq])
  have u := (t false true).add (t true false)
  rw [add_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
    (fun j => div_nonneg (Cut.gap_nonneg ..) (sq_nonneg _)) ?_
  intro j
  dsimp only
  rw [← add_div]
  exact div_le_div_of_nonneg_right (gap_chief h d ..) (sq_nonneg _)

theorem Cusp.uniq (hx : Cusp A P Q F x) (hy : Cusp A P Q F y) : x = y :=
  le_antisymm (hx.mono h d hp hq hy le_rfl) (hy.mono h d hp hq hx le_rfl)

omit hp hq in
theorem cusp_fixed {X Y : Packets G ι}
    (hX : ∀ i, weight X i < P.w i) (hY : ∀ i, weight Y i < Q.w i) :
    Cusp A P Q (X + Y) ((delta A P Q).hi ⊓
      (zBox A (P.cut X) ⊗ᵥ zBox A (Q.cut Y)).lo) :=
  ⟨_,_,_,_,.const hX,.const hY,rfl,
    (zRep_hi_delta h d).inf ((zRep_zBox ..).tensor (zRep_zBox ..)).lo⟩

omit hp in
theorem cusp_rot {X Y : Packets G ι}
    (hX : ∀ i, weight X i < P.w i) (hY : weight Y = Q.w) :
    Cusp A P Q (X + Y) ((delta A P Q).hi ⊓
      (zBox A (P.cut X) ⊗ᵥ zTab A Q Y).lo) :=
  ⟨_,_,_,_,.const hX,.snipped hq hY,rfl,
    (zRep_hi_delta h d).inf ((zRep_zBox ..).tensor (zRep_zTab ..)).lo⟩

end OAI.NumberTheory.Langlands.BlochKato.Square
