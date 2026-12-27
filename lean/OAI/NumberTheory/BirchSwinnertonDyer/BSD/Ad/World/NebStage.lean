module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.CoreFlow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Geometry

/-!
# Stagewise holes

Operations on kernels at spectator layouts. Statement form of the
bottom-limit transfer.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
open RS H.Row CAT Set _root_.Filter Filter
open scoped Real Topology

variable {S : World} {A B : Slot} [Live A] [Live B]
variable {p : S.Space A} {q : S.Space B}
variable {X : Type} [MetricSpace X] [Surface X] [GoodMetric X] [CompactSpace X] [ConnectedSpace X]
    {ι : Type} [Finite ι] [Nonempty ι]
variable {w v : S.Layout}

namespace Layout

/-- Representative-level interpolation. -/
def Pump (w : S.Layout) (H : Config X ι) (a : ι → w.Shot A) (u : X → w.Shot A) : Prop :=
  ∀ n, Core.Flow H (fun i => a i n) (fun z => u z n)

/-- Representative-level (unscaled) cost. -/
def fee (w : S.Layout) (H : Config X ι) (a : ι → w.Shot A) (n : ℕ) :=
  Core.fee H (fun i => a i n)

/-- Fresh spectator layout, enough to install kernels. -/
def port (S : World) : S.Layout where
  slot _ := Core.seat S.e
  seat _ := 0

theorem pump_pad (H : Config X ι) (a : ι → w.Shot A) :
    ∃ u, (w.pair (port S)).Pump H (fun i => w.pad (port S) (a i)) u := by
  choose s hs using fun n => Core.exists_flow H (fun i => a i n)
  exact ⟨fun z n => (.assoc A _ _) ◂ₛ s n z, fun n => (hs n).perm _⟩

variable {H : Config X ι} {a : ι → w.Shot A} {u : X → w.Shot A}

theorem Pump.const (H : Config X ι) (a : w.Shot A) :
    w.Pump H (fun _ => a) (fun _ => a) :=
  fun _ => .const ..

theorem Pump.disk (h : w.Pump H a u) (i : ι) {z} (hz : z ∈ (H.hole i).disk) :
    u z = a i :=
  funext fun n => (h n).disk i hz

theorem Pump.pad (h : w.Pump H a u) (v) :
    (w.pair v).Pump H (fun i => w.pad v (a i)) (fun z => w.pad v (u z)) :=
  fun n => ((h n).ten (.const ..)).perm _

theorem Pump.pad' (h : w.Pump H a u) (v : S.Layout) :
    (v.pair w).Pump H (fun i => v.pad' w (a i)) (fun z => v.pad' w (u z)) :=
  fun n => (h.pad v n).perm _

theorem Pump.pairs (h : w.Pump H a u) {b : ι → v.Shot B} {t}
    (h' : v.Pump H b t) :
    (w.pair v).Pump H (fun i => w.pairs v (a i) (b i)) (fun z => w.pairs v (u z) (t z)) :=
  fun n => ((h n).ten (h' n)).perm _

theorem Pump.act (h : w.Pump H a u) (g : ℕ → Gate S.e A B) :
    w.Pump H (fun i n => (a i n).act ((g n).kron (.refl _)))
      (fun z n => (u z n).act ((g n).kron (.refl _))) :=
  fun n => (h n).act _

variable (H a)

theorem fee_pad (v) :
    (w.pair v).fee H (fun i => w.pad v (a i)) = w.fee H a := by
  funext n
  simp only [fee,pad,pair,Core.fee_perm, Core.fee_ten_const]

theorem fee_pad' (v : S.Layout) :
    (v.pair w).fee H (fun i => v.pad' w (a i)) = w.fee H a := by
  funext n
  simp only [fee,pad',pad,pair,Core.fee_perm, Core.fee_ten_const]

end Layout

namespace Neb

open Layout

/-- A layout with representatives and interpolation. -/
theorem stage (H : Config X ι) (x : ι → S.Neb p) :
    ∃ w : S.Layout, ∃ a : ι → w.Shot A, ∃ u,
      (∀ i, (x i).val.Rep w (a i)) ∧ w.Pump H a u := by
  obtain ⟨w,a,ha⟩ := Space.common (fun i => (x i).val)
  obtain ⟨u,hu⟩ := pump_pad H a
  exact ⟨_,_,u,fun i => (ha i).pad _,hu⟩

variable {Y : Type} [MetricSpace Y] [Surface Y] [GoodMetric Y] [CompactSpace Y] [ConnectedSpace Y]
    {κ : Type} [Finite κ] [Nonempty κ]

/-- Simultaneous representatives and interpolation for a pair of data. -/
theorem stage₂ (H : Config X ι) (G : Config Y κ)
    (x : ι → S.Neb p) (y : κ → S.Neb q) :
    ∃ w : S.Layout, ∃ a : ι → w.Shot A, ∃ b : κ → w.Shot B, ∃ u t,
      (∀ i, (x i).val.Rep w (a i)) ∧ (∀ i, (y i).val.Rep w (b i)) ∧
        w.Pump H a u ∧ w.Pump G b t := by
  obtain ⟨w,a,u,ha,hu⟩ := stage H x
  obtain ⟨v,b,t,hb,ht⟩ := stage G y
  exact ⟨_,_,_,_,_,fun i => (ha i).pad _, fun i => (hb i).pad' _,hu.pad v,ht.pad' w⟩

theorem stage_many (H : Config X ι) {σ : Type*} [Finite σ] (x : σ → ι → S.Neb p) :
    ∃ w : S.Layout, ∃ a : σ → ι → w.Shot A, ∃ u : σ → X → w.Shot A,
      (∀ s i, (x s i).val.Rep w (a s i)) ∧ ∀ s, w.Pump H (a s) (u s) := by
  obtain ⟨w,a,ha⟩ := Space.common (fun p : σ × ι => (x p.1 p.2).val)
  choose u hu using fun s => pump_pad H (fun i => a (s,i))
  exact ⟨_,_,u,fun s i => (ha (s,i)).pad _,hu⟩

/-- Stage with extras. -/
theorem stage_more (H : Config X ι) {σ : Type*} [Finite σ]
    (x : ι → S.Neb p) (y : σ → S.Neb q) :
    ∃ w : S.Layout, ∃ a : ι → w.Shot A, ∃ b : σ → w.Shot B, ∃ u,
      (∀ i, (x i).val.Rep w (a i)) ∧ (∀ i, (y i).val.Rep w (b i)) ∧
        w.Pump H a u := by
  obtain ⟨w,a,u,ha,hu⟩ := stage H x
  obtain ⟨v,b,hb⟩ := Space.common (fun i => (y i).val)
  exact ⟨_,_,_,_,fun i => (ha i).pad _, fun i => (hb i).pad' _,hu.pad v⟩

/-- Solver transferred along representatives. -/
structure Transfer {H : Config X ι} (k : W.Solver (S.Neb p) H) : Prop where
  j_lim {x : ι → S.Neb p} {w : S.Layout} {a : ι → w.Shot A} :
    (∀ i, (x i).val.Rep w (a i)) →
      Tendsto (fun n => S.μ ^ 2 * w.fee H a n) deep (𝓝 (k.j x))
  solve_rep {x : ι → S.Neb p} {w : S.Layout} {a : ι → w.Shot A} {u : X → w.Shot A} :
    (∀ i, (x i).val.Rep w (a i)) → w.Pump H a u →
      ∀ z, (k.solve x z).val.Rep w (u z)

/-- Specification for the bottom-limit W structure. -/
def Lift [WSpace (S.Neb p)] (H : Config X ι) :=
  Transfer (WSpace.solver (X := S.Neb p) H) ∧
  ∀ C δ, mezz.Regular H C δ → W.Regular (S.Neb p) H C δ

def ReadyW (p : S.Space A) : Prop :=
  ∃ _ : WSpace (S.Neb p), ∀ {X : Type} [MetricSpace X] [Surface X] [GoodMetric X] [CompactSpace X] [ConnectedSpace X]
    {ι : Type} [Finite ι] [Nonempty ι]
    (H : Config X ι), Lift (p:=p) H

variable {x y : ι → S.Neb p} {a b : ι → w.Shot A}

omit [Nonempty ι] in
theorem rep_bound_of (ha : ∀ i, (x i).val.Rep w (a i)) (hb : ∀ i, (y i).val.Rep w (b i))
    {D : ℝ} (h : ∀ i, dist (x i) (y i) < D) :
    ∀ᶠ n in deep, ∀ i, dist (a i n) (b i n) ≤ D / S.μ :=
  eventually_all.mpr fun i =>
    (((ha i).dist_lim (hb i)).eventually (ge_mem_nhds (h i))).mono
      fun _ => (le_div_iff₀' S.μ_pos).mpr

omit [Nonempty ι] in
theorem rep_bound (ha : ∀ i, (x i).val.Rep w (a i)) (hb : ∀ i, (y i).val.Rep w (b i)) :
    ∃ D : ℝ, ∀ᶠ n in deep, ∀ i, dist (a i n) (b i n) ≤ D := by
  obtain ⟨D,h⟩ := (finite_range (fun i => dist (x i) (y i))).bddAbove
  exact ⟨_, rep_bound_of ha hb fun i => (h (mem_range_self i)).trans_lt (lt_add_one _)⟩

theorem Transfer.solve_move {H : Config X ι} {k : W.Solver (S.Neb p) H} (hk : Transfer k)
    (ha : ∀ i, (x i).val.Rep w (a i)) {u} (hu : w.Pump H a u)
    {z} {t : ℕ → X} (ht : Tendsto t deep (𝓝 z)) :
    (k.solve x z).val.Rep w (fun n => u (t n) n) := by
  obtain ⟨C,δ,hr⟩ := (mezz.works H).regular
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨D,hD⟩ := rep_bound ha (fun _ => ha i)
  apply ((hk.solve_rep ha hu z).close_iff _).mp
  have h : Tendsto (fun n => C * D * dist z (t n)) deep (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=z)).dist ht).const_mul (C * D)
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (hD.mono fun n hd => (hu n).lip hr _ hd _ _) h

end Neb
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
