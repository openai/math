module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Kiln
public import OAI.NumberTheory.Langlands.BlochKato.SR.Azure
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles

/-!
# Axis heat on a single central pivot identifies endpoints

At each temperature the gauge on the primary marker rack achieves
full rate by the Lead endpoint assay. Pass to all spots using azure.
Additional marker racks inherit full rate via passive split insertion.
All positive temperatures then agree on a unit hot endpoint by
thermal pairing at any axis spot.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

private lemma shared {X : Type} [MetricSpace X] [CAT0 X] {ξ : Tits X}
    {f g : X → ℝ} {s : ℝ} (hs : 0 < s) (h : Beacon (fun x => f x/s) ξ)
    (lip : ∀ x y, g y - g x ≤ s * dist x y)
    (sat : ∀ x y, s * dist x y ≤ f y - f x → s * dist x y ≤ g y - g x)
    (x y) :
    g x - g y = f x - f y := by
  have b (x y) : g x - g y ≤ f x - f y := by
    have l := (ξ.tendsto_dist_sub x y).const_mul s
    rw [h.buse,← sub_div,mul_div_cancel₀ _ hs.ne'] at l
    refine ge_of_tendsto l ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [h.unit]
    have d := ξ.dist_ray x le_rfl ht
    simp [h.unit,abs_of_nonneg ht] at d
    have v := sat x (ξ.ray x t)
    rw [d] at v
    have m := ξ.busemann_ray x ht
    rw [h.buse, h.unit, ← sub_div, div_eq_iff hs.ne'] at m
    linarith [v (by linarith),lip y (ξ.ray x t)]
  linarith [b x y,b y x]

namespace Sky
variable (Y : Sky T)

abbrev arch (o : Bool) (w : Y.stage.ArmSpot) : Kiln T w.u Y.g where
  toLantern := Y.stage.axis o false w
  forest := Y.forest.over w

abbrev roof (o : Bool) {f} (w : Y.stage.FaceSpot f) : Kiln T w.u Y.g where
  toLantern := Y.stage.ray o 1 w
  forest := Y.forest.over w

structure Ignited : Prop extends Y.Ready, Y.Azure where
  lead : Y.Lead

variable (o : Bool) (e : Entries n ↪ a.ι)

abbrev pipes (s) (p) := (Y.A p).piped o e s

abbrev flare (s) := Y.ember o (Y.pipes o e s)

abbrev wick (w : Y.stage.ArmSpot) : (Y.arch o w).Trace (Entries n) :=
  fun j => (Y.stage.A j.1).pipe o _ (Y.stage.mark j.1 j.2)

abbrev weft {f} (w : Y.stage.FaceSpot f) : (Y.roof o w).Trace (Entries n) :=
  fun j => (Y.stage.A j.1).pipe o _ (Y.stage.mark j.1 j.2.1)

abbrev Hot (s : ℝ) := Beacon (fun x => Y.flare o e s x / s)

namespace Ignited
variable {Y} (h : Y.Ignited)
include h

lemma arch (w) : (Y.arch o w).Lit :=
  ⟨h.toStable.resonant.axis ..,h.toStable.forest.over _⟩

lemma roof {f} (w : Y.stage.FaceSpot f) : (Y.roof o w).Lit :=
  ⟨h.toStable.resonant.ray o zero_lt_one _,h.toStable.forest.over _⟩

lemma flare {s} (hs : 0 < s) : Y.AzureArm o (Y.pipes o e s) s :=
  h.axis o hs (fun p => .inl ((Y.A p).pipedWarm o e hs.le))

lemma front_spot : Nonempty (Y.stage.FaceSpot none) :=
  (h.toStable.stage_fits none).spot

variable {o e} {s : ℝ} {ξ : Tits (Y.g.X a)}

lemma hot_arch (hs : 0 < s) (k : Y.Hot o e s ξ) (w) (x y) :
    let f := (Y.arch o w).score ((Y.arch o w).fire e (Y.wick o w) s)
    f x - f y = Y.flare o e s x - Y.flare o e s y :=
  shared hs k
    (fun x y => ((h.arch o w).valid.fire_lip e _ hs.le y x).trans_eq
      (by rw [dist_comm]))
    (fun _ _ l => (h.flare o e hs).saturated l w) x y

lemma hot_roof (hs : 0 < s) (k : Y.Hot o e s ξ) (w : Y.stage.FaceSpot none) (x y) :
    let f := (Y.roof o w).score ((Y.roof o w).fire e (Y.weft o w) s)
    f x - f y = Y.flare o e s x - Y.flare o e s y :=
  shared hs k
    (fun x y => ((h.roof o w).valid.fire_lip e _ hs.le y x).trans_eq
      (by rw [dist_comm]))
    (fun _ _ l => (h.flare o e hs).front l w) x y

private lemma heat_of_peak (hs : 0 < s)
    (v : Peak (fun x => Y.flare o e s x / s) (Y.g.o a)) :
    ∃ ξ, Y.Hot o e s ξ := by
  apply v.beacon
  · intro x y
    rw [←sub_div, div_le_iff₀' hs]
    exact (h.flare o e hs).lip x y
  intro x y t ht ht'
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right ((h.flare o e hs).concave _ _ _ ht ht') hs.le

lemma flare_ins (hs : 0 < s) (k : Y.Hot o e s ξ)
    {b c} (j : Join a b c) (x y P Q) :
    let f := Y.flare o (e.trans j.left) s
    f (Y.g.ins j x P) - f (Y.g.ins j y Q) = Y.flare o e s x - Y.flare o e s y := by
  apply (h.flare _ _ hs).agrees
  intro w
  exact ((h.arch o w).valid.fire_ins j e (Y.wick o w) hs.le x y P Q).trans
    (h.hot_arch hs k w x y)

private lemma soloPeak (o l) (hs : 0 < s) :
    let b := T.spotlight o l
    let e : Entries n ↪ b.ι := .refl _
    Peak (fun x => Y.flare o e s x / s) (Y.g.o b) := by
  intro b e
  exact h.peak h.lead o l s hs (fun p => .inl ((Y.A p).pipedWarm o e hs.le))

lemma exists_hot {c : Rack (Blocks n T.top)} (o) {l} (j : Join (T.spotlight o l) a c) (hs : 0 < s) :
    ∃ ξ, Y.Hot o j.left s ξ := by
  let b := T.spotlight o l
  let e : Entries n ↪ b.ι := .refl _
  obtain ⟨ξ,k⟩ := h.heat_of_peak hs (h.soloPeak o l hs)
  apply h.heat_of_peak hs
  intro t ht ht' B'
  let f := Y.flare o j.left s
  let g := Y.flare o e s
  obtain ⟨x,v⟩ := h.soloPeak o l hs t ht ht'
    (B' + g (Y.g.o b)/s - f (Y.g.o c)/s)
  have d : dist (Y.g.o c) (Y.g.ins j x 1) = dist (Y.g.o b) x := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [←h.toStable.forest.law.ins_o j,h.toStable.forest.law.chart]; simp [b]
  use Y.g.ins j x 1
  rw [d]
  have a : f (Y.g.ins j x 1) - f (Y.g.ins j (Y.g.o b) 1) = g x - g (Y.g.o b) :=
    h.flare_ins hs k j ..
  rw [h.toStable.forest.law.ins_o] at a
  have a' := congrArg (· / s) a
  change _ < g x / s at v
  change _ < f _ / s
  rw [sub_div,sub_div] at a'
  linarith

private lemma hot_le {t} {η} (hs : 0 < s) (ht : s ≤ t)
    (x : Y.Hot o e s ξ) (y : Y.Hot o e t η) : ξ = η := by
  have tpos := hs.trans_le ht
  obtain ⟨w⟩ := h.front_spot
  refine x.eq y (b := t) hs (fun p q => ?_)
  rw [←sub_div,←sub_div,mul_div_cancel₀ _ tpos.ne',mul_div_cancel₀ _ hs.ne',
    ←h.hot_roof hs x w,←h.hot_roof tpos y w,dist_comm]
  exact (h.roof o w).valid.fire_temp _ _ hs.le ht q p

lemma hot_unique {t} {η} (hs : 0 < s) (ht : 0 < t)
    (x : Y.Hot o e s ξ) (y : Y.Hot o e t η) : ξ = η := by
  rcases le_total s t with b|b
  · exact h.hot_le hs b x y
  · exact (h.hot_le ht b y x).symm

end Ignited

def zenith : Tits (Y.g.X a) :=
  Classical.epsilon (Y.Hot o e 1)

lemma Ignited.zenith {c : Rack (Blocks n T.top)} {Y : Sky T} (h : Y.Ignited) {o} {l}
    (j : Join a (T.spotlight o l) c) {s} (hs : 0 < s) :
    Y.Hot o j.right s (Y.zenith o j.right) := by
  have b : Y.Hot o j.right 1 (Y.zenith o j.right) :=
    Classical.epsilon_spec (h.exists_hot _ j.swap zero_lt_one)
  obtain ⟨η,x⟩ := h.exists_hot o j.swap hs
  rw [h.hot_unique zero_lt_one hs b x]
  exact x

end Sky
end OAI.NumberTheory.Langlands.BlochKato.SR
