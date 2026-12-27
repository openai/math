module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Sat.Double
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Fog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Ornament
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.HOps

/-!
# Flying into the fog

Having constructed the doubling operation at a change of scale, we
iterate it and prove the mistiness criterion for coherent generic
inputs. After k steps there is room for dyadic inputs: continue to
send the combined state along later steps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT

open CategoryTheory MonoidalCategory
open P2.Count (Scale)

namespace Sat

variable {P : Places} {G H K : Rig} {σ : Scale}
variable {A B : Label σ} {j : Option P}
variable {X : Anchored P G σ} {Y : Anchored P H σ} {Z : Anchored P K σ}

private lemma factor_zoom : Zoom.factor factor = factor :=
  _root_.ite_eq_left factor_pos

section
variable (X : Anchored P G σ)

private def zoomShrink : Shrink X (X.zoom factor) where
  forward
    | none => X.gen.zoomEmb factor_zoom
    | some v => (X.loc v).zoomEmb factor_zoom
  backward
    | none => X.gen.valEmb factor_zoom
    | some v => (X.loc v).valEmb factor_zoom
  left j := by cases j <;> intros <;> rfl
  map_R _ := by intros; rfl
  h_map x := (X.zoomEmb factor_zoom).h_map _

lemma double (o : Ornament P) (h : o.On X.toHSystem) :
    ∃ Y : Anchored P G σ, o.On Y.toHSystem ∧ Nonempty (Doubler X Y) :=
  ⟨(zoomShrink X).target,
    ⟨o.embed (X.zoomEmb factor_zoom) h.1,
      fun _ l => (X.gen.valEmb factor_zoom).obeys (h.2 _ l)⟩,
    ⟨(zoomShrink X).doubler⟩⟩

end

structure Flight (P : Places) (G : Rig) (σ : Scale) where
  stop : ℕ → Anchored P G σ
  next (n) : Doubler (stop n) (stop (n+1))

lemma flight (o : Ornament P) (h : o.On X.toHSystem) :
    ∃ F : Flight P G σ, F.stop 0 = X ∧ ∀ n, o.On (F.stop n).toHSystem := by
  let M := { X : Anchored P G σ // o.On X.toHSystem }
  have (x : M) : ∃ y : M, Nonempty (Doubler x.1 y.1) := by
    obtain ⟨y,hy,k⟩ := double x.1 o x.2
    exact ⟨⟨y,hy⟩,k⟩
  choose d k using this
  let xs (n : ℕ) := Nat.rec (motive := fun _ => M) ⟨X,h⟩ (fun _ => d) n
  exact ⟨⟨fun n => (xs n).1, fun n => (k (xs n)).some⟩, rfl, fun n => (xs n).2⟩

namespace Flight

variable (F : Flight P G σ)

def step : (n : ℕ) → Step (F.stop 0) (F.stop n)
  | 0 => .id _
  | n+1 => (step n).trans (F.next n).toStep

lemma step_zero (x : (F.stop 0).st j A) :
    (F.step 0).map j x = x := rfl

lemma step_succ (x : (F.stop 0).st j A) (n) :
    (F.step (n+1)).map j x = (F.next n).map j ((F.step n).map j x) := rfl

open _root_.Filter Filter Topology Raw MeasureTheory

/-- After stage k, follow the doubling maps. -/
structure Coasts (F : Flight P G σ) (k : ℕ) (y : ∀ n, (F.stop n).st none A) : Prop where
  center : Centered (y k)
  next (n : ℕ) : k ≤ n → y (n+1) = (F.next n).map none (y n)

variable {F} {k : ℕ} {x y : ∀ n, (F.stop n).st none A}

lemma Coasts.centered (hx : F.Coasts k x) {n} (hn : k ≤ n) : Centered (x n) := by
  induction n, hn using Nat.le_induction with
  | base => exact hx.center
  | succ n hn ih => rw [hx.next n hn]; exact (F.next n).centered ih

lemma Coasts.distance (hx : F.Coasts k x) (hy : F.Coasts k y)
    {n} (hn : k ≤ n) : dist (x n) (y n) = dist (x k) (y k) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [hx.next n hn, hy.next n hn, (F.next n).dist_map (hx.centered hn) (hy.centered hn), ih]

lemma Coasts.norm (hx : F.Coasts k x) {n} (hn : k ≤ n) :
    dist 0 (x n) = dist 0 (x k) :=
  Coasts.distance (x := fun _ => 0)
    ⟨by rw [centered_iff, vol_zero], fun i _ => ((F.next i).map_zero ..).symm⟩ hx hn

lemma Coasts.agree (hx : F.Coasts k x) (hy : F.Coasts k y)
    (e : x k = y k) {n} (hn : k ≤ n) : x n = y n := by
  rw [← dist_eq_zero, hx.distance hy hn, e, dist_self]

lemma Coasts.limits (hx : F.Coasts k x) :
    ∃ r : ℝ, Tendsto (fun n => dist 0 (x n)) atTop (𝓝 r) ∧
      Tendsto (fun n => stateLaw (x n)) atTop (𝓝 (Fog.mist r)) := by
  refine ⟨dist 0 (x k), tendsto_const_nhds.congr'
    ((eventually_ge_atTop k).mono fun n hn => (hx.norm hn).symm), ?_⟩
  suffices Tendsto (fun n => stateLaw (x (k+n))) atTop (𝓝 (Fog.mist (dist 0 (x k)))) from
    (tendsto_add_atTop_iff_nat k).mp (this.congr fun n => by rw [Nat.add_comm k n])
  refine Fog.tendsto_doubling _ ?_ (disp_integrable_sq 0 (x k)) ?_ ?_
  · exact (disp_mean 0 (x k)).trans (by rw [(centered_iff _).mp hx.center, vol_zero, sub_self])
  · exact near_iff_disp_sq.mp (near 0 (x k))
  · intro n t
    change charFun (stateLaw (x ((k+n)+1))) t = _
    rw [hx.next _ (Nat.le_add_right k n)]
    exact (F.next _).char_rule (x _) t

lemma coasts_map (k : ℕ) {u : (F.stop 0).st none A} (hu : Centered u) :
    F.Coasts k (fun n => (F.step n).map none u) :=
  ⟨(F.step k).centered hu, fun _ _ => rfl⟩

variable (F)

def sail (k : ℕ) (u : (F.stop k).st none A) (n : ℕ) : (F.stop n).st none A :=
  if h : k ≤ n then Nat.leRec (motive := fun i _ => (F.stop i).st none A)
    u (fun {i} _ => (F.next i).map none) h else 0

@[simp] lemma sail_self (k : ℕ) (u : (F.stop k).st none A) : F.sail k u k = u := by
  rw [sail, _root_.dite_eq_left le_rfl, Nat.leRec_self]

lemma coasts_sail (k : ℕ) {u : (F.stop k).st none A} (hu : Centered u) :
    F.Coasts k (F.sail k u) :=
  ⟨by rwa [sail_self], fun n hn => by
    rw [sail, _root_.dite_eq_left (Nat.le_succ_of_le hn), sail, _root_.dite_eq_left hn, Nat.leRec_succ _ _ hn]⟩

/-! ### The dyadic inputs -/

abbrev Bits (k : ℕ) := Fin (2^k)

def joinBits (k : ℕ) : Fin 2 × Bits k ≃ Bits (k+1) :=
  Fintype.equivOfCardEq (by simp [Bits, pow_succ, mul_comm])

open scoped BigOperators

lemma halves (f : Bits (k+1) → ℝ) :
    𝔼 i, f i =
      ((𝔼 i, f (joinBits k (0,i))) + 𝔼 i, f (joinBits k (1,i))) / 2 := by
  rw [← Fintype.expect_equiv (joinBits k) (fun i => f (joinBits k i)) f (fun _ => rfl),
    ← Finset.univ_product_univ, Finset.expect_product]
  suffices ∀ g : Fin 2 → ℝ, 𝔼 j, g j = (g 0 + g 1) / 2 from
    this (fun j => 𝔼 i, f (joinBits k (j,i)))
  intro g
  simp [Finset.expect_eq_sum_div_card, Fin.sum_univ_two]

def gather : (n : ℕ) → (Bits n → (F.stop 0).st none A) → (F.stop n).st none A
  | 0, u => u 0
  | n+1, u => (F.next n).combine
      (gather n (fun i => u (joinBits n (0,i))))
      (gather n (fun i => u (joinBits n (1,i))))

variable {u v : Bits k → (F.stop 0).st none A}

lemma center_gather (hu : ∀ i, Centered (u i)) :
    Centered (F.gather k u) := by
  induction k with
  | zero => exact hu 0
  | succ k ih => exact (F.next k).center (ih (fun _ => hu _)) (ih (fun _ => hu _))

lemma gather_self (k : ℕ) (x : (F.stop 0).st none A) :
    F.gather k (fun _ => x) = (F.step k).map none x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gather, (F.next k).combine_self, ih, step_succ]

lemma dist_gather (hu : ∀ i, Centered (u i)) (hv : ∀ i, Centered (v i)) :
    dist (F.gather k u) (F.gather k v)^2 = 𝔼 i, dist (u i) (v i)^2 := by
  induction k with
  | zero =>
    simp [gather, Bits, Finset.expect_eq_sum_div_card]
  | succ k ih =>
    rw [gather, gather, (F.next k).square
      (F.center_gather (fun _ => hu _)) (F.center_gather (fun _ => hv _)), halves]
    rw [ih (fun _ => hu _) (fun _ => hv _), ih (fun _ => hu _) (fun _ => hv _)]

/-- Criterion: if the endpoint realizes the metric of coasting states as
Gaussian states, it has dyadic spreads on the centered image. -/
theorem hasDyadic (f : Step (F.stop 0) Y)
    (L : (∀ n, (F.stop n).st none A) → Y.st none A)
    (lm : ∀ x, Centered x → L (fun n => (F.step n).map none x) = f.map none x)
    (ld : ∀ k x y, F.Coasts k x → F.Coasts k y →
      dist (L x) (L y) = dist (x k) (y k))
    (lf : ∀ k x, F.Coasts k x → Fog (L x)) :
    HasDyadic { y : Y.st none A | ∃ x, Centered x ∧ f.map none x = y } := by
  classical
  intro k
  let s := { y : Y.st none A | ∃ x, Centered x ∧ f.map none x = y }
  have (y : Y.st none A) : ∃ x, y ∈ s → Centered x ∧ f.map none x = y := by
    by_cases h : y ∈ s
    · obtain ⟨x,hx⟩ := h
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0, fun hy => (h hy).elim⟩
  choose pre hp using this
  let state (u : Bits k → Y.st none A) := F.sail k (F.gather k (fun i => pre (u i)))
  have coast (u : Bits k → Y.st none A) (hu : ∀ i, u i ∈ s) : F.Coasts k (state u) :=
    F.coasts_sail k (F.center_gather fun i => (hp _ (hu i)).1)
  exact ⟨{
    map u := L (state u)
    diagonal {x} hx := by
      have hc := (hp x hx).1
      have h := ld k _ _ (coast (fun _ => x) (fun _ => hx)) (coasts_map k hc)
      rw [lm _ hc, (hp x hx).2] at h
      apply dist_eq_zero.mp
      rw [h]
      dsimp only [state]
      rw [sail_self, gather_self, dist_self]
    dist_sq {u v} hu hv := by
      have xu := fun i => (hp _ (hu i)).1
      have xv := fun i => (hp _ (hv i)).1
      rw [ld k _ _ (coast u hu) (coast v hv)]
      dsimp only [state]
      rw [sail_self, sail_self, F.dist_gather xu xv]
      refine Finset.expect_congr rfl fun i _ => ?_
      rw [← f.dist_map (xu i) (xv i), (hp _ (hu i)).2, (hp _ (hv i)).2]
    gaussian hu := lf k _ (coast _ hu) }⟩

end Flight

/-- A comparison into a system with dyadic spreads on the image. -/
def Turns (f : Step X Y) : Prop :=
  ∀ A, HasDyadic { y : Y.st none A | ∃ x, Centered x ∧ f.map none x = y }

lemma Turns.fog {f : Step X Y} (h : Turns f)
    {x : X.st none A} (hx : Centered x) : Fog (f.map none x) :=
  (h A).fog ⟨x, hx, rfl⟩

end Sat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
