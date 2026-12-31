module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Chart
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spin

/-!
# Migrating integer-matrix actions

A fleet with base objects uniform in the batch is canonically a `Spin` by applying
the matrices before transfer. Diagonal operators act by scalars even on slot cohomology
representatives.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Filter Scale Studio
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
  (T : Point.Transfer E uf.ultra s κ) (I : Batch)
  (F : ∀ n, Fabric (E n).R (Paint K))

namespace Point.Transfer

variable (M : ℕ → Type) [∀ n, AddCommGroup (M n)] [∀ n, Module (E n).R (M n)]

def mixRow (_T : Point.Transfer E uf.ultra s κ) (I : Batch) (M : ℕ → Type)
    [∀ n, AddCommGroup (M n)] [∀ n, Module (E n).R (M n)]
    (g : I.Mix) (n : ℕ) : Module.End (E n).R (I n → M n) where
  toFun x i := ∑ j, g.val n i j • x j
  map_add' _ _ := by ext; simp [smul_add, Finset.sum_add_distrib]
  map_smul' r _ := by ext; simp [Finset.smul_sum, smul_comm _ r]

def mixMap (g : I.Mix) :
    Module.End T.target.R (T.lanes (fun n (_ : I n) => M n)) :=
  T.lin (T.mixRow I M g)

lemma rep_mixMap (g : I.Mix) (x) :
    ∀ᶠ ω in T.env, ∀ i, T.rep (T.mixMap I M g x) ω i =
      ∑ j, g.val (T.idx ω) i j • T.rep x ω j :=
  (T.rep_lin _ x).mono fun _ h => congrFun h

def mix : I.Mix →+* Module.End T.target.R (T.lanes (fun n (_ : I n) => M n)) where
  toFun := T.mixMap I M
  map_zero' := by
    refine LinearMap.ext fun x => T.lanes_ext ?_
    filter_upwards [T.rep_mixMap I M 0 x, T.lanes_zero (fun n (_ : I n) => M n)] with ω a b i
    rw [a, LinearMap.zero_apply, b]
    simp
  map_one' := by
    refine LinearMap.ext fun x => T.lanes_ext ?_
    filter_upwards [T.rep_mixMap I M 1 x] with ω a i
    rw [a, Module.End.one_apply]
    simp [Matrix.one_apply]
  map_add' f g := by
    refine LinearMap.ext fun x => T.lanes_ext ?_
    filter_upwards [T.rep_mixMap I M f x, T.rep_mixMap I M g x, T.rep_mixMap I M (f+g) x,
      T.rep_add (T.mixMap I M f x) (T.mixMap I M g x)] with ω a b c d i
    rw [c, LinearMap.add_apply, d, Pi.add_apply, a, b]
    simp [add_smul, Finset.sum_add_distrib]
  map_mul' f g := by
    refine LinearMap.ext fun x => T.lanes_ext ?_
    filter_upwards [T.rep_mixMap I M f (T.mixMap I M g x), T.rep_mixMap I M g x,
      T.rep_mixMap I M (f*g) x] with ω a b c i
    rw [c, Module.End.mul_apply, a]
    simp_rw [b, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp [Matrix.mul_apply, Finset.sum_smul, mul_smul]

lemma rep_mix (g : I.Mix) (x) :
    ∀ᶠ ω in T.env, ∀ i, T.rep (T.mix I M g x) ω i =
      ∑ j, g.val (T.idx ω) i j • T.rep x ω j :=
  T.rep_mixMap I M g x

lemma mix_flock (N : ℕ → Type) [∀ n, AddCommGroup (N n)] [∀ n, Module (E n).R (N n)]
    (f : ∀ n, M n →ₗ[(E n).R] N n) (g : I.Mix) (x) :
    T.mix I N g (T.flock (fun n _ => f n) x) =
      T.flock (fun n _ => f n) (T.mix I M g x) := by
  apply T.lanes_ext
  filter_upwards [T.rep_mix I N g (T.flock (fun n _ => f n) x),
    T.rep_flock (fun n _ => f n) x,
    T.rep_flock (fun n _ => f n) (T.mix I M g x), T.rep_mix I M g x] with ω a b c d i
  simp_rw [a, b, c, d, map_sum, map_zsmul]

variable (X : ∀ n, DC (E n).R)

def mixDC : I.Mix →+* (T.dc (fun n (_ : I n) => X n)).End where
  toFun g := {
    f := T.mix I (fun n => X n) g
    d_f x := (T.mix_flock I _ _ (fun n => (X n).d) g x).symm
    p_f j x := (T.mix_flock I _ _ (fun n => (X n).p j) g x).symm
  }
  map_one' := DC.Hom.ext (map_one (T.mix I (fun n => X n)))
  map_zero' := DC.Hom.ext (map_zero (T.mix I (fun n => X n)))
  map_mul' _ _ := DC.Hom.ext (map_mul (T.mix I (fun n => X n)) _ _)
  map_add' _ _ := DC.Hom.ext (map_add (T.mix I (fun n => X n)) _ _)

local notation "FF" => fun n (_ : I n) => F n

def fleetSpin : (T.fleet FF).Spin where
  mix := T.mixDC I (fun n => (F n).A)
  stay := by
    intro g d h x hx
    rw [fleet_w T FF (draw d), mem_lane] at hx ⊢
    filter_upwards [T.rep_mix I (fun n => (F n).A) g x, hx,
      T.eventually (((draw d).laid g).mp h)] with ω a b c i
    change T.rep (T.mix I (fun n => (F n).A) g x) ω i ∈ _
    rw [a]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hij : g.val (T.idx ω) i j = 0
    · simp [hij]
    · rw [c i j hij]
      exact Submodule.smul_of_tower_mem _ _ (b j)

lemma rep_fleetSpin (g : I.Mix) (x) :
    ∀ᶠ ω in T.env, ∀ i, T.rep (((T.fleetSpin I F).mix g).f x) ω i =
      ∑ j, g.val (T.idx ω) i j • T.rep x ω j :=
  T.rep_mix I _ g x

lemma rep_spin_diag (g : I.Mix) (z : ∀ n, I n → ℤ)
    (hg : ∀ n, g.val n = Matrix.diagonal (z n)) (x) :
    ∀ᶠ ω in T.env, ∀ i, T.rep (((T.fleetSpin I F).mix g).f x) ω i =
      z _ i • T.rep x ω i := by
  filter_upwards [T.rep_fleetSpin I F g x] with ω a i
  rw [a, hg]
  simp [Matrix.diagonal_apply]

lemma fixed_mix (x) :
    ((T.fleetSpin I F).mix I.e).f x = x ↔
      ∀ᶠ ω in T.env, ∀ i ≠ I.first _, T.rep x ω i = 0 := by
  rw [lanes_eq_iff]
  refine eventually_congr ?_
  filter_upwards [T.rep_spin_diag I F I.e _ I.e_val x] with ω a
  refine forall_congr' fun i => ?_
  rw [a]
  by_cases h : i = I.first _
  · simp [h]
  · simp [h, eq_comm]

variable {c : Set (HD I K)} {c' : RowSeq I (Set (Paint K))}
variable {d : HD I K} {d' : RowSeq I (Paint K)}
variable (hc : Cart c c') (hd : Draw d d')

lemma fixed_WChart (x : (T.fleet FF).W d) :
    ((T.fleetSpin I F).mix I.e).f x.val = x.val ↔
      ∀ᶠ ω in T.env, ∀ i ≠ I.first _, T.rep (T.WChart FF hd x) ω i = 0 := by
  rw [fixed_mix]
  refine eventually_congr ?_
  filter_upwards [T.rep_WChart FF hd x] with ω a
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [← a, Subtype.ext_iff]
  rfl

lemma zoom_act_diag (z : ∀ n, I n → ℤ) (hz : Batch.QEntries z) :
    (T.slotChart FF hc hd).Zoom (T.slotChart FF hc hd)
      ((T.fleetSpin I F).act (I.diag z hz) c d)
      (fun n i => z n i • (1 : ((F n).slot (c' n i) (d' n i)).End)) := by
  intro x
  obtain ⟨x, rfl⟩ := (T.fleet FF).rf_surj c d x
  let y : ((T.fleet FF).w d).space :=
    ⟨_, (T.fleetSpin I F).stay (.diag z hz) _ x.property⟩
  rw [Fabric.Spin.act_rf _ (.diag z hz) (.diag z hz)]
  filter_upwards [T.zoom_rf FF hc hd x, T.zoom_rf FF hc hd y,
    T.rep_wChart FF hd x, T.rep_wChart FF hd y,
    T.rep_spin_diag I F (I.diag z hz) z (I.diag_val z hz) x.val] with ω a b u v e i
  rw [b, DC.Hom.zsmul_f, LinearMap.smul_apply, DC.Hom.one_f, LinearMap.id_apply, a,
    ← map_zsmul]
  congr 1
  exact Subtype.ext ((v i).trans ((e i).trans (congrArg (_ • ·) (u i).symm)))

private lemma int_H {R : Type} [Ring R] (X : DC R) (z : ℤ) (j) (x) :
    (z • (1 : X.End)).H j x = z • x := by
  change DC.End.hRing X j _ x = _
  rw [map_zsmul, map_one]
  rfl

lemma repH_act_diag (z : ∀ n, I n → ℤ) (hz : Batch.QEntries z) (j) (x) :
    ∀ᶠ ω in T.env, ∀ i,
      (T.slotChart FF hc hd).repH j (((T.fleetSpin I F).act (I.diag z hz) c d).H j x) ω i =
        z _ i • (T.slotChart FF hc hd).repH j x ω i := by
  filter_upwards [(T.zoom_act_diag I F hc hd z hz).repH j x] with ω e i
  rw [e, int_H]

lemma repH_act_e (j) (x) :
    ∀ᶠ ω in T.env, ∀ i,
      (T.slotChart FF hc hd).repH j (((T.fleetSpin I F).act I.e c d).H j x) ω i =
        if i = I.first _ then (T.slotChart FF hc hd).repH j x ω i else 0 := by
  let z n (i : I n) : ℤ := if i = I.first n then 1 else 0
  have hz : Batch.QEntries z := ⟨fun _ => 1, qp_one, .of_forall fun _ _ => by
    unfold z; split <;> simp⟩
  have eq : I.e = I.diag z hz := Subtype.ext (funext fun n => by rw [I.e_val]; rfl)
  rw [eq]
  filter_upwards [T.repH_act_diag I F hc hd _ hz j x] with ω e i
  rw [e]
  unfold z
  split <;> simp

lemma pickLane_zero_iff (N : ∀ n, I n → Type) [∀ n i, AddCommGroup (N n i)]
    [∀ n i, Module (E n).R (N n i)] (j) (x) :
    T.pickLane N j x = 0 ↔ ∀ᶠ ω in T.env, T.rep x ω (j _) = 0 := by
  constructor
  · intro h
    filter_upwards [T.rep_pickLane N j x, T.rep_zero (X := fun n => N n (j n))] with ω e e0
    rw [← e, h, e0]
  · intro h
    apply T.ext
    filter_upwards [T.rep_pickLane N j x, T.rep_zero (X := fun n => N n (j n)), h] with ω e e0 h
    rw [e, e0, h]

lemma pickLane_H_zero (j) (x) :
    T.pickLane _ I.first ((T.slotChart FF hc hd).H j x) = 0 ↔
      ((T.fleetSpin I F).act I.e c d).H j x = 0 := by
  rw [pickLane_zero_iff, ← map_eq_zero_iff _ ((T.slotChart FF hc hd).H j).injective, lanes_zero_iff]
  refine eventually_congr ?_
  filter_upwards [T.repH_act_e I F hc hd j x] with ω a
  simp only [Bridge.repH] at a
  constructor
  · intro e i
    rw [a]
    split
    · subst i; exact e
    · rfl
  · intro h
    simpa only [a, ↓reduceIte] using h (I.first _)

end Point.Transfer

end OAI.NumberTheory.Langlands.BlochKato.TP
