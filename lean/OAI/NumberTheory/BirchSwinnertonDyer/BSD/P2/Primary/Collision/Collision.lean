module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Charge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.RoomRead
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.RoomMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Proof.Room


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical

namespace BSD.P2.Primary

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat SharedCat

namespace Collision

section

variable {B C I : Type} [Fintype B]

private def tab (l : C → B → Qbar) (m : B → C) : Matrix B B Qbar :=
  Matrix.of fun r b ↦ l (m b) r

private lemma recover {l : C → B → Qbar} (hl : Function.Injective l)
    {m m' : B → C} {v : B → Qbar} {b} (hv : v b ≠ 0)
    (hm : ∀ j, j ≠ b → m j = m' j)
    (he : (tab l m).mulVec v = (tab l m').mulVec v) :
    m = m' := by
  funext i
  by_cases h : i = b; swap
  · exact hm i h
  subst i
  apply hl
  funext r
  apply mul_right_cancel₀ hv
  rw [← sub_eq_zero]
  calc
    _ = ∑ i, (l (m i) r * v i - l (m' i) r * v i) := by
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
      intro j _ h
      rw [hm _ h, sub_self]
    _ = 0 := by rw [Finset.sum_sub_distrib, sub_eq_zero]; exact congrFun he r

private lemma counting [Finite C] [Nonempty C] [Finite I]
    {l : C → B → Qbar} (hl : Function.Injective l)
    (p : (B → C) → I) (v : I → B → Qbar) (hv : ∀ m, v (p m) ≠ 0)
    (z : (B → C) → B → Qbar) (hz : ∀ m, z m = (tab l m).mulVec (v (p m))) :
    Nat.card C ≤ Nat.card I * (Set.range z).ncard := by
  choose w hw using fun i : Set.range p ↦ show ∃ b, v i b ≠ 0 from by
    obtain ⟨_,m,rfl⟩ := i
    exact Function.ne_iff.mp (hv m)
  let b m := w (Set.rangeFactorization p m)
  apply le_of_mul_le_mul_left _ (show 0 < Nat.card (B → C) from Nat.card_pos)
  rw [← Nat.card_coe_set_eq, ← Nat.card_prod, ← Nat.card_prod, ← Nat.card_prod]
  refine Nat.card_le_card_of_injective (fun (m,c) ↦
    (Function.update m (b m) c, p m, Set.rangeFactorization z m)) ?_
  rintro ⟨m,c⟩ ⟨m',c'⟩ e
  obtain ⟨e,u⟩ := Prod.mk.inj e
  obtain ⟨ep,ez⟩ := Prod.mk.inj u
  have eb : b m = b m' := congrArg w (Subtype.ext ep)
  rw [← eb] at e
  congr
  · refine recover hl (hw (Set.rangeFactorization p m)) ?_ ?_
    · intro j hj
      change j ≠ b m at hj
      simpa [hj] using congrFun e j
    · have he : z m = z m' := congrArg Subtype.val ez
      rw [hz, hz, ← ep] at he
      exact he
  · simpa using congrFun e (b m)
end

variable {σ : Scale}

private structure Game (σ : Scale) where
  F : Level
  a : Coords σ
  s : ℝ
  h : ℝ
  U : Subobject (wire F a h)
  gap : 2 * len (wire F a s) + size U < len (wire F a (h-s))

namespace Game

variable (g : Game σ)

private abbrev C := wire g.F g.a (g.h-g.s)
private abbrev X := wire g.F g.a g.s
private abbrev M : Index := ⟨fun n ↦ g.a n → g.C.index n⟩
private abbrev I : Index := ⟨fun n ↦ g.M n × g.X.index n⟩
private abbrev liftAll (t : ℝ) : Lists (wire g.F g.a t) g.a :=
  roomLift g.a g.F (t • Pole.H)

private lemma bound (t : ℝ) : BB σ g.F (t • Pole.H) (g.liftAll t) :=
  roomDecode_bound (I := (wire g.F g.a t).index) (valH _) (fun _ ↦ id)

private abbrev roll (n) (m : g.M n) := tab (g.liftAll (g.h-g.s) n) m

private lemma allowed (m : ∀ n, g.M n) :
    Allowed σ g.F (g.h-g.s) (fun n ↦ g.roll n (m n)) := by
  constructor
  · have hr := Bound.reindex (J := fun n ↦ g.a n × g.a n) (g.bound (g.h-g.s))
      (fun n ij ↦ (m n ij.2,ij.1))
    exact hr
  refine .of_forall fun n i j ↦ ?_
  change IsIntegral ℤ (roomLift g.a g.F ((g.h-g.s) • Pole.H) n (m n j) i)
  rw [roomLift_uniform _ _ _ (by simp)]
  exact Proof.decode_integral _

private abbrev output : Lists g.I g.a :=
  fun n i ↦ (g.roll n i.1).mulVec (g.liftAll g.s n i.2)

private lemma box : BB σ g.F (g.h • Pole.H) g.output := by
  let J n := (g.I n × g.a n) × g.a n
  have hc := Bound.reindex (J := J) (g.bound (g.h-g.s))
    (fun _ z ↦ (z.1.1.1 z.2,z.1.2))
  have hx := Bound.reindex (J := J) (g.bound g.s)
    (fun _ z ↦ (z.1.1.2,z.2))
  have hy := (hc.mul hx).sum_inner g.a.slow
  rw [← add_smul, sub_add_cancel] at hy
  exact hy

private abbrev shadow (J : Index) (f : ∀ n, J n → g.I n) : Lists J g.a :=
  fun n j ↦ g.output n (f n j)

/-- Representatives in the quotient for the whole test of outputs
(at all matrix/input pairs), thus also for any specialization. -/
private def Reports (q : ∀ n, g.I n → g.U.quot n) : Prop :=
  ∀ (J : Index) (f : ∀ n, J n → g.I n),
    CountCat.app J g.U.proj
      (roomRead g.a g.F (g.h • Pole.H) J (g.shadow J f)) =
      Reduced.mk σ J _ (fun n j ↦ q n (f n j))

private lemma reports : ∃ q, g.Reports q := by
  obtain ⟨q,h⟩ := Reduced.mk_surj (CountCat.app g.I g.U.proj
    (roomRead g.a g.F (g.h • Pole.H) g.I g.output))
  refine ⟨q, fun J f ↦ ?_⟩
  rw [← Reduced.reindex_mk (I := g.I) f q, h, naturality, reindex_roomRead (valH _) g.box]

variable {q : ∀ n, g.I n → g.U.quot n}

private lemma cost_le (hq : g.Reports q) {J : Index} {f k : ∀ n, J n → g.I n}
    (h : ∀ᶠ n in σ.f, ∀ i, q n (f n i) = q n (k n i)) :
    cost σ (g.shadow J f - g.shadow J k) ≤ ENNReal.ofReal (size g.U) := by
  have hb (i) : BB σ g.F (g.h • Pole.H) (g.shadow J i) := g.box.reindex i
  rw [← charge_roomRead (valH _) ((hb f).sub (hb k))]
  apply In.charge_le
  rw [in_iff_proj, roomRead_sub (valH _) (hb f) (hb k), map_sub, hq, hq]
  rw [sub_eq_zero, Reduced.mk_eq_mk]
  refine (cost_congr ?_).trans (cost_zero σ)
  filter_upwards [h] with n hn
  funext i
  exact sub_eq_zero.mpr (hn i)

private lemma no_losses (hq : g.Reports q) {x y : ∀ n, g.M n → g.X n}
    (h : ∀ᶠ n in σ.f, ∀ m, q n (m,x n m) = q n (m,y n m) ∧ x n m ≠ y n m) : False := by
  let f (n) (m) : g.I n := (m,x n m)
  let k (n) (m) : g.I n := (m,y n m)
  let z := g.shadow g.M f - g.shadow g.M k
  have hz : cost σ z ≤ _ :=
    g.cost_le hq (f := f) (k := k) (h.mono fun _ hn m ↦ (hn m).1)
  have hc : ∀ᶠ n in σ.f, Nat.card (g.C n) ≤ Nat.card (g.X n) * Nat.card (g.X n) *
      (Set.range (z n)).ncard := by
    filter_upwards [h] with n hn
    rw [← Nat.card_prod]
    have hi (t) : Function.Injective (g.liftAll t n) := roomLift_injective ..
    refine counting (hi (g.h-g.s)) (fun m ↦ (x n m,y n m))
      (fun i ↦ g.liftAll g.s n i.1 - g.liftAll g.s n i.2) ?_ (z n) ?_
    · exact fun m ↦ sub_ne_zero.mpr ((hi _).ne (hn m).2)
    · intro m
      rw [Matrix.mulVec_sub]
      rfl
  have hr : g.C.weight ≤ g.X.weight + g.X.weight + ENNReal.ofReal (size g.U) :=
    (rate_mono hc).trans ((rate_mul_le ..).trans (add_le_add (rate_mul_le ..) hz))
  have hh := len_nonneg g.X
  have hh' := add_nonneg hh hh
  rw [weight_eq, weight_eq, ← ENNReal.ofReal_add hh hh,
    ← ENNReal.ofReal_add hh' (size_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg hh' (size_nonneg _)), ← two_mul] at hr
  exact g.gap.not_ge hr

private lemma win (hq : g.Reports q) :
    ∃ m : ∀ n, g.M n, ∀ᶠ n in σ.f, Function.Injective (fun i ↦ q n (m n,i)) := by
  let s := {n | ∃ m, Function.Injective (fun i ↦ q n (m,i))}
  rcases σ.u.mem_or_compl_mem s with h | h
  · have hem (n) : Nonempty (g.M n) := ⟨fun _ ↦ (0 : g.C n)⟩
    choose! m hm using fun n (hn : n ∈ s) ↦
      show ∃ m, Function.Injective (fun i ↦ q n (m,i)) from hn
    exact ⟨m, (show ∀ᶠ n in σ.f, n ∈ s from h).mono hm⟩
  · have h' (n) (hn : n ∉ s) : ∀ m, ∃ x y : g.X n, q n (m,x) = q n (m,y) ∧ x ≠ y := by
      simp [s, Function.Injective] at hn
      exact hn
    choose! x y hxy using h'
    exact (g.no_losses hq ((show ∀ᶠ n in σ.f, n ∉ s from h).mono hxy)).elim

private lemma dodge :
    ∃ N : Mat g.a g.a, Allowed σ g.F (g.h-g.s) N ∧
      size (imageSubobject (feed g.F g.s g.h N)) = len g.X ∧
      imageSubobject (feed g.F g.s g.h N) ⊓ g.U = ⊥ := by
  obtain ⟨q,hq⟩ := g.reports
  obtain ⟨m,hm⟩ := g.win hq
  let N := fun n ↦ g.roll n (m n)
  refine ⟨N,g.allowed m,?_⟩
  let V := imageSubobject (feed g.F g.s g.h N)
  have hb : BB σ g.F (g.s • Pole.H) (I := g.X.index) (g.liftAll g.s) := g.bound _
  have hx : In (roomRead _ _ _ g.X.index (g.shadow g.X.index (fun n i ↦ (m n,i)))) V := by
    apply in_image.mpr
    exact ⟨_, roomMap_read (valH _) (valH _) (g.allowed m).mb hb⟩
  have hh := (hx.app g.U.proj).charge_le
  rw [hq, Reduced.charge_mk] at hh
  have hlo : len g.X ≤ size (V.push g.U.proj) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (size_nonneg _), ← weight_eq]
    refine le_trans (rate_mono ?_) hh
    exact hm.mono fun _ h ↦ (Set.ncard_range_of_injective h).symm.le
  have hi : size V ≤ len g.X := by
    unfold V
    rw [← push_top]
    exact (size_push_le ..).trans (size_top _).le
  refine ⟨le_antisymm hi (hlo.trans (size_push_le ..)), size_eq_zero.mp ?_⟩
  have he := size_inf_add_size_push g.U.proj V
  rw [← pull_bot, pull_proj_bot] at he
  exact le_antisymm (by linarith only [he, hi, hlo]) (size_nonneg _)

end Game

/-- Collision estimate: from width s to width h try matrices with
columns drawn at width h-s. If column entropy exceeds two inputs
plus the size of U, obtain an image of full size disjoint from U. -/
public theorem evade {F : Level} {a : Coords σ} {s h : ℝ} {U : Subobject (wire F a h)}
    (gap : 2 * len (wire F a s) + size U < len (wire F a (h-s))) :
    ∃ N : Mat a a, Allowed σ F (h-s) N ∧
      size (imageSubobject (feed F s h N)) = len (wire F a s) ∧
      imageSubobject (feed F s h N) ⊓ U = ⊥ :=
  Game.dodge ⟨F,a,s,h,U,gap⟩

end BSD.P2.Primary.Collision

end OAI.NumberTheory.BirchSwinnertonDyer
