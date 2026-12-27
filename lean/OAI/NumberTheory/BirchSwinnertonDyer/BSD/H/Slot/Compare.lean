module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Back
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Cheap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Codim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Chart

/-!
# Comparing simplex levels locally

As in H's local comparison: for each rectangular generator at the higher
threshold, prove that its raw test follows from tests at the lower threshold.
For translation use a single crossing, for change of label use the entrywise
contact estimates on an expansion in the new basis. This applies even to a
group of rows not used at all at the lower threshold: one needs the extra
divisibility for the full drop in age.

Here we always use strict levels and take advantage of slack already
present on each generating rectangle.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory OrderDual
open scoped Classical

namespace BSD.H.Slot
open SharedCat P2 P2.Count P2.Primary Model

variable {σ : Scale} {F : Level} {A : Plan σ F} {t : Tariff}
  {ι : Type} {c : Coords σ} {l : Loom ι c}

open Filter Real

namespace Comparison

/-- A finite net approximating from above. -/
lemma mesh {η : ℝ} (hη : 0 < η) :
    ∃ S : Finset ℝ, (∀ y ∈ S, 0 ≤ y ∧ y ≤ 1) ∧
      ∀ x : ℝ, 0 ≤ x → ∃ y ∈ S, (y = 1 ∨ x ≤ y) ∧ y - η ≤ x := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  refine ⟨(Finset.range (N+1)).image (fun n : ℕ => min 1 (n * η)), ?_, ?_⟩
  · intro y hy
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨by positivity, min_le_left ..⟩
  intro x hx
  have mem (n : ℕ) (hn : n ≤ N) :=
    Finset.mem_image_of_mem (fun n : ℕ => min 1 (n * η)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  obtain hlo | hlo := le_total 1 x
  · refine ⟨_, mem N le_rfl, Or.inl (min_eq_left ((div_lt_iff₀ hη).mp hN).le), ?_⟩
    exact (sub_le_self _ hη.le).trans ((min_le_left ..).trans hlo)
  let n := ⌈x / η⌉₊
  refine ⟨_, mem n (Nat.ceil_le.mpr
    ((div_le_div_of_nonneg_right hlo hη.le).trans hN.le)),
    Or.inr (le_min hlo ((div_le_iff₀ hη).mp (Nat.le_ceil _))), ?_⟩
  rw [sub_le_iff_le_add]
  refine (min_le_right ..).trans ?_
  rw [← le_div_iff₀ hη, add_div, div_self hη.ne']
  exact (Nat.ceil_lt_add_one (by positivity)).le

/-- Choose a mesh covering all rows, with exact lower bound on index
using the successor of the zero-based index. -/
lemma row_mesh (σ : Scale) (r : Reel) (ha : 0 < r.a) {η : ℝ} (hη : 0 < η) :
    ∃ S : Finset ℝ, S.Nonempty ∧ (∀ y ∈ S, 0 ≤ y ∧ y ≤ 1) ∧
      ∀ n (z : r.A n), ∃ y ∈ S, r.Pick σ y z ∧
        (σ.k n : ℝ) * (r.a * (y - η)) ≤ (r.num z : ℝ) + 1 := by
  obtain ⟨S, hS, h⟩ := mesh hη
  obtain ⟨x, hx, _⟩ := h 0 le_rfl
  refine ⟨S, ⟨x, hx⟩, hS, ?_⟩
  intro n z
  have hp := mul_pos (show (0:ℝ) < σ.k n from Nat.cast_pos.mpr (σ.k_pos n)) ha
  obtain ⟨y, hy, hpick, hlo⟩ := h (((r.num z : ℝ)+1) / (σ.k n * r.a)) (by positivity)
  refine ⟨y, hy, ?_, ?_⟩
  · refine hpick.imp Eq.ge (fun hhi => Nat.le_floor ?_)
    push_cast
    rw [← mul_assoc]
    exact (div_le_iff₀' hp).mp hhi
  · rw [← mul_assoc]
    exact (le_div_iff₀' hp).mp hlo

lemma picked {r : Reel} {n : ℕ} {z : r.A n} {y : ℝ} (ha : 0 < r.a)
    (h : r.Pick σ y z) (hy : 0 ≤ y) (hlt : y < 1) :
    (r.num z : ℝ) + 1 ≤ (σ.k n : ℝ) * (r.a * y) := by
  rw [← Nat.cast_add_one]
  exact (Nat.cast_le.mpr (h.resolve_left hlt.not_ge)).trans (Nat.floor_le (by positivity))

/-- Thickness used at the lower threshold. `d` is the threshold difference,
`2*δ` part of our slack, `y` the depth on the changed axis for the
higher threshold, `z` that used at the lower threshold. -/
def depth (u H d δ k y z : ℝ) :=
  max 0 (u + H * (d + 2 * δ - k * (z-y)))

lemma depth_lt {u H d δ k y z : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hk : 0 < k)
    (hH : 0 < H) (hlt : depth u H d δ k y z < u) :
    y < z := by
  by_contra! h
  have le : k*(z-y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le (by linarith)
  have : u ≤ depth u H d δ k y z :=
    le_max_of_le_right (le_add_of_nonneg_right (mul_nonneg hH.le (by linarith)))
  exact hlt.not_ge this

/-- Contact estimate supplies the required divisibility when the available
thickness at the lower threshold is insufficient to simply restrict. -/
lemma contact_bound {u H d δ k y z η P a j N r s x A D ε : ℝ}
    (hk : 0 < k) (hH : 0 < H) (hp : 0 < P)
    (hj : 1 ≤ j) (ha : k * H ≤ a) (hn : 0 ≤ N)
    (hη : k * η ≤ δ) (hlt : depth u H d δ k y z < u)
    (hA : A = a / k * (j * P))
    (hD : D / exp x = A * d)
    (hε : ε = A * δ / 2)
    (hr : r + 1 ≤ N * (a*y)) (hs : N * (a*(z-η)) ≤ s + 1) :
    exp (N * ε) * exp (-j * P * (s-r)) ≤
      exp (-N * (D / exp x + (u - depth u H d δ k y z) * P + ε)) := by
  let b := k*(z-y-η) - (d+δ)
  have hb : -(d + 2*δ - k*(z-y)) ≤ b := by unfold b; linarith only [hη]
  have hdiff : u - depth u H d δ k y z ≤ H * b := calc
    _ ≤ H * -(d + 2*δ - k*(z-y)) := by
      rw [sub_le_iff_le_add', mul_neg, ← sub_eq_add_neg, le_sub_iff_add_le]
      exact le_max_right ..
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hH.le
  have hb' : 0 < b :=
    pos_of_mul_pos_right ((sub_pos.mpr hlt).trans_le hdiff) hH.le
  have hj' : 0 < j := zero_lt_one.trans_le hj
  have hA' : H * P ≤ A :=
    hA.symm ▸ mul_le_mul ((le_div_iff₀' hk).mpr ha)
      (le_mul_of_one_le_left hp.le hj) hp.le
      (div_nonneg ((mul_pos hk hH).le.trans ha) hk.le)
  rw [← exp_add, exp_le_exp, hD, hε]
  suffices N * ((u - depth u H d δ k y z) * P + A*(d+δ)) ≤ j*P*(s-r)
    by linarith only [this]
  have hpay : (u - depth u H d δ k y z) * P ≤ A*b :=
    (mul_le_mul_of_nonneg_right hdiff hp.le).trans <| by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hA' hb'.le
  calc
    _ ≤ N * (A*b + A*(d+δ)) := by gcongr
    _ = N * (A * (k*(z-y-η))) := by rw [← mul_add, show b + _ = _ from sub_add_cancel ..]
    _ = j * P * (N * a * (z-y-η)) := by rw [hA]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hr, hs]) (mul_pos hj' hp).le

variable [Fintype ι]
variable {E : Level} {w : FPlace E} {k d D : ℝ} {j : ℕ}

lemma blocks (hl : ReadyLoom l F w.p) (g : E.G) (B : FreqBox)
    (x x' : l.Labels) (i : ι) (eq : ∀ i', i' ≠ i → x i' = x' i')
    (hk : 0 < k) (ha : k * B.h ≤ (l.reel i).a) (hj : 0 < j)
    (hc : (l.reel i).Contact σ (g • w) j (x i) (x' i))
    (hd : 0 < d) (hD : D = exp B.x * ((l.reel i).a / k) * (j * logPeriod w.p) * d)
    (V V' u : ℝ) (y : ι → ℝ) (hy : Cube y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : Finset ℝ, (∀ z ∈ T, 0 ≤ z ∧ z ≤ 1) ∧
      Derive F (.single E w g) D B
        (fun z : T => page V' (l.basis x') (l.pick (Function.update y i z))
          (depth u B.h d δ k (y i) z))
        (page V (l.basis x) (l.pick y) u) := by
  have hp := (hl.good i).pos
  obtain ⟨T, ne, hT, cover⟩ := row_mesh σ (l.reel i) hp (div_pos hδ hk)
  let ε := ((l.reel i).a / k * (j * logPeriod w.p)) * δ / 2
  have hε : 0 < ε := by have := logPeriod_pos w.p; unfold ε; positivity
  have : Nonempty T := ne.to_subtype
  refine ⟨T, hT, page_derive hε ?_⟩
  filter_upwards [hl.change_ok x x', hl.change_solo x x' i eq, hc ε hε]
    with n ⟨hm, hz⟩ solo hc
  refine ⟨_, hm, hz, fun row hrow r hne => ?_⟩
  have he : ∀ i', i' ≠ i → l.e n r i' = l.e n row i' := by
    by_contra hh
    exact hne ((solo row r).trans (_root_.ite_eq_right hh))
  obtain ⟨z, hzt, hpick, hnum⟩ := cover n (l.e n r i)
  refine ⟨⟨z, hzt⟩, fun i' => ?_, fun v hv hlt => ?_⟩
  · obtain rfl | ho := eq_or_ne i' i
    · rwa [Function.update_self]
    · rw [Function.update_of_ne ho, he _ ho]
      exact hrow _
  have hyi := (depth_lt hd hδ hk B.pos hlt).trans_le (hT z hzt).2
  rw [solo, _root_.ite_eq_left he]
  refine (hc v hv _ _).trans ?_
  rw [FPlace.p_smul]
  exact contact_bound hk B.pos (logPeriod_pos w.p) (by exact_mod_cast hj)
    ha (by positivity) (mul_div_cancel₀ δ hk.ne').le hlt rfl
    (by rw [hD, div_eq_iff (exp_pos B.x).ne']; ring)
    rfl (picked hp (hrow i) (hy.1 i) hyi) hnum

omit [Fintype ι] in
lemma cube_update (y : ι → ℝ) (hy : Cube y) (i : ι) (z : ℝ) (hz : 0 ≤ z ∧ z ≤ 1) :
    Cube (Function.update y i z) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · rcases eq_or_ne j i with rfl|hne
    · rw [Function.update_self]; exact hz.1
    · rw [Function.update_of_ne hne]; exact hy.1 _
  · rcases eq_or_ne j i with rfl|hne
    · rw [Function.update_self]; exact hz.2
    · rw [Function.update_of_ne hne]; exact hy.2 _

lemma new_value (f f' : l.Pattern F) (hB : f'.B = f.B) (hk : f'.k = f.k)
    (y : ι → ℝ) (u : ℝ) (i : ι) (z : ℝ) {δ : ℝ}
    (pos : 0 < depth u f.B.h d δ (f.k i) (y i) z) :
    f'.value (depth u f.B.h d δ (f.k i) (y i) z) (Function.update y i z)
      = f.value u y - d - 2 * δ := by
  have e :
      ∑ a, f.k a * Function.update y i z a - ∑ a, f.k a * y a
      = f.k i * (z - y i) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [Function.update_self, mul_sub]
    · intro a _ hne
      rw [Function.update_of_ne hne, sub_self]
  rw [Blob.value, Blob.value, hB, hk, depth,
    max_eq_right (((lt_max_iff.mp pos).resolve_left (lt_irrefl _)).le),
    add_div, mul_div_cancel_left₀ _ f.B.pos.ne']
  linarith only [e]

end Comparison

variable [Fintype ι]
variable {E : Level} {w : FPlace E}
variable {W V D r s : ℝ} {f f' : l.Pattern F}

namespace Fleet
open Comparison

variable (S : Fleet A t) (v : FPlace F)

lemma raw_positive (hd : 0 ≤ D) (hl : l.Good F) (ha : f.OK W) (hr : 0 ≤ r)
    (hv : W ≤ V) {b : Shade F} {x : l.Labels} (hs : Solid f b x)
    (allow : Allowed σ F (V-W) (l.basis x))
    {y : ι → ℝ} {h : ℝ} (hy : Cube y) (hh : 0 ≤ h) (val : 0 < h → r < f.value h y) :
    S.raw v D W f.B b (page V (l.basis x) (l.pick y) h) ≤
      A.reduce v D ((S.score W f).strict r) := by
  obtain hz|hp := hh.eq_or_lt
  · rw [S.raw_zero v _ (show (page ..).h = 0 from hz.symm)]
    exact bot_le
  exact S.raw_step_le v hd hl ha hr hv hs allow ⟨h, y, hp, hy, val hp⟩

variable {he : E ≤ F}
  (hd : 0 ≤ D)
  (hit : Level.below he (.finite v) = .finite w)
  (hl : ReadyLoom l F w.p)
  (hf' : f'.OK W)
  (keq : f'.k = f.k)
  (hr : 0 ≤ r) (hrs : r < s)
include hd hit hl hf' keq hr hrs

lemma raw_change (hv : W ≤ V)
    {g : F.G} {x x' : l.Labels}
    (hs : Solid f' (chip he g) x')
    (allow : Allowed σ F (V-W) (l.basis x))
    (i : ι) {j : ℕ} (hj : 0 < j) (hk : 0 < f.k i) (ha : f.k i * f.B.h ≤ (l.reel i).a)
    (eq : ∀ i', i' ≠ i → x i' = x' i')
    (hc : (l.reel i).Contact σ (Level.restr he g • w) j (x i) (x' i))
    (hB : f'.B = f.B)
    (hD : D = exp f.B.x * ((l.reel i).a / f.k i) * (j * logPeriod w.p) * (s-r))
    (q : Step f s) :
    S.raw v D W f.B (chip he g) (page V (l.basis x) (l.pick q.y) q.u) ≤
      A.reduce v D ((S.score W f').strict r) := by
  obtain ⟨δ, hδ, hlt⟩ := exists_between (half_pos (sub_pos.mpr q.lt))
  obtain ⟨V', hv', allow'⟩ := (hl.good.moderate x').up W
  obtain ⟨T, hT, der⟩ := blocks hl _ f.B x x' i eq hk ha hj hc (sub_pos.mpr hrs)
    hD V V' q.u q.y q.cube hδ
  have hw := f'.B.μ_pos.le.trans hf'.usable
  refine (S.raw_le (a := .single E w (Level.restr he g)) v hd hw he ⟨he, hit⟩ _ _
    (fun _ => page_ok hv' allow' _ (le_max_left ..)) (page_ok hv allow _ q.pos.le) der).trans
    (iSup_le fun z => ?_)
  have value : ∀ z : ℝ, 0 < depth q.u f.B.h (s-r) δ (f.k i) (q.y i) z →
      r < f'.value (depth q.u f.B.h (s-r) δ (f.k i) (q.y i) z) (Function.update q.y i z) := by
    intro z hp
    rw [new_value f f' hB keq _ _ _ _ hp]
    linarith only [hlt]
  exact (congrArg (fun B => S.raw v D W B (chip he g) _) hB).ge.trans <|
    S.raw_positive v hd hl.good hf' hr hv' hs allow'
      (cube_update _ q.cube _ z (hT z z.prop)) (le_max_left ..) (value z)

lemma raw_translate (hu : E.Unram w.p) (hv : W ≤ V)
    {g : F.G} (hg : g ∈ f.tint) (allow : Allowed σ F (V-W) (l.basis (f.labels g)))
    (hB : f'.B = f.B.trans (logPeriod w.p))
    (agree : ∀ g', Level.restr he g' = Level.restr he g * w.frobOver ℚ → l.Match f f' g g')
    (hD : D = exp f.B.x * f.B.h * logPeriod w.p * (s-r))
    (q : Step f s) :
    S.raw v D W f.B (chip he g) (page V (l.basis (f.labels g)) (l.pick q.y) q.u) ≤
      A.reduce v D ((S.score W f').strict r) := by
  let a := Route.single E w (Level.restr he g)
  have ok : a.tint.Good F := he
  let b := Shade.ofTint (a.turn 1) (a.turn_allowed ok 1)
  have match' : ∀ g' ∈ b.colors, l.Match f f' g g' := by
    intro g' hg'
    rw [Shade.colors_ofTint] at hg'
    simp only [a, Route.turn, zpow_one, Tint.mem_fiber_single he] at hg'
    exact agree _ hg'
  have hs : Solid f' b (f.labels g) :=
    ⟨fun _ hx => (match' _ hx).1.mp hg, fun _ hx => ((match' _ hx).2 hg).symm⟩
  let u := q.u + f.B.h * (s-r)
  have gt : q.u < u := lt_add_of_pos_right _ (mul_pos f.B.pos (sub_pos.mpr hrs))
  have up := q.pos.trans gt
  have val : r < f'.value u q.y := by
    have := q.lt
    unfold Blob.value at *
    rw [hB, FreqBox.trans_h, keq]
    unfold u
    rw [add_div, mul_div_cancel_left₀ _ f.B.pos.ne']
    linarith only [this]
  refine le_trans ?_ (S.raw_positive v hd hl.good hf' hr hv hs allow q.cube up.le (fun _ => val))
  rw [S.raw_page _ _ _ q.pos, S.raw_page _ _ _ up]
  have cross : S.eval v D c V (f'.B.resize u up) b ≤ S.eval v D c V q.B (chip he g) := by
    refine S.cross v hd a ok ⟨he, hit⟩ hu c
      (f'.B.μ_pos.le.trans (hf'.usable.trans hv)) 1 _ _ ?_ gt ?_
    · rw [Int.cast_one, one_mul, FreqBox.resize_band, hB]; rfl
    · have e : exp f.B.x ≤ exp f'.B.x :=
        exp_le_exp.mpr (by rw [hB, FreqBox.trans_x]; exact le_add_of_nonneg_right (logPeriod_pos _).le)
      change D ≤ min (exp f.B.x) (exp f'.B.x) * logPeriod w.p * (u-q.u)
      rw [min_eq_left e, hD]
      unfold u
      exact le_of_eq (by ring)
  exact Subobject.pull_mono _ cross

/-- Comparison at active width. -/
theorem compare (hu : E.Unram v.p) (hf : f.OK W) (act : f.B.Active v.p W)
    (res : l.Resolved he f) (res' : l.Resolved he f')
    {α : ℝ} (jump : l.Jump he w f f' α) (hD : D = α * (s-r)) :
    A.reduce v D ((S.score W f).strict s) ≤
      A.reduce v D ((S.score W f').strict r) := by
  refine S.strict_reduce_le v w hd hit hu hl hf res (hr.trans hrs.le) act ?_
  intro g hg q V hv allow
  cases jump with
  | translate box agree =>
    exact S.raw_translate v hd hit hl hf' keq hr hrs
      (by rw [part_prime hit]; exact hu) hv hg allow box (agree g) hD q
  | change i j hj hk ha box tint agree contact =>
    exact S.raw_change v hd hit hl hf' keq hr hrs hv (solid_chip res' (by rwa [tint])) allow i
      hj hk ha (fun i' ne => congrFun (agree i' ne) g) (contact g hg) box hD q

end Fleet
end BSD.H.Slot

/-!
# Slot comparison relays

To compare at narrow width, widen until active; compare strict levels there.
Loss on returning to narrow width is controlled simply by the **first**
box with the whole (all-color) tint. Indeed on its reduction the loss is
exactly the eval deficit, since eval passes through the widening with
equality, and that box alone has controlled height.

Gives `Panel.similar`'s requirement. Together with the cheap simplex
bound this supplies the thread.
-/


open CategoryTheory OrderDual
open scoped Classical

namespace BSD.H.Slot
open SharedCat P2 P2.Count P2.Primary Model

variable {σ : Scale} {F : Level} {A : Plan σ F} {t : Tariff}
  {ι : Type} {c : Coords σ} {l : Loom ι c}

open Real

variable {E : Level} {w : FPlace E} {he : E ≤ F} {α : ℝ}
  {f g : l.Pattern F}

lemma jump_info (hl : l.Good F) (hj : l.Jump he w f g α) :
    0 < α ∧ f.B.μ = g.B.μ ∧ f.tint.card = g.tint.card := by
  have hp := logPeriod_pos w.p
  cases hj with
  | translate box agree =>
    refine ⟨mul_pos (mul_pos (exp_pos _) f.B.pos) hp, by rw [box, FreqBox.trans_μ], ?_⟩
    obtain ⟨u, hu⟩ := Level.surjective_restr he (w.frobOver ℚ)
    have hm (x : F.G) : x ∈ f.tint ↔ x * u ∈ g.tint :=
      (agree x _ (by rw [map_mul, hu])).1
    exact Finset.card_equiv (Equiv.mulRight u) hm
  | change i j hj hk _ box tint _ _ =>
    exact ⟨mul_pos (mul_pos (exp_pos _) (div_pos (hl i).pos hk))
      (mul_pos (Nat.cast_pos.mpr hj) hp), by rw [box], by rw [tint]⟩

namespace Fleet
attribute [local instance] world_good

variable (S : Fleet A t) (hc : cap F c = 1)
  {v : FPlace F} {W V : ℝ}
private abbrev full : Shade F := .ofTint .all trivial

private def deficitRate (c : Coords σ) (W : ℝ) (B : FreqBox) (v : FPlace F) (D : ℝ) : ℝ :=
  (D * ((full (F := F)).units c * B.μ) - codim (S.eval v D c W B full)) / W

/-- This deficit equals normalized kernel length on reduction:
pull the active all-color box to narrow width. -/
private lemma carrier_loss {D : ℝ} (hd : 0 ≤ D)
    {B : FreqBox} (hb : B.μ ≤ W)
    (act : B.Active v.p V) (hv : W ≤ V) :
    D * size (S.base c V B full) -
      size (A.travel v D (widen F c W V) (A.reduce v D (S.base c V B full))) =
      W * S.deficitRate c W B v D := by
  have hw := B.μ_pos.trans_le hb
  have eq : A.travel v D (widen F c W V) (S.rawBase v D c V B full) =
      S.rawBase v D c W B full :=
    congrArg toDual (S.through_widen v hd c hw.le hv B full)
  rw [S.reduce_base v hd c act, eq, S.size_base _ (hb.trans hv), size_eq_codim, deficitRate,
    mul_div_cancel₀ _ hw.ne']
  rfl

include hc

variable [Fintype ι] (hl : l.Good F)
include hl

/-- Same size when the two shapes agree. -/
lemma same_size (hf : f.OK W) (hg : g.OK V)
    (b : f.B.μ = g.B.μ) (col : f.tint.card = g.tint.card) (k : f.k = g.k)
    {z : ℝ} (hz : 0 ≤ z) :
    size ((S.score W f).strict z) = size ((S.score V g).strict z) := by
  have hw := f.B.μ_pos.trans_le hf.usable
  have hv := g.B.μ_pos.trans_le hg.usable
  have cap' : 0 < cap F c := hc.symm ▸ zero_lt_one
  have gw := hl.weave_good S.world cap' hw
  have gv := hl.weave_good S.world cap' hv
  rw [score, score, gw.simplex_strict_size hf hz, gv.simplex_strict_size hg hz,
    gw.pad_size _ hf.usable, gv.pad_size _ hg.usable, S.tape_size hc hw.le,
    S.tape_size hc hv.le, div_self hw.ne', div_self hv.ne', Ink.frac, Ink.frac, b, col, k]

lemma over_widen (hv : W ≤ V) (hf : f.OK W) :
    A.Over (widen F c W V) (S.score W f) (S.score V f) := by
  have hf' : f.OK V := ⟨hf.usable.trans hv, hf.nn⟩
  exact ⟨S.exists_rate hl hf, S.exists_rate hl hf',
    fun _ hz => (S.strict_widen hl hf hz hv).le,
    fun _ => S.same_size hc hl hf hf' rfl rfl rfl⟩

private theorem similar
    {ep : Effects (A.Emit (wire F c W)) (FPlace F)} {j}
    (panel : A.Panel j ep)
    (hit : Level.below he (.finite v) = .finite w)
    (hu : E.Unram v.p)
    (hm : ∀ i, (l.reel i).Unimodular σ v.p)
    (hf : f.OK W) (hg : g.OK W) (hk : g.k = f.k)
    (rf : l.Resolved he f) (rg : l.Resolved he g)
    (jump : l.Jump he w f g α)
    {η : ℝ} (nn : 0 ≤ η) (hη : 4 * S.deficitRate c W f.B v α ≤ α * η ^ 2) :
    ep.similar (S.score W f) (S.score W g) v α η := by
  obtain ⟨hα, b, col⟩ := jump_info hl jump
  let V := max W (f.B.h * logPeriod v.p)
  have hv : W ≤ V := le_max_left ..
  have act : f.B.Active v.p V := le_max_right ..
  have hw := f.B.μ_pos.trans_le hf.usable
  have hf' : f.OK V := ⟨hf.usable.trans hv, hf.nn⟩
  have hg' : g.OK V := ⟨hg.usable.trans hv, hg.nn⟩
  have ready : ReadyLoom l F w.p := by rw [part_prime hit]; exact ⟨hl, hm⟩
  have relay : A.Relay v α η (widen F c W V) (S.score W f) (S.score W g)
      (S.score V f) (S.score V g) (S.base c V f.B full) := {
    left := S.over_widen hc hl hv hf
    right := S.over_widen hc hl hv hg
    pos := by rw [S.tape_size hc hw.le]; exact hw
    dur := hα
    nn := nn
    equal _ := S.same_size hc hl hf' hg' b col hk.symm
    compare _ _ hr hrs _ := S.compare v (mul_nonneg hα.le (sub_nonneg.mpr hrs.le)) hit ready
      hg' hk hr hrs hu hf' act rf rg jump rfl
    carrier := S.strict_le_base hf' le_rfl _ (by
      intro g _
      rw [Shade.colors_ofTint]
      simp)
    deficit := by
      rw [S.tape_size hc hw.le, mul_assoc W, S.carrier_loss hα.le hf.usable act hv,
        mul_left_comm]
      exact mul_le_mul_of_nonneg_left hη hw.le
  }
  exact panel.similar relay

theorem thread {ep : Effects (A.Emit (wire F c W)) (FPlace F)} {j}
    (panel : A.Panel j ep) (hw : 0 < W) :
    l.Thread t.r t.key S.world W ep (l.weave S.world W) where
  good := hl.weave_good S.world (by rw [hc]; positivity) hw
  col x _ _ := congrArg ofDual (hl.col S.world hw.le x _)
  single x _ _ p i _ _ hy' _ hv hs := hl.single S.world hw.le x _ p i hy' hv hs
  cheap ha _ ht hd _ hs := panel.cheap (S.rate hl ha (by
    unfold Sticker.price
    exact mul_nonneg (by positivity)
      (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => hgt_nonneg _)))
    (t.chips ht hd).some hs)
  kernel {B} h := ⟨{
    κ := S.deficitRate c W B
    nn v _ hd := by
      rw [deficitRate]
      refine div_nonneg (sub_nonneg.mpr ?_) hw.le
      exact (codim_anti (S.red_le v hd c hw.le B full)).trans_eq (by
        rw [A.codim_red v hd, S.codim_ker c B h])
    total T d hd := by
      simp only [deficitRate, ← mul_div_assoc, ← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ hw.le
      exact (S.deficit c B h full (Tariff.gens_spec _) T d hd).trans_eq (by
        rw [Tariff.price_ofTint, hc, one_mul])
    similar he _ _ hit hu hm _ _ hf hg hk rf rg _ jump box := by
      cases box
      exact S.similar hc hl panel hit hu hm hf hg hk rf rg jump
  }⟩

end Fleet
end BSD.H.Slot

end OAI.NumberTheory.BirchSwinnertonDyer
