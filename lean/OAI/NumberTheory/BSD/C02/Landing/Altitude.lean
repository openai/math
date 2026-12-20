module

public import OAI.NumberTheory.BSD.C02.Landing.Manifest
public import OAI.NumberTheory.BSD.C02.Sync.Result

/-!
# Landing at measured places

Here we apply the limit plates of a `Result` to realize the manifest and
graph laws at the measured places. For the climate we do need the plates
to represent every local point, to deduce the spectator control test;
for the dioramas we need them to realize arbitrary suitably bounded
sample rows; for quotes we have `realizes`.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02

open HeckeWeil AR G Filter Sync
open scoped BigOperators

variable {B : Bench} {M : Mesh B.wt} {T : Frame} [Copies T]
variable {D : Persona M T} {E : Result D} {v : B.V} {V : View M v M.scale}
variable {Y : Web T} [Lat Y] [Blocks Y]

namespace Sync.Plate
variable (p : Plate D V Y)
variable {A A' : T} {f g : V.Row D A} {x y : Y A}

private theorem eq (hx : p.Lim f x) (hy : p.Lim g y)
    (h : ∀ i j, f i j = g i j) : x = y :=
  p.eq_of_eq hx hy (.of_forall h)

private theorem le (hx : p.Lim f x) (hy : p.Lim g y)
    (h : ∀ i j, f i j ≤ g i j) : x ≤ y :=
  p.le_of_le hx hy (.of_forall h)

private theorem dist_sq_eq (hx : p.Lim f x) (hy : p.Lim g y) {a : ℝ}
    (h : ∀ i j, dist (f i j) (g i j) ^ 2 = V.unit i ^ 2 * a) :
    dist x y ^ 2 = a := by
  refine tendsto_nhds_unique (p.dist_sq hx hy) (tendsto_const_nhds.congr ?_)
  intro i
  simp [div_pow,h,(V.pos i).ne']

private theorem size_sq_bound (hx : p.Lim f x) {a : ℝ}
    (h : ∀ i j, size (f i j)^2 ≤ V.unit i ^ 2 * a) :
    size x ^ 2 ≤ a := by
  refine le_of_tendsto (p.size_sq hx) (.of_forall fun i =>
    Finset.expect_le Finset.univ_nonempty fun j _ => ?_)
  rw [div_pow, div_le_iff₀' (pow_pos (V.pos i) 2)]
  exact h i j

private theorem lift_size (f : V.Row D A) {a : ℝ}
    (h : ∀ i j, size (f i j)^2 = V.unit i ^ 2 * a) : ∃ x, p.Lim f x := by
  apply p.lift
  exact ⟨a,.of_forall fun i => le_of_eq (by simp [div_pow,h,(V.pos i).ne'])⟩

private theorem center (hx : p.Lim f x) (h : ∀ i j, Center (f i j)) :
    Center x := by
  unfold Center at *
  refine tendsto_nhds_unique (p.size_sq (p.ten hx hx)) (((p.size_sq hx).const_mul 2).congr ?_)
  intro i
  simp only [div_pow, h, mul_div_assoc, Finset.mul_expect]

private theorem cmp (hx : p.Lim f x) (hy : p.Lim g y)
    {f' g' : V.Row D A'} {x' y' : Y A'} (hx' : p.Lim f' x') (hy' : p.Lim g' y')
    {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i j, dist (f i j) (g i j) ≤ a * dist (f' i j) (g' i j)) :
    dist x y ≤ a * dist x' y' := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine le_of_tendsto_of_tendsto' (p.dist_sq hx hy) ((p.dist_sq hx' hy').const_mul _)
    fun i => ?_
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun j _ => ?_
  rw [← mul_pow, ← mul_div_assoc]
  exact pow_le_pow_left₀ (div_nonneg dist_nonneg (V.pos i).le)
    (div_le_div_of_nonneg_right (h i j) (V.pos i).le) _

private theorem emits {s : Ent.Scale} {r : Recode (Ent.frame s) T} {A J : Ent.Reg s}
    {f : V.Row D (r A)} {g : V.Row D (r J)} {x : Y (r A)} {y : Y (r J)}
    {val : Ent.Value A J} (hx : p.Lim f x) (hy : p.Lim g y)
    (h : ∀ i j, RawEmit r (f i j) val (g i j)) : RawEmit r x val y :=
  p.eq (p.act _ (p.act _ (p.ten hx hy))) (p.act _ (p.ten hx hy)) h

private theorem pair (hx : p.Lim f x) (hy : p.Lim g y) :
    p.Lim (fun i j => f i j ⊕ᵍ g i j) (x ⊕ᵍ y) := by
  refine p.congr (p.stack .two (f := Bool.rec f g) ?_) (.of_forall fun i j => ?_)
  · rintro (_|_)
    · exact hx
    · exact hy
  unfold pairStack
  congr 1
  funext k; cases k <;> rfl

private theorem shear_pair (hx : p.Lim f x) (hy : p.Lim g y) :
    p.Lim (fun i j => shear (f i j) (g i j)) (shear x y) :=
  p.mix _ _ (p.pair hx hy)

open Landing

private theorem shape (hx : p.Lim f x) {s a : ℝ}
    (h : ∀ i j, Single.Shape (V.unit i * s) a (f i j)) :
    Single.Shape s a x := by
  refine ⟨p.le (p.zero _) hx (fun i j => (h i j).1),
    p.le hx (p.anchor _ _) (fun i j => (h i j).2.1),
    p.len_eq hx (.of_forall fun i j => ?_),
    p.dist_sq_eq (p.zero _) hx (fun i j => ?_)⟩
  · rw [(h i j).2.2.1, mul_left_comm, mul_div_cancel_left₀ _ (V.pos i).ne']
  · rw [(h i j).2.2.2, mul_pow, mul_left_comm]

private theorem arc (hx : p.Lim f x) {s a b : ℝ}
    (h : ∀ i j, 2 * len (f i j) - V.unit i * s ∈
      Set.Icc (V.unit i * s * a - V.unit i * b) (V.unit i * s * a)) :
    2 * len x - s ∈ Set.Icc (s * a - 1 * b) (s * a) := by
  rw [one_mul]
  refine isClosed_Icc.mem_of_tendsto (((p.tendsto_len hx).const_mul 2).sub_const s)
    (.of_forall fun i => ?_)
  rw [Finset.mul_expect]
  rw [Set.mem_Icc, le_sub_iff_add_le, sub_le_iff_le_add]
  constructor
  · refine Finset.le_expect Finset.univ_nonempty fun j _ => ?_
    rw [← mul_div_assoc, le_div_iff₀' (V.pos i), mul_add, mul_sub, ← mul_assoc,
      ← le_sub_iff_add_le]
    exact (h i j).1
  · refine Finset.expect_le Finset.univ_nonempty fun j _ => ?_
    rw [← mul_div_assoc, div_le_iff₀' (V.pos i), mul_add, ← mul_assoc,
      ← sub_le_iff_le_add]
    exact (h i j).2

end Sync.Plate

namespace Landing

variable (E)

/-- Specialization at place v and duration t. -/
@[expose] public def see (v : B.V) {A : T} (x : D.Family A) (t : ℝ) : E.Y v A :=
  E.beam.R v (dil t (E.name x))

public theorem lim_see (v : B.V) {A : T} {x : D.Family A} {b : ℝ} (hx : D.Quote x b)
    (t : ℝ) :
    (E.plate v).Lim ((E.view v).along x t) (see E v x t) := by
  rw [see, ← E.dir_apply]
  exact E.realizes v hx t

namespace Manifest

variable (v)
variable {d : B.F.Pl → Diorama B.size.ent} {goals : Set (Set (Request d))}
variable (a : Manifest D goals)

public theorem local_temps :
    IsTemps (r := a.r) (fun A => see E v (a.anc A)) (Set.Ici 0) := by
  let p := E.plate v
  have ha A t := lim_see E v (a.ticket A) t
  have l i j := a.lineage ((E.view v).obs i j)
  refine {
    zero A := p.eq (ha ..) (p.zero _) (fun i j => (l i j).zero A)
    center A _ ht := p.center (ha ..) (fun i j => (l i j).center A ht)
    speed A _ _ ht hu := ?_
    act g _ ht := p.eq (p.act _ (ha ..)) (ha ..) (fun i j => (l i j).act g ht)
    ten A J {_} ht := p.eq (p.act _ (p.ten (ha ..) (ha ..))) (ha ..)
      (fun i j => (l i j).ten A J ht)
    control f _ _ _ hu hut := p.eq (p.act _ (p.act _ (p.ten (ha ..) (ha ..))))
      (p.act _ (p.ten (ha ..) (ha ..))) (fun i j => (l i j).ctrl f hu hut)
    ea x f g _ ht := ?_
  }
  · rw [← Real.sqrt_sq dist_nonneg, p.dist_sq_eq (ha ..) (ha ..)
      (fun i j => (l i j).speed A ht hu), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  · obtain ⟨z,hz⟩ := p.repr x
    exact p.cmp (p.act _ (p.ten hz (ha ..))) (p.act _ (p.act _ (p.ten hz (ha ..))))
      (p.act _ (p.ten hz (ha ..))) (p.act _ (p.act _ (p.ten hz (ha ..))))
      (by norm_num) (fun i j => (l i j).ea (z i j) f g ht)

private theorem sample_size (ω : M.Ω) (i) (x : (d ω.2.1).Pt i) :
    size (a.picture ω i x) ^ 2 =
      M.scale ω.1 ^ 2 * (d ω.2.1).sq x ((d ω.2.1).anc i 0) := by
  rw [← (a.accurate ω).dist_sq, (a.accurate ω).anchor i le_rfl, (a.lineage ω).zero]
  rfl

public def exhibit : Single.Picture a.r (E.Y v) (d v) :=
  fun k x => (E.plate v).limit (fun i j => a.picture ((E.view v).obs i j) k x)

private theorem lim_exhibit (k) (x : (d v).Pt k) :
    (E.plate v).Lim (fun i j => a.picture ((E.view v).obs i j) k x) (a.exhibit E v k x) :=
  (E.plate v).lim_limit
    ((E.plate v).lift_size _ (a := (d v).sq x ((d v).anc k 0))
      (fun i j => a.sample_size ((E.view v).obs i j) k x))

public theorem accurate_exhibit :
    Single.Accurate 1 (fun A => see E v (a.anc A)) (a.exhibit E v) := by
  let p := E.plate v
  have hp := a.lim_exhibit E v
  have g i j := a.accurate ((E.view v).obs i j)
  exact {
    center k x := p.center (hp ..) (fun i j => (g i j).center k x)
    dist_sq x y := by
      rw [one_pow, one_mul]
      exact p.dist_sq_eq (hp ..) (hp ..) (fun i j => (g i j).dist_sq x y)
    anchor k _ ht := p.eq (hp ..) (lim_see E v (a.ticket _) _)
      (fun i j => (g i j).anchor k ht)
    shear h := p.emits (hp ..) (hp ..) (fun i j => (g i j).shear h)
  }

public theorem solves_exhibit (g : goals) :
    ∃ q ∈ g.val, ∃ x : D.Family (a.r q.lab), D.Quote x q.price ∧
      ∀ v : B.V, Single.Answer 1 q v (a.exhibit E v) (see E v x) := by
  obtain ⟨q,hq,x,hx,e⟩ := a.solves g
  refine ⟨q,hq,x,hx,fun v => ?_⟩
  let p := E.plate v
  have h i j := e ((E.view v).obs i j)
  have seen := lim_see E v hx
  exact {
    center ht := p.center (seen _) (fun i j => (h i j).center ht)
    size_sq ht := by
      rw [one_pow, one_mul]
      exact p.size_sq_bound (seen _) (fun i j => (h i j).size_sq ht)
    lower ht := p.emits (seen _) (p.zero _) (fun i j => (h i j).lower ht)
    emits ht k y f hy := p.emits (seen _) (a.lim_exhibit E v k y)
      (fun i j => (h i j).emits ht k y f hy)
  }

end Manifest

namespace Fleet
open Graphs

variable (v)
variable {d : Dial B} (a : Fleet D d)

public theorem local_formation {t : ℝ} (ht : 0 ≤ t) :
    Single.Formation d v a.r 1 t
      (fun m => see E v (a.graph m) t) (fun m n => see E v (a.fork m n) t) := by
  let p := E.plate v
  have h i j := a.formation ((E.view v).obs i j) (mul_nonneg ((E.view v).pos i).le ht)
  have g {j} (m : Sq B.F j) := lim_see E v (a.graph_quote m.growth.choose_spec) t
  have k {j} (m n : Sq B.F j) := lim_see E v (a.fork_any m n).choose_spec t
  have z := p.zero
  have b A := p.anchor A t
  have hd A := p.shear_pair (b A) (z A)
  exact {
    graph m := p.shape (g _) (fun i j => (h i j).graph m)
    target m := p.eq (p.sup (g _) (p.pair (z _) (b _))) (b _)
      (fun i j => (h i j).target m)
    source m := p.arc (p.sup (g _) (p.pair (b _) (z _))) (fun i j => (h i j).source m)
    cylinder hc := p.eq (g _) (p.act _ (p.ten (g _) (z _)))
      (fun i j => (h i j).cylinder hc)
    swap hs := p.eq (g _) (p.act _ (hd _)) (fun i j => (h i j).swap hs)
    depth hu hm he := p.eq (g _) (p.pair (b _) (z _))
      (fun i j => (h i j).depth hu hm (congrArg (_ * ·) (he.trans (one_mul _))))
    fork m n := p.shape (k ..) (fun i j => (h i j).fork m n)
    thin m n := p.le (k ..) (p.pair (g _) (g _)) (fun i j => (h i j).thin m n)
    diag m n := p.le (p.act _ (k ..)) (p.pair (hd _) (b _)) (fun i j => (h i j).diag m n)
    mul hm := p.le (p.act _ (k ..)) (p.pair (b _) (g _)) (fun i j => (h i j).mul hm)
    add ha := p.le (p.mix _ _ (k ..)) (p.pair (b _) (g _)) (fun i j => (h i j).add ha)
  }

end Fleet
end Landing

/-! ## Separation

Bounds on a finite join of quoted paths. The small-duration requirement
of `Separates` is automatically met since sample durations are multiplied
by the vanishing scale.
-/

open BSD.Sep

namespace Landing

/-- Separation-piece bounds scaled by duration t. -/
@[expose] public def Pieces {s : Schedule} (e : s.Leg) (t : ℝ) {A : T}
    (x : Y (T.copy e.D.slots ▣ A)) : Prop :=
  anchor (-s.K * t) ≤ x ∧ x ≤ anchor (s.K * t) ∧
    1 / s.K * t ≤ (Gate.swap e.D).mDisp x ∧
    ∀ i, (e.req.gate i).mDisp x ≤ s.K * (e.req.ε + (e.req.gate i).err) * t

end Landing

namespace Sync.Plate
open Landing

variable (p : Plate D V Y) {A : T}

private theorem sup' (J : Slot) {f : J → V.Row D A} {x}
    (h : ∀ k, p.Lim (f k) (x k)) {S : Finset J} (hS : S.Nonempty) :
    p.Lim (fun i j => S.sup' hS (fun k => f k i j)) (S.sup' hS x) := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton => simpa using h _
  | cons k S _ hS ih =>
    simp only [Finset.sup'_cons hS]
    exact p.sup (h k) ih

private theorem reps {L : Slot} {f : V.Row D (T.copy L.slots ▣ A)} {x}
    (hx : p.Lim f x) (g : Gate L) :
    p.Lim (fun i j => g.mReps (f i j)) (g.mReps x) :=
  p.act _ (p.stack _ (fun _ => hx))

private theorem pieces {s : Schedule} {e : s.Leg}
    {f : V.Row D (T.copy e.D.slots ▣ A)} {x} {t : ℝ} (hx : p.Lim f x)
    (h : ∀ᶠ i in V.uf, ∀ j, Pieces e (V.unit i * t) (f i j)) :
    Pieces e t x := by
  refine ⟨p.le_of_le (p.anchor _ _) hx ?_, p.le_of_le hx (p.anchor _ _) ?_,
    p.le_dist (p.reps hx _) (p.mix _ _ (p.reps hx _)) ?_,
    fun k => p.dist_le (p.reps hx _) (p.mix _ _ (p.reps hx _)) ?_⟩
  · exact h.mono fun i hi j => by rw [mul_left_comm]; exact (hi j).1
  · exact h.mono fun i hi j => by rw [mul_left_comm]; exact (hi j).2.1
  · exact h.mono fun i hi j => by rw [le_div_iff₀' (V.pos i), mul_left_comm]; exact (hi j).2.2.1
  · exact h.mono fun i hi j => by rw [div_le_iff₀' (V.pos i), mul_left_comm]; exact (hi j).2.2.2 k

end Sync.Plate

namespace Landing

public theorem local_pieces (E : Result D) {s : Schedule} (h : D.Separates s) (e : s.Leg) :
    ∃ (A : T) (J : Slot) (x : J → D.Family (T.copy e.D.slots ▣ A)),
      (∀ j, D.Quote (x j) 0) ∧
      ∀ v (t : ℝ), 0 < t →
        Pieces e t (Finset.univ.sup' Finset.univ_nonempty (fun j => see E v (x j) t)) := by
  obtain ⟨A,J,x,qx,hx⟩ := h e
  refine ⟨A,J,x,qx,fun v t ht => ?_⟩
  let p := E.plate v
  apply p.pieces (p.sup' J (fun j => lim_see E v (qx j) _) _)
  have hu := (E.view v).small.mul_const t
  rw [zero_mul] at hu
  filter_upwards [hu.eventually_le_const zero_lt_one] with i hi j
  exact hx _ _ (mul_pos ((E.view v).pos i) ht) hi

end Landing
end OAI.NumberTheory.BSD.C02
