module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.PatchLimit
import OAI.Probability.Langlands.Cov.LDL

/-!
# Chart continuities needed for patching

Moves and isometry pass through patch limits; for the variable-position tests
the target covariance moves when perturbing the limiting position. Control
that perturbation using only *fixed* covariance comparisons under single patches.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open EN Probability.Langlands.Cov Filter _root_.MeasureTheory
open scoped Topology

variable {N H : Type} {L : UFrame N} {V : UFrame H} {good : N → UFrame H → Prop}
  {Y : Type} [TopologicalSpace Y] [LocallyCompactSpace Y]

variable {r : ℝ} {X : H → Geo finiteKit} {Ω : H → Type}
  {e : ∀ i, Eye (X i) (Ω i)} {w : ∀ i, Ω i}

section
variable {κ : Type} {E : κ → Type} {W : H → Type} [∀ i, CommRing (W i)] [∀ i, Finite (W i)]
  {c : Tapestry E W X}

lemma PatchLimit.weighsAt (h : PatchLimit L V good)
    (hp : ∀ᶠ d in L.f, ∀ U, good d U → WeighsAt U.f r c e w) :
    WeighsAt V.f r c e w := by
  intro m _ _ S P Q t x hx hf
  let a := √r * dist P Q
  refine h.squeeze hf (Ioi_mem_nhds hx) (fun y => dist (y*a) (x*a)) ?_ ?_
  · simpa only [dist_self, id_eq] using
      ((tendsto_id : Tendsto (fun y => y) (𝓝 x) (𝓝 x)) |>.mul_const a).dist (tendsto_const_nhds (x := x*a))
  filter_upwards [hp] with d hd
  intro U hu y hy hty
  exact ⟨_, (hd U hu S P Q hy hty).dist tendsto_const_nhds, .of_forall (fun _ => le_rfl)⟩

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {S : Stack E m} {T : Stack E n} {A B : ∀ i, Matrix n m (W i)}

lemma PatchLimit.binds (h : PatchLimit L V good)
    {pose : H → Y} {y} (hf : Tendsto pose V.f (𝓝 y))
    (M : Y → Matrix n m ℂ) (hm : Continuous M)
    (hp : ∀ᶠ d in L.f, ∀ U, good d U → Weighs U.f r c ∧
      ∀ x, Tendsto pose U.f (𝓝 x) → Binds U.f c S T A (M x)) :
    Binds V.f c S T A (M y) := by
  intro Q
  let p x := lower (M x) • Q
  have pc : Continuous p := by unfold p; fun_prop
  let err x := √r * dist (p x) (p y)
  have ec : Continuous err := by unfold err; fun_prop
  refine h.squeeze hf univ_mem err ?_ ?_
  · simpa only [err, Point.dist_self, mul_zero] using ec.tendsto y
  filter_upwards [hp] with d hd
  intro U hu x _ hx
  have hz := ((hd U hu).2 x hx Q).add ((hd U hu).1.metric (S.sum T) (p x) (p y))
  rw [zero_add] at hz
  refine ⟨_, hz, .of_forall (fun i => ?_)⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact dist_triangle _ _ _

/-- A pointwise Lipschitz estimate on solar graph rewards (engines with
pointwise solar realizations). -/
def GraphLip (W : Type) [CommRing W] [Finite W] {X : Geo finiteKit}
    {Ω : Type} (e : Eye X Ω) (r : ℝ) : Prop :=
  ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix n m W)
    {a : ℝ}, 0 < a →
      ∀ (x y : State X (Strip W (m ⊕ n))) (w : Ω),
        dist (e.J x (.single (graph A).mulVec a) w)
             (e.J y (.single (graph A).mulVec a) w) ≤
        dist x y * (a * √(r * Fintype.card n))

private def stepJ (c : Tapestry E W X)
    (e : ∀ i, Eye (X i) (Ω i)) (w : ∀ i, Ω i) (S : Stack E m) (T : Stack E n)
    (A : ∀ i, Matrix n m (W i)) (t : ℝ) (a : H → ℝ) (M : Matrix n m ℂ) (i : H) : ℝ :=
  let v : Tone (Strip (W i) (m ⊕ n)) := .single (graph (A i)).mulVec (a i)
  (e i).J (c i (S.sum T) (bridge M t)) v (w i) -
  (e i).J (c i (S.sum T) (bridge M 0)) v (w i)

lemma PatchLimit.rings (h : PatchLimit L V good)
    {pose : H → Y} {y} (hf : Tendsto pose V.f (𝓝 y))
    (M : Y → Matrix n m ℂ) (hm : Continuous M)
    {K : Set Y} (hy : K ∈ 𝓝 y)
    (hp : ∀ᶠ d in L.f, ∀ U, good d U →
      (∀ᶠ i in U.f, GraphLip (W i) (e i) r) ∧
      Weighs U.f r c ∧
      ∀ x ∈ K, Tendsto pose U.f (𝓝 x) → RingsAt U.f r c e w S T A (M x)) :
    RingsAt V.f r c e w S T A (M y) := by
  intro t ht a b hb ha
  let d := r * Fintype.card n
  let j := stepJ c e w S T A t a
  change Tendsto (j (M y)) V.f (𝓝 (t * b * d))
  let cost (x : Y) (s : ℝ) :=
    √r * dist (bridge (M y) s) (bridge (M x) s)
  let err (z : Y × ℝ) :=
    cost z.1 t * (z.2 * √d) + cost z.1 0 * (z.2 * √d) +
      dist (t * z.2 * d) (t * b * d)
  have ec : Continuous err := by unfold err cost bridge; fun_prop
  refine h.squeeze (hf.prodMk_nhds ha) (prod_mem_nhds hy (Ioi_mem_nhds hb)) err ?_ ?_
  · simpa only [err, cost, Point.dist_self, dist_self, mul_zero, zero_mul, add_zero]
      using ec.tendsto (y,b)
  filter_upwards [hp] with D hD
  rintro U hu ⟨x,z⟩ ⟨hx,hz : 0 < z⟩ hp
  obtain ⟨hl, hw, hm⟩ := hD U hu
  have ha' : Tendsto a U.f (𝓝 z) := (continuous_snd.tendsto _).comp hp
  have hx' : Tendsto pose U.f (𝓝 x) := (continuous_fst.tendsto _).comp hp
  have hc (s : ℝ) :=
    (hw.metric (S.sum T) (bridge (M y) s) (bridge (M x) s)).mul
      (ha'.mul_const (√d))
  have hj : Tendsto (j (M x)) U.f (𝓝 (t * z * d)) :=
    hm x hx hx' ht hz ha'
  refine ⟨_, ((hc t).add (hc 0)).add (hj.dist tendsto_const_nhds), ?_⟩
  filter_upwards [hl, ha'.eventually (lt_mem_nhds hz)] with i hl hai
  apply (dist_triangle _ (j (M x) i) _).trans
  refine add_le_add ?_ le_rfl
  exact (dist_sub_sub_le _ _ _ _).trans
    (add_le_add (hl (A i) hai _ _ _) (hl (A i) hai _ _ _))

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {D : Hub} {P : Pattern C D} {k : H → ℕ}
  {c c' : Loom P k X} {pos : ∀ i, TimeGroup (C.G (k i))}

lemma Shows.congr {K0} (h : Shows P V k r c e w K0 pos)
    (eq : ∀ᶠ i in V.f, c i = c' i) :
    Shows P V k r c' e w K0 pos :=
  fun _ hk hz hp => (h hk hz hp).imp fun h => RingsAt.congr h eq

/-! ## Tables via patch limits -/

local notation "Path" => TimeGroup C.base.G

lemma glow_cont (P : Pattern C D) (j) : Continuous (P.glow j) := by
  unfold Pattern.glow; fun_prop

lemma tintU_cont {d} (hv : P.Valid d) (a) :
    Continuous (P.τ a).U := by
  have := (hv.tint a).continuous
  unfold Reel.Tint.U Reel.Tint.rep; fun_prop

lemma opPin_cont {n} : Continuous (opPin (n := n) (R := ℂ)) := by
  apply continuous_matrix
  intro i j
  simp only [opPin_apply]
  split <;> fun_prop

lemma rowPin_cont {n} : Continuous (rowPin (n := n) (R := ℂ)) := by
  apply continuous_matrix
  intro i j
  simp only [rowPin, Matrix.of_apply]; fun_prop

lemma PatchLimit.shows (h : PatchLimit L V good) {d} (hv : P.Valid d)
    (hp : ∀ R : ℝ, ∀ᶠ d in L.f, ∀ U, good d U →
      (∀ᶠ i in U.f, GraphLip (D.W (k i)) (e i) r) ∧
      Weighs U.f r c ∧
      Shows P U k r c e w (Set.Icc (-R) R) pos) :
    Shows P V k r c e w Set.univ pos := by
  intro y _ hy hf
  obtain ⟨R,hR⟩ := exists_gt |y.1.toAdd|
  let K0 : Set Path := {x | x.1.toAdd ∈ Set.Icc (-R) R ∧ C.paint x.2 = 1}
  have hK : K0 ∈ 𝓝 y := by
    have cc : Continuous (fun x : Path => x.1.toAdd) := by fun_prop
    have cq : Continuous (fun x : Path => C.paint x.2) := by fun_prop
    exact inter_mem (cc.tendsto y (Icc_mem_nhds (abs_lt.mp hR).1 (abs_lt.mp hR).2))
      (cq.tendsto y ((isOpen_discrete {x | x = 1}).mem_nhds hy))
  constructor
  · intro a j
    refine h.rings hf
      (fun z => P.glow j z • (1 : Matrix (Sq (P.n a)) (Sq (P.n a)) ℂ))
      ((glow_cont P j).smul continuous_const) hK ?_
    filter_upwards [hp R] with d hd
    intro U hu
    exact ⟨(hd U hu).1,(hd U hu).2.1,
      fun x hx hz => ((hd U hu).2.2 hx.1 hx.2 hz).scalar a j⟩
  · intro a j
    refine h.rings hf (fun z => P.glow j z • opPin ((P.τ a).U z))
      ((glow_cont P j).smul (opPin_cont.comp (tintU_cont hv a))) hK ?_
    filter_upwards [hp R] with d hd
    intro U hu
    exact ⟨(hd U hu).1,(hd U hu).2.1,
      fun x hx hz => ((hd U hu).2.2 hx.1 hx.2 hz).op a j⟩
  · intro a j
    refine h.rings hf (fun z => P.glow j z • rowPin ((P.τ a).U z⁻¹))
      ((glow_cont P j).smul (rowPin_cont.comp ((tintU_cont hv a).comp continuous_inv)))
      hK ?_
    filter_upwards [hp R] with d hd
    intro U hu
    exact ⟨(hd U hu).1,(hd U hu).2.1,
      fun x hx hz => ((hd U hu).2.2 hx.1 hx.2 hz).row a j⟩

lemma Shows.mono {K0 K1} (hk : K1 ⊆ K0) (h : Shows P V k r c e w K0 pos) :
    Shows P V k r c e w K1 pos :=
  fun _ hk1 => h (hk hk1)

abbrev Tied (U : UFrame H) (pick : Crayon D k) (c : Loom P k X) :=
  BaseTable P k U.f pick (fun S T => Binds U.f c S T)

variable {pick pick' : Crayon D k}

lemma Tied.congr {U : UFrame H} (h : Tied U pick c)
    (eq : ∀ᶠ i in U.f, c i = c' i) (cp : ∀ᶠ i in U.f, pick i = pick' i) :
    Tied U pick' c' := by
  constructor
  · intro a l t lt b
    exact (h.fixed a lt b).congr eq (.of_forall fun _ => rfl)
  · intro a l t lt b u z hz
    exact (h.clear a lt b hz).congr eq (by filter_upwards [cp] with i hi using by rw [hi])
  · intro a
    exact (h.column a).congr eq (.of_forall fun _ => rfl)

lemma PatchLimit.tied (h : PatchLimit L V good)
    (hp : ∀ᶠ d in L.f, ∀ U, good d U → Weighs U.f r c ∧ Tied U pick c) :
    Tied V pick c := by
  constructor
  · intro a l t lt b Q
    exact h.tendsto (hp.mono fun _ hn U hu => (hn U hu).2.fixed a lt b Q)
  · intro a l t lt b u z hz
    refine h.binds (r := r) hz
      (fun x => (D.active b * x) • (1 : Matrix (a.shape P.n) (a.shape P.n) ℂ)) (by fun_prop) ?_
    filter_upwards [hp] with d hd
    intro U hu
    exact ⟨(hd U hu).1, fun _ hx => (hd U hu).2.clear a lt b hx⟩
  · intro a Q
    exact h.tendsto (hp.mono fun _ hn U hu => (hn U hu).2.column a Q)

end OAI.NumberTheory.Langlands.BlochKato.Cal
