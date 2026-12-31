module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Outer.Truck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Budding
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.TipScale

/-!
# Pocket families

Inner-disk germs in the variable units b as in `Hear`. The spatial
sections are buds (positive germs), allowing also tensor weights.
We need regularity in time, synchronization, joint lifting, and
preservation of comoving arcs.

We first work in these coordinates alone. Here in particular is the
action of the indicial solver, applied to each spatial section separately.

Then we give a dictionary with local lab fields. In the region strictly
inside a variable scale b, we use lab fields with the matched-profile
control on every slightly smaller disc. This is equivalent to working in
pocket variables. We establish transfer in both directions, including
metric and density weights.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Outer

set_option autoImplicit false

noncomputable section

open ZoomCalc AxK
open scoped Matrix

section

open Wave Wave.Lab Echo Hear Tip Ext

variable [Request] [Design] [Block] [Loom]

variable {X RX : Type} [Reps X RX]

section
variable (S : Scope X)

abbrev base := S.F.dom ×ˢ (Set.univ : Set K)

/-- The arcs we control, either comoving or just within a time disc. -/
inductive Trip : (K → X × K) → Prop
  | time {a} (ha : a ∈ S.F.dom) {t} {f : K → K} (arc : Arc f)
      (mem : Set.MapsTo f delta (timeDisc (S.F.plan a) t)) :
      Trip (fun z => (a,f z))
  | ride {μ f} (path : S.F.paths μ f) (t : K) :
      Trip (fun z => (μ z,f z t))

inductive Repeat : X × K → X × K → Prop
  | period {a} (ha : a ∈ S.F.dom) (t) {n} (hn : IntK n) :
      Repeat (a,t+K.pi*n) (a,t)
  | sync {a b r} (same : S.sync a b r) (t : K) :
      Repeat (a,t) (b,t)

def Budget (k : ℤ) (v : ℝ) (f : X → Ch) : Prop :=
  ∀ ⦃a⦄, a ∈ S.F.dom → ∀ t, BudPrice k v (f a t)

def Coincide (f g : X → Ch) : Prop :=
  ∀ ⦃a⦄, a ∈ S.F.dom → ∀ t, Set.EqOn (f a t) (g a t) budSet

/-- Regular family (ignoring symmetry and parity). -/
structure Stock (k : ℤ) (v : ℝ) (f : X → Ch) : Prop where
  bud {a} : a ∈ S.F.dom → ∀ t, Bud (S.F.plan a).p k (f a t)
  pay : Budget S k v f
  joint : LiftsOn (fun p => f p.1.1 p.1.2 p.2) (base S ×ˢ budSet)
  arc {μ} : Trip S μ → ∀ {y}, y ∈ budSet → Arc (fun z => f (μ z).1 (μ z).2 y)
  agree {a b} : Repeat S a b → Set.EqOn (f a.1 a.2) (f b.1 b.2) budSet

structure Pocket (k : ℤ) (v : ℝ) (f : X → Ch) : Prop extends Stock S k v f where
  symm {a} : a ∈ S.F.dom → ∀ t {y}, y ∈ budSet → (f a t y).IsSymm
  even {a} : a ∈ S.F.dom → ∀ t {y}, y ∈ budSet → EvenAt (f a t) y

end

variable {S : Scope X} {j v w : ℝ} {k : ℤ} {f g : X → Ch}

lemma Budget.mono (p : Budget S k v f) (e : w ≤ v) : Budget S k w f :=
  fun _ h t => (p h t).mono e

lemma Budget.congr (p : Budget S k v f) (h : Coincide S f g) : Budget S k v g :=
  fun _ a t => (p a t).congr (h a t)

lemma Trip.dom {μ} (p : Trip S μ) (s : S.Valid j) {z} (hz : z ∈ delta) : (μ z).1 ∈ S.F.dom := by
  cases p with
  | time h => exact h
  | ride h => exact s.family.mapsTo h hz

lemma Repeat.dom {a b} (p : Repeat S a b) (s : S.Valid j) :
    a.1 ∈ S.F.dom ∧ b.1 ∈ S.F.dom := by
  cases p with
  | period h => exact ⟨h,h⟩
  | sync h => exact ⟨(s.sync h).left,(s.sync h).right⟩

lemma Pocket.ten (p : Pocket S k v f) {a} (ha : a ∈ S.F.dom) (t) :
    BudTen (S.F.plan a).p k (f a t) :=
  ⟨p.bud ha t, fun _ => p.symm ha t, fun _ => p.even ha t⟩

lemma Stock.pack (p : Stock S k v f)
    (h : ∀ ⦃a⦄, a ∈ S.F.dom → ∀ t, BudTen (S.F.plan a).p k (f a t)) :
    Pocket S k v f :=
  ⟨p, fun ha t _ => (h ha t).symm _, fun ha t _ => (h ha t).even _⟩

section
variable [GermTheory]

lemma Stock.congr {k} {f g : X → Ch} (p : Stock S k v f) (s : S.Valid j)
    (e : Coincide S f g) : Stock S k v g := by
  refine ⟨fun h t => (p.bud h t).congr (s.family.plan _ h).pos.le (e h t),
    p.pay.congr e, p.joint.congr (fun _ k => e k.1.1 _ k.2),
    fun q _ k => (p.arc q k).congr (fun _ l => e (q.dom s l) _ k), ?_⟩
  intro _ _ q _ k
  rw [← e (q.dom s).1 _ k, ← e (q.dom s).2 _ k]
  exact p.agree q k

namespace Pocket

lemma zero : Pocket S k v 0 :=
  Stock.pack ⟨fun _ _ => .zero, fun _ _ _ => .zero, .const _, fun _ _ _ => .const _,
    fun _ _ _ => rfl⟩ (fun _ _ _ => .zero)

lemma add (p : Pocket S k v f) (q : Pocket S k v g) : Pocket S k v (f + g) :=
  Stock.pack
    ⟨fun h t => (p.bud h t).add (q.bud h t),
      fun _ h t => (p.pay h t).add (q.pay h t), p.joint.add q.joint,
      fun h _ l => (p.arc h l).add (q.arc h l),
      fun h _ l => congrArg₂ (·+·) (p.agree h l) (q.agree h l)⟩
    (fun _ h t => (p.ten h t).add (q.ten h t))

lemma sub (p : Pocket S k v f) (q : Pocket S k v g) : Pocket S k v (f - g) :=
  Stock.pack
    ⟨fun h t => (p.bud h t).sub (q.bud h t),
      fun _ h t => (p.pay h t).sub (q.pay h t), p.joint.sub q.joint,
      fun h _ l => (p.arc h l).sub (q.arc h l),
      fun h _ l => congrArg₂ (·-·) (p.agree h l) (q.agree h l)⟩
    (fun _ h t => (p.ten h t).sub (q.ten h t))

omit [GermTheory] in
lemma reprice (p : Pocket S k v f) (e : Budget S k w f) : Pocket S k w f :=
  { p with pay := e }

omit [GermTheory] in
lemma mono (p : Pocket S k v f) (e : w ≤ v) : Pocket S k w f :=
  p.reprice (p.pay.mono e)

lemma congr (p : Pocket S k v f) (s : S.Valid j) (e : Coincide S f g) :
    Pocket S k v g := by
  have h {a} (l : a ∈ S.F.dom) t :=
    (p.ten l t).congr (s.family.plan a l).pos.le (e l t)
  exact Stock.pack (p.toStock.congr s e) (fun _ => h)

end Pocket

/-! ### Completeness -/

open Filter

/-- Pointwise limit. -/
def close (u : ℕ → Ch) : Ch :=
  fun t y => Classical.epsilon (LimZ atTop (fun n => u n t y))

omit [GermTheory] [Loom] in
private lemma finish (d : ℝ) (c : K) (hc : c ≠ 0) (u : ℕ → KMat 4 4)
    (h : ∀ n : ℕ, Price (d + n) (c • (u (n+1) - u n))) :
    let b := Classical.epsilon (LimZ atTop u)
    LimZ atTop u b ∧ ∀ n : ℕ, Price (d + n) (c • (b - u n)) := by
  have g (n i : ℕ) (hi : n ≤ i) : Price (d + n) (c • u i - c • u n) := by
    induction i,hi using Nat.le_induction with
    | base => rw [sub_self]; exact .zero
    | succ i hi ih =>
      simpa only [smul_sub, sub_add_sub_cancel] using
        ((h i).mono (by gcongr : d + n ≤ _)).add ih
  have z : PriceCauchy (fun i => c • u i) := by
    intro p
    obtain ⟨n,hn⟩ := exists_nat_gt (p-d)
    refine ⟨n, fun i hi j hj => ?_⟩
    simpa using ((g n i hi).sub (g n j hj)).mono (by linarith : p ≤ d+n)
  obtain ⟨x,hx⟩ := z.complete
  intro b
  have e : LimZ atTop u b := Classical.epsilon_spec (p := LimZ atTop u)
    ⟨_, (hx.limZ.const_smul c⁻¹).congr (.of_forall fun _ => inv_smul_smul₀ hc _)⟩
  refine ⟨e, fun n => ?_⟩
  rw [smul_sub]
  exact (e.const_smul c).sub_price ((eventually_ge_atTop n).mono (g n))

omit [GermTheory] in
lemma radius_lifts [EarTheory] (S : Scope X) (l : ℤ) :
    LiftsOn (fun p => srad p.2 ^ l) (base S ×ˢ budSet) :=
  (Note.rad le_rfl l).lifts.comp LiftsOn.id.snd (fun _ h => h.2.1)

lemma Pocket.complete [ArcTheory] [EarTheory] (s : S.Valid j)
    {u : ℕ → X → Ch} (p : ∀ n : ℕ, Pocket S k v (u n))
    (d : ℝ) (h : ∀ n : ℕ, Budget S k (d + n) (u (n+1) - u n)) :
    let b := fun a => close (fun n => u n a)
    Pocket S k v b ∧ ∀ n : ℕ, Budget S k (d + n) (b - u n) := by
  intro b
  have e a (ha : a ∈ S.F.dom) t y (k' : y ∈ budSet) :=
    finish d _ (zpow_ne_zero (-k) k'.1.ne') (fun n => u n a t y)
      (fun n => h n ha t y k')
  have i (n : ℕ) : Budget S k (d+n) (b-u n) :=
    fun _ ha t y k' => (e _ ha t y k').2 n
  have ap q : ∃ n, Budget S k q (b-u n) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (q-d)
    exact ⟨n, (i n).mono (by linarith)⟩
  have l {a} (ha : a ∈ S.F.dom) t {y} (hy : y ∈ budSet) :
      LimZ atTop (fun n => u n a t y) (b a t y) := (e _ ha t y hy).1
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, i⟩
  · intro a ha t
    refine Bud.of_approx (s.family.plan a ha).pos.le fun q => ?_
    obtain ⟨n,g⟩ := ap q
    exact ⟨_, (p n).bud ha t, g ha t⟩
  · intro a ha t y hy
    exact ((l ha t hy).const_smul _).price (.of_forall fun n => (p n).pay ha t y hy)
  · have r : LiftsOn (fun p => srad p.2 ^ (-k) • b p.1.1 p.1.2 p.2) (base S ×ˢ budSet) := by
      refine .limit fun q => ?_
      obtain ⟨n,g⟩ := ap q
      refine ⟨_, (radius_lifts S (-k)).smul (p n).joint, fun z k' => ?_⟩
      have w := (g k'.1.1 z.1.2 z.2 k'.2).neg
      simpa [smul_sub] using w
    refine ((radius_lifts S k).smul r).congr fun _ h' => ?_
    beta_reduce
    rw [zpow_neg, smul_inv_smul₀ (zpow_ne_zero _ h'.2.1.ne')]
  · intro μ h' y hy
    exact arc_of_limZ (.of_forall fun n => (p n).arc h' hy)
      (fun _ hz => l (h'.dom s hz) _ hy)
  · intro _ _ h' y hy
    exact ((l (h'.dom s).1 _ hy).congr (.of_forall fun n => (p n).agree h' hy)).uniq
      (l (h'.dom s).2 _ hy)
  · intro a ha t y hy
    refine (((l ha t hy).linear (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap).congr
      (.of_forall fun n => (p n).symm ha t hy)).uniq (l ha t hy)
  · intro a ha t y hy
    let L : KMat 4 4 →ₗ[K] KMat 4 4 := {
      toFun := fun m => parityM * m * parityM
      map_add' := by simp [mul_add, add_mul]
      map_smul' := by simp }
    exact ((l ha t (budSet.parity_mem hy)).congr (.of_forall fun n => (p n).even ha t hy)).uniq
      ((l ha t hy).linear L)

/-! ### Operators -/

lemma Stock.common (p : Stock S k v f) (s : S.Valid j) {a} (ha : a ∈ S.F.dom) (t) :
    Bud 1.1 k (f a t) :=
  (p.bud ha t).mono (s.family.plan _ ha).tier.2 le_rfl

lemma Pocket.cured (p : Pocket S (-2) v f) (s : S.Valid j) :
    Pocket S 0 v (fun a t => remedy (f a t)) := by
  have r {a} (ha : a ∈ S.F.dom) := remedies (s.family.plan a ha).pos.le
  have g {a} (ha : a ∈ S.F.dom) t := (r ha).good (p.ten ha t)
  have u {a} (ha : a ∈ S.F.dom) t : BudTen 1.1 (-2) (f a t) :=
    { p.ten ha t with toBud := p.toStock.common s ha t }
  have R := remedies (by norm_num : (0 : ℝ) ≤ 1.1)
  refine Stock.pack ⟨fun ha t => (g ha t).toBud,
    fun _ ha t => (r ha).price (p.ten ha t) (p.pay ha t), ?_, ?_, ?_⟩ (fun _ => g)
  · exact R.lifts (U := base S) (f := fun a : X × K => f a.1 a.2)
      (fun _ h => u h.1 _) (fun _ h => p.pay h.1 _) p.joint
  · intro μ h y hy
    exact R.arc (f := fun z => f (μ z).1 (μ z).2)
      (fun _ hz => u (h.dom s hz) _) (fun _ hz => p.pay (h.dom s hz) _)
      (fun _ hy => p.arc h hy) y hy
  · intro a b h y hy
    rw [R.congr (u (h.dom s).1 _) (p.agree h)]

section
variable [ArcTheory] [Neck.FamilyTheory] [AFTheory] [AxK.Theory]

lemma Stock.diff (p : Stock S k v f) (s : S.Valid j) (i) :
    Stock S (k-1) (v-1.1) (fun a t => Cal.D i (f a t)) := by
  have pos : (0 : ℝ) ≤ 1.1 := by norm_num
  refine ⟨fun ha t => (p.bud ha t).D (s.family.plan _ ha).pos.le i,
    fun _ ha t => (p.common s ha t).price_D pos (p.pay ha t) i, ?_, ?_, ?_⟩
  · exact Indicial.lifts_discD budSet_subset (budSet.disc_subset pos)
      (U := base S) (f := fun a : X × K => f a.1 a.2)
      (fun _ h y hy => ⟨(p.common s h.1 _).hol y hy, (p.common s h.1 _).holAt y hy⟩) p.joint i
  · intro μ h y hy
    let F z := f (μ z).1 (μ z).2
    let e : KV 4 := Pi.single i 1
    let c := srad y * mon 1.1
    have n : c ≠ 0 := mul_ne_zero hy.1.ne' (ExactPrice.mon _).ne_zero
    have mem u (hu : u ∈ delta) : y + u • c • e ∈ discAF 1.1 y := by
      rw [show c = _ from rfl, mul_smul, smul_comm u]
      apply Reed.mem_press _ hy.1.ne'
      simpa using High.smul_price hu ((Price.mon 1.1).smul (Reed.price_basis i))
    have B z (hz : z ∈ delta) : Bud _ k (F z) := p.common s (h.dom s hz) _
    have r : Arc (fun z => difZ (F z) y (c • e)) :=
      arc_difZ
        (fun z hz => ((B z hz).hol y hy).arc
          ((Arc.const _).add (Arc.id.smul (.const _))) (fun _ => mem _))
        (fun u hu => p.arc h (budSet.disc_subset pos _ hy (mem _ hu)))
    refine ((Arc.const c⁻¹).smul r).congr fun z hz => ?_
    beta_reduce
    rw [((B z hz).holAt y hy).difZ_dir_smul, inv_smul_smul₀ n]
    rfl
  · intro a b h y hy
    apply difZ_congr
    filter_upwards [discAF_mem y 1.1] using
      fun _ hu => p.agree h (budSet.disc_subset pos y hy hu)

lemma Pocket.chopped [Cal.ZoomTheory] (p : Pocket S 0 v f) (s : S.Valid j) :
    Pocket S (-2) (v - 2.2) (fun a t => chop level (f a t)) := by
  let H a t y i j := Cal.D i (Cal.D j (f a t)) y
  let L := Indicial.chopMap
  have e {a} (ha : a ∈ S.F.dom) t {y} (hy : y ∈ budSet) :
      chop level (f a t) y = L (H a t y) :=
    Indicial.chop_map ((p.bud ha t).holAt y hy)
  have d i j := (p.toStock.diff s j).diff s i
  have g {a} (ha : a ∈ S.F.dom) t := (p.ten ha t).chopped (s.family.plan a ha).pos.le
  refine Stock.pack ⟨fun ha t => (g ha t).toBud, ?_, ?_, ?_, ?_⟩ (fun _ => g)
  · intro a ha t y hy
    beta_reduce
    rw [e ha t hy, ← map_smul, show v - 2.2 = v - 1.1 - 1.1 by ring]
    exact Indicial.chopMap_price (fun i j => (d i j).pay ha t y hy)
  · have r : LiftsOn (fun p => H p.1.1 p.1.2 p.2) (base S ×ˢ budSet) :=
      .pi fun i => .pi fun j => (d i j).joint
    exact (r.linear L).congr (fun _ h => (e h.1.1 _ h.2).symm)
  · intro μ h y hy
    have r : Arc (fun z => H (μ z).1 (μ z).2 y) :=
      fun i j => (d i j).arc h hy
    exact (r.linear L).congr (fun _ hz => (e (h.dom s hz) _ hy).symm)
  · intro _ _ h y hy
    rw [e (h.dom s).1 _ hy, e (h.dom s).2 _ hy]
    exact congrArg L (funext fun i => funext fun j => (d i j).agree h hy)

end

/-! ### Changing weights and domains -/

variable [EarTheory]

lemma Stock.of_scale (s : S.Valid j) {d : ℝ} (d0 : 0 < d)
    (h : ∀ ε, 0 < ε → ε < d → Stock S 0 v (fun a t y => f a t (mon ε • y))) :
    Stock S 0 v f := by
  let I := {r : ℚ // (r:ℝ) ∈ Set.Ioo 0 d}
  let M : I → K := fun r => mon (r.1 : ℝ)
  have c (r : I) : 0 < M r := mon_pos _
  have g (r : I) := h _ r.2.1 r.2.2
  have cover y (hy : y ∈ budSet) : ∃ r : I, High (r.1 : ℝ) (srad y) := by
    obtain ⟨q,hq,p⟩ := hy.2
    obtain ⟨r,l,u⟩ := exists_rat_btwn (lt_min d0 hq)
    exact ⟨⟨r,l,lt_of_lt_of_le u (min_le_left ..)⟩, q, lt_of_lt_of_le u (min_le_right ..), p⟩
  have mem (r : I) {y} (hy : y ∈ budSet) (hr : High (r.1 : ℝ) (srad y)) :
      (M r)⁻¹ • y ∈ budSet := by
    have j : High 0 ((M r)⁻¹ * srad y) := by
      rw [mul_comm, ← div_eq_mul_inv]
      simpa only [sub_self] using hr.div (ExactPrice.mon (r.1 : ℝ)).low
    exact ⟨scale_mem (inv_pos.mpr (c r)) hy.1, by rwa [srad_scale (inv_pos.mpr (c r)).le]⟩
  have via {y} (hy : y ∈ budSet) :
      ∃ r z, z ∈ budSet ∧ y = M r • z := by
    obtain ⟨r,h⟩ := cover _ hy
    exact ⟨r, _, mem r hy h, (smul_inv_smul₀ (c r).ne' y).symm⟩
  have pay : Budget S 0 v f := by
    intro a ha t y hy
    obtain ⟨r,z,hz,rfl⟩ := via hy
    simpa [M] using (g r).pay ha t z hz
  refine ⟨?_, pay, ?_, ?_, ?_⟩
  · intro a ha t
    have hp := (s.family.plan a ha).pos.le
    refine Bud.of_scale hp (pay ha t) fun ε he => ?_
    obtain ⟨b,l,u⟩ := exists_between (lt_min d0 he)
    obtain ⟨u,v⟩ := lt_min_iff.mp u
    have w := ((h b l u).bud ha t).scale hp (mon_pos (ε-b)) ((Price.mon _).mono (by linarith))
    simpa only [smul_smul, ← mon_add, add_sub_cancel] using w
  · have : Nonempty I := by obtain ⟨r,l,u⟩ := exists_rat_btwn d0; exact ⟨⟨r,l,u⟩⟩
    have l := radius_lifts S 1
    simp only [zpow_one] at l
    refine LiftsOn.glue (fun (r : I) p => High (r.1 : ℝ) (srad p.2)) (fun _ => .highK l _)
      (fun _ h => cover _ h.2) fun r => ?_
    refine ((g r).joint.comp
      (LiftsOn.id.fst.pair ((LiftsOn.const (M r)⁻¹).smul LiftsOn.id.snd))
      (fun _ h => ⟨h.1.1, mem r h.1.2 h.2⟩)).congr fun p _ => ?_
    change f _ _ (M r • _) = _
    rw [smul_inv_smul₀ (c r).ne']
  · intro _ m y hy
    obtain ⟨r,z,hz,rfl⟩ := via hy
    exact (g r).arc m hz
  · intro _ _ m y hy
    obtain ⟨r,z,hz,rfl⟩ := via hy
    exact (g r).agree m hz

lemma Stock.costume (p : Stock S 0 v f) (s : S.Valid j) (k : ℤ) :
    Stock S k v (fun a t y => srad y ^ k • f a t y) := by
  refine ⟨?_, ?_, (radius_lifts S k).smul p.joint,
    fun m _ hy => (Arc.const _).smul (p.arc m hy),
    fun m _ hy => congrArg (_ • ·) (p.agree m hy)⟩
  · intro a ha t
    simpa using (Bud.of_note (Note.rad (s.family.plan _ ha).pos.le k)).smul (p.bud ha t)
  · intro a ha t y hy
    beta_reduce
    rw [zpow_neg, inv_smul_smul₀ (zpow_ne_zero _ hy.1.ne')]
    simpa using p.pay ha t y hy

end

/-! ### Geometry for pocket variables -/

open Kin
open Matrix

structure Desk where
  strip : Strip
  Q : KMat 3 3
  j : ℝ

abbrev table (r : Range) (j : ℝ) : Desk := ⟨r.P.s,r.Q,j⟩
abbrev row (S : Scope X) (j : ℝ) (a : X) : Desk := table (S.range a) j

namespace Desk

variable (d : Desk)

abbrev scale (t) := Hear.b d.strip d.j t
abbrev ratio (x) := xRat d.strip d.j x

/-- Lab point from time and spatial cabin coordinates. -/
def event (t : K) (y : KV 4) := ktx t ((d.scale t / 2) • d.Q *ᵥ ksp y)

/-- Cabin point, spatial part. -/
def localPt (x : KV 4) := ktx 0 ((2 / d.scale (x 0)) • d.Qᵀ *ᵥ ksp x)

/-- Inner region (union of spots at strictly smaller spatial scales). -/
def inside : Set (KV 4) := {x | 0 < rhoDisk x ∧ High 0 (d.ratio x)}

structure Open : Prop where
  scale (t) : 0 < d.scale t
  axes : Truck.Axes d.Q

end Desk

-- We collect the common hypotheses for disk geometry.

set_option linter.unusedSectionVars false

variable [ArcTheory] [AxK.Theory] [BridgeTheory]

lemma space_eq (x) : space x = ksp x := rfl

lemma radius (x) : srad x = krad (ksp x) := (krad_def _).symm

lemma rho (x) : rhoDisk x = 2 * srad x := by rw [radius]; rfl

lemma rinv (x) : rhoDisk (parity x) = rhoDisk x := by rw [rho, rho, srad_parity]

lemma half_price : Price 0 (2:K)⁻¹ := by
  simpa [map_ofNat] using Price.real (2⁻¹)

lemma two_price : Price 0 (2:K) := Price.ofNat _

lemma spin {v : KV 3} {p} {M : KMat 3 3} (m : Price 0 M) (h : High p v) :
    High p (M *ᵥ v) := by
  obtain ⟨q,l,h⟩ := h
  exact ⟨q,l, by simpa using m.mulVec h⟩

lemma arc_spin {f : K → KV 3} (M : KMat 3 3) (h : Arc f) :
    Arc (fun z => M *ᵥ f z) :=
  h.linear ⟨⟨_, mulVec_add _⟩, mulVec_smul _⟩

lemma replace_time (t) (y) : srad (ktx t (ksp y)) = srad y := by
  rw [radius, radius y, ksp_ktx]

namespace Desk

variable (d : Desk)

lemma time (t y) : d.event t y 0 = t := rfl

lemma event_replace (t u y) : d.event t (ktx u (ksp y)) = d.event t y := by
  simp [event]

lemma mirror (t y) : d.event t (parity y) = parity (d.event t y) := by
  simp [event, parity, mulVec_neg]

lemma mirror_in (x) : d.localPt (parity x) = parity (d.localPt x) := by
  simp [localPt, parity, mulVec_neg]

namespace Open

variable {d} (c : d.Open)
include c

lemma tv (t) : Transfer (d.scale t) d.Q := transfer ⟨c.scale t, c.axes⟩

lemma Q : Price 0 d.Q := (c.tv 0).axes_price
lemma Qt : Price 0 d.Qᵀ := price_matrix_iff.mpr fun i j => c.Q.entry j i

lemma out_in (x) : d.event (x 0) (d.localPt x) = x := by
  have n := (c.scale (x 0)).ne'
  rw [event, localPt, ksp_ktx, mulVec_smul, mulVec_mulVec, mul_eq_one_comm.mp c.axes.1,
    one_mulVec, smul_smul, div_mul_div_cancel₀ (by norm_num), div_self n, one_smul, ktx_ksp]

lemma in_out (t y) : d.localPt (d.event t y) = ktx 0 (ksp y) := by
  rw [localPt, time, event, ksp_ktx, mulVec_smul, mulVec_mulVec, c.axes.1, one_mulVec,
    smul_smul, div_mul_div_cancel₀ (c.scale t).ne', div_self (by norm_num), one_smul]

lemma toLab (t y) :
    Kin.toLab (d.scale t) d.Q (ktx (t/d.scale t) (ksp y)) = d.event t y := by
  rw [(c.tv t).toLab_eq, ktx_zero, mul_div_cancel₀ _ (c.scale t).ne', ksp_ktx]
  rfl

lemma radius_event (t y) : rhoDisk (d.event t y) = d.scale t * srad y := by
  rw [← c.toLab, rho, (c.tv t).lab_srad, replace_time]; ring

lemma ratio (t y) : d.ratio (d.event t y) = srad y := by
  rw [Desk.ratio, xRat, c.radius_event, time, mul_div_cancel_left₀ _ (c.scale t).ne']

lemma srad_in (x) : srad (d.localPt x) = d.ratio x := by
  simpa only [c.out_in] using (c.ratio (x 0) (d.localPt x)).symm

variable {x y : KV 4} {p : ℝ}

lemma local_mem (hx : x ∈ d.inside) : d.localPt x ∈ budSet := by
  constructor <;> rw [c.srad_in]
  · exact div_pos hx.1 (c.scale _)
  · exact hx.2

lemma inside (t) (h : y ∈ budSet) : d.event t y ∈ d.inside :=
  ⟨by rw [c.radius_event]; exact mul_pos (c.scale t) h.1,
    by rw [c.ratio]; exact h.2⟩

lemma event_move (t) (h : x ∈ discAF p y) :
    space (d.event t x) ∈ earDisc p (d.event t y) := by
  change High p _ at h ⊢
  rw [c.radius_event]
  simp only [space_eq, event, ksp_ktx, ← smul_sub, ← mulVec_sub]
  have e := spin c.Q h.ksp
  rw [ksp_smul, ksp_sub, mulVec_smul] at e
  rw [smul_smul, _root_.mul_inv_rev, mul_assoc, div_eq_mul_inv,
    inv_mul_cancel_left₀ (c.scale t).ne', mul_comm, mul_smul]
  simpa using half_price.smul_high e

lemma local_move {v : KV 3} (h : v ∈ earDisc p x) :
    d.localPt (ktx (x 0) v) ∈ discAF p (d.localPt x) := by
  change High p _ at h ⊢
  rw [space_eq] at h
  rw [c.srad_in]
  simp only [localPt, ktx_zero, ksp_ktx, ← ktx_sub, ← ktx_smul, sub_self, mul_zero,
    ← smul_sub, ← mulVec_sub]
  apply High.ktx .zero
  have e := spin c.Qt h
  rw [mulVec_smul] at e
  rw [smul_smul, show (d.ratio x)⁻¹ * (2 / d.scale (x 0)) = 2 * (rhoDisk x)⁻¹ by
    change (rhoDisk x / d.scale (x 0))⁻¹ * _ = _
    rw [inv_div, div_eq_mul_inv, mul_comm (d.scale _), mul_assoc, mul_div_cancel₀ _ (c.scale _).ne',
      mul_comm], mul_smul]
  simpa using two_price.smul_high e

end Open
end Desk

variable {r : Range} {x y : KV 4} {i : ℝ}

lemma spot_iff :
    x ∈ r.spot 0 j ↔ 0 < rhoDisk x ∧ Price 0 ((table r j).ratio x) :=
  ⟨fun h => ⟨h.1.1,h.2⟩,
    fun h => ⟨⟨h.1, .inl (by simpa using h.1.le)⟩,h.2⟩⟩

lemma next_ratio (r : Range) (j i) (x) :
    (table r i).ratio x = (table r j).ratio x / mon (i-j) := by
  unfold Desk.ratio xRat table Hear.b
  dsimp only
  rw [div_div, mul_right_comm (mon j), ← mon_add, add_sub_cancel]

lemma spot_inside (lt : j < i) (h : x ∈ r.spot 0 i) : x ∈ (table r j).inside := by
  refine ⟨h.1.1, ?_⟩
  have p := (spot_iff.mp h).2.mul (Price.mon (i-j))
  rw [next_ratio r j, div_mul_cancel₀ _ (ExactPrice.mon _).ne_zero] at p
  exact p.high (by linarith)

lemma spot_witness {k} (lt : j < k) (h : x ∈ (table r j).inside) :
    ∃ i, j < i ∧ i < k ∧ x ∈ r.spot 0 i := by
  obtain ⟨d,l,p⟩ := h.2
  obtain ⟨i,a,b⟩ := exists_between (lt_min lt (show j < d+j by linarith))
  obtain ⟨b,c⟩ := lt_min_iff.mp b
  refine ⟨i,a,b,spot_iff.mpr ⟨h.1,?_⟩⟩
  rw [next_ratio r j]
  exact (p.div (ExactPrice.mon _).low).mono (by linarith)

variable [HearTheory]

lemma opened (g : r.Valid j) : (table r j).Open := ⟨g.b_pos, g.axes⟩

lemma spot_field (g : r.Valid j) (h : x ∈ r.spot 0 j) : x ∈ fieldSet 0 :=
  ⟨h.1.1, by simpa using h.1.1.le, g.spot_tube _ h⟩

lemma event_spot (g : r.Valid j) (t) (h : y ∈ budSet) :
    (table r j).event t y ∈ r.spot 0 j := by
  obtain ⟨a,b⟩ := (opened g).inside t h
  exact spot_iff.mpr ⟨a,b.price⟩

lemma window (g : r.Valid j) (l : j < i) (h : x ∈ r.spot 0 i) :
    (table r j).localPt x ∈ budSet :=
  (opened g).local_mem (spot_inside l h)

/-! ### Following the comoving scale -/

structure Tight (p : ℝ) (a : K → K) : Prop where
  arc : Arc a
  near : ∀ z ∈ delta, High p (a z - 1)

lemma Tight.loosen {p q a} (h : Tight p a) (l : q ≤ p) : Tight q a :=
  ⟨h.arc, fun z hz => (h.near z hz).mono l⟩

lemma Tight.bill {a} (h : Tight 0 a) {z} (hz : z ∈ delta) : ExactPrice 0 (a z) := by
  simpa using ExactPrice.one.add (h.near z hz)

lemma Tight.inv {a} (h : Tight 0 a) : Tight 0 (fun z => (a z)⁻¹) := by
  refine ⟨h.arc.inv (fun _ hz => (h.bill hz).price) (h.bill High.zero).low, ?_⟩
  intro z hz
  have m := (h.near z hz).neg.div (h.bill hz).low
  rwa [neg_sub, sub_div, div_self (h.bill hz).ne_zero, one_div, sub_zero] at m

lemma time_tight {t} {u : K → K} (g : r.Valid j) (h : Arc u)
    (m : Set.MapsTo u delta (timeDisc r.P t)) :
    Tight r.P.p (fun z => (table r j).scale (u z) / (table r j).scale t) := by
  have n := g.plan.strip
  let L := r.P.s.L
  simp only [Desk.scale, Hear.b, mul_div_mul_left _ _ (mon_pos _).ne']
  have ne := (n.pos t).ne'
  have a : Arc (fun z => L (u z)) := by
    let v z := (u z - t) * (L t)⁻¹
    have b : Arc v := (h.sub (.const _)).mul (.const _)
    have c : Set.MapsTo v delta delta := fun z hz =>
      (by
        have p : High r.P.p ((u z-t) / L t) := m hz
        rw [div_eq_mul_inv] at p
        exact p.mono g.plan.pos.le)
    refine ((n.regL t).comp b c).congr fun z _ => ?_
    change L (t + L t * ((u z-t)*(L t)⁻¹)) = L (u z)
    rw [mul_comm (u z-t), mul_inv_cancel_left₀ ne, add_sub_cancel]
  constructor
  · simp only [div_eq_mul_inv]; exact a.mul (.const _)
  · intro z hz
    have p : High r.P.p ((u z-t) / L t) := m hz
    rw [div_eq_mul_inv, high_iff_valZ, valZ_mul] at p
    change High r.P.p (L (u z) / L t - 1)
    rw [← div_self (show L t ≠ 0 from ne), ← sub_div, div_eq_mul_inv, high_iff_valZ, valZ_mul]
    exact p.trans_le (by gcongr; exact HearWork.L_lip n (u z) t)

lemma ride_tight {μ u} (s : S.Valid j) (path : S.F.paths μ u) (t) :
    Tight 2 (fun z => (row S j (μ z)).scale (u z t) / (row S j (μ 0)).scale t) := by
  simp only [Desk.scale, Hear.b, mul_div_mul_left _ _ (mon_pos _).ne']
  have r := s.family.slide path
  constructor
  · simp only [div_eq_mul_inv]; exact (r.arcL t).mul (.const _)
  · exact fun _ hz => (r.width t hz).high (by norm_num)

/-- Joint arc evaluation under small radial change. -/
lemma Stock.stretch [GermTheory] (p : Stock S k v f) (s : S.Valid j) {μ} (m : Trip S μ)
    {y} (hy : y ∈ budSet) {a} (h : Tight 0 a) :
    Arc (fun z => f (μ z).1 (μ z).2 (a z • y)) := by
  refine arc_diag (fun z u => f (μ z).1 (μ z).2 (a u • y)) ?_ ?_
  · intro z hz
    exact ((p.bud (m.dom s hz) _).hol_scale y hy).arc h.arc (fun _ h' => h.near _ h')
  · intro u hu
    have r := (h.near u hu).abs_lt ExactPrice.one.low
    rw [abs_one, abs_lt] at r
    have b : 0 < a u := by linarith
    exact p.arc m ⟨scale_mem b hy.1,
      by rw [srad_scale b.le]; simpa using (h.bill hu).price.mul_high hy.2⟩

lemma dir_price (x) : Price 0 ((rhoDisk x)⁻¹ • space x) := by
  rw [← price_krad_iff, krad_smul]
  change Price 0 (|(2 * krad (space x))⁻¹| * krad (space x))
  by_cases h : krad (space x) = 0
  · rw [h, mul_zero]; exact .zero
  rw [abs_of_nonneg (by have := krad_nonneg (space x); positivity), mul_inv,
    mul_assoc, inv_mul_cancel₀ h, mul_one]
  exact half_price

lemma shift_ear {x} {z : K} {p} (h : High p (z-1)) : z • space x ∈ earDisc p x := by
  change High p _
  rw [show z • space x - space x = (z-1) • space x by rw [sub_smul, one_smul], smul_comm]
  simpa using h.smul_price (dir_price x)

end

open Wave Wave.Lab Echo Hear Tip Kin Matrix

variable [Request] [Design] [Block] [Loom]

variable {X RX : Type} [Reps X RX] {S : Scope X} {r : Range} {j i v : ℝ}

def Desk.up (d : Desk) (f : LabTen) : Ch :=
  fun t y => f 0 (d.event t y)

def Desk.down (d : Desk) (f : Ch) : LabTen :=
  fun _ x => f (x 0) (d.localPt x)

/-- The inner germ. -/
def Halo (S : Scope X) (j v : ℝ) (u : X → LabTen) : Prop :=
  ∀ ⦃i⦄, j < i → i ≤ 15 → S.Mantle 0 i v u

-- Common prerequisites.

set_option linter.unusedSectionVars false
variable [ArcTheory] [AxK.Theory] [BridgeTheory] [HearTheory]

lemma front : Mass 0 := .inr rfl

lemma zero_y (T x) : High 0 (yRat 0 T x) := by
  simp only [yRat, zero_mul, zero_div]; exact .zero

lemma strong (s : S.Valid j) (l : j ≤ i) (v : i ≤ 15) : S.Valid i :=
  s.valid_heat ⟨s.heat.1.trans l,v⟩

lemma orth_pt {Q : KMat 3 3} (h : Qᵀ * Q = 1) (n : KS2) :
    (Q *ᵥ n.1) ⬝ᵥ (Q *ᵥ n.1) = 1 := by
  rw [dotProduct_mulVec, vecMul_mulVec, h, vecMul_one]
  exact n.2

/-! ### Into the pocket -/

lemma event_lifts (s : S.Valid j) :
    LiftsOn (fun p => (row S j p.1.1).event p.1.2 p.2) (base S ×ˢ budSet) := by
  let V := base S ×ˢ budSet
  have a : LiftsOn (fun p => p.1.1) V := LiftsOn.id.fst.fst
  have t : LiftsOn (fun p => p.1.2) V := LiftsOn.id.fst.snd
  have b := HearWork.lifts_b s a (fun _ h => h.1.1) t
  have q := s.axes.lifts.comp a (fun _ h => h.1.1)
  exact HearWork.lifts_point t ((b.div (.const 2) (fun _ _ => by norm_num)).smul
    (q.mulVec (HearWork.lifts_space LiftsOn.id.snd)))

lemma up_trip {u : X → LabTen} (s : S.Valid j) (h : S.Mantle 0 j v u)
    {μ} (m : Trip S μ) {y} (hy : y ∈ budSet) :
    Arc (fun z => u (μ z).1 0 ((row S j (μ z).1).event (μ z).2 y)) := by
  cases m with
  | @time a ha t f af mf =>
    have g := s.range a ha
    let d := row S j a
    let x := d.event t y
    let c z := d.scale (f z) / d.scale t
    have b : Tight _ c := time_tight g af mf
    have A := af.ktx (b.arc.smul (.const (space x)))
    have e z : d.event (f z) y = ktx (f z) (c z • space x) := by
      have n : d.scale t ≠ 0 := ((opened g).scale t).ne'
      unfold x Desk.event c
      rw [space_eq, ksp_ktx, smul_smul, div_mul_div_cancel₀ n]
    change Arc (fun z => u a 0 (d.event _ y))
    simp_rw [e]
    refine HearWork.patch_arc (h.mantle a ha) g (event_spot g t hy)
      (.inr ⟨rfl,zero_y ..⟩) A ?_ (fun _ => 0)
    exact fun z hz => HearWork.patch_point (mf hz) (shift_ear (b.near z hz))
  | @ride a f path t =>
    have g := s.range _ (s.family.mapsTo path High.zero)
    let d z := row S j (a z)
    let v := ((d 0).scale t / 2) • ksp y
    let x := ktx t v
    have ax := g.axes.1
    have ev : x ∈ (S.range (a 0)).spot 0 j := by
      have hx := HearWork.spot_rot (Q := (d 0).Qᵀ) (by
        rw [transpose_transpose, mul_eq_one_comm]; exact ax)
        (event_spot g t hy)
      rw [mulVec_smul, mulVec_mulVec, ax, one_mulVec] at hx
      exact hx
    let c z := (d z).scale (f z t) / (d 0).scale t
    have b : Tight 2 c := ride_tight s path t
    have e z : (d z).event (f z t) y =
        ktx (f z t) (S.Q (a z) *ᵥ (c z • space x)) := by
      have n : (d 0).scale t ≠ 0 := ((opened g).scale t).ne'
      unfold x v c
      rw [space_eq, ksp_ktx, smul_smul, div_mul_div_cancel₀ n, mulVec_smul]; rfl
    change Arc (fun z => u (a z) 0 ((d z).event _ y))
    simp_rw [e]
    exact (HearWork.Trip.mk s path).arc_space h ev (.inr ⟨le_rfl,zero_y ..⟩)
      (b.arc.smul (.const _)) (fun z hz => shift_ear (b.near z hz))

lemma row_sync (s : S.Valid j) {a b r} (h : S.sync a b r) :
    row S j a = row S j b := by
  have m := s.sync h
  change Desk.mk (S.F.plan a).s (S.Q a) j = Desk.mk _ _ _
  rw [m.axes, m.strip]; rfl

lemma up_repeat {u : X → LabTen} (s : S.Valid j) (h : S.Mantle 0 j v u)
    {a b} (m : Repeat S a b) {y} (hy : y ∈ budSet) :
    u a.1 0 ((row S j a.1).event a.2 y) = u b.1 0 ((row S j b.1).event b.2 y) := by
  cases m with
  | @period a ha t n hn =>
    have g := s.range a ha
    have e : (row S j a).scale (t + K.pi*n) = (row S j a).scale t :=
      HearWork.b_period g t hn
    dsimp only
    rw [Desk.event, e]
    exact (h.mantle a ha).period t _ (event_spot g t hy) n hn
  | sync m t =>
    dsimp only
    rw [← row_sync s m]
    exact h.agree m (event_spot (s.range _ (s.sync m).left) t hy)

lemma stock_up {u : X → LabTen} (s : S.Valid j) (h : S.Mantle 0 j v u) :
    Stock S 0 v (fun a => (row S j a).up (u a)) := by
  let f a := (row S j a).up (u a)
  have l : LiftsOn (fun p => f p.1.1 p.1.2 p.2) (base S ×ˢ budSet) :=
    h.joint.comp (LiftsOn.id.fst.fst.pair (event_lifts s))
      (fun p hp => ⟨hp.1.1,event_spot (s.range _ hp.1.1) _ hp.2⟩)
  have pay : Budget S 0 v f := by
    intro a ha t y hy
    simpa using! (h.mantle a ha).price _ (event_spot (s.range a ha) t hy)
  refine ⟨?_, pay, l, fun m _ hy => up_trip s h m hy, fun m _ hy => up_repeat s h m hy⟩
  intro a ha t
  have g := s.range a ha
  have U := h.mantle a ha
  let d := row S j a
  refine ⟨l.comp ((LiftsOn.const (a,t)).pair .id) (fun _ hp => ⟨⟨ha,trivial⟩,hp⟩), ?_, ?_,
    ⟨_, pay ha t⟩, ?_⟩
  · intro y hy
    refine (U.wide _ (event_spot g t hy) (zero_y ..)).comp
      (f := fun y => (d.scale t/2) • d.Q *ᵥ ksp y) ?_ ?_
    · exact fun _ af _ => (Arc.const _).smul (arc_spin d.Q af.ksp)
    · intro y h
      have r := (opened g).event_move t h
      simp only [Desk.event, space_eq, ksp_ktx] at r
      exact r
  · intro y _ t
    unfold Desk.up Desk.event
    rw [ksp_shiftT]
  · intro n
    let q : KS2 := ⟨d.Q *ᵥ n.1, orth_pt g.axes.1 n⟩
    have r := U.neck t q
    simp only [gapScale, zero_mul, zero_div] at r
    have e : Bud.ray 0 (d.up (u a) t) n = ray d.strip d.j (u a) 0 t q := by
      funext k
      simp only [Bud.ray, neg_zero, zpow_zero, one_smul, Desk.up, Desk.event, ray, q,
        ksp_ktx, mulVec_smul, smul_smul, div_mul_eq_mul_div]
    change Neck.End (Bud.ray 0 (d.up (u a) t) n)
    rwa [e]

variable [GermTheory] [EarTheory]

lemma Halo.up {u : X → LabTen} (h : Halo S j v u) (s : S.Valid j) (j15 : j < 15) :
    Stock S 0 v (fun a => (row S j a).up (u a)) := by
  refine Stock.of_scale s (sub_pos.mpr j15) fun ε l hε => ?_
  have g := strong s (show j ≤ j + ε by linarith) (by linarith)
  have e a t y : (row S j a).event t (mon ε • y) = (row S (j+ε) a).event t y := by
    simp only [Desk.event, Desk.scale, b, mon_add, ksp_smul,
      mulVec_smul, smul_smul, div_mul_eq_mul_div]
    rw [mul_right_comm (mon j)]
  unfold Desk.up
  simp only [e]
  exact stock_up g (h (by linarith) (by linarith))

/-! ### Out of the pocket -/

variable [ElemTheory] [Neck.NeckTheory]

lemma hol_turntable {p} (hp : 0 ≤ p) : Hol turntable (disc p 0) := by
  intro f a m
  have c z (hz : z ∈ delta) : Price 0 (f z - 0) :=
    (show High p (f z - 0) from m hz).price.mono hp
  have q z (hz : z ∈ delta) : Price 0 (f z - f 0) := by
    simpa using (c z hz).sub (c 0 High.zero)
  intro i j
  have C := a.cos q
  have S := a.sin q
  fin_cases i <;> fin_cases j <;> simp only [turntable, of_apply] <;>
    first | exact C | exact S | exact S.neg | exact Arc.const _

lemma motion {p} {φ : K} (h : φ ∈ disc p 0) : High p (turntable φ - 1) := by
  obtain ⟨q,l,h⟩ := h
  have c : Price q (K.cos φ - 1) := by simpa using h.cos_sub
  have s : Price q (K.sin φ) := by simpa using h.sin_sub
  refine ⟨q,l,price_matrix_iff.mpr fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [turntable] <;>
    first | exact c | exact s.neg | exact s

lemma yaw {g : KV 3 → KMat 4 4} {x} (s : r.Valid j)
    (h : Hol g (earDisc r.P.p x)) :
    Hol (fun φ => g ((r.Q * turntable φ * r.Qᵀ) *ᵥ space x)) (disc r.P.p 0) := by
  let L : KMat 3 3 →ₗ[K] KV 3 := {
    toFun := fun W => (r.Q * W * r.Qᵀ) *ᵥ space x
    map_add' := by simp [mul_add, add_mul, add_mulVec]
    map_smul' := by simp [smul_mulVec] }
  refine h.comp ((hol_turntable s.plan.pos.le).linear L) ?_
  intro φ hφ
  obtain ⟨q,l,hφ⟩ := motion hφ
  refine ⟨q,l,?_⟩
  have a := opened s
  have q0 : Price 0 r.Q := a.Q
  have q1 : Price 0 r.Qᵀ := a.Qt
  have v := ((q0.matMul hφ).matMul q1).mulVec (dir_price x)
  rw [mulVec_smul, mul_sub, sub_mul, mul_one, mul_eq_one_comm.mp s.axes.1,
    sub_mulVec, one_mulVec, zero_add, add_zero, add_zero] at v
  exact v

namespace Stock

variable {f : X → Ch} (p : Stock S 0 v f) (s : S.Valid j) (l : j < i)
include p s l

lemma down_space {a} (ha : a ∈ S.F.dom) {x} (hx : x ∈ (S.range a).spot 0 i) :
    Hol (fun u => (row S j a).down (f a) 0 (ktx (x 0) u))
      (earDisc (S.range a).P.p x) := by
  have g := s.range a ha
  let d := row S j a
  refine ((p.bud ha (x 0)).hol _ (window g l hx)).comp
    (f := fun u => d.localPt (ktx (x 0) u)) ?_ (fun _ => (opened g).local_move)
  simp only [Desk.localPt, ksp_ktx, ktx_zero]
  exact fun _ h _ => (Arc.const _).ktx ((Arc.const _).smul (arc_spin _ h))

lemma down_time {a} (ha : a ∈ S.F.dom) {x} (hx : x ∈ (S.range a).spot 0 i) :
    Hol (fun t => (row S j a).down (f a) 0 (ktx t (space x)))
      (timeDisc (S.range a).P (x 0)) := by
  have g := s.range a ha
  let d := row S j a
  intro u arc m
  have n : d.scale (x 0) ≠ 0 := ((opened g).scale _).ne'
  refine (p.stretch s (.time ha arc m) (window g l hx)
    ((time_tight g arc m).loosen g.plan.pos.le).inv).congr fun z _ => ?_
  change f a (u z) ((d.scale (u z) / d.scale (x 0))⁻¹ • d.localPt x) =
    f a (u z) (d.localPt (ktx (u z) (space x)))
  rw [Desk.localPt, Desk.localPt, ← ktx_smul, mul_zero, ktx_zero, ksp_ktx, smul_smul, inv_div,
    mul_comm (_ / _), div_mul_div_cancel₀ n, space_eq]

lemma down_ride {a f'} (path : S.F.paths a f') (t) (v : KV 3)
    (hx : ktx t v ∈ (S.range (a 0)).spot 0 i) :
    Arc (fun z => (row S j (a z)).down (f (a z)) 0 (ktx (f' z t) (S.Q (a z) *ᵥ v))) := by
  have g z (hz : z ∈ delta) := s.range _ (s.family.mapsTo path hz)
  have z0 : 0 ∈ delta := High.zero
  have y := HearWork.spot_rot (g 0 z0).axes.1 hx
  let d z := row S j (a z)
  have n : (d 0).scale t ≠ 0 := ((opened (g 0 z0)).scale _).ne'
  refine (p.stretch s (.ride path t) (window (g 0 z0) l y)
    ((ride_tight s path t).loosen (by norm_num)).inv).congr fun z hz => ?_
  have e z (hz : z ∈ delta) u :
      (d z).localPt (ktx u ((d z).Q *ᵥ v)) = ktx 0 ((2 / (d z).scale u) • v) := by
    rw [Desk.localPt, ksp_ktx, ktx_zero, mulVec_mulVec]
    have h : (d z).Qᵀ * (d z).Q = 1 := (g z hz).axes.1
    rw [h, one_mulVec]
  change f (a z) (f' z t) (((d z).scale (f' z t) / (d 0).scale t)⁻¹ •
      (d 0).localPt (ktx t ((d 0).Q *ᵥ v))) =
    f (a z) (f' z t) ((d z).localPt (ktx (f' z t) ((d z).Q *ᵥ v)))
  rw [e 0 z0, e z hz, ← ktx_smul, mul_zero, smul_smul, inv_div,
    mul_comm (_ / _), div_mul_div_cancel₀ n]

lemma down_joint :
    LiftsOn (fun u : X × KV 4 => (row S j u.1).down (f u.1) 0 u.2)
      {u | u.1 ∈ S.F.dom ∧ u.2 ∈ (S.range u.1).spot 0 i} := by
  refine p.joint.comp (f := fun u : X × KV 4 => ((u.1,u.2 0), (row S j u.1).localPt u.2))
    ((LiftsOn.id.fst.pair (LiftsOn.id.snd.apply 0)).pair ?_)
    (fun u h => ⟨⟨h.1,trivial⟩,window (s.range _ h.1) l h.2⟩)
  refine HearWork.lifts_point (.const _)
    (((LiftsOn.const _).div (HearWork.lifts_b s LiftsOn.id.fst (fun _ h => h.1)
      (LiftsOn.id.snd.apply 0)) (fun _ h => ((opened (s.range _ h.1)).scale _).ne')).smul
    (LiftsOn.mulVec ?_ (HearWork.lifts_space LiftsOn.id.snd)))
  exact .matrix fun i j =>
    (s.axes.lifts.comp LiftsOn.id.fst (fun _ h => h.1)).entry j i

lemma down_neck {a} (ha : a ∈ S.F.dom) (t : K) (n : KS2) :
    Neck.End (ray (S.F.plan a).s i ((row S j a).down (f a)) 0 t n) := by
  let d := row S j a
  have c : d.Open := opened (s.range a ha)
  let q : KS2 := ⟨d.Qᵀ *ᵥ n.1, orth_pt
    (by rw [transpose_transpose, mul_eq_one_comm]; exact c.axes.1) n⟩
  have e : ray d.strip i (d.down (f a)) 0 t n =
      fun k => Bud.ray 0 (f a t) q (mon (i-j) * k) := by
    have e : Hear.b d.strip i t = mon (i-j) * d.scale t := by
      rw [Hear.b]
      change _ = _ * (mon j * _)
      rw [← mul_assoc, ← mon_add, sub_add_cancel]
    funext k
    have n0 := (c.scale t).ne'
    rw [ray, Desk.down, ktx_zero, Desk.localPt, ktx_zero, ksp_ktx, mulVec_smul, smul_smul, e,
      Bud.ray, neg_zero, zpow_zero, one_smul,
      show 2 / d.scale t * (mon (i-j) * d.scale t * k / 2) = mon (i-j) * k by field_simp]
  change Neck.End (ray d.strip i (d.down (f a)) 0 t n)
  rw [e]
  exact Neck.Both.scale_end ((p.bud ha t).neck q)
    (mon_pos _) ((Price.mon _).mono (sub_nonneg.mpr l.le))

omit l in
lemma halo : Halo S j v (fun a => (row S j a).down (f a)) := by
  intro i l hi
  have jo := p.down_joint s l
  refine ⟨?_, jo, fun path t v h => p.down_ride s l path t v h, ?_⟩
  · intro a ha
    have g := s.range a ha
    refine ⟨fun _ _ _ => rfl, ?_,
      jo.comp ((LiftsOn.const a).pair .id) (fun _ h => ⟨ha,h⟩), ?_,
      fun _ hx => p.down_time s l ha hx, ?_,
      fun _ hx _ => p.down_space s l ha hx, fun _ hx => yaw g (p.down_space s l ha hx), ?_⟩
    · intro x hx
      simpa using! p.pay ha (x 0) _ (window g l hx)
    · intro t y hx z hz
      unfold Desk.down
      rw [ktx_zero, ktx_zero, ← p.agree (.period ha t hz) (window g l hx)]
      have e : (row S j a).scale (t + K.pi*z) = (row S j a).scale t :=
        HearWork.b_period g t hz
      simp only [Desk.localPt, ktx_zero, ksp_ktx, e]
    · intro x hx
      refine (p.down_space s l ha hx).mono fun _ h => ?_
      exact High.mono h (HearWork.pw g)
    · intro t n
      simp only [gapScale, zero_mul, zero_div]
      exact p.down_neck s l ha t n
  · intro a b _ m x hx
    unfold Desk.down
    rw [← row_sync s m]
    exact p.agree (.sync m _) (window (s.range _ (s.sync m).left) l hx)

end Stock

/-! ### Tensors -/

namespace Desk
variable (d : Desk)

/-- Put a pocket metric onto the lab side. -/
def land (f : Ch) : LabTen :=
  fun θ x => kZ x ^ 2 • Truck.down d.Q (d.down f θ x)

/-- Put a lab load onto the pocket side. -/
def fuel (f : LabTen) : Ch :=
  fun t y =>
    let x := d.event t y
    (d.scale t ^ 2 * kZ x ^ 2) • Truck.carry d.Q (f 0 x)

/-- Fit a corner datum into the pocket. -/
def fit (f : Ch) : Ch :=
  fun t y => f t ((d.scale t / ftn) • y)

end Desk

variable {x y : KV 4}

lemma z_multiply {u : X → LabTen} (s : S.Valid j) (h : S.Mantle 0 j v u) :
    S.Mantle 0 j v (fun a θ x => kZ x ^ 2 • u a θ x) := by
  have z := (Scope.FieldOK.zCoord s front).mantle
  simpa only [smul_smul, pow_two, zero_add] using z.smul (z.smul h s front) s front

lemma kZ_equation (x) : kZ x = 2 / (1 + (rhoDisk x / 2)^2) - 1 := by
  rw [rhoDisk, mul_div_cancel_left₀ _ (by norm_num), krad_sq]
  rfl

lemma kZ_parity (x) : kZ (parity x) = kZ x := by rw [kZ_equation, kZ_equation, rinv]

lemma Pocket.land {f : X → Ch} (h : Pocket S 0 v f) (s : S.Valid j) :
    Halo S j v (fun a => (row S j a).land (f a)) :=
  fun _ l r =>
    have n := strong s l.le r
    z_multiply n ((Truck.frame_down n).mantle front (h.toStock.halo s l r))

lemma Pocket.land_symmetries {f : X → Ch} (h : Pocket S 0 v f) (s : S.Valid j) {a}
    (ha : a ∈ S.F.dom) (θ) (hx : x ∈ (row S j a).inside) :
    let u := (row S j a).land (f a) θ
    (u x).IsSymm ∧ EvenAt u x := by
  intro u
  have g : (row S j a).Open := opened (s.range a ha)
  have k := g.local_mem hx
  have q := Truck.down_good g.axes
  refine ⟨(q.symm (h.symm ha _ k)).smul _, ?_⟩
  unfold u Desk.land EvenAt Desk.down
  beta_reduce
  rw [Desk.mirror_in, kZ_parity, show parity x 0 = x 0 from rfl,
    h.even ha (x 0) k, q.parity, Matrix.mul_smul, Matrix.smul_mul]

/-- Reachable by matched profiles on every slightly smaller spot.
Extensions are allowed to depend on the cutoff. -/
def Reaches (S : Scope X) (j : ℝ) (n : ℕ) (v : ℝ) (f : X → LabTen) : Prop :=
  ∀ ⦃i⦄, j < i → i ≤ 15 →
    ∃ g, S.Lyric 0 i n v g ∧
      ∀ a ∈ S.F.dom, ∀ θ, Set.EqOn (g a θ) (f a θ) ((S.range a).spot 0 i)

variable {n : ℕ} {f : X → LabTen}

lemma reheat (s : S.Valid j) (l : j ≤ i) (u : i ≤ 15) (h : S.Lyric 0 j n v f) :
    S.Lyric 0 i n v f := by
  refine ⟨?_, h.symm,h.invt⟩
  exact h.field.adapt s (strong s l u) front Scope.Adapt.reflect l

lemma reachable (s : S.Valid j) (h : S.Lyric 0 j n v f) : Reaches S j n v f :=
  fun _ l u => ⟨_, reheat s l.le u h, fun _ _ _ _ _ => rfl⟩

lemma Reaches.halo (p : Reaches S j n v f) (s : S.Valid j) :
    Halo S j v (pitch n f) := by
  intro i l u
  obtain ⟨g,h,e⟩ := p l u
  exact h.field.mantle.congr (strong s l.le u) front fun a ha θ x hx =>
    congrArg (_ • ·) (e _ ha θ hx)

lemma parity_spot (hx : x ∈ r.spot 0 j) : parity x ∈ r.spot 0 j := by
  rw [spot_iff] at hx ⊢
  simp only [Desk.ratio, xRat, rinv]
  exact hx

lemma Reaches.symmetry (p : Reaches S j n v f) (s : S.Valid j) (l : j < 15) {a}
    (ha : a ∈ S.F.dom) (θ) (hx : x ∈ (row S j a).inside) :
    (f a θ x).IsSymm ∧ EvenAt (f a θ) x := by
  obtain ⟨i,l,u,hx⟩ := spot_witness l hx
  obtain ⟨g,h,e⟩ := p l u.le
  have k := spot_field ((strong s l.le u.le).range _ ha) hx
  rw [EvenAt, ← e _ ha _ hx, ← e _ ha _ (parity_spot hx)]
  exact ⟨h.symm _ ha θ _ k, Truck.invtT_iff.mp (h.invt _ ha) _ _ k⟩

lemma GetFuel (d : Desk) (c : d.Open) (f : LabTen) (t y) :
    srad y ^ 2 • d.fuel f t y =
      let x := d.event t y
      kZ x ^ 2 • Truck.carry d.Q (rhoDisk x ^ 2 • f 0 x) := by
  rw [Desk.fuel]
  dsimp only
  rw [map_smul, smul_smul, smul_smul, c.radius_event]
  congr 1; ring

lemma Reaches.fuel (p : Reaches S j 2 v f) (s : S.Valid j) (l : j < 15) :
    Pocket S (-2) v (fun a => (row S j a).fuel (f a)) := by
  have g : Halo S j v (fun a θ x => kZ x ^ 2 • Truck.carry (S.Q a) (pitch 2 f a θ x)) :=
    fun _ l u =>
      have n := strong s l.le u
      z_multiply n ((Truck.frame_carry n).mantle front (p.halo s l u))
  refine ⟨((g.up s l).costume s (-2)).congr s ?_, ?_, ?_⟩
  · intro a ha t y hy
    calc
      _ = (srad y ^ 2)⁻¹ • srad y ^ 2 • (row S j a).fuel (f a) t y := by
        rw [GetFuel _ (opened (s.range _ ha))]
        beta_reduce
        rw [_root_.zpow_neg, zpow_ofNat]
        rfl
      _ = _ := inv_smul_smul₀ (pow_ne_zero _ hy.1.ne') _
  · intro a ha t y hy
    have c : (row S j a).Open := opened (s.range a ha)
    exact ((Truck.carry_good c.axes).symm (p.symmetry s l ha 0 (c.inside t hy)).1).smul _
  · intro a ha t y hy
    have c : (row S j a).Open := opened (s.range a ha)
    simp only [EvenAt, Desk.fuel, Desk.mirror, kZ_parity]
    rw [(p.symmetry s l ha 0 (c.inside t hy)).2, (Truck.carry_good c.axes).parity,
      Matrix.mul_smul, Matrix.smul_mul]

lemma reset_time {A : Type} {f : KV 4 → A} {y} (h : StationaryAt f y) (t) :
    f (ktx t (ksp y)) = f y := by
  simpa [shiftT] using h (t-y 0)

lemma ftn_pos : 0 < ftn := mon_pos _

namespace Desk.Open
variable {d : Desk} (h : d.Open)
include h

lemma pos (t) : 0 < d.scale t / ftn := div_pos (h.scale t) ftn_pos

lemma cabin (t y) :
    toCabin ftn d.Q (d.event t y) = ktx (t/ftn) (ksp ((d.scale t / ftn) • y)) := by
  rw [(transfer ⟨ftn_pos,h.axes⟩).toCabin_eq, time, event, ksp_ktx, mulVec_smul,
    mulVec_mulVec, h.axes.1, one_mulVec, smul_smul, ksp_smul,
    mul_comm (_ / ftn), div_mul_div_cancel₀ (by norm_num)]

end Desk.Open

lemma Input.chord {p c} (h : Input S j v f p c) {a} (ha : a ∈ S.F.dom) (t) :
    Chord (S.F.plan a).p 0 (c a t) :=
  ⟨h.notch.note a ha t, h.symm a ha t, h.even a ha t⟩

lemma Input.fit [HearMatchTheory] [Neck.TateTheory] {p c} (h : Input S j v f p c) (s : S.Valid j) :
    Pocket S 0 v (fun a => (row S j a).fit (c a)) := by
  refine Stock.pack ((stock_up s (h.notch.introduce s)).congr s ?_) ?_
  · intro a ha t y hy
    let d := row S j a
    have u : d.Open := opened (s.range a ha)
    change c a (d.event t y 0) (toCabin ftn d.Q (d.event t y)) = _
    rw [Desk.time, u.cabin]
    exact reset_time ((h.chord ha t).sta _ (scale_mem (u.pos t) hy.1)) _
  · intro a ha t
    exact .of_chord ((h.chord ha t).scale ((opened (s.range a ha)).pos t))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Outer
