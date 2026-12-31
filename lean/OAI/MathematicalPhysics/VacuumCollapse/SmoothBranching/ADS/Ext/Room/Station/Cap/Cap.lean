module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Rails
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSolveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Angular relief: working on caps

In the dawn station we reserve stress in advance to finance the
later polar pencil. We want to keep this stress to an accuracy **better**
than the order at which it enters; but as the solve chases ever higher
accuracies, we still allow it to change slightly, and it acts as a relief
valve, to absorb local conservation errors.

Here and in the next files we develop this relief mechanism. It's purely
stationary. A compact stress, supported in the reserved ribbon, to be
paid for to a given accuracy, may be changed to **realize** a force (on
a slightly narrower ribbon) compatible with symmetry, without changing
the force elsewhere (modulo taper; with no demands in waste regions).
We'll prescribe horizontal stress by angular integration, then time-time
component algebraically.

In this file we set up a function algebra on the cap, and carry
out the angular integration itself. Admissible paths (`Spoke`) include the relevant
motion probes and small paths, and remain admissible after polar
contraction (toward axis at fixed spatial radius). Our functions must
be analytic along them.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Cap

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped KArith

open Ultra ZoomCalc

section

variable [Zoom] {x y : KV 4} {u v : K}

def lat (x : KV 4) : K := x 1^2 + x 2^2

def rad (x : KV 4) : K := lat x + x 3^2

def root (u : K) (x : KV 4) : K := x 3^2 + (1-u^2) * lat x

structure Inside (x : KV 4) : Prop where
  low : 7 < rad x
  high : rad x < 11
  z : 1 < x 3^2

def cap : Set (KV 4) := {x | Inside x}

theorem lat_nonneg (x : KV 4) : 0 ≤ lat x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem radius (x : KV 4) : (AxK.srad x)^2 = rad x := by
  have : ksp x ⬝ᵥ ksp x = rad x := by
    simp only [dotProduct, Fin.sum_univ_three, ksp, rad, lat, pow_two]
    rfl
  rw [AxK.srad, this]
  exact K.sq_sqrt (add_nonneg (lat_nonneg x) (sq_nonneg _))

namespace Inside

theorem shell_mem (hx : Inside x) : x ∈ shell 0.36 := by
  have h : 0 ≤ AxK.srad x := K.sqrt_nonneg _
  have e : ∀ t : K, 0 ≤ t →
      7 < t^2 → t^2 < 11 → |t-3| ≤ (0.36 : K) := by
    intro t ht l u
    apply abs_le.mpr
    constructor
    · apply le_of_not_gt; intro r
      karith [l, ht * r, r]
    · karith [sq_nonneg (t-3.36),u]
  apply e _ h
  · exact (radius x).symm ▸ hx.low
  · exact (radius x).symm ▸ hx.high

theorem z_large (hx : Inside x) : 1 < |x 3| :=
  lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) (by simpa using hx.z)

theorem zn (hx : Inside x) : x 3 ≠ 0 :=
  abs_pos.mp (lt_trans zero_lt_one hx.z_large)

end Inside

omit [Zoom] in
theorem four (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

theorem small (hx : rad x < 11) (i : Fin 4) (hi : i ≠ 0) : |x i| < 4 := by
  refine lt_of_pow_lt_pow_left₀ 2 (by karith) ?_
  rw [sq_abs]
  unfold rad lat at hx
  rcases four i with h|h|h|h <;> subst i
  · exact (hi rfl).elim
  all_goals karith [sq_nonneg (x 1),sq_nonneg (x 2),sq_nonneg (x 3),hx]

theorem cheap (hx : rad x < 11) (i : Fin 4) (hi : i ≠ 0) :
    Price 0 (x i) := by
  zprice +sign [small hx i hi]

theorem Inside.z_exact (hx : Inside x) : ExactPrice 0 (x 3) := by
  zprice +sign [cheap hx.high 3 (by decide), hx.z_large]

def interval : Set K := Set.Icc 0 1

theorem unit_mem : 1 ∈ interval := ⟨zero_le_one,le_rfl⟩

theorem mul_mem (hu : u ∈ interval) (hv : v ∈ interval) :
    u*v ∈ interval :=
  ⟨mul_nonneg hu.1 hv.1, (mul_le_of_le_one_right hu.1 hv.2).trans hu.2⟩

theorem cheap_mem (hu : u ∈ interval) : Price 0 u := by
  zprice +sign [hu.1,hu.2]

/-! ### The contraction -/

theorem time_c (u : K) (x : KV 4) : contract u x 0 = x 0 := rfl

theorem x_c (u : K) (x : KV 4) : contract u x 1 = u * x 1 := rfl

theorem y_c (u : K) (x : KV 4) : contract u x 2 = u * x 2 := rfl

theorem z_c (u : K) (x : KV 4) :
    contract u x 3 = (if x 3 < 0 then -(root u x).sqrt else (root u x).sqrt) := rfl

theorem z_abs (u : K) (x : KV 4) :
    |contract u x 3| = (root u x).sqrt := by
  rw [z_c]
  split
  · rw [abs_neg,abs_of_nonneg (K.sqrt_nonneg _)]
  · exact abs_of_nonneg (K.sqrt_nonneg _)

theorem root_one (x : KV 4) : root 1 x = x 3^2 := by unfold root; karith

theorem unit (x : KV 4) : contract 1 x = x := by
  funext i
  rcases four i with h|h|h|h <;> subst i
  · rfl
  · exact one_mul _
  · exact one_mul _
  · rw [z_c,root_one,K.sqrt_sq_eq_abs]
    split
    · rw [abs_of_neg ‹_›, neg_neg]
    · exact abs_of_nonneg (le_of_not_gt ‹_›)

def OK (u : K) (x : KV 4) : Prop := 1 < root u x

theorem Inside.ok (hx : Inside x) (hu : u ∈ interval) : OK u x :=
  hx.z.trans_le (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hu.1 hu.2)) (lat_nonneg x)))

namespace OK

theorem pos (h : OK u x) : 0 < root u x := zero_lt_one.trans h

theorem z_sq (h : OK u x) : contract u x 3 ^ 2 = root u x := by
  rw [← sq_abs, z_abs, K.sq_sqrt h.pos.le]

theorem z_neg (h : OK u x) : contract u x 3 < 0 ↔ x 3 < 0 := by
  rw [z_c]
  split
  · exact iff_of_true (neg_lt_zero.mpr (K.sqrt_pos.mpr h.pos)) ‹_›
  · exact iff_of_false (not_lt_of_ge (K.sqrt_nonneg _)) ‹_›

theorem radial (h : OK u x) : rad (contract u x) = rad x := by
  unfold rad
  rw [h.z_sq]
  unfold root lat
  rw [x_c,y_c]
  karith

theorem maps (h : OK u x) (hx : Inside x) : Inside (contract u x) :=
  ⟨by rw [h.radial]; exact hx.low,
    by rw [h.radial]; exact hx.high,
    by rw [h.z_sq]; exact h⟩

theorem comp_root (h : OK v x) (u : K) :
    root u (contract v x) = root (v*u) x := by
  unfold root
  rw [h.z_sq]
  unfold root lat
  rw [x_c,y_c]
  karith

theorem comp (h : OK v x) (u : K) :
    contract u (contract v x) = contract (v*u) x := by
  funext i
  rcases four i with h|h|h|h <;> subst i
  · rfl
  · rw [x_c,x_c,x_c]; karith
  · rw [y_c,y_c,y_c]; karith
  · simp only [z_c u, z_c (v*u), h.comp_root,h.z_neg]

theorem mul (h : OK v x) (hx : Inside x) (hu : u ∈ interval) :
    OK (v*u) x := by
  unfold OK
  rw [← h.comp_root]
  exact (h.maps hx).ok hu

end OK

theorem Inside.maps (hx : Inside x) (hu : u ∈ interval) :
    Inside (contract u x) :=
  (hx.ok hu).maps hx

/-! ### Differentiation of the contraction -/

private theorem lower [ArcTheory] {f : K → K} {v : K} (hf : HolAt f 1) (hv : v < f 1) :
    ∀ᶠ u in nhdsZ 1, v < f u := by
  have h : 0 < f 1 - v := sub_pos.mpr hv
  obtain ⟨p, hp⟩ := exists_low h.ne'
  obtain ⟨q, hq⟩ := hf.contAtZ p
  refine ⟨q, fun u hu => ?_⟩
  have H : 0 < (f u - f 1) + (f 1 - v) := by zprice +sign [hp,h,hq hu]
  show v < f u
  karith [H]

theorem Inside.near [ArcTheory] (hx : Inside x) :
    ∀ᶠ u in nhdsZ 1, OK u x ∧ 0 < u := by
  have h : HolAt (fun u => root u x) 1 :=
    (HolAt.const _).add (((HolAt.const 1).sub (.pow .id 2)).mul (.const _))
  exact (lower h (hx.ok unit_mem)).and (lower .id zero_lt_one)

def velocity (x : KV 4) : KV 4 := ![0, x 1, x 2, -(lat x / x 3)]

private theorem root_deriv (x : KV 4) :
    HasDifZ (fun u => root u x) 1 1 (-(2 * lat x)) := by
  simpa [root] using (HasDifZ.const (x := (1 : K)) (v := 1) (x 3 ^ 2)).add
    (((HasDifZ.const (x := (1 : K)) (v := 1) (1 : K)).sub
      (.pow (HasDifZ.id (x := (1 : K)) (v := 1)) 2)).mul (.const (lat x)))

private theorem linear_deriv (c : K) : HasDifZ (fun u => u * c) 1 1 c := by
  simpa using (HasDifZ.id (x := (1 : K)) (v := 1)).mul (.const c)

theorem Inside.deriv [ElemTheory] (hx : Inside x) :
    HasDifZ (fun u => contract u x) 1 1 (velocity x) := by
  refine hasDifZ_pi_iff.mpr fun i => ?_
  rcases four i with h|h|h|h <;> subst i
  · exact .const (x 0)
  · exact linear_deriv (x 1)
  · exact linear_deriv (x 2)
  simp only [z_c]
  change HasDifZ _ _ _ (-(lat x / x 3))
  have h := (root_deriv x).sqrt (hx.ok unit_mem).pos
  have eq : -(2 * lat x) / (2 * (root 1 x).sqrt) = -(lat x / |x 3|) := by
    rw [neg_div,root_one,K.sqrt_sq_eq_abs,mul_div_mul_left _ _ (by karith)]
  rw [eq] at h
  split
  · rw [abs_of_neg ‹_›,div_neg,neg_neg] at h
    exact h.neg
  · rw [abs_of_nonneg (le_of_not_gt ‹_›)] at h
    exact h

/-! ### Width behavior -/

variable {w : ℝ}

private theorem square (hw : 0 ≤ w) (hy : y ∈ disc w x) (hr : rad x < 11)
    (i : Fin 4) (hi : i ≠ 0) :
    High w (y i ^ 2 - x i ^ 2) := by
  have h : High w (y i - x i) := High.apply hy i
  rw [sq_sub_sq]
  zprice [h,hw,cheap hr i hi]

private theorem latitude (hw : 0 ≤ w) (hy : y ∈ disc w x) (hr : rad x < 11) :
    High w (lat y - lat x) := by
  unfold lat
  rw [add_sub_add_comm]
  exact (square hw hy hr 1 (by decide)).add (square hw hy hr 2 (by decide))

private theorem root_diff (hw : 0 ≤ w) (hy : y ∈ disc w x) (hr : rad x < 11)
    (hu : u ∈ interval) :
    High w (root u y - root u x) := by
  unfold root
  rw [add_sub_add_comm, ← mul_sub]
  zprice [square hw hy hr 3 (by decide),latitude hw hy hr,cheap_mem hu]

private theorem same (hx : Inside x) (hy : y ∈ disc 0 x) :
    y 3 < 0 ↔ x 3 < 0 := by
  have h : High 0 (y 3 - x 3) := High.apply hy 3
  zprice +sign [h,hx.z_exact]

theorem disc_contract (hw : 0 ≤ w) (h : y ∈ disc w x)
    (hx : Inside x) (hy : Inside y) (hu : u ∈ interval) :
    contract u y ∈ disc w (contract u x) := by
  have hv (i) : High w (y i - x i) := High.apply h i
  refine high_pi_iff.mpr fun i => ?_
  change High w (contract u y i - contract u x i)
  rcases four i with hi|hi|hi|hi <;> subst i
  · exact hv 0
  · rw [x_c,x_c,← mul_sub]
    zprice [hv 1,cheap_mem hu]
  · rw [y_c,y_c,← mul_sub]
    zprice [hv 2,cheap_mem hu]
  · have s : contract u y 3 < 0 ↔ contract u x 3 < 0 := by
      rw [(hy.ok hu).z_neg,(hx.ok hu).z_neg]
      exact same hx (disc_anti hw h)
    have e := root_diff hw h hx.high hu
    rw [← (hy.ok hu).z_sq, ← (hx.ok hu).z_sq, sq_sub_sq] at e
    zprice +sign [(hx.maps hu).z_exact,s,e]

private theorem arc_contract [ElemTheory] {a : K → KV 4} (ha : Arc a)
    (hx : Inside (a 0)) (h : Set.MapsTo a delta (disc 0 (a 0))) (hu : u ∈ interval) :
    Arc (fun t => contract u (a t)) := by
  refine arc_pi_iff.mpr fun i => ?_
  rcases four i with hi|hi|hi|hi <;> subst i
  · exact ha.apply 0
  · exact (Arc.const u).mul (ha.apply 1)
  · exact (Arc.const u).mul (ha.apply 2)
  have hr : Arc (fun t => root u (a t)) :=
    ((ha.apply 3).pow _).add ((Arc.const _).mul
      (((ha.apply 1).pow _).add ((ha.apply 2).pow _)))
  have hs : Arc (fun t => (root u (a t)).sqrt) := by
    refine hr.sqrt (p := 0) ?_ (fun t ht => (root_diff le_rfl (h ht) hx.high hu).price)
    zprice +sign [show 1 < root u (a 0) from hx.ok hu]
  by_cases hn : a 0 3 < 0
  · exact hs.neg.congr (fun _ ht => by rw [z_c, ite_eq_left ((same hx (h ht)).mpr hn)])
  · exact hs.congr (fun _ ht => by rw [z_c, ite_eq_right ((same hx (h ht)).not.mpr hn)])

section
variable {A R : Type} [Reps A R] {S : Set A} {x : A → KV 4} {u : A → K}

theorem lifts_lat (hx : LiftsOn x S) : LiftsOn (fun t => lat (x t)) S :=
  ((hx.apply 1).pow _).add ((hx.apply 2).pow _)

theorem lifts_contract (hu : LiftsOn u S) (hx : LiftsOn x S) (h : ∀ t ∈ S, Inside (x t)) :
    LiftsOn (fun t => contract (u t) (x t)) S := by
  refine .pi fun i => ?_
  rcases four i with hi|hi|hi|hi <;> subst i
  · exact hx.apply 0
  · exact hu.mul (hx.apply 1)
  · exact hu.mul (hx.apply 2)
  have hr : LiftsOn (fun t => root (u t) (x t)) S :=
    ((hx.apply 3).pow _).add (((LiftsOn.const 1).sub (hu.pow 2)).mul (lifts_lat hx))
  have hs := (hx.apply 3).abs.div (hx.apply 3) (fun t ht => (h t ht).zn)
  refine (hs.mul hr.sqrt).congr ?_
  intro t ht
  dsimp only
  rw [z_c]
  split
  · rw [abs_of_neg ‹_›,neg_div,div_self (h t ht).zn, neg_one_mul]
  · rw [abs_of_nonneg (le_of_not_gt ‹_›),div_self (h t ht).zn, one_mul]

end

/-! ### Motion regularity -/

structure Spoke (w : ℝ) (r : Probes) (a : K → KV 4) : Prop where
  inside : ∀ t ∈ delta, Inside (a t)
  tracks : ∀ u ∈ interval, ∃ b, Rail w r b ∧ Arc b ∧ ∀ t ∈ delta, b t = contract u (a t)

variable {r : Probes} {a : K → KV 4}

theorem Spoke.path (ha : Spoke w r a) :
    ∃ b, Rail w r b ∧ Arc b ∧ ∀ t ∈ delta, b t = a t := by
  simpa only [unit] using ha.tracks 1 unit_mem

theorem Spoke.arc (ha : Spoke w r a) : Arc a := by
  obtain ⟨b, _, hb,e⟩ := ha.path
  exact hb.congr e

theorem Spoke.turn (ha : Spoke w r a) (hu : u ∈ interval) :
    Spoke w r (fun t => contract u (a t)) where
  inside t ht := (ha.inside t ht).maps hu
  tracks v hv := by
    obtain ⟨b,hb,hA,e⟩ := ha.tracks (u*v) (mul_mem hu hv)
    exact ⟨b,hb,hA,fun t ht =>
      (e t ht).trans (((ha.inside t ht).ok hu).comp v).symm⟩

theorem Spoke.of_disc [ElemTheory] (hw : 0 ≤ w) (ha : Arc a)
    (h : Set.MapsTo a delta (disc w x)) (hx : ∀ t ∈ delta, Inside (a t)) :
    Spoke w r a where
  inside := hx
  tracks u hu := by
    have h' : Set.MapsTo a delta (disc w (a 0)) := by
      rw [disc_eq (h zero_mem_delta)]
      exact h
    have h0 := hx _ zero_mem_delta
    have hc := arc_contract ha h0 (fun _ ht => disc_anti hw (h' ht)) hu
    exact ⟨_, .inl ⟨hc, contract u (a 0), fun t ht =>
      disc_contract hw (h' ht) h0 (hx t ht) hu⟩, hc, fun _ _ => rfl⟩

structure Good (w : ℝ) (r : Probes) (f : KV 4 → K) : Prop where
  lifts : LiftsOn f cap
  arc : ∀ {a}, Spoke w r a → Arc (fun t => f (a t))

variable {f g : KV 4 → K}

namespace Good

theorem hol [ElemTheory] (hf : Good w r f) (hw : 0 ≤ w) (hx : disc 0 x ⊆ cap) :
    HolAt f x :=
  ⟨w, fun _ ha h => hf.arc (.of_disc hw ha h (fun _ ht => hx (disc_anti hw (h ht))))⟩

theorem of_reg (hf : Regular w r f) : Good w r f where
  lifts := hf.lifts.mono (Set.subset_univ cap)
  arc ha := by
    obtain ⟨b,hb,_,e⟩ := ha.path
    exact (hf.arc hb).congr fun t ht => congrArg f (e t ht)

theorem coord (i : Fin 4) : Good w r (fun x => x i) where
  lifts := LiftsOn.id.apply i
  arc ha := ha.arc.apply i

theorem neg (hf : Good w r f) : Good w r (fun x => -f x) where
  lifts := hf.lifts.neg
  arc ha := (hf.arc ha).neg

theorem add (hf : Good w r f) (hg : Good w r g) : Good w r (fun x => f x + g x) where
  lifts := hf.lifts.add hg.lifts
  arc ha := (hf.arc ha).add (hg.arc ha)

theorem sub (hf : Good w r f) (hg : Good w r g) : Good w r (fun x => f x - g x) where
  lifts := hf.lifts.sub hg.lifts
  arc ha := (hf.arc ha).sub (hg.arc ha)

theorem mul (hf : Good w r f) (hg : Good w r g) : Good w r (fun x => f x * g x) where
  lifts := hf.lifts.mul hg.lifts
  arc ha := (hf.arc ha).mul (hg.arc ha)

theorem pow (hf : Good w r f) (n : ℕ) : Good w r (fun x => f x ^ n) where
  lifts := hf.lifts.pow n
  arc ha := (hf.arc ha).pow n

theorem div [ArcTheory] (hf : Good w r f) (hg : Good w r g)
    (h : ∀ x, Inside x → ExactPrice 0 (g x)) :
    Good w r (fun x => f x / g x) where
  lifts := hf.lifts.div hg.lifts fun x hx => (h x hx).ne_zero
  arc ha := (hf.arc ha).div (hg.arc ha) (fun t ht => (h _ (ha.inside t ht)).price)
    (h _ (ha.inside _ zero_mem_delta)).low

end Good

/-! ### Through a valve -/

private theorem lift_rad : Lifts rad :=
  (lifts_lat LiftsOn.id).add ((LiftsOn.id.apply 3).pow _)

private theorem detect : DetectOn Set.univ Inside :=
  let l : DetectOn Set.univ (fun x => 7 < rad x) := .lt (.const _) lift_rad
  let h : DetectOn Set.univ (fun x => rad x < 11) := .lt lift_rad (.const _)
  let z : DetectOn Set.univ (fun x : KV 4 => 1 < x 3^2) :=
    .lt (.const _) ((LiftsOn.id.apply 3).pow _)
  (l.and (h.and z)).congr (fun _ _ => ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩, fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩)

private def outside (x : KV 4) : Prop :=
  rad x < 7.05 ∨ 10.95 < rad x ∨ x 3^2 < 2

private theorem detect_out : DetectOn Set.univ outside :=
  .or (.lt lift_rad (.const _))
    (.or (.lt (.const _) lift_rad) (.lt ((LiftsOn.id.apply 3).pow _) (.const _)))

private theorem cover (x : KV 4) : Inside x ∨ outside x :=
  or_iff_not_imp_right.mpr fun h => by
    obtain ⟨l,h'⟩ := not_or.mp h
    obtain ⟨u,z⟩ := not_or.mp h'
    exact ⟨by karith [l], by karith [u], by karith [z]⟩

variable {deep ribbon larger : Set (KV 4)}
variable (v : Valve w r deep ribbon larger) (compact : larger ⊆ shell 0.30)

private theorem range (r : K) (hr : |r-3| ≤ 0.30) :
    7.05 ≤ r^2 ∧ r^2 ≤ 10.95 := by
  obtain ⟨l,u⟩ := abs_le.mp hr
  exact ⟨by karith [l,sq_nonneg (r-2.7)], by karith [u,l * u]⟩

include compact

private theorem in_range (hx : v.c x ≠ 0) :
    (7.05 ≤ rad x ∧ rad x ≤ 10.95) ∧ 2 ≤ x 3 ^ 2 :=
  ⟨radius x ▸ range _ (compact (v.support hx)),
    by karith [v.cap x hx, sq_abs (x 3),sq_nonneg (|x 3|-2)]⟩

private theorem safe (hx : v.c x ≠ 0) : ¬outside x :=
  let ⟨⟨l,h⟩,z⟩ := in_range v compact hx
  not_or.mpr ⟨l.not_gt,not_or.mpr ⟨h.not_gt,z.not_gt⟩⟩

theorem inside (hx : v.c x ≠ 0) : Inside x :=
  (cover x).resolve_right (safe v compact hx)

theorem room (hx : v.c x ≠ 0) : disc 0 x ⊆ cap := by
  have ht := (inside v compact hx).high
  intro y hy
  have hz := square le_rfl hy ht 3 (by decide)
  have hr : High 0 (rad y - rad x) := by
    unfold rad
    rw [add_sub_add_comm]
    exact (latitude le_rfl hy ht).add hz
  have sr : |rad y-rad x| < 0.05 := by zprice +sign [hr]
  have sz : |y 3^2-x 3^2| < 1 := by zprice +sign [hz]
  obtain ⟨⟨l,h⟩,z⟩ := in_range v compact hx
  exact ⟨by karith [l,abs_lt.mp sr], by karith [h,abs_lt.mp sr], by karith [z,abs_lt.mp sz]⟩

private theorem patch_lifts (hf : Good w r f) : Lifts (v.c * f) := by
  refine LiftsOn.glue₂ detect detect_out (fun x _ => cover x) ?_ ?_
  · exact (v.mask.lifts.mono (Set.subset_univ _)).mul (hf.lifts.mono (fun _ h => h.2))
  · exact (LiftsOn.const 0).congr (fun _ h => (mul_eq_zero_of_left
      (of_not_not (fun ne => safe v compact ne h.2)) _).symm)

variable [ArcTheory] [ElemTheory] {h : K} (hw : 0 ≤ w) (ht : Trackable h r)
include hw ht

private theorem spoke (ha : Rail w r a) (hu : u ∈ delta) (hne : v.c (a u) ≠ 0) :
    Spoke w r a := by
  have hcap : ∀ t ∈ delta, Inside (a t) := by
    intro t hd
    apply room v compact hne
    rw [disc_eq (ha.mem_disc hw ht hu)]
    exact ha.mem_disc hw ht hd
  rcases ha with ⟨ha, x, hx⟩|⟨b,hb,rfl⟩
  · exact .of_disc hw ha hx hcap
  · refine ⟨hcap,fun u' hu' => ?_⟩
    obtain ⟨c,hc,e⟩ := v.track b hb ⟨u,hu,hne⟩ u' hu'
    have hr : Rail w r (fun t => (c t).2) := .inr ⟨c,hc,rfl⟩
    exact ⟨_,hr,hr.arc ht,e⟩

theorem patch (hf : Good w r f) : Regular w r (v.c * f) := by
  refine .by_rail (patch_lifts v compact hf) (fun a ha => ?_)
  by_cases hz : ∀ t ∈ delta, v.c (a t) = 0
  · exact (Arc.const 0).congr (fun t hd => (mul_eq_zero_of_left (hz t hd) _).symm)
  obtain ⟨t,ht'⟩ := not_forall.mp hz
  obtain ⟨hd,hne⟩ := Classical.not_imp.mp ht'
  exact (v.mask.arc ha).mul (hf.arc (spoke v compact hw ht ha hd hne))

end

variable [Zoom]

/-- Bounded in the ordinary scale. -/
def Bounded (x : K) : Prop := ∃ c, |x| ≤ K.real c

namespace Bounded
variable {x y : K}

theorem price (hx : Bounded x) : Price 0 x := by
  obtain ⟨_,h⟩ := hx
  zprice +sign [h]

theorem of_le (hy : Bounded y) (h : |x| ≤ |y|) : Bounded x :=
  let ⟨_,e⟩ := hy; ⟨_,h.trans e⟩

theorem zero : Bounded 0 := ⟨0,by rw [abs_zero,map_zero]⟩

theorem one : Bounded 1 := ⟨1,by rw [abs_one,map_one]⟩

theorem neg (hx : Bounded x) : Bounded (-x) :=
  hx.of_le (abs_neg _).le

theorem add (hx : Bounded x) (hy : Bounded y) : Bounded (x+y) :=
  let ⟨a,h⟩ := hx
  let ⟨b,k⟩ := hy
  ⟨a+b,by rw [map_add]; exact (abs_add_le _ _).trans (add_le_add h k)⟩

theorem sub (hx : Bounded x) (hy : Bounded y) : Bounded (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem mul (hx : Bounded x) (hy : Bounded y) : Bounded (x*y) := by
  obtain ⟨a,h⟩ := hx
  obtain ⟨b,k⟩ := hy
  refine ⟨a*b,?_⟩
  rw [map_mul,abs_mul]
  exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

theorem div (hx : Bounded x) (hy : Bounded y⁻¹) : Bounded (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy

theorem sq (hx : Bounded x) : Bounded (x ^ 2) :=
  pow_two x ▸ hx.mul hx

theorem sum {ι : Type} (s : Finset ι) {f : ι → K} (h : ∀ i, Bounded (f i)) :
    Bounded (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

end Bounded

variable {x : KV 4} {w : ℝ} {r : Probes}

theorem Inside.bounded (hx : Inside x) (i : Fin 4) (hi : i ≠ 0) : Bounded (x i) :=
  ⟨4,by rw [map_ofNat]; exact (small hx.high i hi).le⟩

/-! ### A module of admissible functions -/

def Tiny : Option ℝ → K → Prop
  | none => Bounded
  | some p => Price p

/-- Admissible, bounded (`none`) or at a specified price. -/
structure Fair (w : ℝ) (r : Probes) (p : Option ℝ) (f : KV 4 → K) : Prop
    extends Good w r f where
  tiny : ∀ {x}, Inside x → Tiny p (f x)

namespace Tiny
variable {p : Option ℝ} {a b : K}

theorem zero : Tiny p 0 := by
  cases p
  · exact Bounded.zero
  · exact Price.zero

theorem neg (ha : Tiny p a) : Tiny p (-a) := by
  cases p
  · exact Bounded.neg ha
  · exact Price.neg ha

theorem add (ha : Tiny p a) (hb : Tiny p b) : Tiny p (a + b) := by
  cases p
  · exact Bounded.add ha hb
  · exact Price.add ha hb

theorem mul (ha : Tiny p a) (hb : Bounded b) : Tiny p (a * b) := by
  cases p
  · exact Bounded.mul ha hb
  · simpa only [add_zero,Tiny] using Price.mul ha hb.price

end Tiny

namespace Fair
variable {p : Option ℝ} {f g : KV 4 → K}

theorem const {c : K} (hc : Tiny p c) : Fair w r p (fun _ => c) :=
  ⟨⟨.const c, fun _ => .const c⟩,fun _ => hc⟩

theorem zero : Fair w r p (fun _ => 0) := const Tiny.zero

theorem one : Fair w r none (fun _ => 1) := const Bounded.one

theorem neg (hf : Fair w r p f) : Fair w r p (fun x => -f x) :=
  ⟨hf.toGood.neg,fun hx => (hf.tiny hx).neg⟩

theorem add (hf : Fair w r p f) (hg : Fair w r p g) :
    Fair w r p (fun x => f x + g x) :=
  ⟨hf.toGood.add hg.toGood,fun hx => (hf.tiny hx).add (hg.tiny hx)⟩

theorem sub (hf : Fair w r p f) (hg : Fair w r p g) :
    Fair w r p (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : Fair w r p f) (hg : Fair w r none g) :
    Fair w r p (fun x => f x * g x) :=
  ⟨hf.toGood.mul hg.toGood,fun hx => (hf.tiny hx).mul (hg.tiny hx)⟩

theorem mul' (hf : Fair w r none f) (hg : Fair w r p g) :
    Fair w r p (fun x => f x * g x) := by
  simpa only [mul_comm] using hg.mul hf

theorem sum {ι : Type} {s : Finset ι} {f : KV 4 → ι → K}
    (hf : ∀ i, Fair w r p (fun x => f x i)) : Fair w r p (fun x => ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

theorem coord (i : Fin 4) (hi : i ≠ 0) : Fair w r none (fun x => x i) :=
  ⟨.coord i,fun hx => hx.bounded i hi⟩

end Fair

def FairV (w : ℝ) (r : Probes) (p : Option ℝ) (f : KV 4 → KV 4) : Prop :=
  ∀ i, Fair w r p (fun x => f x i)

namespace FairV
variable {p : Option ℝ} {f : KV 4 → KV 4}

theorem lifts (hf : FairV w r p f) : LiftsOn f cap :=
  .pi fun i => (hf i).lifts

theorem arc (hf : FairV w r p f) {a} (ha : Spoke w r a) :
    Arc (fun s => f (a s)) :=
  arc_pi_iff.mpr fun i => (hf i).arc ha

theorem hol [ElemTheory] (hf : FairV w r p f) (hw : 0 ≤ w) (hx : disc 0 x ⊆ cap) :
    HolAt f x :=
  ⟨w, fun _ ha h => hf.arc (.of_disc hw ha h (fun _ ht => hx (disc_anti hw (h ht))))⟩

end FairV

abbrev axis (i : Fin 4) : KV 4 := Pi.single i 1

theorem fair_axis (i : Fin 4) : FairV w r none (fun _ => axis i) := by
  intro j
  unfold axis
  simp only [Pi.single_apply]
  split
  · exact Fair.one
  · exact Fair.zero

/-- Convenience interface for linearity. -/
def Lin {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module K A] [Module K B]
    (f : A → B) : Prop :=
  ∀ (a : K) (x y), f (a • x + y) = a • f x + f y

namespace Lin

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module K A] [Module K B] {f : A → B}

theorem add (h : Lin f) (x y) : f (x+y) = f x + f y := by simpa using h 1 x y

theorem zero (h : Lin f) : f 0 = 0 :=
  (add_eq_left.mp (by simpa using (h.add 0 0).symm : f 0 + f 0 = f 0))

theorem smul (h : Lin f) (a : K) (x) : f (a • x) = a • f x := by
  simpa only [add_zero,h.zero] using h a x 0

def map (h : Lin f) : A →ₗ[K] B where
  toFun := f
  map_add' := h.add
  map_smul' := h.smul

theorem sub (h : Lin f) (x y) : f (x-y) = f x - f y :=
  map_sub h.map _ _

theorem expansion {f : KV 4 → B} (h : Lin f) (x) :
    f x = ∑ i, x i • f (axis i) := by
  change h.map x = ∑ i, x i • h.map (axis i)
  have e : ∑ i, x i • axis i = x := by
    ext i
    simp [axis,Pi.single_apply]
  simpa only [map_sum,map_smul] using congrArg h.map e.symm

end Lin

/-! ### Size estimates -/

open ZoomCalc.Cart (size)

section
variable [GenericTheory]

private theorem abs_le_size (x : KV 4) (i : Fin 4) : |x i| ≤ size x :=
  by
    have h := Cart.abs_coord_le_size x
    exact h ⟨i, ()⟩

private theorem size_sum {ι : Type} (s : Finset ι) (f : ι → KV 4) :
    size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, size (f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty,Cart.size_zero,Finset.sum_empty]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (Cart.size_add_le ..).trans (add_le_add le_rfl ih)

private theorem size_bd (hx : ∀ i, Bounded (x i)) : Bounded (size x) := by
  have h : Bounded (∑ i, |x i|) :=
    .sum _ fun i => (hx i).of_le (abs_abs _).le
  refine h.of_le ?_
  rw [abs_of_nonneg (Cart.size_nonneg _)]
  refine Cart.size_le_iff.mpr ⟨abs_nonneg _, ?_⟩
  rintro ⟨i,_⟩
  exact (Finset.single_le_sum (f := fun i => |x i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (le_abs_self _)

private theorem size_lin {f : KV 4 → KV 4} (h : Lin f) (x) :
    size (f x) ≤ (∑ i, size (f (axis i))) * size x := by
  rw [h.expansion x,mul_comm,Finset.mul_sum]
  refine (size_sum ..).trans (Finset.sum_le_sum (fun i _ => ?_))
  rw [Cart.size_smul]
  exact mul_le_mul_of_nonneg_right (abs_le_size ..) (Cart.size_nonneg _)

end

open Set

private theorem int_bd [GenericTheory] [IntegrationTheory] {a b : K} {f : K → K}
    (ha : Bounded a) (hb : Bounded b) (hf : LiftsOn f (uIcc a b))
    (h : ∀ t ∈ uIcc a b, Bounded (f t)) :
    Bounded (∫ᶻ t in a..b, f t) := by
  have hf' : LiftsOn f (boxZ a b).set := by rw [boxZ_set_k]; exact hf
  rcases size_integralZ_le_or_zero hf' with e | ⟨t,ht,g⟩
  · exact e.symm ▸ Bounded.zero
  rw [boxZ_set_k] at ht
  rw [boxZ_mass_k, Cart.size_k, Cart.size_k, ← abs_mul] at g
  exact ((hb.sub ha).mul (h t ht)).of_le g

/-! ### Euler equation

Solve
`∂_E y + (n+1) y = f + M u y`, where `E` generates the contractions,
`u` scales linearly on rays, and `M` is a field of bilinear maps.

Desingularize: on the ray through x write the unknown as
`Y(t) = t^(n+1) y(contract t x)`.
-/

structure Euler where
  n : ℕ
  f : KV 4 → KV 4
  u : KV 4 → KV 4
  M : KV 4 → KV 4 → KV 4 → KV 4
  left : ∀ x v, Lin (fun z => M x z v)
  right : ∀ x z, Lin (M x z)
  scale : ∀ t x, u (contract t x) = t • u x

namespace Euler
variable (e : Euler) {p : ℝ}

structure Ready (w : ℝ) (r : Probes) (p : ℝ) : Prop where
  f : FairV w r (some p) e.f
  u : FairV w r none e.u
  M : ∀ z v, FairV w r none z → FairV w r none v →
    FairV w r none (fun x => e.M x (z x) (v x))

def rhs (x : KV 4) (t : K) (v : KV 4) : KV 4 :=
  t^e.n • e.f (contract t x) + e.M (contract t x) (e.u x) v

def path (x : KV 4) : K → KV 4 := flowZ (e.rhs x) 0 0

/-- Solution. -/
def y (x : KV 4) : KV 4 := e.path x 1

theorem init (x : KV 4) : e.path x 0 = 0 := flowZ_self ..

private theorem formula (x z v : KV 4) :
    e.M x z v = ∑ i, v i • ∑ j, z j • e.M x (axis j) (axis i) := by
  conv => lhs; rw [(e.right x z).expansion]
  exact Finset.sum_congr rfl (fun i _ => congrArg (v i • ·) ((e.left x (axis i)).expansion _))

namespace Ready
variable {e} (h : e.Ready w r p)
include h

private theorem basis (i j) : FairV w r none (fun x => e.M x (axis i) (axis j)) :=
  h.M _ _ (fair_axis _) (fair_axis _)

section
variable {A R : Type} [Reps A R] {s : Set A} {x z v : A → KV 4} {t : A → K}

private theorem lifts_M (hx : LiftsOn x s) (hc : MapsTo x s cap)
    (hz : LiftsOn z s) (hv : LiftsOn v s) :
    LiftsOn (fun a => e.M (x a) (z a) (v a)) s := by
  conv => lhs; intro a; rw [formula]
  exact .sum (fun i _ => (hv.apply i).smul
    (.sum fun j _ => (hz.apply j).smul ((h.basis j i).lifts.comp hx hc)))

private theorem lifts_rhs (hx : LiftsOn x s) (hc : ∀ a ∈ s, Inside (x a))
    (ht : LiftsOn t s) (ho : ∀ a ∈ s, OK (t a) (x a)) (hv : LiftsOn v s) :
    LiftsOn (fun a => e.rhs (x a) (t a) (v a)) s :=
  let hl := lifts_contract ht hx hc
  let hm : MapsTo (fun a => contract (t a) (x a)) s cap :=
    fun a ha => (ho a ha).maps (hc a ha)
  ((ht.pow _).smul (h.f.lifts.comp hl hm)).add
    (h.lifts_M hl hm (h.u.lifts.comp hx (fun a => hc a)) hv)

end

private theorem arc_rhs {a} (ha : Spoke w r a) {t} (ht : t ∈ interval)
    {v : K → KV 4} (hv : Arc v) :
    Arc (fun s => e.rhs (a s) t (v s)) := by
  have hc := ha.turn ht
  refine ((Arc.const (t^e.n)).smul (h.f.arc hc)).add ?_
  conv => arg 1; intro s; rw [formula]
  exact .sum fun i _ => (hv.apply i).smul
    (.sum fun j _ => ((h.u.arc ha).apply j).smul ((h.basis j i).arc hc))

variable [GenericTheory] [IntegrationTheory]

private theorem soft (hx : Inside x) (I : Set K)
    (ho : ∀ t ∈ I, OK t x) (hb : ∀ t ∈ I, Bounded t) :
    ∃ L, FlowSoftZ (e.rhs x) I (fun _ => univ) L := by
  let L t := ∑ i, size (e.M (contract t x) (e.u x) (axis i))
  have maps : MapsTo (fun t => contract t x) I cap :=
    fun t ht => (ho t ht).maps hx
  have lifts : LiftsOn L I := .sum fun i _ =>
    Cart.lifts_size.comp (h.lifts_M (lifts_contract .id (.const x) (fun _ _ => hx))
      maps (.const _) (.const _)) (mapsTo_univ _ _)
  refine ⟨_,.of_limited ?_ ?_ lifts (fun _ _ =>
    Finset.sum_nonneg fun _ _ => Cart.size_nonneg _) ?_⟩
  · exact h.lifts_rhs (.const _) (fun _ _ => hx) (.fst .id)
      (fun _ ht => ho _ ht.1) (.snd .id)
  · intro t _ v _ v' _
    unfold rhs
    rw [add_sub_add_left_eq_sub, ← (e.right _ _).sub]
    exact size_lin (e.right _ _) _
  · intro a b hs
    apply int_bd (hb _ (hs left_mem_uIcc)) (hb _ (hs right_mem_uIcc)) (lifts.mono hs)
    intro t ht
    have hu : FairV w r none (fun _ => e.u x) :=
      fun i => Fair.const ((h.u i).tiny hx)
    exact Bounded.sum _ fun i =>
      size_bd (fun j => (h.M _ _ hu (fair_axis i) j).tiny (maps (hs ht)))

end Ready

private theorem base_eq : uIcc (0 : K) 1 = interval :=
  uIcc_of_le zero_le_one

private def span (x : KV 4) : Set K := {t | 0 ≤ t ∧ t ≤ 2 ∧ OK t x}

private theorem bd {t} (ht : t ∈ span x) : Bounded t :=
  ⟨2,by rw [abs_of_nonneg ht.1,map_ofNat]; exact ht.2.1⟩

private theorem base_sub (hx : Inside x) : uIcc 0 1 ⊆ span x := by
  rw [base_eq]
  exact fun _ ht => ⟨ht.1,ht.2.trans (by karith),hx.ok ht⟩

private theorem conn (x : KV 4) : (span x).OrdConnected := by
  constructor
  intro a ha b hb c hc
  have l := ha.1.trans hc.1
  refine ⟨l,hc.2.trans hb.2.1,hb.2.2.trans_le ?_⟩
  have hsq := pow_le_pow_left₀ l hc.2 2
  unfold root
  karith [hsq * (lat_nonneg x)]

private theorem scale_sub {t} (ht : t ∈ span x) (hx : Inside x) :
    MapsTo (fun s => t*s) (uIcc 0 1) (span x) := by
  rw [base_eq]
  exact fun _ hs => ⟨mul_nonneg ht.1 hs.1,
    (mul_le_of_le_one_right ht.1 hs.2).trans ht.2.1, ht.2.2.mul hx hs⟩

private theorem near_span [ArcTheory] (hx : Inside x) : NearZ 1 (span x) := by
  have lo : ∀ᶠ t in nhdsZ (1 : K), -2 < -t := lower (.neg .id) (by karith)
  exact (hx.near.and lo).mono
    (fun _ ht => ⟨ht.1.2.le,(neg_lt_neg_iff.mp ht.2).le, ht.1.1⟩)

namespace Ready
variable [GenericTheory] [IntegrationTheory] {e} (h : e.Ready w r p)
include h

private theorem soft_span (hx : Inside x) :
    ∃ L, FlowSoftZ (e.rhs x) (span x) (fun _ => univ) L :=
  h.soft hx _ (fun _ ht => ht.2.2) (fun _ => bd)

variable [SolveTheory]

private theorem flow (hx : Inside x) : FlowZ (e.rhs x) (e.path x) (span x) :=
  let ⟨_,hl⟩ := h.soft_span hx
  hl.toFlowLipZ.ivp (conn x) (base_sub hx left_mem_uIcc) 0

private theorem price (hx : Inside x) : ∀ t ∈ span x, Price p (e.path x t) := by
  obtain ⟨_,hl⟩ := h.soft_span hx
  have h0 := base_sub hx left_mem_uIcc
  have H := hl.price_defect_iff (p := p) (conn x) h0 (h.flow hx).toSolvesZ
    (fun _ _ => trivial) (.const 0) (fun _ _ => trivial)
  simp only [defectZ,init,sub_zero] at H
  refine H.mp fun t ht => Price.zero.sub ?_
  have hs : (boxZ 0 t).set ⊆ span x := by
    rw [boxZ_set_k]; exact (conn x).uIcc_subset h0 ht
  rw [← zero_add p]
  refine price_integralZ_finite ?_ ?_ (fun s hm => ?_)
  · rw [boxZ_mass_k,sub_zero]
    exact (bd ht).price
  · exact h.lifts_rhs (.const x) (fun _ _ => hx) .id
      (fun _ hu => (hs hu).2.2) (.const 0)
  · rw [rhs,(e.right _ _).zero,add_zero]
    have hf : Price p (e.f (contract s x)) :=
      price_pi_iff.mpr fun i => (h.f i).tiny ((hs hm).2.2.maps hx)
    zprice [hf,(bd (hs hm)).price]

private theorem lifts : LiftsOn e.y cap := by
  refine liftsOn_flowZ (a := fun _ => 0) (D := fun _ _ => univ) (y := e.path)
    (fun _ hx => (h.flow hx).mono (base_sub hx)) ?_ ?_ (.const _) ?_ (.const 1)
  · exact h.lifts_rhs (.fst .id) (fun _ ht => ht.1) (.fst (.snd .id))
      (fun _ ht => (base_sub ht.1 ht.2.1).2.2) (.snd (.snd .id))
  · exact fun _ _ => ⟨1,zero_lt_one,fun _ _ _ _ => trivial⟩
  · simp only [init]
    exact .const _

private theorem arc {a} (ha : Spoke w r a) : Arc (fun s => e.y (a s)) := by
  refine arc_solution (a := 0) (b := 1) (d := p-1) (y := fun s => e.path (a s))
    (F := fun s => e.rhs (a s)) (c := fun _ _ => 0)
    ?_ ?_ (fun _ _ => .const _) ?_ (fun _ _ => .const _) ?_ ?_
  · intro s hs
    have hx := ha.inside s hs
    exact (h.flow hx).toSolvesZ.mono (base_sub hx)
  · intro s hs
    have hx := ha.inside s hs
    obtain ⟨_,hl⟩ := h.soft_span hx
    exact ⟨_,hl.mono (base_sub hx) (fun _ _ => subset_univ _)⟩
  · intro s hs t ht
    have hx := ha.inside s hs
    show High (p-1) (e.path (a s) t - 0)
    zprice [h.price hx t (base_sub hx ht)]
  · rw [base_eq]
    exact fun _ ht _ hv _ => h.arc_rhs ha ht hv
  · simp only [init]
    exact .const _

theorem fair : FairV w r (some p) e.y := fun i =>
  ⟨⟨h.lifts.apply i, fun ha => (h.arc ha).apply i⟩, fun hx =>
    (h.price hx 1 (base_sub hx right_mem_uIcc)).apply i⟩

end Ready

/-! ### Intertwining and ray identity -/

private theorem map_solution {F G : K → KV 4 → KV 4} {v : K → KV 4} {I : Set K}
    (L : KV 4 →ₗ[K] KV 4) (hv : SolvesZ F v I)
    (h : ∀ t ∈ I, ∀ z, L (F t z) = G t (L z)) :
    SolvesZ G (fun t => L (v t)) I where
  lifts := hv.lifts.linear L
  lifts_rhs := (hv.lifts_rhs.linear L).congr fun t ht => h t ht _
  sub hs := by
    rw [← map_sub, hv.sub hs, map_integralZ]
    apply integralZ_congr'
    rw [boxZ_set_k]
    exact fun t ht => h t (hs ht) _

namespace Ready
variable [GenericTheory] [IntegrationTheory] [SolveTheory] {e} (h : e.Ready w r p)
include h

theorem intertwine {x'} (hx : Inside x) (hx' : Inside x') (L : KV 4 →ₗ[K] KV 4)
    (hf : ∀ t ∈ interval, L (e.f (contract t x)) = e.f (contract t x'))
    (hM : ∀ t ∈ interval, ∀ v, L (e.M (contract t x) (e.u x) v) =
      e.M (contract t x') (e.u x') (L v)) :
    L (e.y x) = e.y x' := by
  refine (h.flow hx').unique (base_sub hx') (map_solution L
    ((h.flow hx).toSolvesZ.mono (base_sub hx)) ?_) (by rw [init,init,map_zero])
  rw [base_eq]
  intro t ht v
  rw [rhs,rhs,map_add,map_smul,hf t ht,hM t ht]

private theorem cocycle (hx : Inside x) {t} (ht : t ∈ span x) :
    t^(e.n+1) • e.y (contract t x) = e.path x t := by
  have ho := ht.2.2
  have hc := ho.maps hx
  have affine : MapsTo (fun s => 0 + s*t) (uIcc 0 1) (span x) := by
    simpa only [zero_add,mul_comm _ t] using scale_sub ht hx
  have flow := FlowZ.affine (h.flow hx) affine
  simp only [zero_add,mul_comm _ t] at flow
  let L : KV 4 →ₗ[K] KV 4 := t^(e.n+1) • LinearMap.id
  suffices L (e.path (contract t x) 1) = e.path x (t * 1) by
    rw [mul_one] at this; exact this
  refine flow.unique (Subset.rfl) (map_solution L
    ((h.flow hc).toSolvesZ.mono (base_sub hc)) ?_) (by rw [mul_zero,init,init,map_zero])
  intro s _ v
  simp only [L,LinearMap.smul_apply,LinearMap.id_apply,rhs,ho.comp,e.scale]
  have m := (e.left (contract (t*s) x) v).smul t (e.u x)
  rw [m,(e.right _ _).smul]
  simp only [smul_add,smul_smul,pow_succ,mul_pow,mul_assoc,mul_left_comm]

theorem equation [ElemTheory] [ArcTheory] (hw : 0 ≤ w) (hx : disc 0 x ⊆ cap) :
    ((e.n : K)+1) • e.y x + difZ e.y x (velocity x) =
      e.f x + e.M x (e.u x) (e.y x) := by
  have he : HolAt e.y (contract 1 x) := by rw [unit]; exact h.fair.hol hw hx
  have hi : Inside x := hx (NearZ.disc 0 x).mem
  have d := ((HasDifZ.id (x := (1 : K)) (v := 1)).pow (e.n+1)).smul
    (hi.deriv.comp he)
  simp [unit] at d
  have eq : ∀ᶠ t in nhdsZ 1, t^(e.n+1) • e.y (contract t x) = e.path x t :=
    Filter.mem_of_superset (mem_nhdsZ.mpr (near_span hi))
      (fun _ ht => h.cocycle hi ht)
  have H := (h.flow hi).toSolvesZ.hasDifZ (near_span hi)
  simpa [rhs, unit, y] using (d.congr eq).difZ.symm.trans H.difZ

end Ready
end Euler

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Cap
