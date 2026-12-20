module
public import OAI.NumberTheory.BSD.AG.Curve.Point
public import OAI.NumberTheory.BSD.AG.Curve.Degree
public import OAI.NumberTheory.BSD.AG.Curve.Geometry
import OAI.NumberTheory.BSD.AG.Curve.Lift
public import OAI.NumberTheory.BSD.AG.Curve.InternalDegree
import OAI.NumberTheory.BSD.AG.Curve.MonProof

/-!
# Rigidity

For function rigidity use section calculation (bad points trivial).
For splitting, we reduce to a two-variable map f vanishing on the
axes.

* Fix the second point to be an infinitesimal deformation of zero.
  Then f in the first variable vanishes at all field points. Hence Z
  of its image is a nonunit everywhere, thus an ordinary regular
  function. So f is zero, by function rigidity.
* Thus f vanishes on the loci Z^n = 0 in the second variable. By
  Cartier and degree theory it follows that f vanishes on all field
  points, hence vanishes.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)
open scoped Ring

variable [Model.CartierAPI] [CoordAPI] [ThetaAPI] {E F G : Geo} {S : Space} {R : LR}

theorem const_of_reg' {t : Val (Curve.over E S)} (h : Reg t) (s : S R) (p : Curve E R) :
    t (s,p) = t (s,0) :=
  (publicModel E).const_of_reg h s p

/-- In a family of pointed maps, vanishing may be tested over fields. -/
public theorem pointed_zero
    (g : Hom (Curve.over E S) (Curve G))
    (h : ∀ ⦃R : LR⦄ (s : S R), g (s,0) = 0)
    (k : ∀ (K : Type) [Field K] (p : Curve.over E S (LR.of K)), g p = 0)
    (p : Curve.over E S R) : g p = 0 := by
  have ht : (θ G).pull g = 0 := by
    refine θ_pull_of_nonunit g ?_
    intro T q hq
    let i : T →+* IsLocalRing.ResidueField T := IsLocalRing.residue T
    apply (hq.map i).ne_zero
    apply (hasRep_map (g q) (S := LR.of (IsLocalRing.ResidueField T)) i).zero_iff.mp
    rw [← g.naturality]
    exact k (IsLocalRing.ResidueField T) _
  have t := section_pull_Z g
  rw [ht, Line.zero_section_iff] at t
  exact Z_eq_zero.mp ((const_of_reg' t p.1 p.2).trans (Z_eq_zero.mpr (h p.1)))

namespace Rigidity

variable (f : Hom (Curve.over F (Curve.over E S)) (Curve G))
    (he : ∀ ⦃R : LR⦄ (s : S R) (q : Curve F R), f ((s,0),q) = 0)
    (hf : ∀ ⦃R : LR⦄ (s : S R) (p : Curve E R), f ((s,p),0) = 0)

include he hf

theorem infinitesimal (s : S R) (p : Curve E R) (q : Curve F R)
    (hq : IsNilpotent (Z F q)) : f ((s,p),q) = 0 := by
  let g := f.comp ((bc E (test s)).pair ((test q).comp (Hom.fst _ _)))
  have e : g (atPt p) = f ((s,p),q) := by simp [g, atPt]
  rw [← e]
  apply pointed_zero g (fun _ i => he _ _)
  rintro K _ ⟨i,x⟩
  have z : test q i = 0 := (hasRep_map q i).zero_iff.mpr ((hq.map i).eq_zero)
  change f ((_,x), test q i) = 0
  rw [z]
  exact hf _ _

variable [Model.FieldAPI]

open Model

omit he hf [CoordAPI] [ThetaAPI] in
theorem zero_of_flat {m : Model E} {K : Type} [Field K] [Smooth E K]
    {L : Line (m.over (Spec K))} {t} (ht : L.Section t)
    (hz : ∀ ⦃R : LR⦄ (q : m.over (Spec K) R), IsNilpotent (m.z q.2) → t q = 0) :
    t = 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (deg L)
  have hc := CartierAPI.cartier_pow (good_spec E K) (m.thetaDiv _) n
  obtain ⟨u,hu,rfl⟩ := hc.divide ht (fun _ q h => hz q ⟨n,h⟩)
  have : u = 0 := by
    by_contra h
    have := (m.field K).nonneg hu h
    rw [deg_sub, deg_nsmul, deg_theta, mul_one] at this
    exact (sub_neg.mpr hn).not_ge this
  rw [this, mul_zero]

theorem zero (s : S R) (p : Curve E R) (q : Curve F R) : f ((s,p),q) = 0 := by
  apply pointed_zero f (fun _ x => hf x.1 x.2)
  rintro K _ ⟨x,y⟩
  by_cases h : Smooth F K
  · let g := f.comp (bc F (test x))
    have z : g.val (Z G) = 0 := zero_of_flat (m := publicModel F) (section_pull_Z g)
      (fun _ q h => Z_eq_zero.mpr
        (infinitesimal f he hf (test x q.1).1 (test x q.1).2 q.2 h))
    have : g (atPt y) = 0 := Z_eq_zero.mp (congrArg (Val.eval (atPt y)) z)
    simpa only [g, Hom.comp_apply, bc_atPt] using this
  · rw [eq_zero_of_bad h y]
    exact hf x.1 x.2

end Rigidity

public theorem rigidAPI [Model.FieldAPI] : RigidAPI where
  global x := O.ext (Val.ext _ _ (fun p => (const_of_reg' x.reg p.1 p.2).symm))
  square {E F G S} f {R} s p q := by
    let u := bc F ((origin E S).comp (Hom.fst _ (Curve E)))
    let v := (origin F (Curve.over E S)).comp (Hom.fst _ (Curve F))
    let g := f + f.comp (v.comp u) - (f.comp v + f.comp u)
    have eq {R : LR} (s : S R) (p : Curve E R) (q : Curve F R) :
        g ((s,p),q) = 0 ↔
          f ((s,p),q) + f ((s,0),0) = f ((s,p),0) + f ((s,0),q) :=
      sub_eq_zero
    exact (eq s p q).mp (Rigidity.zero g
      (fun _ t r => (eq t 0 r).mpr (add_comm _ _))
      (fun _ t r => (eq t r 0).mpr rfl) s p q)

end OAI.NumberTheory.BSD.AG.Curve

/-!
# Comparison with Mathlib's additive group

Extract the center relation from a section vanishing at as many
distinct points as the degree. The vertical and chord lines give
the group identities for distinct intersections; this already
determines the entire group law by translation.

Also proves the inversion coordinate formula over rings. The
coordinate candidate and actual inversion agree over fields
(by the Mathlib comparison), so their difference is everywhere
in the stratum where Z is a nonunit. This means Z evaluated at
this difference is a global function and therefore constant.
-/

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)
open scoped Ring

variable {E : Geo} {K : Type} [Field K] [Smooth E K]
variable [CoordAPI] [RRAPI] [DivisorAPI]

/-- A full set (cardinality equals degree) of distinct rational zeros sums to the center. -/
public theorem sum_zeros {L : Line (Curve.over E (Spec K))} {s} (hs : L.Section s)
    (hne : s ≠ 0) (t : Finset (Curve E (LR.of K))) (hd : degree L = t.card)
    (hz : ∀ p ∈ t, s (atPt p) = 0) :
    ∑ p ∈ t, p = center L := by
  classical
  induction t using Finset.induction_on generalizing L s with
  | empty =>
    obtain ⟨u,rfl⟩ := RRAPI.unit hs hne (by simpa using hd)
    simpa using center_iso (show Line.Iso 0 L from ⟨u,by rwa [sub_zero]⟩)
  | @insert p t hp ih =>
    obtain ⟨v,hv,rfl⟩ := divide_atPt p hs (hz p (by simp))
    rw [Finset.card_insert_of_notMem hp] at hd
    rw [Finset.sum_insert hp, ih hv (fun e => hne (by rw [e, mul_zero]))
      (by simp [hd]), center_sub, RRAPI.center_point, test_id, add_sub_cancel]
    intro q hq
    have e := hz q (Finset.mem_insert_of_mem hq)
    have hn : q ≠ p := fun h => hp (h ▸ hq)
    exact (mul_eq_zero (M₀ := K)).mp e |>.resolve_left (mt (pointZ_atPt ..).mp hn)

namespace Comparison

open Filter
open WeierstrassCurve

local notation "W" => WeierstrassCurve.toAffine (Geo.over E K)
local notation "P" => Curve E (LR.of K)
local notation "g" => barePoint E K

/-! ## For both vertical and chord sections -/

def HasZeros (n : ℕ) (f : P → K) : Prop :=
  ∃ s, (n • θOver E (Spec K)).Section s ∧ ∀ p, f p = s (atPt p)

variable {n : ℕ} {f : Curve E (LR.of K) → K}

theorem HasZeros.sum (h : HasZeros n f) (hf : f 0 ≠ 0) (t : Finset P)
    (hd : t.card = n) (hz : ∀ p ∈ t, f p = 0) :
    ∑ p ∈ t, p = 0 := by
  obtain ⟨s,hs,e⟩ := h
  rw [sum_zeros hs (fun k => hf (by rw [e,k]; rfl)) t (by simp [hd])
      (fun p hp => (e p).symm.trans (hz p hp))]
  simp

theorem HasZeros.avoid (h : HasZeros n f) (hf : f 0 ≠ 0) :
    ∀ᶠ p : (W).Point in cofinite, f (g p) ≠ 0 := by
  obtain ⟨s,hs,e⟩ := h
  have hne : s ≠ 0 := fun k => hf (by rw [e,k]; rfl)
  simp only [e]
  rw [eventually_cofinite]
  simp only [not_not, ne_eq]
  exact (zeros_finite hs hne).preimage (barePoint_injective E K).injOn

variable (E) [ThetaAPI]

def vertical (a : K) (p : P) : K := X E p - a * (Z E p)^2

def chord (a b m : K) (p : P) : K :=
  Y E p - (m * (vertical E a p * Z E p) + b * Z E p ^ 3)

omit [CoordAPI] [RRAPI] [DivisorAPI] [Smooth E K] in
theorem hasVertical (a : K) : HasZeros 2 (vertical E a) :=
  let k := Hom.snd (Spec K) (Curve E)
  ⟨_,(section_pull_X k).sub (((section_pull_Z k).pow 2).smul a),fun _ => rfl⟩

omit [CoordAPI] [RRAPI] [DivisorAPI] [Smooth E K] in
theorem hasChord (a b m : K) : HasZeros 3 (chord E a b m) := by
  obtain ⟨s,hs,e⟩ := hasVertical E a
  have hz := section_ZOver E (Spec K)
  have hm := (hs.mul hz).smul m
  rw [← succ_nsmul] at hm
  refine ⟨_,(section_pull_Y (Hom.snd _ _)).sub (hm.add ((hz.pow 3).smul b)),fun p => ?_⟩
  rw [chord, e]
  rfl

section
omit [RRAPI] [DivisorAPI] [ThetaAPI]

omit [Smooth E K] in
theorem vertical_o (a : K) : vertical E a (0 : P) ≠ 0 := by
  simp [vertical]

omit [Smooth E K] in
theorem chord_o (a b m : K) : chord E a b m (0 : P) ≠ 0 := by
  simp [chord]

theorem vertical_at (a : K) {x y} (h : (W).Nonsingular x y) :
    vertical E a (g (.some _ _ h)) = x-a := by
  obtain ⟨hz,hx,-⟩ := barePoint_some E K h
  rw [vertical, hx, hz, one_pow, mul_one]

theorem chord_at (a b m : K) {x y} (h : (W).Nonsingular x y) :
    chord E a b m (g (.some _ _ h)) = y-(m*(x-a)+b) := by
  obtain ⟨hz,-,hy⟩ := barePoint_some E K h
  rw [chord, vertical_at, hy, hz, mul_one, one_pow, mul_one]

end

variable (K) [DecidableEq K]

omit [DecidableEq K] in
theorem ne_neg : ∀ᶠ p : (W).Point in cofinite, -p ≠ p := by
  filter_upwards [(hasChord (K := K) E 0 0 0).avoid (chord_o E 0 0 0),
    eventually_cofinite_ne (0 : (W).Point)] with p hp hp' e
  cases p with
  | zero => exact hp' rfl
  | some x y h =>
    rw [chord_at] at hp
    rw [Affine.Point.neg_some, Affine.Point.some.injEq, negY] at e
    have : y = 0 := (Smooth.two E K).mul_right_eq_zero.mp
      (by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp e.2)
    simp [this] at hp

theorem distinct (p : (W).Point) : ∀ᶠ q in cofinite, q ≠ -(p+q) := by
  by_cases h : ∃ q, q = -(p+q)
  · obtain ⟨t,ht⟩ := h
    have hi : Function.Injective (fun q => q - t) := fun _ _ => sub_left_inj.mp
    filter_upwards [hi.tendsto_cofinite.eventually (ne_neg E K)] with q hq e
    exact hq (calc
      -(q-t) = -(-(p+q) - -(p+t)) := congrArg _ (congrArg₂ (· - ·) e ht)
      _ = q-t := by abel)
  · exact Eventually.of_forall (fun q e => h ⟨q,e⟩)

omit [DecidableEq K] in
theorem neg : ∀ᶠ q : (W).Point in cofinite, g (-q) = -g q := by
  classical
  filter_upwards [ne_neg E K, eventually_cofinite_ne (0 : (W).Point)] with q h h0
  have hne : g (-q) ≠ g q := (barePoint_injective E K).ne h
  cases q with
  | zero => exact (h0 rfl).elim
  | some x y hp =>
    apply eq_neg_of_add_eq_zero_left
    have := (hasVertical E x).sum (vertical_o E x)
      {g (-.some x y hp), g (.some x y hp)}
      (by simp only [Finset.card_pair hne])
      (by simp [Affine.Point.neg_some, vertical_at])
    exact (Finset.sum_pair hne).symm.trans this

variable {E K}

theorem triple (p q : (W).Point) (a b : K)
    (hp : (∃ h, p = .some a b h))
    (hq : q ≠ 0) (hv : vertical E a (g q) ≠ 0)
    (hpq : p ≠ q) (hpr : p ≠ -(p+q)) (hqr : q ≠ -(p+q)) :
    g p + (g q + g (-(p+q))) = 0 := by
  classical
  obtain ⟨m,h₁,h₂,h₃⟩ : ∃ m,
      chord E a b m (g p) = 0 ∧ chord E a b m (g q) = 0 ∧
      chord E a b m (g (-(p+q))) = 0 := by
    obtain ⟨hp',rfl⟩ := hp
    cases q with
    | zero => exact (hq rfl).elim
    | some x y h =>
      rw [vertical_at] at hv
      have ne : a ≠ x := (sub_ne_zero.mp hv).symm
      refine ⟨(W).slope a x b y, by simp [chord_at], ?_, ?_⟩
      · rw [chord_at, Affine.slope_of_X_ne ne, ← neg_sub a x, mul_neg,
          div_mul_cancel₀ _ (sub_ne_zero.mpr ne)]
        abel
      · rw [Affine.Point.add_of_X_ne' ne, neg_neg, chord_at]
        simp only [Affine.negAddY, sub_self]
  let r := -(p+q)
  have hpr' : g p ≠ g r := (barePoint_injective E K).ne hpr
  have hpq' : g p ≠ g q := (barePoint_injective E K).ne hpq
  have hqr' : g q ≠ g r := (barePoint_injective E K).ne hqr
  have hp' : g p ∉ ({g q, g r} : Finset P) := by simp [hpq', hpr']
  have := (hasChord E a b m).sum (chord_o E a b m) {g p,g q,g r}
    (by rw [Finset.card_insert_of_notMem hp', Finset.card_pair hqr'])
    (by simpa [h₁,h₂,r] using h₃)
  rwa [Finset.sum_insert hp', Finset.sum_pair hqr'] at this

theorem chord_add (p : (W).Point) :
    ∀ᶠ q in cofinite, g (p+q) = g p + g q := by
  rcases (show p = 0 ∨ ∃ a b h, p = .some a b h from
    by cases p; exact .inl rfl; exact .inr ⟨_,_,_,rfl⟩) with rfl|⟨a,b,h,e⟩
  · simp
  have ht := (add_right_injective p).tendsto_cofinite
  filter_upwards [eventually_cofinite_ne 0, eventually_cofinite_ne p,
    (hasVertical E a).avoid (vertical_o E a), distinct E K p,
    ht.eventually (eventually_cofinite_ne (-p)), ht.eventually (neg E K)]
    with q hq hqp hv hd hd' hn
  have hpr : p ≠ -(p+q) := fun eq =>
    hd' (Eq.trans (neg_neg _).symm (congrArg _ eq.symm))
  have := triple p q a b ⟨h,e⟩ hq hv hqp.symm hpr hd
  rwa [← add_assoc, hn, ← sub_eq_add_neg, sub_eq_zero, eq_comm] at this

variable (E K)

theorem additive [GeometryAPI] [IsAlgClosed K] : BareAdditive E K := by
  have : Infinite P := GeometryAPI.infinite E K
  have : Infinite (W).Point := Infinite.of_surjective g (barePoint_surjective E K)
  intro p q
  obtain ⟨r,h₁,h₂,h₃⟩ := ((chord_add (p+q)).and ((chord_add q).and
    ((add_right_injective q).tendsto_cofinite.eventually (chord_add p)))).exists
  rw [add_assoc, h₃, h₂, ← add_assoc] at h₁
  exact add_right_cancel h₁.symm

end Comparison

public theorem pointAPI [ThetaAPI] [GeometryAPI] : PointAPI where
  additive E K _ _ _ := by
    classical
    have := Smooth.baseChange E K (AlgebraicClosure K)
    exact bareAdditive_desc E K (AlgebraicClosure K) (algebraMap _ _) (Comparison.additive E _)

end OAI.NumberTheory.BSD.AG.Curve

namespace OAI.NumberTheory.BSD.AG.Curve
open RankCircuits.EC (Geo)

variable [CoordAPI] [ThetaAPI] [Model.CartierAPI] [PointAPI] {E : Geo} {R : LR}

omit [PointAPI] in
theorem zero_field_test (g : Hom (Curve E) (Curve E)) (h : ∀ {R : LR}, g (0 : Curve E R) = 0)
    (k : ∀ (K : Type) [Field K] [Smooth E K] (p : Curve E (LR.of K)), g p = 0)
    (p : Curve E R) : g p = 0 := by
  apply pointed_zero (g.comp (Hom.snd (Spec R) _)) (fun _ _ => h) _ (atPt p)
  intro K _ q
  by_cases hg : Smooth E K
  · exact k K q.2
  · exact eq_zero_of_bad hg _

theorem neg_fst (p : Curve E R) :
    HasRep (-p) (Z E p) (X E p) (-Y E p) := by
  obtain ⟨f,hf⟩ := exists_lift (E := E)
    (show Weighted (θ E) (Z E) (X E) (-Y E) from
      ⟨section_Z E, section_X E, (section_Y E).neg⟩)
    (by
      intro _ p
      exact ⟨by rw [Val.neg_apply, neg_sq]; exact (coord p).equation,
        (coord p).raw.cover, (coord p).bad⟩)
  have h {R : LR} : f (0 : Curve E R) = 0 := (hf _).zero_iff.mpr (by simp)
  suffices f p = -p from this ▸ hf p
  refine eq_neg_of_add_eq_zero_left (zero_field_test (f + Hom.id _) (by simp [h]) ?_ p)
  intro K _ _ q
  classical
  obtain ⟨q,rfl⟩ := point_surjective E K q
  rw [Hom.add_apply, Hom.id_apply, ← eq_neg_iff_add_eq_zero, ← map_neg]
  cases q with
  | zero =>
    change f (point E K 0) = point E K (-0)
    simp [h]
  | some x y he =>
    apply (hf _).eq
    rw [Val.neg_apply]
    rw [WeierstrassCurve.Affine.Point.neg_some, Z_point_some, X_point_some, Y_point_some]
    rw [← negY E x y]
    convert hasRep _ using 1
    · rw [Z_point_some]
    · rw [X_point_some]
    · rw [Y_point_some]

public theorem negAPI : NegAPI where
  neg_rep {E R p z x y} h := by
    refine (neg_fst p).rescale ?_
    obtain ⟨u,hu,rfl,rfl,rfl⟩ := h
    exact Rescale.symm ⟨u,hu,rfl,rfl,(mul_neg _ _).symm⟩

end OAI.NumberTheory.BSD.AG.Curve
