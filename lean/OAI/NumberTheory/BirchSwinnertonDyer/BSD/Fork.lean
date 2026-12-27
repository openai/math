module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpinShape
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber

/-!
# Binary subdivisions of ribbons

Four corners as two trimmings and their common refinement, paying a
root guard in the comparison of the kernels. Here just the geometry.

`Ribbon.Forking X L R M i` says that `X` trims to `L,R` on the marked
leaf, `L,R` trim to `M`, and their spoke differences agree. For actual
MV we use `Ribbon.Fenced X L R M i g`, adds the contact guard `g` between
the opposite trimmed differences (`X-L` and `X-R`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4

open P2

namespace Spoke

/-- Two outgoing trims. `x=l+B=r+C`, `r=m+B`, `l=m+C`. -/
structure Bisect (x l r m : Spoke) : Prop where
  valid : x.Valid
  l_valid : l.Valid
  r_valid : r.Valid
  m_valid : m.Valid
  left : l ≤ x
  right : r ≤ x
  balance : x.seam + m.seam = l.seam + r.seam

variable {x l r m : Spoke}

/-- Guard at the target of the bisected spoke. -/
def Fence (x l r : Spoke) (g : Place ℚ →₀ ℝ) : Prop :=
  Guards (.ofSeam (x.profile - l.profile)) (.ofSeam (x.profile - r.profile)) (Pole.uniform g)

variable {g : Place ℚ →₀ ℝ}

lemma Fence.flip (h : x.Fence l r g) : x.Fence r l g := Guards.symm h

lemma Fence.nonneg (h : x.Fence l r g) : 0 ≤ g :=
  Pole.uniform_le.mp ((Pole.uniform_zero).trans_le (Guards.nonneg h))

lemma Fence.mono (h : x.Fence l r g) {g'} (le : g ≤ g') : x.Fence l r g' :=
  Guards.mono h (Pole.uniform_le.mpr le) (Pole.isPin_uniform _)

/-- Bound to pay at infinity for a binary subdivision of separation δ. -/
def wire (x : Spoke) (δ : ℝ) : ℝ :=
  x.height * (x.span + Real.log (1 + 2 * x.span / δ))

lemma Valid.wire_nonneg (h : x.Valid) {δ} (d : 0 ≤ δ) : 0 ≤ x.wire δ := by
  have := h.span_nonneg
  exact mul_nonneg h.height_nonneg
    (add_nonneg this (Real.log_nonneg (le_add_of_nonneg_right (by positivity))))

namespace Bisect

variable (h : Bisect x l r m)
include h

lemma flip : Bisect x r l m :=
  ⟨h.valid,h.r_valid,h.l_valid,h.m_valid,h.right,h.left,h.balance.trans (add_comm ..)⟩

lemma balance' : x.profile + m.profile = l.profile + r.profile :=
  congrArg Seam.toProfile h.balance

lemma nonneg_left : 0 ≤ x.profile - l.profile :=
  sub_nonneg.mpr ((h.l_valid.profile_le h.valid).mpr h.left)

private lemma sum_le :
    (x.profile - l.profile) + (x.profile - r.profile) ≤ x.profile := by
  rw [sub_add_sub_comm, ← h.balance',add_sub_add_left_eq_sub]
  exact sub_le_self _ m.profile_nonneg

private lemma support (z : TimeAxis)
    (hz : 0 < ((x.profile - l.profile) + (x.profile - r.profile)) z) :
    z.t ∈ Set.Icc x.lo x.hi :=
  x.seam_mem (hz.trans_le (h.sum_le z)).ne'

private lemma height (z : TimeAxis) :
    z.R * ((x.profile - l.profile) + (x.profile - r.profile)) z ≤ x.height := by
  refine (mul_le_mul_of_nonneg_left (h.sum_le z) (Real.exp_pos z.t).le).trans ?_
  rw [h.valid.apply]
  exact h.valid.le_height _ _

private lemma pos (z : TimeAxis) :
    0 < (x.profile - l.profile) z ↔ l z.g z.t < x z.g z.t := by
  rw [Profile.sub_apply,h.valid.apply,h.l_valid.apply,sub_pos]

variable {F : Level} {δ : ℝ}

private lemma arch (v : IPlace F) (d : 0 < δ)
    (sep : ∀ c t s, l c t < x c t → r c s < x c s → δ ≤ |t - s|) :
    cost F (.infinite v) (.ofSeam (x.profile - l.profile)) (.ofSeam (x.profile - r.profile)) ≤
      ENNReal.ofReal (x.wire δ) := by
  refine cost_arch_gap h.valid.lo_le_hi d h.nonneg_left h.flip.nonneg_left
    h.valid.height_nonneg h.support h.height ?_
  intro z z' p q e
  rw [h.pos z,e] at p
  exact sep _ _ _ p ((h.flip.pos z').mp q)

private lemma finite_zero (v : FPlace F) (small : x.span < Guard.period v)
    (apart : ∀ a b t, l a t < x a t → ¬ r b t < x b t) :
    cost F (.finite v) (.ofSeam (x.profile - l.profile)) (.ofSeam (x.profile - r.profile)) = 0 := by
  apply cost_fin_zero
  intro z z' p q same
  change 0 < (x.profile - l.profile) (F.liftTime z) at p
  change 0 < (x.profile - r.profile) (F.liftTime z') at q
  obtain ⟨p₀,p₁⟩ : z.t ∈ Set.Icc x.lo x.hi :=
    h.support (F.liftTime z) (add_pos_of_pos_of_nonneg p (h.flip.nonneg_left _))
  obtain ⟨q₀,q₁⟩ : z'.t ∈ Set.Icc x.lo x.hi :=
    h.support (F.liftTime z') (add_pos_of_nonneg_of_pos (h.nonneg_left _) q)
  obtain ⟨k,e,_⟩ := same
  change -z.t + z'.t = _ at e
  have abs : |(k : ℝ)| < 1 := by
    unfold span at small
    apply lt_of_mul_lt_mul_right _ ((h.valid.span_nonneg.trans_lt small).le)
    rw [← abs_of_pos (h.valid.span_nonneg.trans_lt small), ← abs_mul, ← e,one_mul,
      abs_of_pos (h.valid.span_nonneg.trans_lt small)]
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have : |k| < 1 := by exact_mod_cast abs
  have : k = 0 := by rw [abs_lt] at this; omega
  rw [this,Int.cast_zero,zero_mul] at e
  rw [h.flip.pos,show (F.liftTime z').t = (F.liftTime z).t from by change z'.t = z.t; linarith] at q
  exact apart _ _ _ ((h.pos _).mp p) q

private lemma inf_eq
    (apart : ∀ a b t, l a t < x a t → ¬ r b t < x b t) :
    (x.profile - l.profile) ⊓ (x.profile - r.profile) = 0 := by
  apply le_antisymm _ (le_inf h.nonneg_left h.flip.nonneg_left)
  intro z
  rw [Profile.inf_apply,Profile.zero_apply]
  exact min_le_iff.mpr (or_iff_not_imp_left.mpr fun p => le_of_not_gt fun q =>
    apart _ _ _ ((h.pos _).mp (not_le.mp p)) ((h.flip.pos _).mp q))

-- As for the grid-split fare (P4/Time/Fare.lean).
private lemma finite_le (v : FPlace F) (large : Guard.period v ≤ x.span)
    (apart : ∀ a b t, l a t < x a t → ¬ r b t < x b t) :
    cost F (.finite v) (.ofSeam (x.profile - l.profile)) (.ofSeam (x.profile - r.profile)) ≤
      ENNReal.ofReal (x.height * (2 * x.span)) := by
  have hp : 0 < Guard.period v := Real.log_pos (by exact_mod_cast v.p.2.one_lt)
  let n := ⌊x.span / Guard.period v⌋₊ + 1
  have hi : x.span < n * Guard.period v := by
    rw [← div_lt_iff₀ hp]; simpa [n] using Nat.lt_floor_add_one (x.span / Guard.period v)
  have lo : n * Guard.period v ≤ 2*x.span := by
    have := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg h.valid.span_nonneg hp.le))
    dsimp [n]; push_cast; linarith
  refine (cost_fin_upper (m := n) (h.inf_eq apart) (U := 0) le_rfl
    h.valid.height_nonneg h.height ?_ ?_).trans ?_
  · intro z z' p q
    exact (sub_le_sub (h.support _ q).2 (h.support _ p).1).trans_lt hi
  · intro z z' p q e
    have p' := (h.pos (F.liftTime z)).mp p
    have q' := (h.flip.pos (F.liftTime z')).mp q
    rw [show (F.liftTime z).t = (F.liftTime z').t from e] at p'
    exact (apart _ _ _ p' q').elim
  · rw [add_zero,mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left lo h.valid.height_nonneg)

/-- Guard criterion. Assume opposite differences never both present at the
same time (e.g. monochrome). -/
lemma fence (d : 0 < δ)
    (apart : ∀ a b t, l a t < x a t → ¬ r b t < x b t)
    (sep : ∀ c t s, l c t < x c t → r c s < x c s → δ ≤ |t - s|)
    (nn : 0 ≤ g)
    (arch : x.wire δ ≤ g (.infinite ()))
    (fin : ∀ p : Nat.Primes, Real.log p ≤ x.span →
      x.height * (2 * x.span) ≤ g (.finite p)) :
    x.Fence l r g := by
  obtain ⟨K,hK⟩ := (x.profile - l.profile).level
  obtain ⟨L,hL⟩ := (x.profile - r.profile).level
  refine ⟨K ⊔ L,?_,Pole.isPin_uniform _,⟨hK.mono le_sup_left,Pole.AtLevel.zero _,Pole.AtLevel.zero _⟩,
    ⟨hL.mono le_sup_right,Pole.AtLevel.zero _,Pole.AtLevel.zero _⟩,Pole.atLevel_uniform ..,?_⟩
  · rw [← Pole.uniform_zero]; exact Pole.uniform_le.mpr nn
  · intro v
    rw [Pole.down_uniform]
    cases v with
    | infinite w => exact (h.arch w d sep).trans (ENNReal.ofReal_le_ofReal arch)
    | finite w =>
      rcases le_or_gt (Guard.period w) x.span with hl|hs
      · rw [Place.below,w.below_rat]
        exact (h.finite_le w hl apart).trans (ENNReal.ofReal_le_ofReal (fin _ hl))
      · rw [h.finite_zero w hs apart]
        exact bot_le

end Bisect

lemma Bisect.fence_short (h : Bisect x l r m) (small : x.span < Real.log 2)
    {δ : ℝ} (d : 0 < δ)
    (sep : ∀ a b t s, l a t < x a t → r b s < x b s → δ ≤ |t - s|)
    {C} (pay : x.wire δ ≤ C) :
    x.Fence l r (Finsupp.single (.infinite ()) C) := by
  refine h.fence d ?_ (fun c => sep c c)
    (Finsupp.single_nonneg.mpr ((h.valid.wire_nonneg d.le).trans pay)) (by simpa) ?_
  · intro a b t p q
    simpa using d.trans_le (sep a b t t p q)
  intro p hp
  exact (small.not_ge ((Real.log_le_log (by norm_num) (by exact_mod_cast p.2.two_le)).trans hp)).elim

end Spoke

namespace Ribbon

/-- Two trims and common refinement with matching differences. -/
structure Forking (X L R M : Ribbon) (i : ℝ) : Prop where
  leaf : i ∈ X.leaves
  xl : X.Trim L {i}
  xr : X.Trim R {i}
  lm : L.Trim M {i}
  rm : R.Trim M {i}
  balance : (X.star.spoke i).seam + (M.star.spoke i).seam =
    (L.star.spoke i).seam + (R.star.spoke i).seam

/-- A fork with root guard for the intersection. -/
structure Fenced (X L R M : Ribbon) (i : ℝ) (g : Place ℚ →₀ ℝ) : Prop
    extends Forking X L R M i where
  fence : Spoke.Fence (X.star.spoke i) (L.star.spoke i) (R.star.spoke i) g

variable {X L R M : Ribbon} {i : ℝ} {g : Place ℚ →₀ ℝ}

lemma Forking.flip (h : Forking X L R M i) : Forking X R L M i :=
  ⟨h.leaf,h.xr,h.xl,h.rm,h.lm,h.balance.trans (add_comm ..)⟩

lemma Forking.bisect (h : Forking X L R M i)
    (hx : X.star.Arithmetic) (hl : L.star.Arithmetic) (hr : R.star.Arithmetic)
    (hm : M.star.Arithmetic) :
    Spoke.Bisect (X.star.spoke i) (L.star.spoke i) (R.star.spoke i) (M.star.spoke i) :=
  ⟨hx _ (X.mem_leaves.mp h.leaf),
    hl _ (L.mem_leaves.mp (h.xl.subset h.leaf)),hr _ (R.mem_leaves.mp (h.xr.subset h.leaf)),
    hm _ (M.mem_leaves.mp (h.lm.subset (h.xl.subset h.leaf))),
    h.xl.spoke_le _ h.leaf,h.xr.spoke_le _ h.leaf,h.balance⟩

lemma Fenced.flip (h : Fenced X L R M i g) : Fenced X R L M i g :=
  ⟨h.toForking.flip,h.fence.flip⟩

lemma Fenced.nonneg (h : Fenced X L R M i g) : 0 ≤ g := h.fence.nonneg

lemma Fenced.mono (h : Fenced X L R M i g) {g'} (le : g ≤ g') :
    Fenced X L R M i g' := ⟨h.toForking,h.fence.mono le⟩

end Ribbon
end BSD.P4


/-! ## Uncolored star workshops -/

namespace BSD

open P3.Stars P4

namespace P4.Ribbon

/-- Use the same ribbon parameters, with a plain (monochrome) star. -/
abbrev plain (T : Ribbon) (A : Aster ℝ Unit) : Ribbon :=
  {T with star := A.uniform}

variable (T : Ribbon)

lemma plain_trim {A B : Aster ℝ Unit} {s : Set ℝ}
    (hf : A.face = B.face) (hr : A.root = B.root)
    (leaf : ∀ i ∈ s, B.Leaf i)
    (le : B.wind ≤ A.wind) (eq : ∀ i ∉ s, B.wind i = A.wind i) :
    (T.plain A).Trim (T.plain B) s where
  root := hr
  coeff := rfl
  base := rfl
  scale := rfl
  mem i := by
    rw [mem_leaves,mem_leaves]
    change B.Leaf i ↔ A.Leaf i ∨ _
    rw [Aster.Leaf,Aster.Leaf,hf,hr]
    exact ⟨Or.inl,fun e => e.elim id (leaf i)⟩
  spoke_le i _ _ := le i ()
  spoke i _ h := congrArg (fun (w : Unit → Window) (_ : P2.GQ) => w ()) (eq i h)

lemma plain_setWind {A : Aster ℝ Unit} {i} (hi : A.Leaf i) {u v} (le : v ≤ u) :
    (T.plain (A.setWind i u)).Trim (T.plain (A.setWind i v)) {i} := by
  refine plain_trim T rfl rfl (by rintro _ rfl; exact hi) (fun j => ?_)
    (fun j h => by rw [Aster.setWind_wind_of_ne _ h,Aster.setWind_wind_of_ne _ h])
  by_cases h : j = i
  · simpa [h] using le
  rw [Aster.setWind_wind_of_ne _ h,Aster.setWind_wind_of_ne _ h]

lemma plain_shrink {J : Finset ℝ} (A : Aster ℝ Unit) (w : ℝ → Unit → Window)
    (leaf : ∀ i ∈ J, A.Leaf i) (le : w ≤ A.wind) :
    Squeeze (fun t : Corners J => T.plain (A.shrink w t.val)) id where
  inj := Set.injOn_id _
  active i m := (mem_leaves _).mpr (leaf i m)
  trim r t l := by
    rw [Set.image_id]
    refine plain_trim T rfl rfl (fun i hi => leaf i (t.property hi.1))
      (fun i => ?_) (fun i m => ?_)
    · by_cases h : i ∈ r.val
      · simp [Aster.shrink_wind,h,l h]
      simp [Aster.shrink_wind,h]
      split <;> [exact le i; exact le_rfl]
    · have : i ∈ t.val ↔ i ∈ r.val :=
        ⟨fun a => by_contra fun n => m ⟨a,n⟩,fun a => l a⟩
      simp [Aster.shrink_wind,this]

end P4.Ribbon

namespace P3.Stars.BinaryCut

variable (c : BinaryCut ℝ Unit) (T : Ribbon)

lemma forking :
    Ribbon.Forking (T.plain c.parent) (T.plain c.left)
      (T.plain c.right) (T.plain c.meet) c.i where
  leaf := (Ribbon.mem_leaves _).mpr c.leaf
  xl := by simpa [left,right] using T.plain_setWind c.leaf c.u_le
  xr := by simpa [left,right] using T.plain_setWind c.leaf c.v_le
  lm := T.plain_setWind c.leaf c.both_u
  rm := T.plain_setWind c.leaf c.both_v
  balance := by
    refine P2.Seam.toProfile_injective ?_
    change (c.parent.uniform.spoke c.i).profile + (c.meet.uniform.spoke c.i).profile =
      (c.left.uniform.spoke c.i).profile + (c.right.uniform.spoke c.i).profile
    ext z
    simp [Aster.spoke,(Spoke.Valid.const _).apply,left,right,meet,c.hi,c.lo]

/-- Quantitative separation of strict loci. -/
def Slit (δ : ℝ) : Prop :=
  ∀ g t s, c.u g t < c.v g t → c.v g s < c.u g s → δ ≤ |t - s|

lemma slit_gap {δ} (h : c.Slit δ) (a b : P2.GQ) (t s : ℝ) :
    c.left.uniform.spoke c.i a t < c.parent.uniform.spoke c.i a t →
    c.right.uniform.spoke c.i b s < c.parent.uniform.spoke c.i b s →
    δ ≤ |t - s| := by
  simpa [left,right,Aster.spoke,c.hi] using h () t s

lemma fenced {δ} (d : 0 < δ) (h : c.Slit δ) {g : Place ℚ →₀ ℝ}
    (nn : 0 ≤ g) (arch : (c.parent.uniform.spoke c.i).wire δ ≤ g (.infinite ()))
    (fin : ∀ p : Nat.Primes, Real.log p ≤ (c.parent.uniform.spoke c.i).span →
      (c.parent.uniform.spoke c.i).height * (2 * (c.parent.uniform.spoke c.i).span)
        ≤ g (.finite p)) :
    Ribbon.Fenced (T.plain c.parent) (T.plain c.left) (T.plain c.right)
      (T.plain c.meet) c.i g := by
  refine ⟨c.forking T,?_⟩
  refine ((c.forking T).bisect (Aster.arithmetic_uniform _) (Aster.arithmetic_uniform _)
    (Aster.arithmetic_uniform _) (Aster.arithmetic_uniform _)).fence d ?_
      (fun a => c.slit_gap h a a) nn arch fin
  intro a b t p q
  simpa using d.trans_le (c.slit_gap h a b t t p q)

lemma fenced_short {δ} (d : 0 < δ) (h : c.Slit δ)
    (small : (c.parent.uniform.spoke c.i).span < Real.log 2)
    {C} (pay : (c.parent.uniform.spoke c.i).wire δ ≤ C) :
    Ribbon.Fenced (T.plain c.parent) (T.plain c.left) (T.plain c.right)
      (T.plain c.meet) c.i (Finsupp.single (.infinite ()) C) :=
  ⟨c.forking T, ((c.forking T).bisect (Aster.arithmetic_uniform _) (Aster.arithmetic_uniform _)
    (Aster.arithmetic_uniform _) (Aster.arithmetic_uniform _)).fence_short small d (c.slit_gap h) pay⟩

end P3.Stars.BinaryCut
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
