module

public import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.ElemReg
import OAI.Analysis.AsymptoticField.KSet
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# A shrinking box

Elementary divergence estimate used to propagate smallness of the density
through the neck, with no assumptions on characteristic non-concentration.

* For a subsolution current with finite propagation speed, `drop`
  integrates one spatial dimension away. Iterate to produce a nonincreasing
  function of time. The moving boundary terms have the right sign by speed.
* Go from signed density `m` to `|m|` by convex regularization. This gives
  the same estimate even for a signed solution (`Conservation.sum`). The
  divergence of the regularized current is no longer zero (`deficit`);
  add a tiny linearly decreasing density to make it nonpositive.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ConeMass
open Analysis.AsymptoticField Set

variable [Scale]

abbrev d {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    (v : X) (f : X → 𝓡) := dirDerivWithin univ v f

section Reduce
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

variable {S : Set X} {f g : X × 𝓡 → 𝓡} {x : X} {r : X → 𝓡}

abbrev band (r : 𝓡) := Icc (-r) r

abbrev sweep (r : X → 𝓡) (f : X × 𝓡 → 𝓡) (x : X) :=
  intervalIntegral (-(r x)) (r x) (fun y => f (x, y))

private theorem reg_d (o : IsOpen S) {F : X → 𝓡} (h : RegularOn F S) (v) :
    RegularOn (d v F) S :=
  h.cds_univ o [v]

private theorem mono (hx : x ∈ S) (rr : 0 ≤ r x)
    (hf : RegularOn f (S ×ˢ univ)) (hg : RegularOn g (S ×ˢ univ))
    (h : ∀ y ∈ band (r x), f (x, y) ≤ g (x, y)) :
    sweep r f x ≤ sweep r g x :=
  intervalIntegral_mono ((neg_nonpos.mpr rr).trans rr)
    (hf.holdLeft hx).ni.onSet (hg.holdLeft hx).ni.onSet h

private theorem sweep_add (hx : x ∈ S) (hf : RegularOn f (S ×ˢ univ)) (hg : RegularOn g (S ×ˢ univ)) :
    sweep r (fun z => f z + g z) x = sweep r f x + sweep r g x :=
  intervalIntegral_add (hf.holdLeft hx).ni.onSet (hg.holdLeft hx).ni.onSet

omit [NormedAddCommGroup X] [NormedSpace 𝓡 X] in
private theorem sweep_zero : sweep r (fun _ => 0) x =
    0 := by rw [sweep, intervalIntegral_const, smul_zero]

private theorem sweep_speed (hx : x ∈ S) (rr : 0 ≤ r x)
    (hf : RegularOn f (S ×ˢ univ)) (hg : RegularOn g (S ×ˢ univ)) {a}
    (h : ∀ y ∈ band (r x), |g (x, y)| ≤ a * f (x, y)) :
    |sweep r g x| ≤ a * sweep r f x := by
  have e : sweep r (fun z => a * f z) x = a * sweep r f x :=
    intervalIntegral_smul (hf.holdLeft hx).ni.onSet _
  have e' : sweep r (fun z => -g z) x = -sweep r g x :=
    intervalIntegral_neg (hg.holdLeft hx).ni.onSet
  rw [← e, abs_le, neg_le, ← e']
  have u := (RegularOn.const a).mul hf
  exact ⟨mono hx rr hg.neg u (fun y hy => (neg_le_abs _).trans (h y hy)),
         mono hx rr hg u (fun y hy => (le_abs_self _).trans (h y hy))⟩

private theorem ftc (o : IsOpen S) (hx : x ∈ S) (hf : RegularOn f (S ×ˢ univ)) :
    sweep r (d (0, 1) f) x = f (x, r x) - f (x, -r x) := by
  refine intervalIntegral_eq_sub (hf.holdLeft hx).ni.onSet (fun y _ => ?_)
  unfold d
  rw [← (hf.regAt ((o.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)).dirDerivWithin_right]
  exact (hasDerivAt_dirDerivWithin (hf.holdLeft hx).atPoint.diff).hasDerivWithinAt

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]

private theorem sweep_reg (o : IsOpen S) (hr : RegularOn r S) (hf : RegularOn f (S ×ˢ univ)) :
    RegularOn (sweep r f) S :=
  RegularOn.ci (hf.mono (fun _ h => ⟨h.1, trivial⟩)) hr.neg hr (.of_isOpen o) o.uniqueDiffOn

private theorem rate (o : IsOpen S) (hr : RegularOn r S) (hx : x ∈ S)
    (hf : RegularOn f (S ×ˢ univ)) (v) :
    d v (sweep r f) x =
      sweep r (d (v, 0) f) x + d v r x * f (x, r x) + d v r x * f (x, -r x) := by
  have ambient (F : X → 𝓡) : dirDerivWithin S v F x =
    d v F x := dirDerivWithin_of_mem_nhds (o.mem_nhds hx) v
  rw [← ambient]
  refine (RegularOn.dirDerivWithin_intervalIntegral
    (f := fun x y => f (x, y)) hf hr.neg hr (.of_isOpen o) o.uniqueDiffOn
    ordConnected_univ (mapsTo_univ ..) (mapsTo_univ ..) hx v).trans ?_
  rw [(hr.cdr o.uniqueDiffOn hx).dirDerivWithin_neg, ambient r, neg_smul, sub_neg_eq_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (intervalIntegral_congr fun y _ => ?_) rfl) rfl
  exact (ambient _).trans
    ((hf.regAt ((o.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)).dirDerivWithin_left v)

/-- Divergence inequality in one fewer variable. -/
private theorem drop (o : IsOpen S) (hr : RegularOn r S) (hx : x ∈ S) (rr : 0 ≤ r x) {v : X}
    (hf : RegularOn f (S ×ˢ univ)) (hg : RegularOn g (S ×ˢ univ))
    {k} (hk : RegularOn k (S ×ˢ univ))
    {a} (ha : d v r x = -a)
    (speed : ∀ y ∈ band (r x), |g (x, y)| ≤ a * f (x, y))
    (h : ∀ y ∈ band (r x), d (v, 0) f (x, y) + k (x, y) + d (0, 1) g (x, y) ≤ 0) :
    d v (sweep r f) x + sweep r k x ≤ 0 := by
  have A := reg_d (o.prod isOpen_univ) hf (v, 0)
  have B := reg_d (o.prod isOpen_univ) hg (0, 1)
  have w := mono hx rr ((A.add hk).add B) (.const 0) h
  rw [sweep_zero, sweep_add hx (A.add hk) B, sweep_add hx A hk, ftc o hx hg] at w
  rw [rate o hr hx hf, ha, neg_mul, neg_mul]
  have rle := (neg_nonpos.mpr rr).trans rr
  have l := (abs_le.mp (speed _ (left_mem_Icc.mpr rle))).2
  have u := (abs_le.mp (speed _ (right_mem_Icc.mpr rle))).1
  linear_combination w + l + u

end Reduce

abbrev Space := (𝓡 × 𝓡) × 𝓡
abbrev Box := Space → 𝓡
abbrev dt := d (X := Space) ((1, 0), 0)
abbrev dx := d (X := Space) ((0, 1), 0)
abbrev dy := d (X := Space) (0, 1)
abbrev dom (S : Set 𝓡) : Set Space := (S ×ˢ univ) ×ˢ univ

structure Cone where
  S : Set 𝓡
  isOpen : IsOpen S
  sub : Icc 0 1 ⊆ S
  speed : 𝓡
  width : 𝓡
  sn : 0 ≤ speed
  wn : 0 < width

namespace Cone

variable (c : Cone)

def r (t : 𝓡) := c.width + (1 - t) * c.speed

def region (p : Space) : Prop :=
  p.1.1 ∈ Icc (0 : 𝓡) 1 ∧ p.1.2 ∈ band (c.r p.1.1) ∧ p.2 ∈ band (c.r p.1.1)

abbrev Reg (f : Box) := RegularOn f (dom c.S)

/-- Local subsolution, flux restricted to a forward cone. -/
structure Current (f g h : Box) : Prop where
  density : c.Reg f
  left : c.Reg g
  right : c.Reg h
  div (p) (hp : c.region p) : dt f p + dx g p + dy h p ≤ 0
  x (p) (hp : c.region p) : |g p| ≤ c.speed * f p
  y (p) (hp : c.region p) : |h p| ≤ c.speed * f p

private abbrev r' (x : 𝓡 × 𝓡) := c.r x.1

private abbrev square (f : Box) := sweep c.r (sweep c.r' f)

private theorem reg : RegularOn c.r c.S :=
  .add (.const _) (.mul (.sub (.const _) .id) (.const _))

private theorem reg' : RegularOn c.r' (c.S ×ˢ univ) := c.reg.liftLeft

theorem pos {t} (ht : t ∈ Icc (0 : 𝓡) 1) : 0 < c.r t :=
  add_pos_of_pos_of_nonneg c.wn (mul_nonneg (sub_nonneg.mpr ht.2) c.sn)

private theorem slope (t) : d 1 c.r t = -c.speed := by
  apply dirDerivWithin_of_hasDerivAt
  simpa only [neg_one_mul] using!
    (((hasDerivAt_id' t).const_sub 1).mul_const c.speed).const_add c.width

theorem open_dom : IsOpen (dom c.S) := (c.isOpen.prod isOpen_univ).prod isOpen_univ

variable {c} {f g h : Box}

private theorem inner (k : c.Current f g h) {t} (ht : t ∈ Icc (0 : 𝓡) 1)
    {x} (hx : x ∈ band (c.r t)) :
    d (1, 0) (sweep c.r' f) (t, x) + d (0, 1) (sweep c.r' g) (t, x) ≤ 0 := by
  have m : (t, x) ∈ c.S ×ˢ univ := ⟨c.sub ht, trivial⟩
  have o := c.isOpen.prod (isOpen_univ (X := 𝓡))
  have q := c.reg'.regAt (o.mem_nhds m)
  have z : d (0, 1) c.r' (t, x) = 0 :=
    (q.dirDerivWithin_right 1).symm.trans (dirDerivWithin_const (c.r t) _)
  rw [rate o c.reg' m k.left, z, zero_mul, zero_mul, add_zero, add_zero]
  exact drop o c.reg' m (c.pos ht).le k.density k.right (reg_d c.open_dom k.left _)
    ((q.dirDerivWithin_left 1).symm.trans (c.slope t))
    (fun _ hy => k.y _ ⟨ht, hx, hy⟩) (fun _ hy => k.div _ ⟨ht, hx, hy⟩)

private theorem row (r : c.Reg f) :
    RegularOn (sweep c.r' f) (c.S ×ˢ univ) :=
  sweep_reg (c.isOpen.prod isOpen_univ) c.reg' r

private theorem slope_square (k : c.Current f g h) {t} (ht : t ∈ Icc (0 : 𝓡) 1) :
    d 1 (c.square f) t ≤ 0 := by
  have rr := (c.pos ht).le
  have m := c.sub ht
  have q := drop c.isOpen c.reg m rr (row k.density) (row k.left) (.const 0)
    (c.slope t)
    (fun x hx => sweep_speed (r := c.r') (S := c.S ×ˢ univ) (x := (t, x))
       ⟨m, trivial⟩ rr k.density k.left (fun _ hy => k.x _ ⟨ht, hx, hy⟩))
    (fun x hx => by rw [add_zero]; exact inner k ht hx)
  rwa [sweep_zero, add_zero] at q

private theorem nonincrease (k : c.Current f g h) :
    c.square f 1 ≤ c.square f 0 := by
  have r : RegularOn (c.square f) c.S := sweep_reg c.isOpen c.reg (row k.density)
  exact (r.ni.mono c.sub).le_of_deriv_nonpos zero_le_one fun _ ht =>
    have m := Ioo_subset_Icc_self ht
    ⟨_, hasDerivAt_dirDerivWithin (r.regAt (c.isOpen.mem_nhds (c.sub m))).diff, slope_square k m⟩

private theorem square_mono (hf : c.Reg f) (hg : c.Reg g)
    {t} (ht : t ∈ Icc (0 : 𝓡) 1)
    (h : ∀ p, c.region p → p.1.1 = t → f p ≤ g p) :
    c.square f t ≤ c.square g t :=
  mono (c.sub ht) (c.pos ht).le (row hf) (row hg) fun x hx =>
    mono (x := (t, x)) (S := c.S ×ˢ univ) (r := c.r') ⟨c.sub ht, trivial⟩
      (c.pos ht).le hf hg (fun y hy => h ((t, x), y) ⟨ht, hx, hy⟩ rfl)

private theorem area (c : Cone) (b t) :
    c.square (fun _ => b) t = 4 * (c.r t) ^ 2 * b := by
  simp only [square, sweep, r', intervalIntegral_const, smul_eq_mul]
  ring

theorem Current.sum (k : c.Current f g h) {a b : 𝓡}
    (lo : ∀ p, c.region p → p.1.1 = 1 → a ≤ f p)
    (hi : ∀ p, c.region p → p.1.1 = 0 → f p ≤ b) :
    c.width ^ 2 * a ≤ (c.width + c.speed) ^ 2 * b := by
  have q := (square_mono (.const _) k.density ⟨zero_le_one, le_rfl⟩ lo).trans
    ((nonincrease k).trans (square_mono k.density (.const _) ⟨le_rfl, zero_le_one⟩ hi))
  rw [area, area] at q
  simpa only [r, sub_self, zero_mul, add_zero, sub_zero, one_mul, mul_assoc,
    mul_le_mul_iff_right₀ (show (0 : 𝓡) < 4 by norm_num)] using q

/-! ## Conservation of signed mass -/

private theorem bounded (h : c.Reg f) :
    ∃ N, 0 ≤ N ∧ ∀ p, c.region p → f p ≤ N := by
  let M := c.width + c.speed
  let K := (Icc (0 : 𝓡) 1 ×ˢ band M) ×ˢ band M
  have hm : 0 ≤ M := add_nonneg c.wn.le c.sn
  have hz : 0 ∈ band M := ⟨neg_nonpos.mpr hm, hm⟩
  have k : KSet K := (kSet_Icc.prod kSet_Icc).prod kSet_Icc
  obtain ⟨x, _, a⟩ := k.exists_isMaxOn ⟨((0, 0), 0), ⟨⟨le_rfl, zero_le_one⟩, hz⟩, hz⟩
    (h.ni.mono (fun _ hp => ⟨⟨c.sub hp.1.1, trivial⟩, trivial⟩))
  refine ⟨max (f x) 0, le_max_right .., fun p hp => le_max_of_le_left (a ?_)⟩
  have b : c.r p.1.1 ≤ M :=
    add_le_add le_rfl (mul_le_of_le_one_left c.sn (sub_le_self _ hp.1.1))
  have s := Icc_subset_Icc (neg_le_neg b) b
  exact ⟨⟨hp.1, s hp.2.1⟩, s hp.2.2⟩

/-- Continuity equation, signed density. -/
structure Conservation (c : Cone) (m u v : Box) : Prop where
  mass : c.Reg m
  x : c.Reg u
  y : c.Reg v
  div (p) (hp : c.region p) :
    dt m p + dx (fun z => u z * m z) p + dy (fun z => v z * m z) p = 0
  speed (p) (hp : c.region p) : |u p| ≤ c.speed ∧ |v p| ≤ c.speed

private abbrev soft (ε : 𝓡) (m : Box) (p : Space) := csqrt ((m p) ^ 2 + ε ^ 2)

variable {m u v : Box} {p : Space} {ε N : 𝓡}

private theorem reg_soft (h : c.Reg m) (e : 0 < ε) : c.Reg (soft ε m) :=
  ((h.pow 2).add (.const _)).csqrt (fun _ _ => add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos e _))

private theorem soft_sq : soft ε m p ^ 2 = m p ^ 2 + ε ^ 2 :=
  sq_csqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem above : ε ≤ soft ε m p :=
  le_of_sq_le_sq (by rw [soft_sq]; exact le_add_of_nonneg_left (sq_nonneg _)) (csqrt_nonneg _)

private theorem rate_soft (h : RegularAt m p) (k : RegularAt (soft ε m) p) (v) :
    soft ε m p * d v (soft ε m) p = m p * d v m p := by
  have q : (fun z => soft ε m z * soft ε m z) = fun z => m z * m z + ε ^ 2 :=
    funext fun z => by rw [← sq, soft_sq, sq]
  have w := congrArg (fun f => dirDerivWithin univ v f p) q
  rw [k.cdr.dirDerivWithin_mul k.cdr, (h.mul h).cdr.dirDerivWithin_add (RegularAt.const _).cdr,
    h.cdr.dirDerivWithin_mul h.cdr, dirDerivWithin_const] at w
  unfold d
  linear_combination w / 2

private theorem rate_flux (h : RegularAt m p) (k : RegularAt (soft ε m) p) (l : RegularAt u p) (v) :
    soft ε m p * d v (fun z => u z * soft ε m z) p =
      m p * d v (fun z => u z * m z) p + ε ^ 2 * d v u p := by
  have r := rate_soft h k v
  have s := soft_sq (ε := ε) (m := m) (p := p)
  unfold d at r ⊢
  rw [l.cdr.dirDerivWithin_mul k.cdr, l.cdr.dirDerivWithin_mul h.cdr]
  linear_combination u p * r + dirDerivWithin univ v u p * s

private theorem deficit (h : c.Conservation m u v) (hp : c.region p)
    (e : 0 < ε) (n : 0 ≤ N) (a : dx u p + dy v p ≤ N) :
    dt (soft ε m) p + dx (fun z => u z * soft ε m z) p +
      dy (fun z => v z * soft ε m z) p ≤ ε * N := by
  have w := c.open_dom.mem_nhds (x := p) ⟨⟨c.sub hp.1, trivial⟩, trivial⟩
  have hm := h.mass.regAt w
  have k := (reg_soft h.mass e).regAt w
  apply le_of_mul_le_mul_left _ (show 0 < soft ε m p from e.trans_le above)
  rw [mul_add, mul_add, rate_soft hm k, rate_flux hm k (h.x.regAt w), rate_flux hm k (h.y.regAt w)]
  have b := mul_le_mul_of_nonneg_left a (sq_nonneg ε)
  have r := mul_le_mul_of_nonneg_right (above (ε := ε) (m := m) (p := p)) (mul_nonneg e.le n)
  linear_combination b + r + m p * h.div p hp

private abbrev augmented (N ε : 𝓡) (m : Box) (p : Space) :=
  soft ε m p + ε * N * (1 - p.1.1)

private theorem aug_rate (k : RegularAt (soft ε m) p) :
    dt (augmented N ε m) p = dt (soft ε m) p - ε * N := by
  have i := RegularAt.id (p := p)
  have a := (RegularAt.const (1 : 𝓡)).sub i.fst.fst
  have b := RegularAt.const (p := p) (ε * N)
  unfold dt d augmented
  rw [k.cdr.dirDerivWithin_add (b.mul a).cdr, b.cdr.dirDerivWithin_mul a.cdr, dirDerivWithin_const,
    (RegularAt.const _).cdr.dirDerivWithin_sub i.fst.fst.cdr, dirDerivWithin_const,
    i.fst.cdr.dirDerivWithin_fst, i.cdr.dirDerivWithin_fst, dirDerivWithin_id_univ]
  simp [sub_eq_add_neg]

private theorem speed_soft (e : 0 < ε) (n : 0 ≤ N) (hp : c.region p)
    (s : |u p| ≤ c.speed) :
    |u p * soft ε m p| ≤ c.speed * augmented N ε m p := by
  have r : 0 < soft ε m p := e.trans_le above
  rw [abs_mul, abs_of_pos r]
  exact mul_le_mul s (le_add_of_nonneg_right (mul_nonneg (mul_nonneg e.le n)
    (sub_nonneg.mpr hp.1.2))) r.le c.sn

private theorem current (h : c.Conservation m u v) (e : 0 < ε) (n : 0 ≤ N)
    (b : ∀ p, c.region p → dx u p + dy v p ≤ N) :
    c.Current (augmented N ε m) (fun z => u z * soft ε m z) (fun z => v z * soft ε m z) :=
  have r := reg_soft h.mass e
  {
    density := r.add (.mul (.const _) (.sub (.const _) RegularOn.id.fst.fst))
    left := h.x.mul r
    right := h.y.mul r
    x := fun p hp => speed_soft e n hp (h.speed p hp).1
    y := fun p hp => speed_soft e n hp (h.speed p hp).2
    div := fun p hp => by
      have w := c.open_dom.mem_nhds (x := p) ⟨⟨c.sub hp.1, trivial⟩, trivial⟩
      rw [aug_rate (r.regAt w), sub_add_eq_add_sub, sub_add_eq_add_sub]
      exact sub_nonpos.mpr (deficit h hp e n (b p hp))
  }

private theorem soft_lower : |m p| ≤ soft ε m p :=
  le_of_sq_le_sq (by rw [sq_abs, soft_sq]; exact le_add_of_nonneg_right (sq_nonneg _))
    (csqrt_nonneg _)

private theorem soft_upper (e : 0 < ε) : soft ε m p ≤ |m p| + ε :=
  le_of_sq_le_sq (by
    rw [soft_sq, add_sq, sq_abs]
    exact add_le_add (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) e.le)) le_rfl)
    (add_nonneg (abs_nonneg _) e.le)

/-- Peak density on the initial slice dominates any lower bound on the
final slice, up to the ratio of areas. Only the continuity equation on
the cone itself is used. No sign condition. -/
theorem Conservation.sum (h : c.Conservation m u v) {a b : 𝓡}
    (lo : ∀ p, c.region p → p.1.1 = 1 → a ≤ |m p|)
    (hi : ∀ p, c.region p → p.1.1 = 0 → |m p| ≤ b) :
    c.width ^ 2 * a ≤ (c.width + c.speed) ^ 2 * b := by
  obtain ⟨N, n, d⟩ := bounded ((reg_d c.open_dom h.x ((0, 1), 0)).add (reg_d c.open_dom h.y (0, 1)))
  let L := (c.width + c.speed) ^ 2
  have r : 0 < L * (1 + N) := mul_pos (pow_pos (add_pos_of_pos_of_nonneg c.wn c.sn) _)
    (add_pos_of_pos_of_nonneg one_pos n)
  refine le_of_forall_pos_le_add (fun δ hδ => ?_)
  let ε := δ / (L * (1 + N))
  have e : 0 < ε := div_pos hδ r
  have eq : L * (b + ε + ε * N) = (c.width + c.speed) ^ 2 * b + δ := by
    have w : ε * (L * (1 + N)) = δ := div_mul_cancel₀ δ r.ne'
    change _ = L * b + δ
    linear_combination w
  rw [← eq]
  apply (current h e n d).sum
  · intro p hp t
    rw [augmented, t, sub_self, mul_zero, add_zero]
    exact (lo p hp t).trans soft_lower
  · intro p hp t
    rw [augmented, t, sub_zero, mul_one]
    exact add_le_add ((soft_upper e).trans (add_le_add (hi p hp t) le_rfl)) le_rfl

end Cone
end HarmonicTransfer.ConeMass

end

end OAI.MathematicalPhysics.NavierStokes
