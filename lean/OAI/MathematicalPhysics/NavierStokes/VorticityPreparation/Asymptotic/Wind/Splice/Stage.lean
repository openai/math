module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Pull
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Straight
import OAI.Analysis.AsymptoticField.Length


open OAI.Analysis.AsymptoticField Hyperfinite
open PlanarIsometry
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.Asymptotic.Wind.Splice

open Set Filter
open scoped FastCol Topology

variable [Scale]

/-! ## Seams -/

section

open Taper

/-- Seam from A to B. L and M are lower and upper bounds on sharp
stretch. We can transport shifts, accelerating the incoming horizontal
action up to sharp cost L. If marked plain, stretch is constant. -/
structure Seam (plain : Prop) (A B : Gate)
    (F : AsymptoticVector3 → AsymptoticVector3) (L M : ℝ) : Prop where
  truss : Truss A F
  curved : B.curved
  maps : MapsTo F A.scope B.scope
  core : MapsTo F A.core B.core
  one : 1 ≤ L
  big : 1 ≤ M
  lower : ∀ p ∈ A.scope, L ≤ ‖stretch F p‖
  upper : ∀ p ∈ A.scope, ‖stretch F p‖ ≤ M
  push : CanPush A F L
  constant : plain → ∀ p q, stretch F p = stretch F q

variable {m n : Prop} {A B C : Gate} {F G : AsymptoticVector3 → AsymptoticVector3}
  {L M R N : ℝ} {p : AsymptoticVector3}

namespace Seam
variable (f : Seam m A B F L M) (g : Seam n B C G R N)
include f

theorem rim : MapsTo F A.scope Wind.rim := fun _ h => B.on_rim (f.maps h) f.curved
theorem rail : Rail A F := f.truss.toRail
theorem pos : 0 < L := one_pos.trans_le f.one

theorem forget : Seam False A B F L M :=
  { f with constant := nofun }

include g

-- Along two seams, acquire the leaf S on the intermediate chart, pushed
-- from the first. Its stride at the longitude adjustment through G agrees
-- with the input stride (transported forward) for the adjustment through
-- the composite. Choose a speed that takes full advantage of G's lower rate.
private theorem midpoint {H} (i : Factor A B F G H)
    {b c : 𝓡} (hc : 1 ≤ ‖c‖) (hb : ‖b‖ ≤ L * R * ‖c‖) (T : Leaf) (per : A.curved → T.Periodic) :
    ∃ a, ‖a‖ ≤ R * ‖c‖ ∧ ∃ S, Test B G a c S ∧ ∀ p ∈ A.core, ∀ d, ‖c * d‖ < 1 →
      S.stride a (wiggle G (F p) d) (F p) = F (T.stride b (wiggle H p d) p) := by
  have z := one_le_mul_of_one_le_of_one_le g.one hc
  obtain ⟨a, eq⟩ := exists_norm_col_eq (one_pos.trans_le z)
  obtain ⟨S, s, j⟩ := f.push b a (z.trans_eq eq.symm) (by rwa [eq, ← mul_assoc]) T per
  have t := start_test g.lower hc eq.le (fun _ => s)
  refine ⟨a, eq.le, S, t, fun p hp d hd => ?_⟩
  have e := mul_div_cancel_left₀ d (speed_ne hc)
  rw [i.wiggle_eq (A.mem hp) (e ▸ div_disk hc hd)]
  exact j _ hp _ (by simpa [tuck, e] using t.live g.rail (f.maps (A.mem hp)) hd)

private theorem regular_comp : Regular (G ∘ F) := g.rail.reg.after f.rail.reg

private theorem axial_comp (hp : p ∈ A.scope) (v) :
    dirDerivWithin univ v (G ∘ F) p 2 = stretch F p * stretch G (F p) * v 2 :=
  f.rail.dirDerivWithin_axial_comp g.rail (fun _ _ => rfl) hp (f.maps hp) v

theorem stretch_comp (hp : p ∈ A.scope) :
    stretch (G ∘ F) p = stretch F p * stretch G (F p) :=
  stretch_of_axial (f.regular_comp g) (f.axial_comp g hp)

private theorem transverse_comp (hp : p ∈ A.scope) (v : AsymptoticVector3) (hv : v 2 = 0) :
    dirDerivWithin univ v (G ∘ F) p = (width F p * width G (F p)) • v := by
  rw [Function.comp_def,
    (((f.rail.reg.regAt univ_mem).cdat v).after G (g.rail.reg.regAt univ_mem)).eqn,
    f.truss.transverse _ hp _ hv, g.truss.transverse _ (f.maps hp) _ (by simp [hv]),
    smul_smul, mul_comm]

private theorem width_comp (hp : p ∈ A.scope) :
    width (G ∘ F) p = width F p * width G (F p) :=
  width_of_transverse (f.transverse_comp g hp)

variable (k : M = 1 ∨ n)
include k

private theorem truss_comp : Truss A (G ∘ F) where
  reg := f.regular_comp g
  positive _ hp := by
    rw [f.stretch_comp g hp]
    exact mul_pos (f.rail.positive _ hp) (g.rail.positive _ (f.maps hp))
  fast _ hp := by
    rw [f.stretch_comp g hp, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (f.rail.fast _ hp) (g.rail.fast _ (f.maps hp))
  deck ha j hj := by
    obtain ⟨_, hm, e⟩ := f.rail.deck ha _ hj
    obtain ⟨_, hn, d⟩ := g.rail.deck f.curved _ hm
    exact ⟨_, hn, fun _ => by rw [Function.comp_apply, e, d]; rfl⟩
  axial _ hp := by rw [f.stretch_comp g hp]; exact f.axial_comp g hp
  jet _ hp := by
    rw [f.stretch_comp g hp, norm_mul, mul_inv_rev]
    have h := (f.rail.jet _ hp).toMap.shrink_ball (inv_pos.mpr (g.rail.stretch_pos (f.maps hp)))
      (inv_le_one_of_one_le₀ (g.rail.fast _ (f.maps hp)))
    simp only [mul_one] at h
    exact (g.rail.jet _ (f.maps hp)).comp h
  -- Here we use the requirement on costly variation.
  stretch_jet _ hp := by
    rw [f.stretch_comp g hp, norm_mul]
    refine ((f.rail.stretch_jet _ hp).mul (g := stretch G ∘ F) ?_).congr
      ((A.isOpen.eventually_mem hp).mono (fun _ => f.stretch_comp g))
    rcases k with k | k
    · have u := f.rail.jet _ hp
      rw [le_antisymm ((f.upper _ hp).trans_eq k) (f.rail.fast _ hp), inv_one] at u
      exact u.feed (g.rail.stretch_jet _ (f.maps hp))
    · exact (JetBound.const _).congr (Eventually.of_forall (fun _ => g.constant k _ _))
  transverse _ hp := by rw [f.width_comp g hp]; exact f.transverse_comp g hp
  volume := by
    obtain ⟨a, ha, x⟩ := f.truss.volume
    obtain ⟨b, hb, y⟩ := g.truss.volume
    refine ⟨a * b, by rw [norm_mul, ha, hb, one_mul], fun p hp => ?_⟩
    rw [f.width_comp g hp, mul_pow, f.stretch_comp g hp, mul_mul_mul_comm,
      (x p hp).2, (y _ (f.maps hp)).2]
    exact ⟨mul_pos (x _ hp).1 (y _ (f.maps hp)).1, rfl⟩

/-- Composition when M=1 or second seam plain. -/
theorem thenSeam : Seam False A C (G ∘ F) (L * R) (M * N) where
  truss := f.truss_comp g k
  curved := g.curved
  maps := g.maps.comp f.maps
  core := g.core.comp f.core
  one := one_le_mul_of_one_le_of_one_le f.one g.one
  lower _ hp := by
    rw [f.stretch_comp g hp, norm_mul]
    exact mul_le_mul (f.lower _ hp) (g.lower _ (f.maps hp)) g.pos.le (norm_nonneg _)
  big := one_le_mul_of_one_le_of_one_le f.big g.big
  upper _ hp := by
    rw [f.stretch_comp g hp, norm_mul]
    exact mul_le_mul (f.upper _ hp) (g.upper _ (f.maps hp)) (norm_nonneg _)
      (zero_le_one.trans f.big)
  constant := nofun
  push b c hc hb T per := by
    have i : Factor A B F G (G ∘ F) :=
      ⟨f.rail, g.rail, (f.truss_comp g k).toRail, f.maps, fun _ _ => rfl⟩
    obtain ⟨a, ha, S, s, e⟩ := f.midpoint g i hc hb T per
    obtain ⟨U, u, h⟩ := g.push a c hc ha S s.periodic
    exact ⟨U, u, fun _ hp _ hd => (h _ (f.core hp) _ hd).trans (congrArg G (e _ hp _ hd))⟩

end Seam

section
variable {l s : 𝓡} (a : Taper.Linear A F l s)

include a

theorem linearSeam
    (e : ‖l‖ = L) (c : B.curved)
    (maps : MapsTo F A.scope B.scope) (core : MapsTo F A.core B.core)
    (push : CanPush A F L) : Seam m A B F L L :=
  have pos : 1 ≤ L := e ▸ a.fast
  have u (p) : ‖stretch F p‖ = L := by rw [a.toStraight.rate, e]
  ⟨a.truss, c, maps, core, pos, pos, fun _ _ => (u _).ge, fun _ _ => (u _).le,
    push, fun _ _ _ => by rw [a.toStraight.rate, a.toStraight.rate]⟩

theorem shortSeam
    (e : ‖l‖ = 1) (c : B.curved)
    (maps : MapsTo F A.scope B.scope) (core : MapsTo F A.core B.core)
    (seat : Seated A F) : Seam m A B F 1 1 :=
  linearSeam a e c maps core (a.truss.toRail.push_short seat a.truss.lower
    (fun _ _ => by rw [a.toStraight.rate, e]))

end

/-! ### Cuts -/

private theorem idLinear : Taper.Linear A id 1 1 where
  reg := .id
  axial _ := by simp
  repeats _ _ _ p := by simp
  jet p _ := by rw [norm_one, inv_one]; exact varJet p
  pos := one_pos
  fast := norm_one.ge
  degree _ := cInt.one_mem
  shrink := one_pos
  shape := by simp
  transverse _ _ _ _ := HasRegularDerivAlongAt.id.eqn.trans (one_smul _ _).symm

private theorem idSeam (c : A.curved) : Seam m A A id 1 1 :=
  shortSeam idLinear norm_one c (mapsTo_id _) (mapsTo_id _)
    ⟨fun _ hp => A.on_rim hp c, fun _ _ _ _ h => Or.inr ⟨c, h⟩⟩

/-- An intermediate shape of a seam. We keep a factorization
into two seams with the same marker. -/
inductive Cut (m : Prop) (A B : Gate) (H : AsymptoticVector3 → AsymptoticVector3) :
    ℝ → ℝ → (AsymptoticVector3 → AsymptoticVector3) → Prop where
  | mk {C F G l u r v} (a : Seam m A C F l u) (b : Seam m C B G r v)
      (e : EqOn H (G ∘ F) A.scope) : Cut m A B H (l * r) (u * v) F

theorem Seam.finish (f : Seam m A B F L M) : Cut m A B F L M F := by
  simpa using (Cut.mk f (idSeam f.curved) (H := F) (fun _ _ => rfl))

namespace Cut

variable {F' G' : AsymptoticVector3 → AsymptoticVector3}

theorem left (i : Cut m A B F L M F') (g : Seam n B C G R N) (k : M = 1 ∨ n) :
    Cut False A C (G ∘ F) (L * R) (M * N) F' := by
  obtain ⟨a, b, e⟩ := i
  rw [mul_assoc, mul_assoc]
  exact .mk a.forget (b.thenSeam g (k.imp_left fun h =>
    le_antisymm ((le_mul_of_one_le_left (zero_le_one.trans b.big) a.big).trans_eq h) b.big))
    (fun _ hp => congrArg G (e hp))

theorem right (i : Cut n B C G R N G') (f : Seam m A B F L M) (k : M = 1 ∨ n) :
    Cut False A C (G ∘ F) (L * R) (M * N) (G' ∘ F) := by
  obtain ⟨a, b, e⟩ := i
  rw [← mul_assoc, ← mul_assoc]
  exact .mk (f.thenSeam a k) b.forget (fun _ hp => e (f.maps hp))

variable (i : Cut m A B G R N F)
include i

theorem truss : Truss A F := by obtain ⟨a, -, -⟩ := i; exact a.truss
theorem rim : MapsTo F A.scope Wind.rim := by obtain ⟨a, -, -⟩ := i; exact a.rim

theorem le (g : Seam m A B G R N) (hp : p ∈ A.scope) :
    ‖stretch F p‖ ≤ ‖stretch G p‖ := by
  obtain @⟨C, F, H, _, _, _, _, a, b, e⟩ := i
  have f : Factor A C F H G := ⟨a.rail, b.rail, g.rail, a.maps, e⟩
  rw [f.stretch_eq hp, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (b.rail.fast _ (a.maps hp))

end Cut

/-! ### Pair estimate at a cut -/

/-- At a cut F of seam G, consider the displacement u of a point
(moving it on input according to leaf T, with an allowed acceleration b,
for final longitude shift t). Then u is Lipschitz-small as a function of
position in the circular chart at the cut. -/
theorem Cut.pair (i : Cut m A B G R N F) (g : Seam m A B G R N)
    (T : Leaf) (tr : A.curved → T.Periodic) {b t : 𝓡}
    (hb : ‖b‖ ≤ R) (ht : ‖t‖ < 1)
    {q} (hp : p ∈ A.core) (hq : q ∈ A.core) :
    let u x := F (T.stride b (wiggle G x t) x) - F x
    ‖u p - u q‖ ≤ ‖t‖ * ‖ring (F p) - ring (F q)‖ := by
  obtain @⟨C, F, H, _, _, _, _, l, r, h⟩ := i
  intro u
  have f : Factor A C F H G := ⟨l.rail, r.rail, g.rail, l.maps, h⟩
  obtain ⟨a, _, S, s, d⟩ := l.midpoint r f (b := b) norm_one.ge (by simpa) T tr
  have eq {x} (hx : x ∈ A.core) : u x = seed H a 1 S t (F x) := by
    rw [show u x = _ from congrArg (· - F x) (d _ hx t (by simpa)).symm]
    simp [Leaf.stride, seed, tuck]
  rw [eq hp, eq hq]
  exact s.around r.rail l.curved ht (l.maps (A.mem hq)) (l.maps (A.mem hp))

end

section

open AsymptoticSynthesis

/-! ## Scaling requests -/

/-- Conjugation by a plain spatial dilation. -/
def enlarge (s : 𝓡) (f : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (t : 𝓡) (x : AsymptoticVector3) :=
  s • f t (s⁻¹ • x)

def dilate (s : 𝓡) (m : Travel) : Travel :=
  ⟨enlarge s m.f, enlarge s m.b, enlarge s m.v⟩

variable {r s : 𝓡}

namespace Size

theorem one : Size 1 := ⟨one_pos, norm_one⟩

theorem mul (a : Size r) (b : Size s) : Size (r * s) :=
  ⟨mul_pos a.pos b.pos, by rw [norm_mul, a.unit, b.unit, mul_one]⟩

theorem max (a : Size r) (b : Size s) : Size (max r s) := by
  rcases le_total r s with h | h
  · simpa [max_eq_right h]
  · simpa [max_eq_left h]

end Size

section
open Function
variable {f : 𝓡 → AsymptoticVector3 → AsymptoticVector3}

private theorem reg (h : Regular (uncurry f)) : Regular (uncurry (enlarge s f)) :=
  (RegularOn.const s).smul
    (h.after (RegularOn.id.fst.prod ((RegularOn.const s⁻¹).smul RegularOn.id.snd)))

private theorem dirDerivWithin_enlarge (a : Size s) (h : Regular (uncurry f)) (t x v) :
    dirDerivWithin univ v (enlarge s f t) x = dirDerivWithin univ v (f t) (s⁻¹ • x) := by
  have u : Regular (f t) := h.after ((RegularOn.const t).prod .id)
  unfold enlarge
  rw [((HasRegularDerivAlongAt.const s).smul
    (((HasRegularDerivAlongAt.const s⁻¹).smul .id).after _ (u.regAt univ_mem))).eqn,
      zero_smul, zero_add, zero_smul, zero_add, dirDerivWithin_smul_dir, smul_inv_smul₀ a.pos.ne']

private theorem jac (a : Size s) (h : Regular (uncurry f)) (t x) :
    jacobianWithin univ (enlarge s f t) x = jacobianWithin univ (f t) (s⁻¹ • x) :=
  Matrix.ext fun _ _ => congrFun (dirDerivWithin_enlarge a h t x _) _

private theorem rad (a : Size s) {x : AsymptoticVector3}
    (hx : s * r < clen x) : r < clen (s⁻¹ • x) := by
  rw [clen_smul, abs_of_pos (inv_pos.mpr a.pos), lt_inv_mul_iff₀ a.pos]
  exact hx

private theorem rate (a : Size s) (h : ∀ p, Rate 0 (uncurry f) p) (p) :
    Rate 0 (uncurry (enlarge s f)) p := by
  simp only [Rate, neg_zero, Real.exp_zero] at h ⊢
  have j := varJet p
  exact (JetBound.const_of a.unit.le).smul_one_left
    ((j.fst.prod_same ((j.snd.const_smul s⁻¹).mono (by
      rw [norm_inv, a.unit, inv_one, mul_one]))).feed (h _))

/-- Scale a synthesis request (preserving all budgets but radius). -/
theorem large {m} {R : 𝓡} (a : Size s) (h : Request 0 r m) (le : s * r ≤ R) :
    Request 0 R (dilate s m) where
  regular_f := reg h.regular_f
  regular_b := reg h.regular_b
  regular_v := reg h.regular_v
  start := by ext x : 1; simp [dilate, enlarge, h.start, a.pos.ne']
  left_inv t x := by simp [dilate, enlarge, a.pos.ne', h.left_inv t _]
  right_inv t x := by simp [dilate, enlarge, a.pos.ne', h.right_inv t _]
  ode t x := by
    simp only [dilate, enlarge, inv_smul_smul₀ a.pos.ne']
    exact (h.ode _ _).const_smul s
  sol t x := by
    simp only [dilate, cdiv, dirDerivWithin_enlarge a h.regular_v]
    exact h.sol t _
  supp t _ hx := by simp [dilate, enlarge, h.supp t (rad a (le.trans_lt hx))]
  silent ht := by ext x : 1; simp [dilate, enlarge, h.silent ht]
  rate_v := rate a h.rate_v
  jac_f t x := by simp only [dilate, jac a h.regular_f]; exact h.jac_f ..
  jac_b t x := by simp only [dilate, jac a h.regular_b]; exact h.jac_b ..

theorem weaken {m} (h : Request 0 r m) (k : r ≤ s) : Request 0 s m :=
  { h with supp := fun _ _ hx => h.supp _ (k.trans_lt hx) }

end

/-! ## Runs -/

theorem heat (s : 𝓡) (f : AsymptoticVector3 → AsymptoticVector3) (x) :
    rehearse s 0 f x = s • f (s⁻¹ • x) := by
  simp [rehearse, O2.rotate]

namespace Run

def scale (a : Run) (u : Size s) : Run where
  r := s * a.r
  n := a.n
  step i := dilate s (a.step i)
  ambient i := withLens u.unit 0 (a.ambient i)

variable {a b : Run} {M N : ℝ}

theorem OK.one (h : a.OK M) : 1 ≤ M :=
  (h.warp le_rfl).bound

theorem apply_scale (a : Run) (u : Size s) (i x) :
    (a.scale u).ambient i x = s • a.ambient i (s⁻¹ • x) :=
  heat s _ x

theorem OK.scale (h : a.OK M) (u : Size s) : (a.scale u).OK M where
  radius := u.mul h.radius
  n_pos := h.n_pos
  n_small := h.n_small
  step hi := large u (h.step hi) le_rfl
  start := Equiv.ext fun _ => by
    rw [apply_scale, h.start, Equiv.refl_apply, smul_inv_smul₀ u.pos.ne']; rfl
  recur hi x := by
    rw [apply_scale, apply_scale, h.recur hi]
    simp only [Run.scale, dilate, enlarge, inv_smul_smul₀ u.pos.ne']
  warp hi := (h.warp hi).rehearse u.unit _
  ni_step := (NearlyInternalOn.const s).smul (h.ni_step.comp
    (NearlyInternalOn.id.fst.prod (NearlyInternalOn.id.snd.fst.prod
      ((NearlyInternalOn.const s⁻¹).smul NearlyInternalOn.id.snd.snd)))
    (fun _ hp => ⟨hp.1, trivial⟩))
  ni := by
    simp only [apply_scale]
    exact (NearlyInternalOn.const s).smul (h.ni.comp
      (NearlyInternalOn.id.fst.prod ((NearlyInternalOn.const s⁻¹).smul NearlyInternalOn.id.snd))
      (fun _ hp => ⟨hp.1, trivial⟩))
  ni_symm := by
    simp only [Run.scale, withLens_symm, withLens_apply, heat]
    exact (NearlyInternalOn.const s).smul (h.ni_symm.comp
      (NearlyInternalOn.id.fst.prod ((NearlyInternalOn.const s⁻¹).smul NearlyInternalOn.id.snd))
      (fun _ hp => ⟨hp.1, trivial⟩))

private theorem split_at {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    {S : Set (Hyper ℕ × X)} {f : Hyper ℕ × X → AsymptoticVector3}
    (n : Hyper ℕ)
    (l : NearlyInternalOn f {p | p ∈ S ∧ p.1 < n})
    (r : NearlyInternalOn f {p | p ∈ S ∧ n ≤ p.1}) :
    NearlyInternalOn f S :=
  (NearlyInternalOn.cut_lt NearlyInternalOn.id.fst (.const n)).split Model.Germ.mv l
    (r.mono fun _ hp => ⟨hp.1, le_of_not_gt hp.2⟩)

/-- Concatenate runs. -/
def join (a b : Run) : Run where
  r := max a.r b.r
  n := a.n + b.n
  step i := if i < a.n then a.step i else b.step (i - a.n)
  ambient i :=
    if i < a.n then a.ambient i
    else (a.ambient a.n).trans (b.ambient (i - a.n))

variable {i : Hyper ℕ}

theorem right (d : a.n ≤ i) :
    (a.join b).ambient i = (a.ambient a.n).trans (b.ambient (i - a.n)) :=
  ite_eq_right d.not_gt

theorem OK.left (h : b.OK N) (d : i ≤ a.n) :
    (a.join b).ambient i = a.ambient i := by
  rcases d.lt_or_eq with d | rfl
  · exact ite_eq_left d
  · rw [right le_rfl, tsub_self, h.start]
    rfl

omit [Scale] in
private theorem ni_sub {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    {S : Set (Hyper ℕ × X)} : NearlyInternalOn (fun p => p.1 - i) S := by
  have u : NearlyInternal (fun j => j - i) := by ni_hyper
  exact u.after NearlyInternalOn.id.fst

theorem OK.join (h : a.OK M) (k : b.OK N) : (a.join b).OK (M * N) where
  radius := h.radius.max k.radius
  n_pos := h.n_pos.trans_le le_self_add
  n_small := h.n_small.add k.n_small
  step {i} hi := by
    simp only [Run.join]
    split
    · exact weaken (h.step ‹_›) (le_max_left ..)
    · exact weaken (k.step ((tsub_lt_iff_left (le_of_not_gt ‹_›)).mpr hi)) (le_max_right ..)
  start := (k.left h.n_pos.le).trans h.start
  recur {i} hi x := by
    rcases lt_or_ge i a.n with d | d
    · rw [k.left (by transfer j [d]; omega), k.left d.le, h.recur d]
      simp [Run.join, d]
    · rw [right (d.trans le_self_add), right d,
        ← tsub_add_eq_add_tsub d,
        Equiv.trans_apply, k.recur ((tsub_lt_iff_left d).mpr hi)]
      simp [Run.join, d.not_gt]
  warp {i} hi := by
    rcases lt_or_ge i a.n with d | d
    · rw [k.left d.le]
      exact (h.warp d.le).mono (le_mul_of_one_le_right (zero_le_one.trans h.one) k.one)
    · rw [right d]
      exact (h.warp le_rfl).trans (k.warp (tsub_le_iff_left.mpr hi))
  ni_step := by
    refine split_at a.n ?_ ?_
    · exact (h.ni_step.mono (fun _ hp => ⟨hp.2, trivial⟩)).congr
        (fun _ hp => by simp [Run.join, hp.2])
    · exact (k.ni_step.comp ((ni_sub (i := a.n)).prod NearlyInternalOn.id.snd)
        (fun _ hp => ⟨(tsub_lt_iff_left hp.2).mpr hp.1.1, trivial⟩)).congr
          (fun _ hp => by simp [Run.join, hp.2.not_gt])
  ni := by
    refine split_at a.n ?_ ?_
    · exact (h.ni.mono (fun _ hp => ⟨hp.2.le, trivial⟩)).congr
        (fun _ hp => by rw [k.left hp.2.le])
    · exact (k.ni.comp ((ni_sub (i := a.n)).prod
        ((h.warp le_rfl).reg.ni.after NearlyInternalOn.id.snd))
        (fun _ hp => ⟨tsub_le_iff_left.mpr (show _ ≤ a.n + b.n from hp.1.1), trivial⟩)).congr
          (fun _ hp => by rw [right hp.2]; rfl)
  ni_symm := by
    refine split_at a.n ?_ ?_
    · exact (h.ni_symm.mono (fun _ hp => ⟨hp.2.le, trivial⟩)).congr
        (fun _ hp => by rw [k.left hp.2.le])
    · exact ((h.warp le_rfl).regular_symm.ni.after
        (k.ni_symm.comp ((ni_sub (i := a.n)).prod NearlyInternalOn.id.snd)
          (fun _ hp => ⟨tsub_le_iff_left.mpr (show _ ≤ a.n + b.n from hp.1.1), trivial⟩))).congr
            (fun _ hp => by rw [right hp.2]; rfl)

def once (r : 𝓡) (m : Travel) (E : AsymptoticVector3 ≃ AsymptoticVector3) : Run :=
  ⟨r, 1, fun _ => m, fun i => if i < 1 then .refl _ else E⟩

theorem single {m : Travel} {E : AsymptoticVector3 ≃ AsymptoticVector3}
    (radius : Size r) (step : Request 0 r m)
    (eq : ∀ x, E x = m.f 1 x)
    (warp : Warp E 1) : (once r m E).OK 1 where
  radius := radius
  n_pos := show (0 : Hyper ℕ) < 1 from one_pos
  n_small := Hyper.small_one
  step _ := step
  start := ite_eq_left one_pos
  recur {i} hi x := by
    simp only [once, ite_eq_left (show i < 1 from hi),
      ite_eq_right (show ¬ i + 1 < 1 from le_add_self.not_gt)]
    exact eq x
  warp _ := by simp only [once]; split; exact Warp.refl; exact warp
  ni_step := step.regular_v.ni.after NearlyInternalOn.id.snd
  ni := by
    refine split_at 1 ?_ ?_
    · exact NearlyInternalOn.id.snd.congr (fun _ hp => by simp [once, hp.2])
    · exact (warp.reg.ni.after NearlyInternalOn.id.snd).congr
        (fun _ hp => by simp [once, hp.2.not_gt])
  ni_symm := by
    refine split_at 1 ?_ ?_
    · exact NearlyInternalOn.id.snd.congr (fun _ hp => by simp [once, hp.2])
    · exact (warp.regular_symm.ni.after NearlyInternalOn.id.snd).congr
        (fun _ hp => by simp [once, hp.2.not_gt])

end Run

end

/-! ## Stages -/

open Taper

open scoped Classical in
def start (A : Gate) (p : AsymptoticVector3) := if A.curved then ring p else p

/-- Placement through the source chart (straight or curved) into the
scaled target chart. -/
structure Position (A : Gate) (F : AsymptoticVector3 → AsymptoticVector3)
    (E : AsymptoticVector3 ≃ AsymptoticVector3) (s : 𝓡) : Prop where
  size : Size s
  placed : ∀ p ∈ A.scope, E (start A p) = s • ring (F p)

/-- Placement for each nonempty prefix of the run via some cut,
including the final placement through F. -/
def Scenes (m : Prop) (A B : Gate)
    (F : AsymptoticVector3 → AsymptoticVector3) (L M : ℝ) (a : Run) : Prop :=
  ∀ i ∈ Ioc 0 a.n, ∃ H s, Cut m A B F L M H ∧ Position A H (a.ambient i) s ∧
    (i = a.n → H = F)

/-- Stage realizing a seam F with stretch bounds L and M; realized orbits
come from a slow hyperfinite sequence of requests. M also serves as the
Warp budget for every prefix of the orbit. Again m marks a plain stage
(constant stretch on the final and intermediate shapes and remaining
factors). -/
structure Stage (m : Prop) (A B : Gate)
    (F : AsymptoticVector3 → AsymptoticVector3) (L M : ℝ) : Prop where
  seam : Seam m A B F L M
  play : ∃ a : Run, a.OK M ∧ Scenes m A B F L M a

variable {m n : Prop} {A B C : Gate} {F G : AsymptoticVector3 → AsymptoticVector3} {L M K N : ℝ}

/-- A single request gives a stage. -/
theorem stage {r s} {d} {E : AsymptoticVector3 ≃ AsymptoticVector3}
    (radius : Size r) (step : AsymptoticSynthesis.Request 0 r d)
    (eq : ∀ x, E x = d.f 1 x) (warp : Warp E 1)
    (pos : Position A F E s) (seam : Seam m A B F 1 1) :
    Stage m A B F 1 1 := by
  refine ⟨seam, _, Run.single radius step eq warp, ?_⟩
  rintro i ⟨h, -⟩
  refine ⟨F, s, seam.finish, ?_, fun _ => rfl⟩
  simpa [Run.once, show ¬ i < 1 by transfer j [h]; omega]

/-- Joining stages: scale the second run up to match the first output
(with the first stage costing one or the second stage plain). -/
theorem Stage.join (f : Stage m A B F L M) (g : Stage n B C G K N)
    (k : M = 1 ∨ n) :
    Stage False A C (G ∘ F) (L * K) (M * N) := by
  obtain ⟨a, u, h⟩ := f.play
  obtain ⟨b, v, j⟩ := g.play
  obtain ⟨_, s, -, d, e⟩ := h _ ⟨u.n_pos, le_rfl⟩
  rw [e rfl] at d
  have w := v.scale d.size
  refine ⟨f.seam.thenSeam g.seam k, _, u.join w, ?_⟩
  rintro i ⟨ip, il⟩
  change i ≤ a.n + b.n at il
  rcases le_or_gt i a.n with l | l
  · rw [w.left l]
    obtain ⟨_, _, c, p, -⟩ := h i ⟨ip, l⟩
    have ni : i ≠ a.n + b.n := (l.trans_lt (lt_add_of_pos_right _ v.n_pos)).ne
    exact ⟨_, _, c.left g.seam k, p, fun hi => (ni hi).elim⟩
  · rw [Run.right l.le]
    obtain ⟨H, t, c, p, fin⟩ := j (i - a.n) ⟨tsub_pos_of_lt l, tsub_le_iff_left.mpr il⟩
    refine ⟨_, _, c.right f.seam k, ⟨d.size.mul p.size, ?_⟩, ?_⟩
    · intro x hx
      rw [Equiv.trans_apply, Run.apply_scale, d.placed _ hx,
        inv_smul_smul₀ d.size.pos.ne',
        show ring (F x) = start B (F x) by simp [start, f.seam.curved],
        p.placed _ (f.seam.maps hx), smul_smul]
      rfl
    · intro hi
      change i = a.n + b.n at hi
      rw [fin (by rw [hi, add_tsub_cancel_left])]

end VorticityPreparation.Asymptotic.Wind.Splice

end

end OAI.MathematicalPhysics.NavierStokes
