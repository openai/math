module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldTransform
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Ribbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.ShortTube
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Elementary soft-field toolkit

* Algebra for widths (`Fine` etc.) and bands.
* Reversible stationary fields (`Awake`), including closure.
* Stage arithmetic; core and gap as radial sets.
* Pitch windows as tubes; straight windows around MID.
* Regularity from pitch widths and support.
* Stability under differentiation and limits.

See also `Short.Tube` for general tube calculus (including rates
in the straight and pitch directions, primitives and dilations).

Limit statements use approximation to all prices (`Approach`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

/-! ## Limits -/

section
variable {A B : Type}

/-- Approximation to all prices. -/
def Approach [Sub A] [Prices A] (x : A) (P : A → Prop) :=
  ∀ p, ∃ y, P y ∧ Price p (y - x)

namespace Approach

section
variable [Sub A] [Prices A] {x : A} {P Q : A → Prop}

theorem mono (h : Approach x P) (g : ∀ ⦃y⦄, P y → Q y) : Approach x Q :=
  fun p =>
    let ⟨y, hy, hp⟩ := h p
    ⟨y, g hy, hp⟩

theorem nonempty (h : Approach x P) : ∃ y, P y :=
  let ⟨y, hy, _⟩ := h 0
  ⟨y, hy⟩

theorem map [Sub B] [Prices B] (h : Approach x P) (f : A → B) {R : B → Prop}
    (g : ∀ ⦃y⦄, P y → R (f y))
    (hc : ∀ ⦃p y⦄, Price p (y-x) → Price p (f y - f x)) : Approach (f x) R :=
  fun p =>
    let ⟨y, hy, hp⟩ := h p
    ⟨f y, g hy, hc hp⟩

theorem eq [AddCommGroup B] [Prices B] [PriceGroup B]
    {f g : A → B} (h : Approach x P)
    (he : ∀ ⦃y⦄, P y → f y = g y)
    (hf : ∀ ⦃p y⦄, Price p (y-x) → Price p (f y - f x))
    (hg : ∀ ⦃p y⦄, Price p (y-x) → Price p (g y - g x)) :
    f x = g x := by
  refine eq_of_price fun p => ?_
  obtain ⟨y, hy, hp⟩ := h p
  refine (hf hp).sub_symm.sub_trans ?_
  rw [he hy]
  exact hg hp

end

section
variable [AddCommGroup A] [Prices A] [PriceGroup A]
         {x : A} {P : A → Prop}

theorem fixed (h : Approach x P) (f : A → A)
    (he : ∀ ⦃y⦄, P y → f y = y)
    (hf : ∀ ⦃p y⦄, Price p (y-x) → Price p (f y - f x)) :
    f x = x :=
  h.eq (g := id) he hf (fun _ _ hp => hp)

theorem price {p : ℝ} (h : Approach x P)
    (he : ∀ ⦃y⦄, P y → Price p y) : Price p x := by
  obtain ⟨y, hy, hp⟩ := h p
  simpa only [sub_sub_cancel] using (he hy).sub hp

theorem vanishes {f : B → A} {P : (B → A) → Prop} (h : Approach f P)
    {b : B} (he : ∀ ⦃g⦄, P g → g b = 0) : f b = 0 := by
  refine zero_of_price fun p => ?_
  obtain ⟨g, hg, hp⟩ := h p
  simpa only [Pi.sub_apply, he hg, sub_zero] using hp.sub_symm.apply b

theorem support {f : B → A} {P : (B → A) → Prop} {U : Set B} (h : Approach f P)
    (he : ∀ ⦃g⦄, P g → Function.support g ⊆ U) : Function.support f ⊆ U := by
  intro b hb
  by_contra hu
  exact hb (h.vanishes fun g hg => not_ne_iff.mp fun hn => hu (he hg hn))

end

section
variable [Zoom] [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {f : A → B} {P : (A → B) → Prop}

theorem hol_comp {X : Type} [Arcs X] {U : Set X} (h : Approach f P) (r : X → A)
    (he : ∀ ⦃g⦄, P g → Hol (fun x => g (r x)) U) : Hol (fun x => f (r x)) U := by
  intro x hx hu
  refine arc_of_approx fun _ _ p => ?_
  obtain ⟨g, hg, hp⟩ := h p
  exact ⟨_, he hg hx hu, fun t _ => hp.sub_symm.apply _⟩

theorem hol [Arcs A] {U : Set A} (h : Approach f P)
    (he : ∀ ⦃g⦄, P g → Hol g U) : Hol f U :=
  h.hol_comp id he

variable {R S : Type} [Reps A R] [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem lifts (h : Approach f P)
    (he : ∀ ⦃g⦄, P g → Lifts g) : Lifts f := by
  refine .limit fun p => ?_
  obtain ⟨g, hg, hp⟩ := h p
  exact ⟨g, he hg, fun a _ => hp.apply a⟩

theorem uniform [Arcs A] [Sub A] [Prices A] {w : ℝ} (h : Approach f P)
    (he : ∀ ⦃g⦄, P g → UniformZ w g) : UniformZ w f :=
  ⟨h.lifts fun _ hg => (he hg).lifts, fun _ => h.hol fun _ hg => (he hg).hol _⟩

end

section

variable [Zoom] [AddCommGroup A] [Prices A] [PriceGroup A]

theorem sym {f : K4 → Matrix (Fin 4) (Fin 4) A} {P : _ → Prop} (h : Approach f P)
    (he : ∀ ⦃g⦄, P g → SymF g) : SymF f :=
  SymF.iff.mpr fun X i j =>
    h.eq (f := fun g => g X j i) (g := fun g => g X i j)
      (fun _ hg => (he hg).apply _ _ _)
      (fun _ _ hp => (hp.apply X).entry j i)
      (fun _ _ hp => (hp.apply X).entry i j)

variable {f : K4 → A} {P : (K4 → A) → Prop}

theorem still (h : Approach f P)
    (he : ∀ ⦃g⦄, P g → Still g) : Still f :=
  fun X y u k hk =>
    h.eq (f := fun g => g (X + shift4 y u k)) (g := fun g => g X)
      (fun _ hg => he hg X y u k hk)
      (fun _ _ hp => hp.apply (X + shift4 y u k))
      (fun _ _ hp => hp.apply X)

theorem flo [Module KC A] [PriceSMul KC A] (h : Approach f P)
    {l : Label} (he : ∀ ⦃g⦄, P g → Flo l g) : Flo l f := by
  intro X y u k hk
  refine h.eq (f := fun g => g (X + shift4 y u k)) (g := fun g => ph l y u k • g X)
    (fun _ hg => he hg X y u k hk) (fun _ _ hp => hp.apply (X + shift4 y u k)) ?_
  intro p g hp
  rw [← smul_sub, ← zero_add p]
  exact (Price.phase _).smul (hp.apply X)

end
end Approach
end

variable [Zoom]

/-! ## Straight widths and stationary fields -/

variable {w z : ℝ}

namespace Shell
variable {A : Type} [Arcs A] {f g : K4 → A}

theorem mono {w' z'} (h : Shell w z f) (hw : w ≤ w') (hz : z ≤ z') :
    Shell w' z' f :=
  fun x u => (h x u).mono (Set.prod_mono (disc_anti hz) (disc_anti hw))

theorem const (c : A) : Shell w z (fun _ => c) := fun _ _ => .const _

theorem zero [Zero A] : Shell w z (0 : K4 → A) := const 0

theorem hol_still (h : Shell w z f) (h₀ : Still f) {p : ℝ} (hw : w ≤ p) (hz : z ≤ p)
    (X : K4) : Hol f (disc p X) :=
  let hf : Hol (fun X : K4 => (X 2, X 3)) (disc p X) := (Hol.id.apply _).pair (Hol.id.apply _)
  ((h (X 2) (X 3)).comp hf (fun _ hy =>
    ⟨disc_anti hz ((mem_disc.mp hy).apply 2),
    disc_anti hw ((mem_disc.mp hy).apply 3)⟩)).congr fun Y _ => h₀.section_eq Y

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]

theorem add (h : Shell w z f) (k : Shell w z g) : Shell w z (f + g) :=
  fun x u => (h x u).add (k x u)

theorem neg (h : Shell w z f) : Shell w z (-f) :=
  fun x u => (h x u).neg

theorem sub (h : Shell w z f) (k : Shell w z g) : Shell w z (f - g) :=
  fun x u => (h x u).sub (k x u)

theorem const_smul {S : Type*} [Monoid S] [DistribMulAction S A] [SMulCommClass K S A]
    (h : Shell w z f) (c : S) : Shell w z (c • f) :=
  fun x u => (h x u).linear (c • (LinearMap.id : A →ₗ[K] A))

theorem limit (h : Approach f (Shell w z)) : Shell w z f :=
  fun x u => h.hol_comp (fun v : K × K => section4 v.1 v.2) fun _ hg => hg x u

end Shell

namespace Awake
variable {f g : MF}

theorem mono {w' z'} (h : Awake w z f) (hw : w ≤ w') (hz : z ≤ z') :
    Awake w' z' f :=
  { h with shell := h.shell.mono hw hz }

theorem zero : Awake w z 0 where
  reg := .zero
  sym := .zero
  still := .const _
  reality := bar_zero
  reversible := revF_zero
  shell := .zero

theorem add (h : Awake w z f) (k : Awake w z g) : Awake w z (f + g) where
  reg := h.reg.add k.reg
  sym := h.sym.add k.sym
  still := h.still.add k.still
  reality := by rw [bar_add, h.reality, k.reality]
  reversible := by rw [revF_add, h.reversible, k.reversible]
  shell := h.shell.add k.shell

theorem smul (h : Awake w z f) (c : K) : Awake w z (c • f) where
  reg := h.reg.const_smul c
  sym := h.sym.const_smul c
  still := h.still.post (c • ·)
  reality := by rw [bar_smul_K, h.reality]
  reversible := by rw [revF_smul, h.reversible]
  shell := h.shell.const_smul c

theorem neg (h : Awake w z f) : Awake w z (-f) := by
  simpa only [neg_one_smul] using h.smul (-1)

theorem sub (h : Awake w z f) (k : Awake w z g) : Awake w z (f - g) :=
  sub_eq_add_neg f g ▸ h.add k.neg

theorem uniform (h : Awake w z f) (hw : w ≤ z) : UniformZ z f :=
  ⟨h.reg.lifts, h.shell.hol_still h.still hw le_rfl⟩

theorem limit (h : Approach f (Awake w z)) : Awake w z f where
  reg := ⟨max w z, h.uniform fun _ hg =>
    (hg.mono le_rfl (le_max_right _ _)).uniform (le_max_left _ _)⟩
  sym := h.sym fun _ hg => hg.sym
  still := h.still fun _ hg => hg.still
  reality := h.fixed _ (fun _ hg => hg.reality)
    (fun _ _ hp => by rw [← bar_sub]; exact price_bar_iff.mpr hp)
  reversible := h.fixed _ (fun _ hg => hg.reversible)
    (fun _ _ hp => by rw [← revF_sub]; exact price_revF _ hp)
  shell := .limit (h.mono fun _ hg => hg.shell)

end Awake

theorem Pad.limit {v : Ribbon} (h : Approach v (Pad w)) : Pad w v where
  lifts := h.lifts fun _ hu => hu.lifts
  freq := fun _ ha => Classical.byContradiction fun hn =>
    ha (h.vanishes fun _ hu => hu.van hn)

variable [Request] [Design] [Forecast] {s : Stage} {i : Beat}

namespace AwakeData
variable {v : Ribbon}

theorem mono {w'} (h : AwakeData s w v) (he : w ≤ w') : AwakeData s w' v :=
  { h with pad := h.pad.mono he }

theorem limit (h : Approach v (AwakeData s w)) : AwakeData s w v where
  pad := .limit (h.mono fun _ hu => hu.pad)
  reality := h.fixed _ (fun _ hu => hu.reality)
    (fun _ _ hp => by rw [← conjR_sub]; exact price_conjR hp)
  reversible := h.fixed _ (fun _ hu => hu.reversible)
    (fun _ _ hp => by rw [← revR_sub]; exact price_revR hp)
  sighted := h.fixed _ (fun _ hu => hu.sighted)
    (fun _ _ hp => by rw [← sight_sub]; exact price_sight _ _ hp)

end AwakeData

/-! ## Labels -/

section
variable (s i)

theorem lab_eq :
    lab s i = ((s.α * (s.ct * s.sound i), 0), s.τ * s.sound i) := by
  simp only [lab, Frame.lab, mul_zero, add_zero]
  rfl

theorem lab_b : (lab s i).b = s.α * (s.ct * s.sound i) := by rw [lab_eq]

theorem lab_q : (lab s i).q = 0 := by rw [lab_eq]

theorem lab_ell : (lab s i).ell = s.τ * s.sound i := by rw [lab_eq]

theorem lab_zero : lab s 0 = 0 := by
  have : s.sound 0 = 0 := by simp [Stage.sound, Clk.tone]
  rw [lab_eq, this, mul_zero, mul_zero, mul_zero]
  rfl

theorem lab_add (j : Beat) : lab s (i+j) = lab s i + lab s j := by
  have : s.sound (i+j) = s.sound i + s.sound j := by
    simp only [Stage.sound, Clk.tone, Beat.pair_add, Prod.fst_add, Prod.snd_add]
    ring
  rw [lab, this, lab, lab, ← Frame.lab_add]
  exact congrArg _ (Prod.ext rfl (add_zero (0 : K)).symm)

theorem lab_neg : lab s (-i) = -lab s i :=
  eq_neg_of_add_eq_zero_left (by rw [← lab_add, neg_add_cancel, lab_zero])

theorem lab_sub (j : Beat) : lab s (i-j) = lab s i - lab s j := by
  rw [sub_eq_add_neg, lab_add, lab_neg, sub_eq_add_neg]

theorem lab_lifts : Lifts (lab s) := by
  have hs : Lifts s.sound :=
    ((Zed.lifts_val_iff.mpr LiftsOn.id.fst).mul (.const _)).add
      ((Zed.lifts_val_iff.mpr LiftsOn.id.snd).mul (.const _))
  rw [funext (lab_eq s)]
  exact (((LiftsOn.const _).mul ((LiftsOn.const _).mul hs)).pair (.const _)).pair
    ((LiftsOn.const _).mul hs)

end

theorem tick_zero : Tick s 0 := ⟨fun _ => rfl, .zero⟩

theorem Tick.add {j} (hi : Tick s i) (hj : Tick s j) : Tick s (i+j) :=
  ⟨fun h => by rw [Prod.snd_add, hi.1 h, hj.1 h, add_zero], hi.2.add hj.2⟩

/-! ## Pitch widths -/

variable {t : K}

namespace Fine
variable {A : Type} [Arcs A] {f g : K4 → A}

theorem mono {w'} (h : Fine s f t w) (e : w ≤ w') : Fine s f t w' :=
  fun u => (h u).mono (Set.prod_mono (disc_anti e) le_rfl)

theorem center {t'} (h : Fine s f t w) (e : t' ∈ disc w t) :
    Fine s f t' w :=
  fun u => (h u).mono (Set.prod_mono (disc_subset e) le_rfl)

theorem const (c : A) : Fine s (fun _ => c) t w :=
  fun _ => .const _

theorem zero [Zero A] : Fine s (0 : K4 → A) t w := const 0

theorem pre_rev (h : Fine s f t w) (hs : s.Valid) :
    Fine s (fun X => f (rev X)) t w := by
  intro u
  have hk : Hol (fun p : K × K => (p.1, -p.2)) (disc w t ×ˢ disc s.bandN u) :=
    Hol.id.fst.pair Hol.id.snd.neg
  refine ((h (-u)).comp hk ?_).congr fun p _ => ?_
  · intro p hp
    refine ⟨hp.1, mem_disc.mpr ?_⟩
    change High _ (-p.2 - -u)
    rw [neg_sub_neg]
    exact (mem_disc.mp hp.2).sub_symm
  · simp only [pitched, onSlice]
    have he : Function.Even s.ξ := hs.frame.plane.ξ_reg.even
    rw [he]
    congr 1
    funext j
    fin_cases j <;> simp [rev, section4]

section
variable {m n : Type} {f : K4 → Matrix m n A}

theorem entry (h : Fine s f t w) (a b) :
    Fine s (fun X => f X a b) t w :=
  fun u => ((h u).apply a).apply b

theorem matrix (h : ∀ a b, Fine s (fun X => f X a b) t w) : Fine s f t w :=
  fun u => hol_pi_iff.mpr fun a => hol_pi_iff.mpr fun b => h a b u

end

theorem conjKC {f : K4 → KC} (h : Fine s f t w) :
    Fine s (fun X => conj (f X)) t w :=
  fun u => (h u).linear (starLinearEquiv K (A := KC)).toLinearMap

theorem bar {f : MF} (h : Fine s f t w) : Fine s (bar f) t w :=
  .matrix fun a b => (h.entry a b).conjKC

theorem keepOff {f : MF} (h : Fine s f t w) (c) : Fine s (keepOff c f) t w := by
  refine .matrix fun a b => ?_
  simp only [keepOff_apply]
  by_cases he : a = c ∨ b = c
  · simp only [ite_eq_left he]; exact .const _
  · simp only [ite_eq_right he]; exact h.entry a b

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]

theorem add (h : Fine s f t w) (k : Fine s g t w) : Fine s (f + g) t w :=
  fun u => (h u).add (k u)

theorem neg (h : Fine s f t w) : Fine s (-f) t w :=
  fun u => (h u).neg

theorem sub (h : Fine s f t w) (k : Fine s g t w) : Fine s (f - g) t w :=
  fun u => (h u).sub (k u)

theorem const_smul {S : Type*} [Monoid S] [DistribMulAction S A] [SMulCommClass K S A]
    (h : Fine s f t w) (c : S) : Fine s (c • f) t w :=
  fun u => (h u).linear (c • (LinearMap.id : A →ₗ[K] A))

theorem smul {B : Type} [Ring B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Module B A] [IsScalarTower K B A] [SMulCommClass K B A]
    {f : K4 → B} (h : Fine s f t w) (k : Fine s g t w) :
    Fine s (fun X => f X • g X) t w :=
  fun u => (h u).smul' (k u)

theorem revF {f : MF} (h : Fine s f t w) (hs : s.Valid) :
    Fine s (revF f) t w :=
  .matrix fun a b =>
    ((h.entry a b).pre_rev hs).const_smul (revWeight a * revWeight b)

theorem limit (h : Approach f (fun g => Fine s g t w)) : Fine s f t w :=
  fun u => h.hol_comp (fun v : K × K => section4 (v.1 * s.ξ v.2) v.2) fun _ hg => hg u

end Fine

namespace Filmy

theorem bar {f : MF} (h : Filmy s f) : Filmy s (bar f) :=
  fun _ _ a => (h _ _ a).bar

theorem revF {f : MF} (h : Filmy s f) (hs : s.Valid) : Filmy s (revF f) :=
  fun _ _ a => (h _ _ a).revF hs

variable {A : Type} [Arcs A] {f g : K4 → A}

theorem zero [Zero A] : Filmy s (0 : K4 → A) :=
  fun _ _ _ => .zero

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]

theorem add (h : Filmy s f) (k : Filmy s g) : Filmy s (f + g) :=
  fun _ _ a => (h _ _ a).add (k _ _ a)

theorem neg (h : Filmy s f) : Filmy s (-f) :=
  fun _ _ a => (h _ _ a).neg

theorem sub (h : Filmy s f) (k : Filmy s g) : Filmy s (f - g) :=
  fun _ _ a => (h _ _ a).sub (k _ _ a)

theorem const_smul {S : Type*} [Monoid S] [DistribMulAction S A] [SMulCommClass K S A]
    (h : Filmy s f) (c : S) : Filmy s (c • f) :=
  fun _ _ a => (h _ _ a).const_smul c

theorem limit (h : Approach f (Filmy s)) : Filmy s f :=
  fun _ _ a => .limit (h.mono fun _ hg => hg _ _ a)

end Filmy

namespace NoRougher
variable {A : Type} [Arcs A] {f g h : K4 → A}

theorem refl : NoRougher s f f := fun _ _ _ => id

theorem trans (hfg : NoRougher s f g) (hgh : NoRougher s g h) : NoRougher s f h :=
  fun _ _ a e => hgh _ _ a (hfg _ _ a e)

theorem filmy (hfg : NoRougher s f g) (hf : Filmy s f) : Filmy s g :=
  fun _ _ a => hfg _ _ a (hf _ _ a)

theorem of_filmy (hg : Filmy s g) : NoRougher s f g :=
  fun _ _ a _ => hg _ _ a

theorem add [AddCommGroup A] [Module K A] [Prices A] [Cart A]
    (hfg : NoRougher s f g) (hfh : NoRougher s f h) : NoRougher s f (g + h) :=
  fun _ _ a e => (hfg _ _ a e).add (hfh _ _ a e)

end NoRougher

/-! ## Band algebra -/

namespace Band

theorem bar {f : MF} (h : Band s i f) : Band s (-i) (bar f) where
  toProfile := by rw [lab_neg]; exact h.toProfile.bar
  fine t := (h.fine t).bar

theorem revF {f : MF} (h : Band s i f) (hs : s.Valid) :
    Band s (-i) (revF f) where
  toProfile := by rw [lab_neg]; exact h.toProfile.revF
  fine t := (h.fine t).revF hs

theorem keepOff {f : MF} (h : Band s i f) (c) : Band s i (keepOff c f) where
  toProfile := h.toProfile.keepOff c
  fine t := (h.fine t).keepOff c

variable {A R : Type} [Arcs A] [Reps A R] {f g : K4 → A}

section
variable [Zero A] [SMul KC A] {m n : Type} {f : K4 → Matrix m n A}

theorem entry (h : Band s i f) (a b) :
    Band s i (fun X => f X a b) where
  toProfile := h.toProfile.entry a b
  fine t := (h.fine t).entry a b

theorem matrix [Finite m] [Finite n] (h : ∀ a b, Band s i (fun X => f X a b)) :
    Band s i f where
  toProfile := .matrix fun a b => (h a b).toProfile
  fine t := .matrix fun a b => (h a b).fine t

end

variable [AddCommGroup A] [Module KC A]

theorem zero : Band s i (0 : K4 → A) where
  toProfile := .zero
  fine _ := .zero

variable [Module K A] [Prices A] [Cart A]
         [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem add (h : Band s i f) (k : Band s i g) : Band s i (f + g) where
  toProfile := h.toProfile.add k.toProfile
  fine t := (h.fine t).add (k.fine t)

theorem neg (h : Band s i f) : Band s i (-f) where
  toProfile := h.toProfile.neg
  fine t := (h.fine t).neg

theorem sub (h : Band s i f) (k : Band s i g) : Band s i (f - g) :=
  sub_eq_add_neg f g ▸ h.add k.neg

theorem const_smul {S : Type*} [Monoid S] [DistribMulAction S A]
    [SMulCommClass K S A] [SMulCommClass KC S A]
    (h : Band s i f) (c : S) : Band s i (c • f) where
  toProfile := h.toProfile.const_smul c
  fine t := (h.fine t).const_smul c

variable {B T : Type} [Ring B] [Module K B] [Prices B] [Arcs B] [Cart B]
         [Reps B T] [AddCommGroup T] [Module ℝ T] [RepsCart B T]
         [Module B A] [IsScalarTower K B A] [SMulCommClass K B A]
         [SMulCommClass KC B A] {f : K4 → B}

theorem still_smul (h : Band s i g) (hr : Reg f) (hs : Still f)
    (hf : ∀ t, Fine s f t s.bandN) :
    Band s i (fun X => f X • g X) where
  toProfile := h.toProfile.still_smul hs hr
  fine t := (hf t).smul (h.fine t)

theorem smul [SMul KC B] [IsScalarTower KC B A] {j}
    (h : Band s i f) (k : Band s j g) : Band s (i + j) (fun X => f X • g X) where
  toProfile := by rw [lab_add]; exact h.toProfile.smul k.toProfile
  fine t := (h.fine t).smul (k.fine t)

end Band

/-! ## Supported bands -/

section
omit [Request] [Design] [Forecast]

theorem support_keepOff (f : MF) (c) :
    Function.support (keepOff c f) ⊆ Function.support f := by
  intro X hx e
  apply hx
  ext a b : 1
  simp [keepOff_apply, e]

theorem support_bar (f : MF) :
    Function.support (bar f) ⊆ Function.support f := by
  intro X hx e
  apply hx
  ext a b : 1
  simp [bar_apply, e]

theorem rev_mem_support {f : MF} {X} (hx : X ∈ Function.support (revF f)) :
    rev X ∈ Function.support f := by
  intro e
  apply hx
  ext a b : 1
  simp [revF_apply, e]

theorem support_smul_subset {A : Type} {S : Type*} [Zero A] [SMulZeroClass S A]
    (f : K4 → S) (g : K4 → A) :
    Function.support (fun X => f X • g X) ⊆ Function.support g := by
  intro X hx e
  apply hx
  simp only [e, smul_zero]

private theorem support_matrix {m n A : Type} [Zero A] {f : K4 → Matrix m n A} {U : Set K4}
    (h : ∀ a b, Function.support (fun X => f X a b) ⊆ U) :
    Function.support f ⊆ U := by
  intro X hx
  by_contra hu
  exact hx (Matrix.ext fun a b => not_ne_iff.mp fun hn => hu (h a b hn))

end

section
variable {A R : Type} [Arcs A] [Reps A R] {f g : K4 → A} {d : ℝ}

theorem Belt.bar {f : MF} (h : Belt s i f) : Belt s (-i) (bar f) :=
  ⟨h.toBand.bar, (support_bar f).trans h.support⟩

theorem Belt.revF {f : MF} (h : Belt s i f) (hs : s.Valid) :
    Belt s (-i) (revF f) :=
  ⟨h.toBand.revF hs, fun X hx => show rev X ∈ core s from h.support (rev_mem_support hx)⟩

theorem Belt.keepOff {f : MF} (h : Belt s i f) (c) : Belt s i (keepOff c f) :=
  ⟨h.toBand.keepOff c, (support_keepOff f c).trans h.support⟩

theorem Sleeve.bar {f : MF} (h : Sleeve s d i f) : Sleeve s d (-i) (bar f) :=
  ⟨h.toBand.bar, (support_bar f).trans h.support⟩

theorem Sleeve.revF {f : MF} (h : Sleeve s d i f) (hs : s.Valid) :
    Sleeve s d (-i) (revF f) :=
  ⟨h.toBand.revF hs, fun X hx => show rev X ∈ gap s d from h.support (rev_mem_support hx)⟩

theorem Sleeve.keepOff {f : MF} (h : Sleeve s d i f) (c) : Sleeve s d i (keepOff c f) :=
  ⟨h.toBand.keepOff c, (support_keepOff f c).trans h.support⟩

section
variable [Zero A] [SMul KC A]

theorem Belt.van (h : Belt s i f) {X} (hx : X ∉ core s) : f X = 0 :=
  not_ne_iff.mp fun hn => hx (h.support hn)

theorem Sleeve.van (h : Sleeve s d i f) {X} (hx : X ∉ gap s d) : f X = 0 :=
  not_ne_iff.mp fun hn => hx (h.support hn)

variable {m n : Type} {f : K4 → Matrix m n A}

theorem Belt.entry (h : Belt s i f) (a b) :
    Belt s i (fun X => f X a b) :=
  ⟨h.toBand.entry a b, fun _ hx => h.support fun e => hx (congrArg (· a b) e)⟩

theorem Belt.matrix [Finite m] [Finite n] (h : ∀ a b, Belt s i (fun X => f X a b)) :
    Belt s i f :=
  ⟨.matrix fun a b => (h a b).toBand, support_matrix fun a b => (h a b).support⟩

theorem Sleeve.entry (h : Sleeve s d i f) (a b) :
    Sleeve s d i (fun X => f X a b) :=
  ⟨h.toBand.entry a b, fun _ hx => h.support fun e => hx (congrArg (· a b) e)⟩

theorem Sleeve.matrix [Finite m] [Finite n] (h : ∀ a b, Sleeve s d i (fun X => f X a b)) :
    Sleeve s d i f :=
  ⟨.matrix fun a b => (h a b).toBand, support_matrix fun a b => (h a b).support⟩

end

variable [AddCommGroup A] [Module KC A]

theorem Belt.zero : Belt s i (0 : K4 → A) :=
  ⟨.zero, fun _ hx => (hx rfl).elim⟩

theorem Sleeve.zero : Sleeve s d i (0 : K4 → A) :=
  ⟨.zero, fun _ hx => (hx rfl).elim⟩

variable [Module K A] [Prices A] [Cart A]
         [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem Belt.add (h : Belt s i f) (k : Belt s i g) : Belt s i (f + g) :=
  ⟨h.toBand.add k.toBand,
    (Function.support_add f g).trans (Set.union_subset h.support k.support)⟩

theorem Belt.neg (h : Belt s i f) : Belt s i (-f) :=
  ⟨h.toBand.neg, by rw [Function.support_neg]; exact h.support⟩

theorem Belt.sub (h : Belt s i f) (k : Belt s i g) : Belt s i (f - g) :=
  sub_eq_add_neg f g ▸ h.add k.neg

theorem Belt.const_smul {S : Type*} [Monoid S] [DistribMulAction S A]
    [SMulCommClass K S A] [SMulCommClass KC S A]
    (h : Belt s i f) (c : S) : Belt s i (c • f) :=
  ⟨h.toBand.const_smul c, (support_smul_subset _ _).trans h.support⟩

theorem Sleeve.add (h : Sleeve s d i f) (k : Sleeve s d i g) : Sleeve s d i (f + g) :=
  ⟨h.toBand.add k.toBand,
    (Function.support_add f g).trans (Set.union_subset h.support k.support)⟩

theorem Sleeve.neg (h : Sleeve s d i f) : Sleeve s d i (-f) :=
  ⟨h.toBand.neg, by rw [Function.support_neg]; exact h.support⟩

theorem Sleeve.sub (h : Sleeve s d i f) (k : Sleeve s d i g) : Sleeve s d i (f - g) :=
  sub_eq_add_neg f g ▸ h.add k.neg

theorem Sleeve.const_smul {S : Type*} [Monoid S] [DistribMulAction S A]
    [SMulCommClass K S A] [SMulCommClass KC S A]
    (h : Sleeve s d i f) (c : S) : Sleeve s d i (c • f) :=
  ⟨h.toBand.const_smul c, (support_smul_subset _ _).trans h.support⟩

variable {B T : Type} [Ring B] [Module K B] [Prices B] [Arcs B] [Cart B]
         [Reps B T] [AddCommGroup T] [Module ℝ T] [RepsCart B T]
         [Module B A] [IsScalarTower K B A] [SMulCommClass K B A]
         [SMulCommClass KC B A] {f : K4 → B}

theorem Belt.still_smul (h : Belt s i g) (hr : Reg f) (hs : Still f)
    (hf : ∀ t, Fine s f t s.bandN) :
    Belt s i (fun X => f X • g X) :=
  ⟨h.toBand.still_smul hr hs hf, (support_smul_subset _ _).trans h.support⟩

theorem Belt.smul [SMul KC B] [IsScalarTower KC B A] {j}
    (h : Belt s i f) (k : Belt s j g) : Belt s (i + j) (fun X => f X • g X) :=
  ⟨h.toBand.smul k.toBand, (support_smul_subset _ _).trans k.support⟩

theorem Sleeve.still_smul (h : Sleeve s d i g) (hr : Reg f) (hs : Still f)
    (hf : ∀ t, Fine s f t s.bandN) :
    Sleeve s d i (fun X => f X • g X) :=
  ⟨h.toBand.still_smul hr hs hf, (support_smul_subset _ _).trans h.support⟩

theorem Sleeve.smul [SMul KC B] [IsScalarTower KC B A] {j}
    (h : Sleeve s d i f) (k : Sleeve s d j g) : Sleeve s d (i + j) (fun X => f X • g X) :=
  ⟨h.toBand.smul k.toBand, (support_smul_subset _ _).trans k.support⟩

end

/-! ## Solver inputs -/

variable {f g : MF} {d : ℝ}

namespace PlumeIn

theorem zero (hi : Tick s i) : PlumeIn s i 0 :=
  ⟨.zero, hi, .zero⟩

theorem add (h : PlumeIn s i f) (k : PlumeIn s i g) : PlumeIn s i (f + g) :=
  ⟨h.toBelt.add k.toBelt, h.tick, h.sym.add k.sym⟩

theorem neg (h : PlumeIn s i f) : PlumeIn s i (-f) :=
  ⟨h.toBelt.neg, h.tick, h.sym.neg⟩

theorem sub (h : PlumeIn s i f) (k : PlumeIn s i g) : PlumeIn s i (f - g) :=
  sub_eq_add_neg f g ▸ h.add k.neg

theorem smul (h : PlumeIn s i f) (c : KC) : PlumeIn s i (c • f) :=
  ⟨h.toBelt.const_smul c, h.tick, h.sym.const_smul c⟩

theorem smulK (h : PlumeIn s i f) (c : K) : PlumeIn s i (c • f) :=
  ⟨h.toBelt.const_smul c, h.tick, h.sym.const_smul c⟩

theorem bar (h : PlumeIn s i f) : PlumeIn s (-i) (bar f) :=
  ⟨h.toBelt.bar, tick_neg.mpr h.tick, h.sym.bar⟩

theorem revF (h : PlumeIn s i f) (hs : s.Valid) : PlumeIn s (-i) (revF f) :=
  ⟨h.toBelt.revF hs, tick_neg.mpr h.tick, h.sym.revF⟩

end PlumeIn

namespace TugIn

theorem zero (hi : Tick s i) : TugIn s d i 0 :=
  ⟨.zero, hi, .zero⟩

theorem add (h : TugIn s d i f) (k : TugIn s d i g) : TugIn s d i (f + g) :=
  ⟨h.toSleeve.add k.toSleeve, h.tick, h.sym.add k.sym⟩

theorem neg (h : TugIn s d i f) : TugIn s d i (-f) :=
  ⟨h.toSleeve.neg, h.tick, h.sym.neg⟩

theorem sub (h : TugIn s d i f) (k : TugIn s d i g) : TugIn s d i (f - g) :=
  sub_eq_add_neg f g ▸ h.add k.neg

theorem smul (h : TugIn s d i f) (c : KC) : TugIn s d i (c • f) :=
  ⟨h.toSleeve.const_smul c, h.tick, h.sym.const_smul c⟩

theorem smulK (h : TugIn s d i f) (c : K) : TugIn s d i (c • f) :=
  ⟨h.toSleeve.const_smul c, h.tick, h.sym.const_smul c⟩

theorem bar (h : TugIn s d i f) : TugIn s d (-i) (bar f) :=
  ⟨h.toSleeve.bar, tick_neg.mpr h.tick, h.sym.bar⟩

theorem revF (h : TugIn s d i f) (hs : s.Valid) : TugIn s d (-i) (revF f) :=
  ⟨h.toSleeve.revF hs, tick_neg.mpr h.tick, h.sym.revF⟩

end TugIn

/-! ## Warp row -/

theorem lane_rev (hs : s.Valid) (X : K4) : lane s (rev X) = lane s X := by
  have he : Function.Even s.ξ := hs.frame.plane.ξ_reg.even
  change X 2 / s.ξ (-X 3) = _
  rw [he]
  rfl

namespace EvenFall

theorem zero : EvenFall s 0 := fun _ _ _ => rfl

theorem of_normal (h : NormalF f) : EvenFall s f := fun X _ => h.row X

theorem add (h : EvenFall s f) (k : EvenFall s g) : EvenFall s (f + g) :=
  fun X hx a => by rw [Pi.add_apply, Matrix.add_apply, h X hx a, k X hx a, add_zero]

theorem neg (h : EvenFall s f) : EvenFall s (-f) :=
  fun X hx a => by rw [Pi.neg_apply, Matrix.neg_apply, h X hx a, neg_zero]

theorem sub (h : EvenFall s f) (k : EvenFall s g) : EvenFall s (f - g) :=
  sub_eq_add_neg f g ▸ h.add k.neg

theorem const_smul {S : Type*} [SMulZeroClass S KC]
    (h : EvenFall s f) (c : S) : EvenFall s (c • f) :=
  fun X hx a => by rw [Pi.smul_apply, Matrix.smul_apply, h X hx a, smul_zero]

theorem bar (h : EvenFall s f) : EvenFall s (bar f) :=
  fun X hx a => by rw [bar_apply, h X hx a, map_zero]

theorem revF (h : EvenFall s f) (hs : s.Valid) : EvenFall s (revF f) :=
  fun X hx a => by rw [revF_apply, h (rev X) (by rwa [lane_rev hs]) a, smul_zero]

theorem limit (h : Approach f (EvenFall s)) : EvenFall s f := by
  intro X hx a
  refine zero_of_price fun p => ?_
  obtain ⟨g, hg, hp⟩ := h p
  have hp' := (hp.sub_symm.apply X).entry 2 a
  rwa [Pi.sub_apply, Matrix.sub_apply, hg X hx a, sub_zero] at hp'

end EvenFall

namespace Straight

theorem zero : Straight s 0 := ⟨.zero, .zero⟩

theorem of_normal (h : NormalF f) : Straight s f := ⟨h.sym, .of_normal h⟩

theorem add (h : Straight s f) (k : Straight s g) : Straight s (f + g) :=
  ⟨h.sym.add k.sym, h.fall.add k.fall⟩

theorem neg (h : Straight s f) : Straight s (-f) :=
  ⟨h.sym.neg, h.fall.neg⟩

theorem sub (h : Straight s f) (k : Straight s g) : Straight s (f - g) :=
  sub_eq_add_neg f g ▸ h.add k.neg

theorem const_smul {S : Type*} [SMulZeroClass S KC]
    (h : Straight s f) (c : S) : Straight s (c • f) :=
  ⟨h.sym.const_smul c, h.fall.const_smul c⟩

theorem bar (h : Straight s f) : Straight s (bar f) :=
  ⟨h.sym.bar, h.fall.bar⟩

theorem revF (h : Straight s f) (hs : s.Valid) : Straight s (revF f) :=
  ⟨h.sym.revF, h.fall.revF hs⟩

theorem limit (h : Approach f (Straight s)) : Straight s f :=
  ⟨h.sym fun _ hg => hg.sym, .limit (h.mono fun _ hg => hg.fall)⟩

end Straight

end

open scoped XPay

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {i : Beat}
variable {G : Rest} {w p q d d' : ℝ} {X : K4} {o t : K}

/-! ## Stage costs -/

section
variable (s : Stage)

theorem w_pos : 0 < s.w := by xpay []

theorem geom_pos : 0 < s.geom := by xpay []

theorem b'_pos : 0 < s.b' := by xpay []

theorem bandN_pos : 0 < s.bandN := by xpay s.weight_pos []

theorem freqLow_pos : 0 < freqLow s := by xpay s.weight_pos []

theorem shrink_pos : 0 < shrink s := by xpay s.weight_pos []

theorem bandR_pos : 0 < s.bandR := by xpay s.weight_pos []

theorem crumb_pos : 0 < crumb s := by xpay s.weight_pos []

theorem fee_pos : 0 < fee s := by xpay s.weight_pos []

theorem kickFee_pos : 0 < kickFee s := by xpay s.weight_pos []

theorem localToll_pos : 0 < localToll s := by xpay s.weight_pos []

theorem toll_pos : 0 < toll s := by xpay s.weight_pos []

theorem exactPrice_alpha : ExactPrice (shrink s) s.α :=
  .mon _

theorem alpha_pos : 0 < s.α := mon_pos _

theorem fy_strict : StrictMono s.fy :=
  fun _ _ h => mul_lt_mul_of_pos_left h s.weight_pos

theorem price_alpha_mul {x : K} :
    Price p (s.α * x) ↔ Price (p - shrink s) x := by
  constructor
  · intro h
    simpa only [mul_div_cancel_left₀ _ (alpha_pos s).ne'] using h.div (exactPrice_alpha s).low
  · intro h
    simpa only [add_sub_cancel] using (exactPrice_alpha s).price.mul h

end

/-- Label prices even fit a low rate; Y frequency is very cheap. -/
theorem lab_price (hs : s.Valid) (hi : Tick s i) :
    Price (-s.fy (24*s.b')) (lab s i) ∧
    Price (shrink s - s.fy (24*s.b')) (lab s i).b := by
  have sound : Price (-s.fy (22*s.b')) (s.sound i) :=
    ((hi.2.fst.mul hs.clk.fast_price).mono (by xpay s.weight_pos [])).add
      ((hi.2.snd.mul hs.clk.slow_price).mono (by xpay s.weight_pos []))
  have pb : Price (shrink s - s.fy (24*s.b')) (lab s i).b := by
    rw [lab_b]
    have pc : Price (-(s.fy s.geom)) s.ct := hs.frame.drift.ct_price
    exact ((exactPrice_alpha s).price.mul (pc.mul sound)).mono (by xpay s.weight_pos [])
  refine ⟨⟨⟨pb.mono (by xpay s.weight_pos []), ?_⟩, ?_⟩, pb⟩
  · change Price _ (lab s i).q
    rw [lab_q]
    exact .zero
  · change Price _ (lab s i).ell
    rw [lab_ell]
    exact (hs.frame.drift.τ_price.mul sound).mono (by xpay s.weight_pos [])

theorem Tick.price_freqLow (hi : Tick s i) (hs : s.Valid) :
    Price (-freqLow s) (lab s i) :=
  (lab_price hs hi).1.mono (by xpay s.weight_pos [])

theorem Tick.price (hi : Tick s i) (hs : s.Valid) : Price (-s.bandN) (lab s i) :=
  (lab_price hs hi).1.mono (by xpay s.weight_pos [])

/-! ### Thin -/

section
omit [Request] [Design] [Forecast]

private theorem plane_reg_mono {f : K → K} (h : Plane.Reg f p) (e : p ≤ q) :
    Plane.Reg f q :=
  { h with hol := fun u => (h.hol u).mono (disc_anti e) }

theorem plane_valid_mono {P : Plane} (h : P.Valid p) (e : p ≤ q) :
    P.Valid q :=
  { h with
    nonneg := h.nonneg.trans e
    A_reg := plane_reg_mono h.A_reg e
    B_reg := plane_reg_mono h.B_reg e
    C_reg := plane_reg_mono h.C_reg e
    ρ_reg := plane_reg_mono h.ρ_reg e
    ξ_reg := plane_reg_mono h.ξ_reg e }

end

theorem Thin.mono (h : Thin s G p) (e : p ≤ q) : Thin s G q :=
  ⟨h.1.mono' e, plane_valid_mono h.2 e⟩

theorem Thin.nonneg (h : Thin s G p) : 0 ≤ p := h.2.nonneg

theorem Calm.thin_min (h : Calm s G) (hs : s.Valid) : Thin s G (s.fy s.b') :=
  ⟨h.timber.uniform, plane_valid_mono hs.frame.plane (by xpay s.weight_pos [])⟩

theorem Calm.thin_freqLow (h : Calm s G) (hs : s.Valid) : Thin s G (freqLow s) :=
  (h.thin_min hs).mono (by xpay s.weight_pos [])

theorem Calm.thin (h : Calm s G) (hs : s.Valid) : Thin s G s.bandN :=
  (h.thin_min hs).mono (by xpay s.weight_pos [])

/-! ## Radial zones -/

section
omit [Request] [Design] [Forecast]

/-- A radial zone. -/
def bank (q : ℝ) : Set K4 := {X | Price q (X 2)}

theorem bank_anti (e : p ≤ q) : bank q ⊆ bank p :=
  fun X h => Price.mono (show Price q (X 2) from h) e

theorem bank_disc (hx : X ∈ bank q) : disc q X ⊆ bank q := by
  intro Y hy
  have : Price q (Y 2 - X 2) := (mem_disc.mp hy).price.apply 2
  change Price q (Y 2)
  simpa only [sub_add_cancel] using this.add hx

theorem bank_wide : WideZ (bank q) := ⟨q, fun _ => bank_disc⟩

theorem outside_wide : WideZ (bank q)ᶜ :=
  ⟨q, fun _ hx _ hy h => hx (bank_disc h (mem_disc.mp hy).sub_symm)⟩

theorem bank_short {A : Type} [Zero A] {f : K4 → A}
    (h : Function.support f ⊆ bank q) : Short f := ⟨q, fun _ hX => h hX⟩

end

theorem core_eq (s : Stage) : core s = bank (-s.bandR) := rfl

theorem core_of_price (hx : Price 0 (X 2)) : X ∈ core s :=
  hx.mono (by xpay s.weight_pos [])

theorem mem_gap : X ∈ gap s d ↔ Price (s.fy d - shrink s) (X 2) :=
  price_alpha_mul s

theorem gap_eq (s : Stage) (d) : gap s d = bank (s.fy d - shrink s) :=
  Set.ext fun _ => mem_gap

theorem gap_anti (e : d ≤ d') : gap s d' ⊆ gap s d :=
  fun X h => Price.mono (show Price _ (s.α * X 2) from h) ((fy_strict s).monotone e)

theorem core_subset_gap (e : d ≤ 10*s.w) : core s ⊆ gap s d := by
  refine Set.Subset.trans ?_ (gap_anti e)
  rw [gap_eq, core_eq]
  exact bank_anti (by xpay s.weight_pos [])

theorem gap_subset (e : 0 ≤ d) : gap s d ⊆ bank (-shrink s) := by
  refine Set.Subset.trans (gap_anti e) ?_
  rw [gap_eq]
  exact bank_anti (by xpay s.weight_pos [])

theorem Ease.d'_pos (h : Ease s d d') : 0 < d' :=
  lt_of_lt_of_le (by xpay []) h.outer

theorem Ease.d_pos (h : Ease s d d') : 0 < d :=
  h.d'_pos.trans h.widen

/-! ### Vacua -/

theorem Calm.vacuum_gap (h : Calm s G) (hx : X ∈ gap s (0.01*s.w)) :
    G.Vacuum (dil s.α X) :=
  h.vacuum _ (Price.high hx (by xpay s.weight_pos []))

theorem Calm.vacuum_core (h : Calm s G) (hx : X ∈ core s) :
    G.Vacuum (dil s.α X) :=
  h.vacuum_gap (core_subset_gap (by xpay []) hx)

/-! ### Support consequences -/

section
variable {A R : Type} [Arcs A] [Reps A R] [Zero A] [SMul KC A] {f : K4 → A}

theorem Belt.home {f : MF} (h : Belt s i f) : Home (-s.bandR) f :=
  ⟨⟨_, h.flo⟩, fun _ hX => h.support hX⟩

theorem Sleeve.bank (h : Sleeve s d i f) :
    Function.support f ⊆ bank (s.fy d - shrink s) :=
  gap_eq s d ▸ h.support

theorem Sleeve.home {f : MF} (h : Sleeve s d i f) : Home (s.fy d - shrink s) f :=
  ⟨⟨_, h.flo⟩, fun _ hX => h.bank hX⟩

theorem Belt.sleeve (h : Belt s i f) (e : d ≤ 10*s.w) : Sleeve s d i f :=
  ⟨h.toBand, h.support.trans (core_subset_gap e)⟩

theorem Sleeve.mono (h : Sleeve s d i f) (e : d' ≤ d) : Sleeve s d' i f :=
  ⟨h.toBand, h.support.trans (gap_anti e)⟩

end

theorem PlumeIn.tugIn {f : MF} (h : PlumeIn s i f) (e : d ≤ 10*s.w) :
    TugIn s d i f :=
  ⟨h.toBelt.sleeve e, h.tick, h.sym⟩

theorem TugIn.mono {f : MF} (h : TugIn s d i f) (e : d' ≤ d) :
    TugIn s d' i f :=
  ⟨h.toSleeve.mono e, h.tick, h.sym⟩

/-! ## Pitch sets -/

theorem admits_iff :
    Admits s t w ↔ s.bandN - shrink s ≤ w ∧ (0 ≤ w ∨ Low w t) := by
  have e : s.fy (s.β - (1-s.β)/2) = s.bandN - shrink s := mul_sub _ _ _
  unfold Admits
  rw [e, and_congr_right_iff]
  intro _
  constructor
  · intro h
    rcases le_or_gt 0 w with hw|hw
    · exact Or.inl hw
    · refine Or.inr (fun ht => h ?_)
      exact (Price.one.high hw).add ht.abs
  · rintro (hw|ht)
    · apply (ExactPrice.one.low.mono hw).of_abs_le
      simp only [abs_one]
      exact (le_add_of_nonneg_right (abs_nonneg t)).trans (le_abs_self _)
    · exact ht.of_abs_le ((le_add_of_nonneg_left zero_le_one).trans (le_abs_self _))

namespace Admits

theorem cost (h : Admits s t w) : s.bandN - shrink s ≤ w :=
  (admits_iff.mp h).1

theorem nonneg (h : Admits s t w) (ht : Price 0 t) : 0 ≤ w := by
  by_contra! hw
  exact ((admits_iff.mp h).2.resolve_left hw.not_ge) (ht.high hw)

theorem of_nonneg (h : 0 ≤ w) : Admits s t w :=
  admits_iff.mpr ⟨le_trans (by xpay s.weight_pos []) h, Or.inl h⟩

theorem mono (h : Admits s t w) (e : w ≤ p) : Admits s t p :=
  ⟨h.1.trans e, h.2.mono e⟩

theorem center {t'} (h : Admits s t w) (e : t' ∈ disc w t) :
    Admits s t' w := by
  rw [admits_iff] at h ⊢
  refine ⟨h.1, h.2.imp_right fun ht => ?_⟩
  simpa only [add_sub_cancel] using ht.add (mem_disc.mp e)

theorem price_iff {t'} (h : Admits s t w) (e : t' ∈ disc w t) (hp : p ≤ 0) :
    Price p t' ↔ Price p t := by
  rcases le_or_gt p w with le|lt
  · have g := (mem_disc.mp e).price.mono le
    constructor
    · intro h'; simpa only [sub_sub_cancel] using h'.sub g
    · intro h'; simpa only [add_sub_cancel] using h'.add g
  · have nh (t : K) (h : Admits s t w) (ht : Price p t) : False :=
      ((admits_iff.mp h).2.resolve_left (lt.trans_le hp).not_ge) (ht.high lt)
    exact iff_of_false (nh t' (h.center e)) (nh t h)

end Admits

theorem mem_verge (hs : s.Valid) (hx : 0 ≤ o * X 2) : X ∈ verge s o := by
  change -2 ≤ o * lane s X
  rw [lane, ← mul_div_assoc]
  exact le_trans (by norm_num) (div_nonneg hx (hs.frame.plane.ξ_pos _).le)

theorem mem_verge_of_small (ho : Sign o) (hx : |lane s X| ≤ 2) : X ∈ verge s o :=
  neg_le.mp ((neg_le_abs _).trans (by
    rwa [abs_mul, show |o| = 1 from by rcases ho with rfl|rfl <;> simp, one_mul]))

variable [ArcTheory] [IntegrationTheory] [PlaneTheory]

theorem grid (hs : s.Valid) : Grid s.ξ s.bandN :=
  (Grid.ξ hs.frame.plane).mono (by xpay s.weight_pos [])

theorem price_lane (hs : s.Valid) : Price p (lane s X) ↔ Price p (X 2) :=
  (grid hs).price_slope_iff

theorem mem_core_lane (hs : s.Valid) : X ∈ core s ↔ Price (-s.bandR) (lane s X) :=
  (price_lane hs).symm

theorem mem_gap_lane (hs : s.Valid) :
    X ∈ gap s d ↔ Price (s.fy d - shrink s) (lane s X) :=
  mem_gap.trans (price_lane hs).symm

/-! ## Pitch to tubes -/

section
variable {A : Type} [Arcs A] {f : K4 → A}

theorem Fine.congr {g : K4 → A} (h : Fine s f t w) (hs : s.Valid)
    (e : ∀ X, lane s X ∈ disc w t → f X = g X) :
    Fine s g t w :=
  fun u => (h u).congr fun tu htu => e _ (by
    change slope s.ξ (section4 (tu.1 * s.ξ tu.2) tu.2) ∈ disc w t
    rw [(grid hs).slope_section4]
    exact htu.1)

variable [ElemTheory] [AddCommGroup A] [Module K A] [Prices A] [Cart A]
         [Module KC A] [IsScalarTower K KC A] [SMulCommClass K KC A]

theorem Fine.tube (h : Fine s f t w) (hs : s.Valid) (hi : Tick s i)
    (hf : Flo (lab s i) f) :
    Tube s.ξ s.bandN s.bandN t w f :=
  (fine_iff.mp h).tube (grid hs) hf (hi.price hs).fst.fst (hi.price hs).fst.snd

theorem Fine.hol (h : Fine s f t w) (hs : s.Valid) (hi : Tick s i)
    (hf : Flo (lab s i) f) (hw : w ≤ s.bandN) (ht : Price 0 t)
    (hx : lane s X ∈ disc w t) :
    Hol f (disc s.bandN X) :=
  (h.tube hs hi hf).hol_disc (grid hs) le_rfl le_rfl hw
    (ht.mono (sub_nonpos.mpr hw)) hx

theorem Fine.D {l : Label} (h : Fine s f t w) (hs : s.Valid) (hf : Flo l f)
    (j : Fin 4) :
    Fine s (Cal.D j f) t w :=
  fine_iff.mpr ((fine_iff.mp h).D (grid hs) hf j)

variable {R : Type} [Reps A R]

theorem Band.tube (h : Band s i f) (hs : s.Valid) (hi : Tick s i) (t) :
    Tube s.ξ s.bandN s.bandN t s.bandN f :=
  (h.fine _).tube hs hi h.flo

theorem Band.hol (h : Band s i f) (hs : s.Valid) (hi : Tick s i)
    (hx : Price 0 (X 2)) :
    Hol f (disc s.bandN X) :=
  (h.fine (lane s X)).hol hs hi h.flo le_rfl ((price_lane hs).mpr hx) mem_disc_self

theorem Band.around {f : MF} (h : Band s i f) (hs : s.Valid) (hi : Tick s i) :
    Around s.bandN 0 f :=
  fun _ hx => h.hol hs hi (hx ▸ Price.zero)

theorem Band.of_fine (hs : s.Valid) (hl : Lifts f) (hsupp : Short f)
    (hf : Flo (lab s i) f) (h : ∀ t, Fine s f t s.bandN) :
    Band s i f := by
  refine ⟨⟨?_, hsupp, hf⟩, h⟩
  obtain ⟨p, hp⟩ := exists_price (lab s i)
  rw [← neg_neg p] at hp
  exact reg_of_tubes (grid hs) hl hsupp fun t =>
    (fine_iff.mp (h t)).tube (grid hs) hf hp.fst.fst hp.fst.snd

theorem Belt.of_fine (hs : s.Valid) (hl : Lifts f)
    (hsupp : Function.support f ⊆ core s)
    (hf : Flo (lab s i) f) (h : ∀ t, Fine s f t s.bandN) :
    Belt s i f :=
  ⟨Band.of_fine hs hl (bank_short hsupp) hf h, hsupp⟩

theorem Sleeve.of_fine (hs : s.Valid) (hl : Lifts f)
    (hsupp : Function.support f ⊆ gap s d)
    (hf : Flo (lab s i) f) (h : ∀ t, Fine s f t s.bandN) :
    Sleeve s d i f :=
  ⟨Band.of_fine hs hl (bank_short ((gap_eq s d) ▸ hsupp)) hf h, hsupp⟩

theorem Band.uniform (h : Band s i f) (hs : s.Valid) (hi : Tick s i)
    (hsupp : Function.support f ⊆ bank q)
    (hp : s.bandN ≤ p) (hq : s.bandN - p ≤ q) : UniformZ p f :=
  uniform_of_tubes (grid hs) h.reg.lifts hp hp hp fun _ hx =>
    ⟨Price.mono (hsupp hx) hq, h.tube hs hi _⟩

theorem Belt.uniform (h : Belt s i f) (hs : s.Valid) (hi : Tick s i) :
    UniformZ (s.bandN + s.bandR) f :=
  h.toBand.uniform hs hi h.support (by xpay s.weight_pos []) (by xpay s.weight_pos [])

theorem Sleeve.uniform (h : Sleeve s d i f) (hs : s.Valid) (hi : Tick s i) (hd : 0 ≤ d) :
    UniformZ (s.bandN + shrink s) f :=
  h.toBand.uniform hs hi (h.support.trans (gap_subset hd))
    (by xpay s.weight_pos []) (by xpay s.weight_pos [])

variable [AddCommGroup R] [Module ℝ R] [RepsCart A R]

section
variable [PriceSMul KC A]

theorem Belt.limit (hs : s.Valid) (h : Approach f (Belt s i)) : Belt s i f :=
  of_fine hs (h.lifts fun _ hg => hg.reg.lifts)
    (h.support fun _ hg => hg.support)
    (h.flo fun _ hg => hg.flo)
    (fun t => .limit (h.mono fun _ hg => hg.fine t))

theorem Sleeve.limit (hs : s.Valid) (h : Approach f (Sleeve s d i)) : Sleeve s d i f :=
  of_fine hs (h.lifts fun _ hg => hg.reg.lifts)
    (h.support fun _ hg => hg.support)
    (h.flo fun _ hg => hg.flo)
    (fun t => .limit (h.mono fun _ hg => hg.fine t))

end

theorem PlumeIn.limit {f : MF} (hs : s.Valid) (h : Approach f (PlumeIn s i)) :
    PlumeIn s i f :=
  let ⟨_, hg⟩ := h.nonempty
  ⟨.limit hs (h.mono fun _ hg => hg.toBelt), hg.tick, h.sym fun _ hg => hg.sym⟩

theorem TugIn.limit {f : MF} (hs : s.Valid) (h : Approach f (TugIn s d i)) :
    TugIn s d i f :=
  let ⟨_, hg⟩ := h.nonempty
  ⟨.limit hs (h.mono fun _ hg => hg.toSleeve), hg.tick, h.sym fun _ hg => hg.sym⟩

variable [TransferTheory] [FilterTheory]

theorem Band.D (h : Band s i f) (hs : s.Valid) (j : Fin 4) : Band s i (Cal.D j f) :=
  ⟨h.toProfile.D j, fun _ => (h.fine _).D hs h.flo j⟩

end

omit [Request] [Design] [Forecast] [ArcTheory] [IntegrationTheory] [PlaneTheory] in
theorem support_D {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : K4 → A} (h : Function.support f ⊆ bank q) (j : Fin 4) :
    Function.support (Cal.D j f) ⊆ bank q := by
  intro X hX
  by_contra hx
  have e : Filter.EventuallyEq (nhdsZ X) f (fun _ => 0) :=
    (eventually_high_nhdsZ q).mono fun _ hy => not_ne_iff.mp fun hn =>
      hx (bank_disc (h hn) hy.sub_symm)
  exact hX ((difZ_congr e _).trans (difZ_const _ _ _))

section
variable [ElemTheory] [TransferTheory] [FilterTheory]
         {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
         [Module KC A] [IsScalarTower K KC A] [SMulCommClass K KC A]
         [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] {f : K4 → A}

theorem Belt.D (h : Belt s i f) (hs : s.Valid) (j : Fin 4) : Belt s i (Cal.D j f) :=
  ⟨h.toBand.D hs j, support_D h.support j⟩

theorem Sleeve.D (h : Sleeve s d i f) (hs : s.Valid) (j : Fin 4) :
    Sleeve s d i (Cal.D j f) :=
  ⟨h.toBand.D hs j, (gap_eq s d).symm ▸ support_D h.bank j⟩

end

/-! ## Straight-shell transfer -/

section
omit [Request] [Design] [Forecast] [IntegrationTheory] [PlaneTheory]
variable {A : Type} [Arcs A] {f : K4 → A} {σ : K → K}
section
omit [ArcTheory]

/-- At a pitch whose skew drift is small enough. -/
theorem cone_from_straight (h : Grid σ w)
    (hf : ∀ u, Cone 1 w (t * σ u) p f) (ht : Price (p-w) t) :
    Cone σ w t p f := by
  intro u
  let r (z : K × K) : K × K := (z.1 * σ z.2, z.2)
  have hr : Hol r (disc p t ×ˢ disc w u) :=
    (Hol.id.fst.mul ((h.uniform.hol u).comp Hol.id.snd (fun _ hx => hx.2))).pair Hol.id.snd
  refine (cone_one.mp (hf u) u).comp hr ?_
  intro z hz
  refine ⟨?_, hz.2⟩
  let X := section4 (r z).1 z.2
  suffices X 2 ∈ disc p (t * σ u) from this
  rw [← h.slope_to_disc hz.2 ht]
  rw [h.slope_section4]
  exact hz.1

theorem Cone.mono (h : Cone σ w t p f) {w'} (hw : w ≤ w') (hp : p ≤ q) :
    Cone σ w' t q f :=
  fun u => (h u).mono (Set.prod_mono (disc_anti hp) (disc_anti hw))

theorem Cone.center {t'} (h : Cone σ w t p f) (e : t' ∈ disc p t) :
    Cone σ w t' p f :=
  fun u => (h u).mono (Set.prod_mono (disc_subset e) le_rfl)

end
theorem cone_to_straight (h : Grid σ w)
    (hf : ∀ u, Cone σ w (t / σ u) p f) (ht : Price (p-w) t) :
    Cone 1 w t p f := by
  refine cone_one.mpr fun u => ?_
  let r (z : K × K) : K × K := (z.1 / σ z.2, z.2)
  have hr : Hol r (disc p t ×ˢ disc w u) :=
    (Hol.id.fst.div ((h.uniform.hol u).comp Hol.id.snd (fun _ hx => hx.2))
      (fun _ _ => h.exact _)).pair Hol.id.snd
  refine ((hf u u).comp hr ?_).congr ?_
  · intro z hz
    refine ⟨?_, hz.2⟩
    let X := section4 z.1 z.2
    have hp : Price (p-w) (t / σ u) := by
      simpa only [sub_zero] using ht.div (h.exact u).low
    change slope σ X ∈ _
    rw [h.slope_to_disc hz.2 hp, div_mul_cancel₀ _ (h.ne _)]
    exact hz.1
  · intro z _
    change onSlice f (z.1 / σ z.2 * σ z.2, z.2) = onSlice f z
    rw [div_mul_cancel₀ _ (h.ne _)]

end

theorem Shell.fine {A : Type} [Arcs A] {f : K4 → A} (h : Shell s.bandN p f)
    (hs : s.Valid) (ht : Price (p-s.bandN) t) :
    Fine s f t p :=
  cone_from_straight (grid hs) (fun _ => shell_iff.mp h _) ht

namespace EvenShell
variable {f : MF}

omit [ArcTheory] [IntegrationTheory] [PlaneTheory] in
theorem shell (h : EvenShell s f) :
    Shell s.bandN (s.bandN - shrink s) f := h

omit [ArcTheory] [IntegrationTheory] [PlaneTheory] in
theorem hums (h : EvenShell s f) (xe) : Hums s xe f :=
  h.shell.mono le_rfl (sub_le_self _ (shrink_pos s).le) xe

/-- Isotropy in the undilated chart is also pitch-smooth
on the sleeve. -/
theorem fine (h : EvenShell s f) (hs : s.Valid)
    (hsupp : Function.support f ⊆ bank (-shrink s)) (t) :
    Fine s f t (s.bandN - shrink s) := by
  by_cases ht : Price (-shrink s) t
  · exact h.shell.fine hs (ht.mono (by xpay s.weight_pos []))
  · refine Fine.zero.congr hs fun X hx => Eq.symm (not_ne_iff.mp fun hn => ht ?_)
    have hp := (price_lane hs).mpr (hsupp hn)
    simpa only [sub_sub_cancel] using
      hp.sub ((mem_disc.mp hx).price.mono (by xpay s.weight_pos []))

theorem filmy (h : EvenShell s f) (hs : s.Valid)
    (hsupp : Function.support f ⊆ bank (-shrink s)) :
    Filmy s f :=
  fun t _ a => (h.fine hs hsupp t).mono a.cost

theorem sleeve (h : EvenShell s f) (hs : s.Valid)
    (hp : Profile (lab s i) f)
    (hsupp : Function.support f ⊆ gap s d) (hd : 0 ≤ d) :
    Sleeve s d i f :=
  ⟨⟨hp, fun t =>
    h.filmy hs (hsupp.trans (gap_subset hd)) t _ (.of_nonneg (bandN_pos s).le)⟩,
    hsupp⟩

theorem of_fine (hs : s.Valid)
    (hsupp : Function.support f ⊆ bank (-shrink s))
    (h : ∀ t, Fine s f t (s.bandN - shrink s)) :
    EvenShell s f := by
  intro x
  by_cases hx : Price (-shrink s) x
  · exact cone_one.mp (cone_to_straight (grid hs) (fun _ => h _)
      (hx.mono (by xpay s.weight_pos [])))
  · intro u
    refine (Hol.const 0).congr fun z hz => Eq.symm (not_ne_iff.mp fun hn => hx ?_)
    have hp : Price (-shrink s) z.1 := hsupp hn
    simpa only [sub_sub_cancel] using
      hp.sub ((mem_disc.mp hz.1).price.mono (by xpay s.weight_pos []))

omit [ArcTheory] [IntegrationTheory] [PlaneTheory] in
theorem limit (h : Approach f (EvenShell s)) : EvenShell s f :=
  Shell.limit h

end EvenShell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft
