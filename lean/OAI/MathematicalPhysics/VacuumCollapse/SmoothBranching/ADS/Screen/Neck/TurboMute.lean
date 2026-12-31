module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck.Family

/-!
# Localized split and connection in a Laurent neck

For scales `x` and `y = e / x`, the split into two profiles with matching log
term can globally add spurious tails on either side. Here we use a cutoff
when projecting to one face (`mute`): we don't touch the input for `x ≥ 1`,
and when `y` has positive valuation the cost discrepancy everywhere is
of order `y`, relative to a price of the input on the belt.

Conversely we `connect` two ends with matching log term on the belt, again
with a cutoff. This asymmetric operation need not reconstruct an original
input exactly. We give the estimates and family rules needed for matching
by these operations, including uniformity as scales vary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

def pad (x : K) : K := 1 - K.smoothTransition (2 * x - 1)

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A]

def mute (e : K) (f : K → A) (x : K) :=
  f x + pad x • (outer e f x - f x)

def connect (e : K) (o i : K → A) (x : K) :=
  o x + pad x • (i (e / x) - coeff 0 o 0 (K.log x))

variable {e x : K} {p r : ℝ}

theorem Gap.faces (h : Gap e) (x : K) : High 0 x ∨ High 0 (e / x) := by
  by_cases hx : High 0 x
  · exact .inl hx
  · right
    simpa only [sub_zero] using h.2.div hx

theorem price_pad (x : K) : Price 0 (pad x) :=
  Price.one.sub (.smoothTransition _)

theorem pad_high (hx : High 0 x) : pad x = 1 := by
  have h : High 0 (2 * x) := by simpa only [zero_add] using (Price.ofNat 2).mul_high hx
  have hp := h.abs_lt ExactPrice.one.low
  rw [abs_one, abs_lt] at hp
  rw [pad, K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hp.2.le), sub_zero]

theorem pad_zero (hx : 1 ≤ x) : pad x = 0 := by
  rw [pad, K.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem pad_zero_disc (hx : High 0 (x - 1)) : pad x = 0 := by
  rw [pad, K.smoothTransition.one_of_small, sub_self]
  rw [show 1 - (2 * x - 1) = 2 * (1 - x) by ring]
  simpa only [zero_add] using (Price.ofNat 2).mul_high hx.sub_symm

theorem mute_high (e : K) (f : K → A) (hx : High 0 x) : mute e f x = outer e f x := by
  rw [mute, pad_high hx, one_smul, add_sub_cancel]

theorem mute_eq (e : K) (f : K → A) (hx : 1 ≤ x) : mute e f x = f x := by
  rw [mute, pad_zero hx, zero_smul, add_zero]

variable [Arcs A] [Cart A]

namespace Both
variable [NeckTheory]
variable {f : K → A} (hf : Both e f)
include hf

theorem end_mute : End (mute e f) :=
  hf.end_outer.congr fun _ hx => (mute_high _ _ hx.2.1).symm

theorem price_mute_sub (hp : ∀ x ∈ belt e, Price p (f x)) (hx : 0 < x)
    (hy : High 0 (e / x)) (hr : Price r (e / x)) :
    Price (p + r) (mute e f x - f x) := by
  rw [mute, add_sub_cancel_left]
  simpa only [zero_add] using (price_pad x).smul (hf.price_sub_outer hp hx hy hr).sub_symm

theorem mute_split (he : 0 < e) (hx : 0 < x) (hy : High 0 (e / x)) :
    mute e f x = f x + pad x •
      (coeff e f 0 (K.log x) - mute e (fun y => f (e / y)) (e / x)) := by
  rw [mute_high _ _ hy, mute, hf.split he hx]
  congr 2
  abel

variable [ExpansionTheory]

theorem coeff_mute {j : ℤ} (hj : 0 ≤ j) :
    coeff 0 (mute e f) j = coeff e f j := by
  rw [hf.end_mute.coeff_congr (fun _ hx => mute_high _ _ hx.2.1), hf.coeff_outer hj]

theorem price_mute_end (hp : ∀ x ∈ belt e, Price p (f x)) :
    ∀ x ∈ belt 0, Price p (mute e f x) := by
  apply hf.end_mute.price_iff.mpr
  intro j
  rcases le_or_gt 0 j with hj | hj
  · rw [hf.coeff_mute hj]
    exact hf.price_coeff hp j
  rw [coeff_neg_zero hj]
  exact fun _ => Price.zero

theorem price_mute (hp : ∀ x ∈ belt e, Price p (f x)) (hx : 0 < x)
    (hv : High 0 (e / x) → Price p (f x)) :
    Price p (mute e f x) := by
  rcases hf.gap.faces x with h | h
  · exact hf.price_mute_end hp x (mem_belt_zero.mpr ⟨hx, h⟩)
  · have w := hf.price_mute_sub hp hx h h.price
    rw [add_zero] at w
    simpa only [sub_add_cancel] using w.add (hv h)

/-- Exact matching with the reflected mute. -/
theorem coeff_mute_reflect (he : 0 < e) (hx : 0 < x) :
    coeff 0 (mute e f) 0 (K.log x) =
    coeff 0 (mute e (fun y => f (e / y))) 0 (K.log (e / x)) := by
  rw [hf.coeff_mute le_rfl, (hf.reflect he).coeff_mute le_rfl,
    hf.coeff_reflect he _ (.log _), K.log_div he.ne' hx.ne', neg_zero, sub_sub_cancel]

end Both

/-! ## Linearity -/

namespace Both
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable [ExpansionTheory] [NeckTheory]
variable {f : K → A}
variable (hf : Both e f)
include hf

theorem mute_map_end (L : A →ₗ[K] B) {g : K → B} (hm : ∀ x ∈ belt e, L (f x) = g x) :
    ∀ x ∈ belt 0, L (mute e f x) = mute e g x := by
  have hl := hf.linear L
  have hg : Both e g := hl.congr (fun _ hx => hm _ hx)
  intro x hx
  apply (hf.end_mute.linear L).ext hg.end_mute _ hx
  intro j z _
  rcases le_or_gt 0 j with hj | hj
  · rw [hf.end_mute.coeff_linear, hf.coeff_mute hj, hg.coeff_mute hj,
      ← hl.coeff_congr (fun _ hx => hm _ hx), hf.coeff_linear]
  · rw [coeff_neg_zero hj, coeff_neg_zero hj]

theorem mute_map (L : A →ₗ[K] B) {g : K → B} (hm : ∀ x ∈ belt e, L (f x) = g x)
    (he : 0 < e) (hx : 0 < x)
    (hv : High 0 (e / x) → L (f x) = g x) :
    L (mute e f x) = mute e g x := by
  rcases hf.gap.faces x with h | h
  · exact hf.mute_map_end L hm _ (mem_belt_zero.mpr ⟨hx, h⟩)
  have hl := hf.linear L
  have hg : Both e g := hl.congr (fun _ hx => hm _ hx)
  rw [hf.mute_split he hx h, hg.mute_split he hx h, map_add, hv h, map_smul, map_sub,
    ← hl.coeff_congr (fun _ hx => hm _ hx), hf.coeff_linear]
  congr 3
  exact (hf.reflect he).mute_map_end L (fun _ hy => hm _ (belt_reflect he hy))
    _ (mem_belt_zero.mpr ⟨div_pos he hx, h⟩)

theorem mute_linear (he : 0 < e) (hx : 0 < x) (L : A →ₗ[K] B) :
    mute e (fun y => L (f y)) x = L (mute e f x) :=
  (hf.mute_map L (fun _ _ => rfl) he hx (fun _ => rfl)).symm

theorem mute_smul (he : 0 < e) (hx : 0 < x) (a : K) :
    mute e (fun y => a • f y) x = a • mute e f x :=
  hf.mute_linear he hx (a • LinearMap.id)

theorem mute_congr {g : K → A} (hm : Set.EqOn f g (belt e)) (he : 0 < e) (hx : 0 < x)
    (hv : High 0 (e / x) → f x = g x) :
    mute e f x = mute e g x :=
  hf.mute_map LinearMap.id (fun _ hx => hm hx) he hx hv

theorem mute_add {g : K → A} (hg : Both e g) (he : 0 < e) (hx : 0 < x) :
    mute e (fun y => f y + g y) x = mute e f x + mute e g x := by
  let H := (hf.pair hg).mute_linear he hx (B := A)
  let L := LinearMap.fst K A A
  let M := LinearMap.snd K A A
  exact (H (L + M)).trans (congrArg₂ (· + ·) (H L).symm (H M).symm)

theorem mute_sub {g : K → A} (hg : Both e g) (he : 0 < e) (hx : 0 < x) :
    mute e (fun y => f y - g y) x = mute e f x - mute e g x := by
  have h : mute e (fun y => -g y) x = -mute e g x :=
    hg.mute_linear he hx (-LinearMap.id)
  simp only [sub_eq_add_neg, hf.mute_add hg.neg he hx, h]

end Both

/-! ## Connecting -/

omit [Arcs A] [Cart A] in
theorem connect_eq (e : K) (o i : K → A) (hx : 1 ≤ x) :
    connect e o i x = o x := by
  rw [connect, pad_zero hx, zero_smul, add_zero]

section
variable [ExpansionTheory]
variable {o i : K → A}

theorem both_connect [NeckTheory] (he : Gap e) (he' : 0 < e)
    (ho : End o) (hi : End i) : Both e (connect e o i) := by
  refine ((ho.restrict_end he).add (((hi.restrict_end he).reflect he').sub
    ((ho.tate_coeff 0).both_log he))).congr (fun x hx => ?_)
  rw [connect, pad_high hx.2.1, one_smul]

theorem price_connect (ho : End o) (hp : ∀ x ∈ belt 0, Price p (o x))
    (hx : Price p (o x)) (hy : x < 1 → Price p (i (e / x))) :
    Price p (connect e o i x) := by
  rcases lt_or_ge x 1 with h | h
  · refine hx.add ?_
    simpa only [zero_add] using (price_pad x).smul
      ((hy h).sub (ho.price_coeff hp 0 (K.log x)))
  · rwa [connect_eq _ _ _ h]

/-- Gain toward the first face if log terms match at this point. -/
theorem price_connect_sub_outer (hi : End i) (hp : ∀ y ∈ belt 0, Price p (i y))
    (hy : e / x ∈ belt 0) (hr : Price r (e / x))
    (hm : coeff 0 o 0 (K.log x) = coeff 0 i 0 (K.log (e / x))) :
    Price (p + r) (connect e o i x - o x) := by
  rw [connect, hm, add_sub_cancel_left]
  simpa only [zero_add] using (price_pad x).smul (hi.price_sub_log_end hp hy hr)

/-- Gain toward the second face even if unmatched. -/
theorem price_connect_sub_inner (ho : End o) (hp : ∀ x ∈ belt 0, Price p (o x))
    (hx : x ∈ belt 0) (hr : Price r x) :
    Price (p + r) (connect e o i x - i (e / x)) := by
  rw [connect, pad_high hx.2.1, one_smul, add_sub_assoc, sub_right_comm, sub_self,
    zero_sub, ← sub_eq_add_neg]
  exact ho.price_sub_log_end hp hx hr

theorem connect_linear {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (ho : End o) (L : A →ₗ[K] B) :
    connect e (fun x => L (o x)) (fun x => L (i x)) x = L (connect e o i x) := by
  rw [connect, connect, ho.coeff_linear, map_add, map_smul, map_sub]

theorem connect_smul (ho : End o) (a : K) :
    connect e (fun x => a • o x) (fun x => a • i x) x = a • connect e o i x :=
  connect_linear ho (a • LinearMap.id)

theorem connect_add {o' i' : K → A} (ho : End o) (ho' : End o') :
    connect e (fun x => o x + o' x) (fun x => i x + i' x) x =
      connect e o i x + connect e o' i' x := by
  simp only [connect, ho.coeff_add ho', smul_sub, smul_add]
  abel

theorem connect_sub {o' i' : K → A} (ho : End o) (ho' : End o') :
    connect e (fun x => o x - o' x) (fun x => i x - i' x) x =
      connect e o i x - connect e o' i' x := by
  simp only [connect, ho.coeff_sub ho', smul_sub]
  abel

end

/-! ## Families -/

section
variable {X S : Type} [Reps X S] {U : Set X} {e x : X → K}

theorem lifts_pad (hx : LiftsOn x U) : LiftsOn (fun u => pad (x u)) U :=
  (LiftsOn.const _).sub (((LiftsOn.const _).mul hx).sub (.const _)).smoothTransition

variable [FamilyTheory] {R : Type}
variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem lifts_mute {f : X → K → A} (he : LiftsOn e U)
    (hf : ∀ u ∈ U, Both (e u) (f u))
    (hb : LiftsOn (Function.uncurry f) {v | v.1 ∈ U ∧ v.2 ∈ belt (e v.1)})
    (he' : ∀ u ∈ U, 0 < e u)
    (hp : ∃ p : ℝ, ∀ u ∈ U, ∀ y ∈ belt (e u), Price p (f u y))
    (hx : LiftsOn x U) (hx' : ∀ u ∈ U, 0 < x u)
    (hv : LiftsOn (fun u => f u (x u)) {u ∈ U | High 0 (e u / x u)}) :
    LiftsOn (fun u => mute (e u) (f u) (x u)) U := by
  have hw := lifts_outer he hf hb he' hp hx hx' hv
  have hy := he.div hx (fun u hu => (hx' u hu).ne')
  refine .glue₂ (.highK hx 0) (.highK hy 0) (fun u hu => (hf u hu).gap.faces _) ?_ ?_
  · exact (hw.mono (fun _ h => h.1)).congr fun _ h => (mute_high _ _ h.2).symm
  · exact hv.add (((lifts_pad hx).mono (fun _ h => h.1)).smul
      ((hw.mono (fun _ h => h.1)).sub hv))

theorem lifts_connect {o i : X → K → A}
    (h : ∀ u ∈ U, End (o u))
    (hb : LiftsOn (Function.uncurry o) (U ×ˢ belt 0))
    (hx : LiftsOn x U) (hx' : ∀ u ∈ U, 0 < x u)
    (ho : LiftsOn (fun u => o u (x u)) U)
    (hi : LiftsOn (fun u => i u (e u / x u)) {u ∈ U | x u < 1}) :
    LiftsOn (fun u => connect (e u) (o u) (i u) (x u)) U := by
  refine .glue₂ (.lt hx (.const 1))
    (.or (.lt (.const 1) hx) (.highK (hx.sub (.const 1)) 0)) ?_ ?_ ?_
  · intro u _
    rcases lt_trichotomy (x u) 1 with a | a | a
    · exact .inl a
    · simp [a]
    · exact .inr (.inl a)
  · have hl := (lifts_coeff (.const 0) h hb (.inr fun _ _ => rfl) 0).comp
      (.pair .id (hx.log (fun u hu => (hx' u hu).ne'))) (fun _ hu => ⟨hu, .log _⟩)
    exact (ho.mono (fun _ hu => hu.1)).add (((lifts_pad hx).mono (fun _ hu => hu.1)).smul
      (hi.sub (hl.mono fun _ hu => hu.1)))
  · refine (ho.mono (fun _ hu => hu.1)).congr fun u hu => ?_
    have hp : pad (x u) = 0 := hu.2.elim (fun a => pad_zero a.le) pad_zero_disc
    rw [connect, hp, zero_smul, add_zero]

end

section
variable {e x : K → K}

private theorem one_lt_of_exact {x : K} (hx : 0 < x) (hr : ExactPrice r x) (h : r < 0) :
    1 < x := by
  by_contra! g
  exact h.not_ge (hr.price_iff.mp (Price.one.of_le hx.le g))

variable [ArcTheory]

theorem pad_zero_arc (hx : Arc x) (hx' : ∀ t ∈ delta, 0 < x t)
    (hr : ∀ t ∈ delta, ExactPrice r (x t)) (h : 1 ≤ x 0) {t} (ht : t ∈ delta) :
    pad (x t) = 0 := by
  rcases lt_or_ge r 0 with h' | h'
  · exact pad_zero (one_lt_of_exact (hx' t ht) (hr t ht) h').le
  rcases lt_or_ge (x t) 1 with h'' | h''
  · refine pad_zero_disc ((hx.high_sub (fun t ht => (hr t ht).price.mono h')
      ht zero_mem_delta).of_abs_le ?_)
    rw [abs_of_neg (by linarith : x t - 1 < 0)]
    exact le_trans (by linarith) (neg_le_abs (x t - x 0))
  · exact pad_zero h''

variable [ElemTheory]

omit [ArcTheory] in
theorem arc_pad (hx : Arc x) (hx' : ∀ t ∈ delta, 0 < x t)
    (hr : ∀ t ∈ delta, ExactPrice r (x t)) : Arc (fun t => pad (x t)) := by
  rcases lt_or_ge r 0 with h | h
  · exact (Arc.const 0).congr fun t ht =>
      (pad_zero (one_lt_of_exact (hx' t ht) (hr t ht) h).le).symm
  refine (Arc.const _).sub ((((Arc.const _).mul hx).sub (.const _)).smoothTransition ?_)
  have a (t : K) (ht : t ∈ delta) : Price 0 (2 * x t - 1) := by
    apply Price.sub _ .one
    simpa only [zero_add] using (Price.ofNat 2).mul ((hr t ht).price.mono h)
  exact fun t ht => (a t ht).sub (a 0 zero_mem_delta)

variable [FamilyTheory]

omit [ArcTheory] in
theorem arc_mute [NeckTheory] {f : K → K → A}
    (hf : ∀ t ∈ delta, Both (e t) (f t))
    (he : 0 < e 0) (hc : ∀ t ∈ delta, Price 0 (e t / e 0))
    (hb : ∀ z ∈ belt (e 0), Arc (fun t => f t z))
    (hx : Arc x) (hx' : ∀ t ∈ delta, 0 < x t)
    (hr : ∀ t ∈ delta, ExactPrice r (x t))
    (hv : High 0 (e 0 / x 0) → Arc (fun t => f t (x t))) :
    Arc (fun t => mute (e t) (f t) (x t)) := by
  have hg := (hf _ zero_mem_delta).gap
  have eq (t : K) : e t = e t / e 0 * e 0 := (div_mul_cancel₀ _ he.ne').symm
  have hh (t : K) (ht : t ∈ delta) := (hf t ht).restrict hg (eq t) (hc t ht)
  have hw : Arc (fun t => outer (e t) (f t) (x t)) := by
    refine (arc_outer hh hb he hx (hx' _ zero_mem_delta) ?_ hv).congr fun t ht =>
      (hf t ht).outer_restrict hg (eq t) (hc t ht) (hx' t ht)
    intro t ht
    simpa only [sub_self] using (hr t ht).price.div (hr _ zero_mem_delta).low
  rcases hg.faces (x 0) with h | h
  · have pos := (hr _ zero_mem_delta).high_iff.mp h
    exact hw.congr fun t ht => (mute_high _ _ ((hr t ht).high_iff.mpr pos)).symm
  exact (hv h).add ((arc_pad hx hx' hr).smul (hw.sub (hv h)))

variable [ExpansionTheory] [TateTheory]

theorem arc_coeff_eval {g : K → K → A} {d : K}
    (hg : ∀ t ∈ delta, Both d (g t))
    (hb : ∀ y ∈ belt d, Arc (fun t => g t y))
    (hx : Arc x) (hr : ∀ t ∈ delta, ExactPrice r (x t)) (j) :
    Arc (fun t => coeff d (g t) j (K.log (x t))) := by
  have hl := hx.log (hr _ zero_mem_delta).low
    (fun t ht => (hr t ht).price.sub (hr _ zero_mem_delta).price)
  exact arc_diag (fun t u => coeff d (g t) j (K.log (x u)))
    (fun t ht => ((hg t ht).tate_coeff j).hol hl (fun _ _ => Price.log _))
    (fun _ _ => arc_coeff hg hb j _)

theorem arc_connect {o i : K → K → A}
    (h : ∀ t ∈ delta, End (o t))
    (hb : ∀ y ∈ belt 0, Arc (fun t => o t y))
    (hx : Arc x) (hx' : ∀ t ∈ delta, 0 < x t)
    (hr : ∀ t ∈ delta, ExactPrice r (x t))
    (ho : Arc (fun t => o t (x t)))
    (hi : x 0 < 1 → Arc (fun t => i t (e t / x t))) :
    Arc (fun t => connect (e t) (o t) (i t) (x t)) := by
  rcases lt_or_ge (x 0) 1 with a | a
  · exact ho.add ((arc_pad hx hx' hr).smul ((hi a).sub (arc_coeff_eval h hb hx hr 0)))
  refine ho.congr fun t ht => ?_
  rw [connect, pad_zero_arc hx hx' hr a ht, zero_smul, add_zero]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Neck
