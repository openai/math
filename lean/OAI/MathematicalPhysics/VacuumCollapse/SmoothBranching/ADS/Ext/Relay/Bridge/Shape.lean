module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PairLift

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Slab

/-!
# Inverting a bridge pencil

The slabs of `Slab` map injectively into the chamber in unwrapped
coordinates. For a precise coverage, an explicit renderer of the
inverse label and a few other estimates we use the special meridian
`prompt`: almost a left inverse to the slab, except for a longitude
shear. The shear is harmless; just apply the correction twice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Set ZoomCalc ZoomCalc.Cart KSolve

variable [Zoom]

section
variable [GenericTheory] {q r : KV 4} {d : K}

lemma entry (q : KV 4) (i) : |q i| ≤ size q := by
  have h := abs_coord_le_size q
  exact h ⟨i, ⟨⟩⟩

lemma entry_sub (q r : KV 4) (i) : |q i - r i| ≤ size (q-r) := entry (q-r) i

lemma by_entries (h : ∀ i, |q i| ≤ d) : size q ≤ d := by
  refine size_le_iff.mpr ⟨(abs_nonneg _).trans (h 0), ?_⟩
  rintro ⟨i,⟨⟩⟩
  exact h i

lemma by_entry_diffs (h : ∀ i, |q i - r i| ≤ d) : size (q-r) ≤ d := by_entries h

end

namespace Plate
open scoped KArith PairLift

variable {f : Plate} {σ ε : K} {m : KV 4 → KV 4}
  {x y q r : KV 4}

/-- Buffer estimates for a label. -/
structure View (f : Plate) (σ : K) (x : KV 4) : Prop where
  sign : |σ| = 1
  lat : |σ * x 3| < 0.97
  label : f.labelK (x 2) (σ*x 3) ∈ Ioo 0 1

lemma View.abs (v : f.View σ x) : |x 3| < 0.97 := by
  simpa only [abs_mul,v.sign,one_mul] using v.lat

lemma slab_adjust {a b : K} (h : q ∈ f.slab a)
    (r2 : |r 2 - q 2| ≤ a-b)
    (r3 : |r 3 - q 3| ≤ a-b) :
    r ∈ f.slab b :=
  ⟨⟨by pairlift [r2,h.1.1],by pairlift [r2,h.1.2]⟩,by pairlift [r3,h.2]⟩

lemma slab_mono {a b : K} (le : b ≤ a) : f.slab a ⊆ f.slab b :=
  fun _ h => slab_adjust h (by pairlift [le]) (by pairlift [le])

lemma view_slab {a : K} (s : |σ| = 1) (l : |x 3| < 0.97)
    (h : f.prompt σ x ∈ f.slab a) (b : -0.05 ≤ a) : f.View σ x := by
  have h2 := h.1
  exact ⟨s,by rwa [abs_mul,s,one_mul],
    show (f.prompt σ x) 2 ∈ Ioo 0 1 from
      ⟨by pairlift [h2.1,b],by pairlift [h2.2,b]⟩⟩

omit [Zoom] in
lemma four (P : Fin 4 → Prop) (a : P 0) (b : P 1) (c : P 2) (d : P 3) :
    ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

lemma sqrt27 : (K.sqrt 27 : K) ≤ 6 := by ksolve []

namespace Ready

variable [GenericTheory]

lemma prompt_lip (h : f.Ready) (v : f.View σ x) (l : |y 3| < 0.97) :
    size (f.prompt σ x - f.prompt σ y) ≤ 40 * size (x-y) ∧
    size (x-y) ≤ 40 * size (f.prompt σ x - f.prompt σ y) := by
  let q := f.prompt σ x
  let r := f.prompt σ y
  have ylat : |σ * y 3| < 0.97 := by rwa [abs_mul,v.sign,one_mul]
  obtain ⟨g,j⟩ := h.secLap v.lat ylat
  obtain ⟨a,b⟩ := h.secRadius (r := x 2) (s := y 2) v.lat ylat v.label
  rw [← mul_sub,abs_mul,v.sign,one_mul] at g j a b
  change |x 3-y 3| ≤ |q 3-r 3| at g
  change |q 3-r 3| ≤ _ at j
  change _ ≤ 4 * |q 2-r 2| + _ at a
  change |q 2-r 2| ≤ _ at b
  have p : |(q 0-r 0) - (x 0-y 0)| ≤ 6 * |q 3-r 3| := by
    rw [show (q 0-r 0)-(x 0-y 0) = -(σ * K.sqrt 27 * (q 3-r 3)) by
      change ((x 0 - σ * K.sqrt 27 * q 3) - (y 0 - σ * K.sqrt 27 * r 3)) - _ = _
      karith,
      abs_neg,abs_mul,abs_mul,v.sign,one_mul,abs_of_nonneg (K.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right sqrt27 (abs_nonneg _)
  constructor
  · change size (q-r) ≤ _
    apply by_entry_diffs
    have u := entry_sub x y 3
    apply four
    · pairlift [p,j,u,entry_sub x y 0]
    · change |x 1-y 1| ≤ _
      pairlift [entry_sub x y 1]
    · pairlift [b,entry_sub x y 2,u]
    · pairlift [j,u]
  · change _ ≤ 40 * size (q-r)
    apply by_entry_diffs
    have u := entry_sub q r 3
    apply four
    · pairlift [p,u,entry_sub q r 0]
    · change |q 1-r 1| ≤ _
      pairlift [entry_sub q r 1]
    · pairlift [a,entry_sub q r 2,u,g]
    · pairlift [g,u]

end Ready

/-- Defect of prompt as a left inverse. -/
def offset (f : Plate) (σ : K) (m : KV 4 → KV 4) (q : KV 4) :=
  q - f.prompt σ (m q)

namespace Shape
variable (h : f.Shape σ ε m)
include h

lemma sign_abs : |σ| = 1 := by rcases h.sign with rfl|rfl <;> simp

lemma latitude (a : q ∈ f.slab 0) : |m q 3| < 0.97 :=
  (h.pos a).latitude.trans_lt (by karith)

lemma prompt_slab {u} (hu : 0 ≤ u) (a : q ∈ f.slab u) :
    f.prompt σ (m q) ∈ f.slab (u - ε) := by
  have g := h.pos (slab_mono hu a)
  apply slab_adjust a <;> rw [sub_sub_cancel] <;> exact g.near (by decide)

lemma view (a : q ∈ f.slab 0) : f.View σ (m q) :=
  view_slab h.sign_abs (h.latitude a) (h.prompt_slab le_rfl a) (by karith [h.tiny.2])

lemma offset_lifts : LiftsOn (f.offset σ m) (f.slab 0) :=
  LiftsOn.id.sub (h.ready.prompt_lifts σ h.lifts)

omit h in
lemma step (a : q ∈ f.slab 0) (b : r ∈ f.slab 0)
    {t : K} (bt : t ∈ Icc 0 1) : r+t • (q-r) ∈ f.slab 0 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · change _ ≤ r 2+t*(q 2-r 2)
    pairlift [a.1.1,b.1.1,bt.1,bt.2]
  · change r 2+t*(q 2-r 2) ≤ _
    pairlift [a.1.2,b.1.2,bt.1,bt.2]
  · change |K.real f.start + (r 3+t*(q 3-r 3))| ≤ _
    pairlift [a.2,b.2,bt.1,bt.2]

lemma lonRate (a : q ∈ f.slab 0) : |f.longitudeRate σ (m q)| ≤ 4 := by
  have u : |σ*K.real f.pitch| ≤ 1 := by rw [abs_mul,h.sign_abs,one_mul]; exact h.ready.pitchNear.le
  have v := (h.ready.cos_gap (h.latitude a)).1
  unfold longitudeRate
  have z := abs_of_nonneg (sq_nonneg (K.cos (m q 3)))
  rw [abs_neg,abs_div,z]
  apply (div_le_iff₀ (by pairlift [v])).mpr
  pairlift [u,v]

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]

lemma offset_diff (a : q ∈ f.slab 0) (b : r ∈ f.slab 0) (i) :
    |f.offset σ m q i - f.offset σ m r i| ≤
      ε * size (q-r) + if i = 1 then 4 * |q 3 - r 3| else 0 := by
  by_cases eq : q = r
  · subst r
    simp [size_zero]
  let d := size (q-r)
  have pd : 0 < d := lt_of_le_of_ne (size_nonneg _) (Ne.symm fun z =>
    eq (sub_eq_zero.mp (size_eq_zero.mp z)))
  let v := d⁻¹ • (q-r)
  have vd : d • v = q-r := smul_inv_smul₀ pd.ne' _
  have ge (j) : |v j| ≤ 1 := (entry v j).trans (by
    unfold v
    rw [ size_smul,abs_of_pos (inv_pos.mpr pd),inv_mul_cancel₀ pd.ne'])
  let L (t : K) := r+t • v
  have maps : MapsTo L (Icc 0 d) (f.slab 0) := by
    intro t ht
    dsimp only [L,v]
    rw [smul_smul,← div_eq_mul_inv]
    exact step a b ⟨div_nonneg ht.1 pd.le,(div_le_one pd).mpr ht.2⟩
  have lifts : LiftsOn L (Icc 0 d) := (LiftsOn.const _).add (LiftsOn.id.smul (.const _))
  let w (t) := difZ m (L t) v
  let v' (t) := f.dp σ (m (L t)) (w t)
  have dif (t) (ht : t ∈ Ioo 0 d) :
      HasDifZ (fun t => f.offset σ m (L t) i) t 1 ((v-v' t) i) := by
    have l := maps (Ioo_subset_Icc_self ht)
    have g : HasDifZ L t 1 v := by
      simpa using (HasDifZ.const r).add
        ((HasDifZ.id (x := t) (v := 1)).smul (.const v))
    exact (g.sub (h.ready.prompt_dif (g.comp (h.hol l)) (h.view l).lat)).apply i
  obtain ⟨t,ht,E⟩ := mean_valueZ pd ((h.offset_lifts.comp lifts maps).apply i) dif
  dsimp only [L] at E
  rw [vd,add_sub_cancel,zero_smul,add_zero,sub_zero] at E
  rw [E,abs_mul,abs_of_pos pd]
  have l := maps (Ioo_subset_Icc_self ht)
  have rt := h.rate l ge
  rw [Pi.sub_apply,abs_sub_comm]
  split
  next hi =>
    subst i
    have j : |v' t 1 - v 1| ≤ ε + 4 * |v 3| :=
      (abs_sub_le _ (v 1 + f.longitudeRate σ (m (L t)) * v 3) _).trans (by
        rw [← sub_sub,add_sub_cancel_left,abs_mul]
        exact add_le_add rt.longitude
          (mul_le_mul_of_nonneg_right (h.lonRate l) (abs_nonneg _)))
    apply (mul_le_mul_of_nonneg_right j pd.le).trans
    rw [show q 3-r 3 = d * v 3 from congrFun vd.symm 3, abs_mul,abs_of_pos pd]
    change _ ≤ ε*d + _
    karith
  next hi =>
    rw [add_zero]
    exact mul_le_mul_of_nonneg_right (rt.near hi) pd.le

lemma offset_size (a : q ∈ f.slab 0) (b : r ∈ f.slab 0) :
    size (f.offset σ m q - f.offset σ m r) ≤
      ε * size (q-r) + 4 * |q 3 - r 3| :=
  by_entry_diffs fun i => (h.offset_diff a b i).trans (by
    split
    · exact le_rfl
    · exact add_le_add le_rfl (mul_nonneg (by karith) (abs_nonneg _)))

lemma offset_aff (a : q ∈ f.slab 0) (b : r ∈ f.slab 0) :
    |f.offset σ m q 3 - f.offset σ m r 3| ≤ ε * size (q-r) := by
  simpa using h.offset_diff a b 3

lemma offset_lip (a : q ∈ f.slab 0) (b : r ∈ f.slab 0) :
    size (f.offset σ m q - f.offset σ m r) ≤ 5 * size (q-r) :=
  (h.offset_size a b).trans (by pairlift [entry_sub q r 3,h.tiny.2])

lemma lip (a : q ∈ f.slab 0) (b : r ∈ f.slab 0) :
    size (m q - m r) ≤ 300 * size (q-r) := by
  apply (h.ready.prompt_lip (h.view a) (h.latitude b)).2.trans
  rw [show f.prompt σ (m q)-f.prompt σ (m r) =
    q-r+(f.offset σ m r-f.offset σ m q) by unfold offset; abel]
  rw [← neg_sub (f.offset σ m q)]
  apply (mul_le_mul_of_nonneg_left (size_add_le ..) (by karith : (0:K) ≤ 40)).trans
  rw [size_neg]
  karith [h.offset_lip a b, size_nonneg (q-r)]

lemma anti (a : q ∈ f.slab 0) (b : r ∈ f.slab 0) :
    size (q-r) ≤ 300 * size (m q - m r) := by
  let t := f.prompt σ (m q)-f.prompt σ (m r)
  let v := f.offset σ m q - f.offset σ m r
  have e : q-r = t+v := by unfold t v offset; abel
  have u : |q 3-r 3| ≤ size t + ε * size (q-r) := by
    rw [show q 3-r 3 = t 3 + v 3 from congrFun e _]
    exact (abs_add_le ..).trans (add_le_add (entry t _) (h.offset_aff a b))
  have i : size (q-r) ≤ size t + (ε * size (q-r) + 4 * |q 3-r 3|) :=
    (e ▸ size_add_le t v : size (q-r) ≤ size t + size v).trans
      (add_le_add le_rfl (h.offset_size a b))
  have j : size t ≤ 40 * size (m q - m r) :=
    (h.ready.prompt_lip (h.view a) (h.latitude b)).1
  pairlift [i,j,u,h.tiny.2,size_nonneg (q-r)]

lemma inj : InjOn m (f.slab 0) := by
  intro q a r b e
  have g := h.anti a b
  rw [e,sub_self,size_zero,mul_zero] at g
  exact sub_eq_zero.mp (size_eq_zero.mp (le_antisymm g (size_nonneg _)))

end Shape

/-! ## Coverage

Adjust the label by the discrepancy in prompted coordinates,
which sidesteps a possible longitude wrap in the meridian approximation.
-/

def tick (f : Plate) (σ : K) (m : KV 4 → KV 4) (x q : KV 4) :=
  f.prompt σ x + f.offset σ m q

def tock (f : Plate) (σ : K) (m : KV 4 → KV 4) (x q : KV 4) :=
  f.tick σ m x (f.tick σ m x q)

def porch (f : Plate) (σ : K) (x : KV 4) : Prop :=
  |x 3| < 0.97 ∧ f.prompt σ x ∈ f.slab 0.000001

namespace porch
lemma inner (b : f.porch σ x) : f.prompt σ x ∈ f.slab 0 := slab_mono (by karith) b.2
lemma view (b : f.porch σ x) (s : |σ| = 1) : f.View σ x := view_slab s b.1 b.2 (by karith)
end porch

namespace Shape
variable (h : f.Shape σ ε m)
include h

lemma tick_in (b : f.porch σ x) (a : q ∈ f.slab 0) :
    f.tick σ m x q ∈ f.slab 0.0000005 := by
  have p (i : Fin 4) (hi : i ≠ 1) :
      |f.tick σ m x q i - f.prompt σ x i| ≤ 0.000001 - 0.0000005 := by
    rw [tick,Pi.add_apply,add_sub_cancel_left,offset,Pi.sub_apply,abs_sub_comm]
    exact ((h.pos a).near hi).trans (by karith [h.tiny.2])
  exact slab_adjust b.2 (p _ (by decide)) (p _ (by decide))

lemma tick_maps (b : f.porch σ x) : MapsTo (f.tick σ m x) (f.slab 0) (f.slab 0) :=
  fun _ a => slab_mono (by karith) (h.tick_in b a)

lemma tock_lifts (b : f.porch σ x) : LiftsOn (f.tock σ m x) (f.slab 0) :=
  let t : LiftsOn (f.tick σ m x) _ := (LiftsOn.const _).add h.offset_lifts
  t.comp t (h.tick_maps b)

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]

lemma tock_lip (b : f.porch σ x) : SizeLip 0.01 (f.tock σ m x) (f.slab 0) := by
  intro q a r c
  have i := h.offset_size (h.tick_maps b a) (h.tick_maps b c)
  unfold tock tick
  unfold tick at i
  rw [add_sub_add_left_eq_sub]
  apply i.trans
  rw [add_sub_add_left_eq_sub,Pi.add_apply,Pi.add_apply,add_sub_add_left_eq_sub]
  have g := mul_le_mul_of_nonneg_left (h.offset_lip a c) h.tiny.1
  karith [g,h.offset_aff a c,size_nonneg (q-r),mul_le_mul_of_nonneg_right h.tiny.2 (size_nonneg (q-r))]

lemma tock_shrinks (b : f.porch σ x) : ShrinksZ (f.tock σ m x) (f.slab 0) :=
  (h.tock_lip b).shrinks (by karith)

lemma guard (b : f.porch σ x) : GuardZ ((f.tock σ m x) '' f.slab 0) (f.slab 0) := by
  refine ((GuardZ.ball (f.tick σ m x (f.prompt σ x)) 1e-7).mono_left ?_).mono_right ?_
  · rintro _ ⟨q,a,rfl⟩
    have i := h.offset_size (h.tick_maps b a) b.inner
    have p : size (f.offset σ m q) ≤ 2 := by
      apply by_entry_diffs
      intro j
      rw [abs_sub_comm]
      by_cases e : j = 1
      · subst j; exact (h.pos a).longitude
      exact ((h.pos a).near e).trans (by karith [h.tiny.2])
    change size (f.tock σ m x q - _) < _
    rw [tock,tick, show f.tick σ m x (f.prompt σ x) = f.prompt σ x + _ from rfl,
        add_sub_add_left_eq_sub]
    apply i.trans_lt
    have u : |f.offset σ m q 3| ≤ ε :=
      (abs_sub_comm _ _).trans_le ((h.pos a).near (by decide : (3 : Fin 4) ≠ 1))
    rw [tick,add_sub_cancel_left,Pi.add_apply,add_sub_cancel_left]
    karith [u,h.tiny.2,mul_le_mul_of_nonneg_left p h.tiny.1]
  · intro q a
    have u : size (q-f.tick σ m x (f.prompt σ x)) ≤ 5e-7 - 0 :=
      le_trans (show _ ≤ 1e-7 from a) (by karith)
    exact slab_adjust (h.tick_in b b.inner) ((entry_sub ..).trans u) ((entry_sub ..).trans u)

lemma root_eq (a : q ∈ f.slab 0) (e : m q = x) : f.root m x = q := by
  have g : ∃ q, q ∈ f.slab 0 ∧ m q = x := ⟨_,a,e⟩
  obtain ⟨mem,eq⟩ := Classical.epsilon_spec g
  exact h.inj mem a (eq.trans e.symm)

lemma solve (b : f.porch σ x) :
    let q := fixedZ (f.tock σ m x) (f.slab 0)
    f.root m x = q ∧ q ∈ f.slab 0 ∧ m q = x := by
  intro q
  have s := h.tock_shrinks b
  obtain ⟨a,g⟩ : q ∈ f.slab 0 ∧ f.tock σ m x q = q :=
    s.spec_guard ⟨_,b.inner⟩ (h.guard b) (h.tock_lifts b)
  have t := s.uniq (h.tick_maps b a) a (congrArg (f.tick σ m x) g) g
  have e : m q = x := by
    apply h.ready.prompt_inj h.sign (h.latitude a) b.1
    rw [tick,offset] at t
    exact (add_right_cancel (t.trans (add_sub_cancel _ _).symm)).symm
  exact ⟨h.root_eq a e, a, e⟩

lemma root_spec (b : f.porch σ x) : f.root m x ∈ f.slab 0 ∧ m (f.root m x) = x := by
  rw [(h.solve b).1]
  exact (h.solve b).2

lemma root_lip (a : f.porch σ x) (b : f.porch σ y) :
    size (f.root m x - f.root m y) ≤ 300 * size (x-y) := by
  obtain ⟨ax,ex⟩ := h.root_spec a
  obtain ⟨ay,ey⟩ := h.root_spec b
  simpa only [ex,ey] using h.anti ax ay

lemma root_pos (a : f.porch σ x) : f.Position σ ε (f.root m x) x := by
  obtain ⟨mem,eq⟩ := h.root_spec a
  simpa only [eq] using h.pos mem

end Shape

/-! ## Rendering -/

def promptRaw (f : Plate) (σ : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let y := σ * x 3
  let u := f.span y
  vec4 (x 0 - σ * Real.sqrt 27 * u) (x 1) (f.label (x 2) y) u

def rootRaw (f : Plate) (σ : ℝ) (m : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let v := f.promptRaw σ x
  let t := fun q => v + (q - f.promptRaw σ (m q))
  Render.fixed (t ∘ t) v

section
variable {S : Hy ℝ} {X : Hy (Fin 4 → ℝ)}

lemma Ready.prompt_reads (h : f.Ready) (s : Reads σ S) (e : Reads x X) :
    Reads (f.prompt σ x) (f.promptRaw S X) := by
  have y := s.mul (e.apply 3)
  have u := h.span_reads y
  intro i
  fin_cases i
  · exact (e.apply 0).sub ((s.mul (Reads.ofNat 27).sqrt).mul u)
  · exact e.apply 1
  · exact h.label_reads (e.apply 2) y
  · exact u

lemma Shape.root_reads [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
    (h : f.Shape σ ε m) (b : f.porch σ x) (s : Reads σ S) (e : Reads x X)
    {M : Hy ((Fin 4 → ℝ) → Fin 4 → ℝ)} (m' : ModelsOn m M (f.slab 0)) :
    Reads (f.root m x) (f.rootRaw S M X) := by
  have p := h.ready.prompt_reads s e
  rw [(h.solve b).1]
  unfold rootRaw
  refine (h.tock_shrinks b).render (h.guard b) ?_ b.inner p
  exact fun _ a _ q =>
    let u := p.add (q.sub (h.ready.prompt_reads s (m' a q)))
    p.add (u.sub (h.ready.prompt_reads s (m' (h.tick_maps b a) u)))

end

/-! ## Zooms and arc resolution -/

section
variable [GenericTheory]

lemma tiny (h : High 0 q) : size q ≤ 1e-20 := by
  have g := (high_size.mpr h).abs_lt (ExactPrice.real (c := 1e-20) (by norm_num)).low
  norm_num [map_ofNat,one_div] at g ⊢
  exact (le_abs_self _).trans g.le

lemma slab_disc (a : q ∈ f.slab 2e-6) {p : ℝ} (hp : 0 ≤ p) :
    disc p q ⊆ f.slab 0 := by
  intro r b
  have t : size (r-q) ≤ 2e-6 - 0 := (Plate.tiny (b.mono hp)).trans (by karith)
  exact slab_adjust a ((entry_sub ..).trans t) ((entry_sub ..).trans t)

namespace Shape
variable (h : f.Shape σ ε m)
include h

lemma porch (a : q ∈ f.slab 2e-6) (b : size (x - m q) ≤ 1e-9) :
    f.porch σ x := by
  have nonneg : (0 : K) ≤ 2e-6 := by karith
  have aq := slab_mono nonneg a
  have l : |x 3| < 0.97 := by
    pairlift [(entry_sub x (m q) 3).trans b,(h.pos aq).latitude]
  rw [← neg_sub, size_neg] at b
  have g := (h.ready.prompt_lip (h.view aq) l).1
  rw [← neg_sub (f.prompt σ x),size_neg] at g
  have k := g.trans (show _ ≤ 2e-6 - ε - 1e-6 by karith [b,h.tiny.2])
  exact ⟨l,slab_adjust (h.prompt_slab nonneg a) ((entry_sub ..).trans k) ((entry_sub ..).trans k)⟩

lemma porch_disc (a : q ∈ f.slab 2e-6) {p : ℝ} (hp : 0 ≤ p) (b : x ∈ disc p (m q)) :
    f.porch σ x :=
  h.porch a ((Plate.tiny (b.mono hp)).trans (by karith))

variable [ArcTheory] [ElemTheory] [IntegrationTheory]

omit h [ArcTheory] [ElemTheory] [IntegrationTheory] in
private lemma privatePrice (b : size x ≤ 300 * size y) {p : ℝ} (c : Price p y) : Price p x :=
  price_size.mp ((((Price.ofNat 300).mul (price_size.mpr c)).mono (by simp)).of_le (size_nonneg _) b)

lemma price (a : q ∈ f.slab 0) (b : r ∈ f.slab 0) {p : ℝ} :
    Price p (m q - m r) ↔ Price p (q-r) :=
  ⟨privatePrice (h.anti a b),privatePrice (h.lip a b)⟩

lemma high (a : q ∈ f.slab 0) (b : r ∈ f.slab 0) {p : ℝ} :
    High p (m q - m r) ↔ High p (q-r) := by simp only [High,h.price a b]

lemma root_disc (a : q ∈ f.slab 2e-6) {p : ℝ} (hp : 0 ≤ p) (b : x ∈ disc p (m q)) :
    f.root m x ∈ disc p q := by
  obtain ⟨s,e⟩ := h.root_spec (h.porch_disc a hp b)
  apply (h.high s (slab_mono (by karith) a)).mp
  rwa [e]

end Shape

variable [ArcTheory] [ElemTheory] [IntegrationTheory]

/-- Arc variant. To understand the ray labels in a motion, take
an arc of approximate labels giving the correct positions modulo a
spatial disc (allowing a moving center plays well with large time shifts).
Then it suffices to know arc transport forward for labels in that disc. -/
lemma root_arc {m : K → KV 4 → KV 4} {q x : K → KV 4} {p : ℝ}
    (hp : 0 ≤ p)
    (h : ∀ t ∈ delta, f.Shape σ ε (m t))
    (a : ∀ t ∈ delta, q t ∈ f.slab 2e-6)
    (b : ∀ t ∈ delta, x t ∈ disc p (m t (q t)))
    (move : ∀ z, Arc z → (∀ t ∈ delta, z t ∈ disc p (q t)) →
      Arc (fun t => m t (z t)))
    (l : Arc q) (v : Arc x) :
    Arc (fun t => f.root (m t) (x t)) := by
  have s t ht := (h t ht).root_spec ((h t ht).porch_disc (a t ht) hp (b t ht))
  have d t ht := (h t ht).root_disc (a t ht) hp (b t ht)
  refine arc_implicit p p (fun t z => x t - m t z) l (d _ zero_mem_delta)
    (fun t ht => sub_eq_zero.mpr (s t ht).2.symm)
    (fun z az gz => v.sub (move z az gz)) ?_ ?_
  · intro t ht z hz
    rw [← (s t ht).2]
    exact ((h t ht).price (s t ht).1 (slab_disc (a t ht) hp hz)).mpr
      (((d t ht).sub_trans hz.sub_symm).price)
  · intro t ht z hz r _ g
    rw [← (s t ht).2] at g
    exact ((h t ht).price (s t ht).1 (slab_disc (a t ht) hp hz)).mp g

namespace Shape
variable (h : f.Shape σ ε m)
include h

lemma root_hol (a : q ∈ f.slab 2e-6) : HolAt (f.root m) (m q) := by
  obtain ⟨p,l⟩ := h.hol (slab_mono (by karith) a)
  refine ⟨max 0 p,?_⟩
  intro x v b
  exact root_arc (le_max_left 0 p) (fun _ _ => h) (fun _ _ => a)
    (fun _ t => b t) (fun _ az gz => l az (fun _ t => (gz _ t).mono (le_max_right ..)))
    (.const q) v

open Filter

lemma root_loc (a : q ∈ f.slab 2e-6) :
    (fun r => f.root m (m r)) =ᶠ[nhdsZ q] fun r => r :=
  mem_nhdsZ.mpr ⟨0, fun _ b => h.root_eq (slab_disc a le_rfl b) rfl⟩

lemma root_square (a : q ∈ f.slab 2e-6) :
    (fun x => m (f.root m x)) =ᶠ[nhdsZ (m q)] fun x => x :=
  mem_nhdsZ.mpr ⟨0, fun _ b => (h.root_spec (h.porch_disc a le_rfl b)).2⟩

lemma root_cancel (a : q ∈ f.slab 2e-6) (w) :
    difZ m q (difZ (f.root m) (m q) w) = w := by
  have e := eq_of_eventuallyEq_nhdsZ (h.root_loc a)
  have b : HolAt m (f.root m (m q)) := e.symm ▸ h.hol (slab_mono (by karith) a)
  have c := b.difZ_comp (h.root_hol a) w
  rw [e,difZ_congr (h.root_square a),difZ_id] at c
  exact c.symm

lemma root_inv (a : q ∈ f.slab 2e-6) (w) :
    difZ (f.root m) (m q) (difZ m q w) = w := by
  rw [← (h.root_hol a).difZ_comp (h.hol (slab_mono (by karith) a)),
      difZ_congr (h.root_loc a),difZ_id]

omit h [ArcTheory] [ElemTheory] [IntegrationTheory] in
lemma close_size {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {ι : Type} {l : Filter ι} [l.NeBot] {g : ι → A} {x : A} {d : K} (p : LimZ l g x)
    (a : ∀ᶠ i in l, size (g i) ≤ d) : size x ≤ d := by
  by_contra! e
  have ep := sub_pos.mpr e
  obtain ⟨w,j⟩ := exists_low ep.ne'
  obtain ⟨i,b,c⟩ := (a.and (p (w+1))).exists
  have H := (price_size.mpr c.sub_symm).high (lt_add_one w)
  have r := H.abs_lt j
  have t := (le_abs_self _).trans_lt r
  rw [abs_of_pos ep] at t
  have u := size_add_le (x - g i) (g i)
  rw [sub_add_cancel] at u
  karith [t,u,b]

omit h [ArcTheory] [ElemTheory] [IntegrationTheory] in
lemma lip_dif {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {g : A → B} {x v : A} {w : B} {d : K} (p : HasDifZ g x v w)
    (l : ∀ᶠ y in nhdsZ x, size (g y - g x) ≤ d * size (y-x)) :
    size w ≤ d * size v := by
  apply close_size p.limZ
  filter_upwards [eventually_ne_puncturedZ,
    puncturedZ_le ((limZ_line x v).tendsto.eventually l)] with t ht b
  rw [size_smul,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr ht)]
  rw [add_sub_cancel_left,size_smul,mul_left_comm] at b
  exact b

lemma diff_le (a : q ∈ f.slab 2e-6) (v) : size (difZ m q v) ≤ 300 * size v :=
  let b := slab_mono (by karith : (0 : K) ≤ 2e-6) a
  lip_dif ((h.hol b).hasDifZ v)
    (mem_nhdsZ.mpr ⟨0, fun _ c => h.lip (slab_disc a le_rfl c) b⟩)

lemma root_diff_le (a : q ∈ f.slab 2e-6) (w) :
    size (difZ (f.root m) (m q) w) ≤ 300 * size w :=
  lip_dif ((h.root_hol a).hasDifZ w)
    (mem_nhdsZ.mpr ⟨0, fun _ c =>
      h.root_lip (h.porch_disc a le_rfl c) (h.porch_disc a le_rfl mem_disc_self)⟩)

omit [IntegrationTheory] in
lemma rateScaled (a : q ∈ f.slab 0) {d : K} (hd : 0 < d) {v} (hv : size v ≤ d) :
    f.Rate σ (d*ε) (m q) v (difZ m q v) := by
  have hv' : size (d⁻¹ • v) ≤ 1 := by
    rwa [size_smul,abs_of_pos (inv_pos.mpr hd), inv_mul_le_iff₀ hd,mul_one]
  have u := h.rate a (fun i => (entry _ i).trans hv')
  rw [(h.hol a).difZ_dir_smul] at u
  let w := difZ m q v
  have p (y : KV 4) : HasDifZ (f.prompt σ) (m q) y (f.dp σ (m q) y) :=
    h.ready.prompt_dif HasDifZ.id (h.view a).lat
  have z : f.dp σ (m q) (d⁻¹ • w) = d⁻¹ • f.dp σ (m q) w :=
    (p _).difZ.symm.trans ((p w).dir_smul _).difZ
  constructor
  · intro i hi
    have r := u.near hi
    rw [z,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
        ← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hd), inv_mul_le_iff₀ hd] at r
    exact r
  · have r := u.longitude
    simp only [Pi.smul_apply,smul_eq_mul] at r
    rw [mul_left_comm _ (d⁻¹), ← mul_sub, ← mul_sub,abs_mul,
      abs_of_pos (inv_pos.mpr hd), inv_mul_le_iff₀ hd] at r
    exact r

lemma rateRoot (a : q ∈ f.slab 2e-6) {d : K} (hd : 0 < d) {w} (hw : size w ≤ d) :
    f.Rate σ (300*d*ε) (m q) (difZ (f.root m) (m q) w) w := by
  have r := h.rateScaled (slab_mono (by karith) a) (d := 300*d) (by karith [hd])
    ((h.root_diff_le a w).trans (by karith [hw]))
  rwa [h.root_cancel a w] at r

end Shape

end

/-! ## Along a ruling -/

def range (f : Plate) (inset : K) : Set K :=
  Icc (-(1.249-inset) - K.real f.start) ((1.249-inset) - K.real f.start)

def width (inset : K) : Set K :=
  Icc (0.06 + inset) (0.252 - inset)

def atTime (q : KV 4) (u : K) : KV 4 :=
  vec4 (q 0) (q 1) (q 2) u

def forwardV : KV 4 := vec4 0 0 0 1

def heading (m : KV 4 → KV 4) (q : KV 4) : KV 4 :=
  difZ m q forwardV

lemma slab_iff {e : K} :
    q ∈ f.slab e ↔ q 2 ∈ width e ∧ q 3 ∈ f.range e := by
  unfold slab range width
  simp only [mem_ofPred,abs_le,mem_Icc]
  simp only [sub_le_iff_le_add,le_sub_iff_add_le,add_comm (q 3) (K.real f.start)]

lemma atTime_mem {e u : K} (a : q 2 ∈ width e) (b : u ∈ f.range e) :
    atTime q u ∈ f.slab e := slab_iff.mpr ⟨a,b⟩

lemma atTime_self (q : KV 4) : atTime q (q 3) = q := by
  funext i; fin_cases i <;> rfl

lemma Ready.range_zero (h : f.Ready) : 0 ∈ f.range 0 :=
  ⟨by karith [h.startK.1], by karith [h.startK.2]⟩

/-- The leading accuracy used along a ruling. -/
structure Line (f : Plate) (σ ε : K) (q x w : KV 4) : Prop where
  sign : |σ| = 1
  latitude : |σ * x 3| < 0.97
  meridian : |x 2 - f.orbitK (q 2) (σ*x 3)| ≤ 4*ε
  slope : |w 2 - f.speedK (x 2) (σ*x 3) * (σ*w 3)| ≤ 4*ε
  pace : σ*w 3 ∈ Icc 0.2 2
  time : |w 0 - σ*K.sqrt 27| ≤ 7*ε
  pitch : |w 1 + σ*K.real f.pitch / (K.cos (x 3))^2| ≤ ε

namespace Shape
variable (h : f.Shape σ ε m)
include h

lemma line (a : q ∈ f.slab 0) :
    f.Line σ ε q (m q) (heading m q) := by
  let x := m q
  let w := heading m q
  let y := σ*x 3
  let dy := σ*w 3
  let c := coshK (f.spanK y)
  let r := lapRateK (K.real f.pitch) y
  have v := (h.view a).lat
  obtain ⟨c₁,c₂⟩ : c ∈ Icc 1 4 := h.ready.stretchK v
  have c₀ := zero_lt_one.trans_le c₁
  obtain ⟨r₁,r₂⟩ : r ∈ Icc 1 4 := h.ready.lapRateBoxK v
  have rt : f.Rate σ ε x forwardV w :=
    h.rate a (four _ (show |(0:K)| ≤ 1 by pairlift) (show |(0:K)| ≤ 1 by pairlift)
      (show |(0:K)| ≤ 1 by pairlift) (show |(1:K)| ≤ 1 by pairlift))
  have t : |r*dy-1| ≤ ε := rt.near (by decide : (3:Fin 4) ≠ 1)
  have c_mul : ε*c ≤ 4*ε := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right c₂ h.tiny.1
  change f.Line σ ε q x w
  refine ⟨h.sign_abs,v,?_,?_,?_,?_,?_⟩
  · have g := h.ready.orbit_sub (f.labelK (x 2) y) y (q 2)
    rw [h.ready.orbit_label] at g
    change _ = _ * c at g
    rw [g,abs_mul,abs_of_pos c₀]
    have b : |f.labelK (x 2) y - q 2| ≤ ε := (h.pos a).near (by decide : (2:Fin 4) ≠ 1)
    exact (mul_le_mul_of_nonneg_right b c₀.le).trans c_mul
  · have g : |(w 2 - f.speedK (x 2) y * dy) / c - 0| ≤ ε :=
      rt.near (by decide : (2:Fin 4) ≠ 1)
    rw [sub_zero,abs_div,abs_of_pos c₀,div_le_iff₀ c₀] at g
    exact g.trans c_mul
  · change dy ∈ Icc 0.2 2
    exact ⟨by pairlift [t,r₁,r₂,h.tiny.2],by pairlift [t,r₁,h.tiny.2]⟩
  · let u := σ * K.sqrt 27
    have s : |u| ≤ 6 := by
      unfold u; rw [abs_mul,h.sign_abs,one_mul,abs_of_nonneg (K.sqrt_nonneg _)]
      exact sqrt27
    have g : |w 0 - u*(r*dy) - 0| ≤ ε := rt.near (by decide : (0:Fin 4) ≠ 1)
    change |w 0-u| ≤ 7*ε
    pairlift [t,s,g]
  · have g : |w 1 - 0 - (-(σ * K.real f.pitch / (K.cos (x 3))^2))*1| ≤ ε := rt.longitude
    rwa [mul_one,sub_zero,sub_neg_eq_add] at g

lemma track_lifts (a : q 2 ∈ width 0) :
    LiftsOn (fun t => m (atTime q t)) (f.range 0) := by
  refine h.lifts.comp ?_ (fun _ => atTime_mem a)
  apply LiftsOn.pi
  intro i
  fin_cases i
  · exact LiftsOn.const (q 0)
  · exact LiftsOn.const (q 1)
  · exact LiftsOn.const (q 2)
  · exact LiftsOn.id

variable [ArcTheory]

lemma track_dif {t} (a : atTime q t ∈ f.slab 0) :
    HasDifZ (fun t => m (atTime q t)) t 1 (heading m (atTime q t)) := by
  refine HasDifZ.comp ?_ (h.hol a)
  apply hasDifZ_pi_iff.mpr
  intro i
  fin_cases i
  · exact HasDifZ.const (q 0)
  · exact HasDifZ.const (q 1)
  · exact HasDifZ.const (q 2)
  · exact HasDifZ.id

lemma track_gain [IntegrationTheory] {t u} (a : q 2 ∈ width 0)
    (lt : t ≤ u) (l : t ∈ f.range 0) (r : u ∈ f.range 0) :
    σ * m (atTime q u) 3 - σ * m (atTime q t) 3 ∈ Icc (0.2*(u-t)) (2*(u-t)) := by
  rcases lt.eq_or_lt with rfl|lt
  · simp
  have s := Icc_subset_Icc l.1 r.2
  obtain ⟨k,b,e⟩ := mean_valueZ lt (((h.track_lifts a).apply 3).mono s)
    (fun _ v => (h.track_dif (atTime_mem a (s (Ioo_subset_Icc_self v)))).apply 3)
  obtain ⟨g,j⟩ := (h.line (atTime_mem a (s (Ioo_subset_Icc_self b)))).pace
  rw [← mul_sub,e,← mul_assoc]
  have d := sub_nonneg.mpr lt.le
  exact ⟨mul_le_mul_of_nonneg_right g d,mul_le_mul_of_nonneg_right j d⟩

omit [ArcTheory] in
lemma aff_bounds (a : q ∈ f.slab 0) (b : |m q 3| < 0.96) :
    |K.real f.start + q 3| ≤ 1.244 := by
  have l : |σ*m q 3| < 0.96 := by rwa [abs_mul,h.sign_abs,one_mul]
  have g : |lapK (K.real f.pitch) (σ*m q 3)-K.real f.start-q 3| ≤ ε :=
    (h.pos a).near (by decide : (3:Fin 4) ≠ 1)
  pairlift [g,h.tiny.2,h.ready.lapBoxK l]

omit [ArcTheory] in
lemma track_reach [IntegrationTheory] {y} (a : q 2 ∈ width 0) (ly : |y| < 0.96) :
    ∃ u ∈ f.range 0, σ * m (atTime q u) 3 = y := by
  have l : -(1.249-0)-K.real f.start ≤ (1.249-0)-K.real f.start := by karith
  have lift := (h.ready.prompt_lifts σ (h.track_lifts a)).apply 3
  have e (t) (b : t ∈ f.range 0) :
      |f.prompt σ (m (atTime q t)) 3 - t| ≤ ε :=
    (h.pos (atTime_mem a b)).near (by decide : (3:Fin 4) ≠ 1)
  rw [range,← uIcc_of_le l] at lift
  have g := h.ready.lapBoxK ly
  obtain ⟨u,hu,z⟩ := intermediate_valueZ (y := lapK (K.real f.pitch) y-K.real f.start)
    lift (Icc_subset_uIcc
      ⟨by pairlift [g,h.tiny.2,e _ (left_mem_Icc.mpr l)],
       by pairlift [g,h.tiny.2,e _ (right_mem_Icc.mpr l)]⟩)
  rw [uIcc_of_le l] at hu
  change f.spanK (σ * m (atTime q u) 3) = f.spanK y at z
  have b := (h.ready.secLap (h.view (atTime_mem a hu)).lat
    (ly.trans (by karith : (0.96:K)<0.97))).1
  rw [z, sub_self,abs_zero] at b
  exact ⟨u,hu,abs_sub_nonpos.mp b⟩

end Shape
end Plate

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
