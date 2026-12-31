module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldSleeve

/-!
# Oscillator windows

* The `Window` calculus. A window is simple to read off at the
  section. Windows have differentiation, linear operations,
  multipliers, and transforms (dilations, reversal, conjugation).
* Basic operations also for hard bands.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Set Filter
open scoped ComplexConjugate

variable [Zoom] {A S B T : Type} {f g : K4 → A} {l l' : Label}
         {P R r : ℝ}

/-! ## Energy -/

section
variable {q : K}

namespace Roc
variable {a : ℝ} {x y : K}

/-- Energy region. -/
def zone (P : ℝ) (q : K) : Set K :=
  {x | Price (-P) (q * x^2)}

/-- Energy width. -/
def width (P : ℝ) (q x : K) : Set K :=
  {t | High P (q * (t - x)^2)}

theorem price_of_energy (hq : Low a q) (h : Price P (q * x^2)) :
    Price ((P-a)/2) x := by
  by_contra e
  obtain ⟨b,hb,hx⟩ := not_price_iff.mp e
  have hlo := h.le (hq.mul (hx.pow 2))
  push_cast at hlo
  linarith only [hb,hlo]

theorem high_of_energy (hq : Low a q) (h : High P (q * x^2)) :
    High ((P-a)/2) x :=
  let ⟨b,hb,hx⟩ := h
  (price_of_energy hq hx).high (by linarith only [hb])

theorem zone_mem (hq : ExactPrice a q) :
    x ∈ zone P q ↔ Price ((-P-a)/2) x :=
  ⟨price_of_energy hq.low, fun hx =>
    (hq.price.mul (hx.pow 2)).mono (by linarith only)⟩

theorem zone_add (hx : x ∈ zone P q) (hy : y ∈ zone P q) :
    x+y ∈ zone P q := by
  by_cases h : q = 0
  · simp [zone,h]
  obtain ⟨a,hq⟩ := exists_exact h
  rw [zone_mem hq] at *
  exact hx.add hy

theorem zone_neg (hx : x ∈ zone P q) : -x ∈ zone P q := by
  simpa only [zone, mem_ofPred_eq, neg_sq]

theorem zone_sub (hx : x ∈ zone P q) (hy : y ∈ zone P q) :
    x-y ∈ zone P q :=
  sub_eq_add_neg x y ▸ zone_add hx (zone_neg hy)

theorem width_sub (hq : Low a q) :
    width P q x ⊆ disc ((P-a)/2) x :=
  fun _ h => high_of_energy hq h

theorem sub_width (hq : Price a q) :
    disc ((P-a)/2) x ⊆ width P q x :=
  fun _ h => (hq.mul_high ((mem_disc.mp h).pow (n := 2) (by decide))).mono (by linarith only)

theorem width_eq (hq : ExactPrice a q) :
    width P q x = disc ((P-a)/2) x :=
  (width_sub hq.low).antisymm (sub_width hq.price)

theorem zone_of_adjacent (hp : 0 ≤ P) (hx : x ∈ zone P q) (h : y ∈ width P q x) :
    y ∈ zone P q := by
  change High P _ at h
  exact sub_add_cancel y x ▸ zone_add (x := y-x) (h.price.mono (by linarith only [hp])) hx

theorem zone_iff_adjacent (hp : 0 ≤ P) (h : y ∈ width P q x) :
    y ∈ zone P q ↔ x ∈ zone P q :=
  ⟨fun hy => zone_of_adjacent hp hy (by
    change High P _
    rw [← neg_sub y x, neg_sq]
    exact h), fun hx => zone_of_adjacent hp hx h⟩

theorem zone_evt (q : K) (P : ℝ) (X : K4) :
    ∀ᶠ Y in nhdsZ X, (Y 2 ∈ zone P q ↔ X 2 ∈ zone P q) := by
  obtain ⟨a,hq⟩ := ZoomCalc.exists_price q
  refine mem_nhdsZ.mpr ⟨(-P-a)/2, fun Y h => ?_⟩
  have h' : Y 2 - X 2 ∈ zone P q :=
    (hq.mul ((mem_disc.mp h).price.apply 2 |>.pow 2)).mono (by linarith only)
  constructor
  · intro hy
    rw [← sub_sub_cancel (Y 2) (X 2)]
    exact zone_sub hy h'
  · intro hx
    rw [← sub_add_cancel (Y 2) (X 2)]
    exact zone_add h' hx

end Roc

namespace Within

section
variable [Zero A]

theorem short (hf : Within P q f) (hq : q ≠ 0) : Short f :=
  let ⟨_,hq⟩ := exists_low hq
  ⟨_,fun X e => Roc.price_of_energy hq (hf X e)⟩

theorem widen (hf : Within P q f) (h : P ≤ R) : Within R q f :=
  fun X e => (hf X e).mono (neg_le_neg h)

theorem mono [Zero B] {g : K4 → B} (hf : Within P q f)
    (h : ∀ X, f X = 0 → g X = 0) : Within P q g :=
  fun X e => hf X (mt (h X) e)

theorem zero : Within P q (0 : K4 → A) :=
  fun _ e => False.elim (e rfl)

theorem eq_zero (hf : Within P q f) {X : K4} (h : X 2 ∉ Roc.zone P q) :
    f X = 0 :=
  by_contradiction fun e => h (hf X e)

theorem eq_zero_evt (hf : Within P q f) {X : K4} (h : X 2 ∉ Roc.zone P q) :
    f =ᶠ[nhdsZ X] 0 := by
  filter_upwards [Roc.zone_evt q P X] with Y hY
  exact hf.eq_zero (mt hY.mp h)

theorem neg_q (hf : Within P q f) : Within P (-q) f :=
  fun X e => neg_mul q _ ▸ (hf X e).neg

end

section
variable [AddCommGroup A]

theorem add (hf : Within P q f) (hg : Within P q g) :
    Within P q (fun X => f X + g X) := by
  intro X e
  by_cases h : f X = 0
  · exact hg X (by simpa only [h,zero_add] using e)
  · exact hf X h

theorem neg (hf : Within P q f) : Within P q (fun X => -f X) :=
  hf.mono fun _ e => neg_eq_zero.mpr e

theorem D [Module K A] [Prices A] [Arcs A] [PriceGroup A] (hf : Within P q f) (i) :
    Within P q (Cal.D i f) := by
  intro X e
  by_contra h
  exact e ((difZ_congr (hf.eq_zero_evt h) _).trans (difZ_const ..))

end

section
variable {ι : Type} {E : ι → Type} [∀ i, Zero (E i)] {u : K4 → ∀ i, E i}

theorem apply (h : Within P q u) (i) : Within P q (fun X => u X i) :=
  h.mono fun _ e => congrFun e i

theorem pi (h : ∀ i, Within P q (fun X => u X i)) : Within P q u := by
  intro X e
  by_contra hx
  exact e (funext fun i => (h i).eq_zero hx)

end

end Within
end

/-! ## Basic operations -/

variable {p : Plane} {N : ℝ}

namespace Window

section
variable {ι : Type} {E D : ι → Type}
         [∀ i, Arcs (E i)] [∀ i, Reps (E i) (D i)]
         [∀ i, Zero (E i)] [∀ i, SMul KC (E i)] {u : K4 → ∀ i, E i}

theorem apply (h : Window P R l u) (i) : Window P R l (fun X => u X i) :=
  ⟨h.toProfile.apply i, h.within.apply i, fun x s => (h.hol x s).apply i⟩

theorem pi [Finite ι] (h : ∀ i, Window P R l (fun X => u X i)) : Window P R l u :=
  ⟨.pi fun i => (h i).toProfile, .pi fun i => (h i).within,
    fun x s => hol_pi_iff.mpr fun i => (h i).hol x s⟩

end

variable [Arcs A] [Reps A S]

section
variable [Zero A] [SMul KC A]

theorem cong (h : Window P R l f) (e : ∀ X, f X = g X) : Window P R l g :=
  funext e ▸ h

variable {m n : Type} {u : K4 → Matrix m n A}

theorem entry (h : Window P R l u) (i j) : Window P R l (fun X => u X i j) :=
  (apply (u := fun X i j => u X i j) h i).apply j

theorem matrix [Finite m] [Finite n] (h : ∀ i j, Window P R l (fun X => u X i j)) :
    Window P R l u :=
  pi fun i => pi (h i)

end

variable [AddCommGroup A] [Module KC A]

theorem zero : Window P R l (0 : K4 → A) :=
  ⟨.zero, .zero, fun _ _ => .const _⟩

variable [Module K A] [Prices A] [Cart A]
         [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem add (hf : Window P R l f) (hg : Window P R l g) : Window P R l (f+g) :=
  ⟨hf.toProfile.add hg.toProfile, hf.within.add hg.within, fun x s =>
    (hf.hol x s).add (hg.hol x s)⟩

theorem neg (hf : Window P R l f) : Window P R l (-f) :=
  ⟨hf.toProfile.neg, hf.within.neg, fun x s => (hf.hol x s).neg⟩

theorem sub (hf : Window P R l f) (hg : Window P R l g) : Window P R l (f-g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → K4 → A}
    (hf : ∀ i ∈ s, Window P R l (f i)) : Window P R l (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (Window P R l) (fun _ _ => add) zero hf

theorem fun_sum {ι : Type*} {s : Finset ι} {f : K4 → ι → A}
    (hf : ∀ i ∈ s, Window P R l (fun X => f X i)) :
    Window P R l (fun X => ∑ i ∈ s, f X i) :=
  (sum (f := fun i X => f X i) hf).cong fun _ => Finset.sum_apply ..

theorem const_smul {R' : Type*} [Monoid R'] [DistribMulAction R' A]
    [SMulCommClass K R' A] [SMulCommClass KC R' A]
    (hf : Window P R l f) (c : R') : Window P R l (c • f) :=
  ⟨hf.toProfile.const_smul c, hf.within.mono (fun _ e => congrArg (c • ·) e |>.trans (smul_zero _)),
   fun x s => (hf.hol x s).linear (c • LinearMap.id)⟩

theorem linear [Arcs B] [Reps B T]
    [AddCommGroup B] [Module K B] [Prices B] [Cart B] [Module KC B]
    [AddCommGroup T] [Module ℝ T] [RepsCart B T]
    [IsScalarTower K KC A] [IsScalarTower K KC B]
    (hf : Window P R l f) (L : A →ₗ[KC] B) : Window P R l (fun X => L (f X)) :=
  ⟨hf.toProfile.linear L, hf.within.mono (fun _ e => (congrArg L e).trans (map_zero L)),
    fun x s => (hf.hol x s).linear (L.restrictScalars K)⟩

end Window

namespace Hard

section
variable {ι : Type} {E D : ι → Type}
         [∀ i, Arcs (E i)] [∀ i, Reps (E i) (D i)]
         [∀ i, Zero (E i)] [∀ i, SMul KC (E i)] {u : K4 → ∀ i, E i}

theorem apply (h : Hard p N l u) (i) : Hard p N l (fun X => u X i) :=
  ⟨h.toProfile.apply i, h.within.apply i, fun x s => (h.hol x s).apply i⟩

theorem pi [Finite ι] (h : ∀ i, Hard p N l (fun X => u X i)) : Hard p N l u :=
  ⟨.pi fun i => (h i).toProfile, .pi fun i => (h i).within,
    fun x s => hol_pi_iff.mpr fun i => (h i).hol x s⟩

end

variable [Arcs A] [Reps A S]

section
variable [Zero A] [SMul KC A]

theorem cong (h : Hard p N l f) (e : ∀ X, f X = g X) : Hard p N l g :=
  funext e ▸ h

variable {m n : Type} {u : K4 → Matrix m n A}

theorem entry (h : Hard p N l u) (i j) : Hard p N l (fun X => u X i j) :=
  (apply (u := fun X i j => u X i j) h i).apply j

theorem matrix [Finite m] [Finite n] (h : ∀ i j, Hard p N l (fun X => u X i j)) :
    Hard p N l u :=
  pi fun i => pi (h i)

end

variable [AddCommGroup A] [Module KC A]

theorem zero : Hard p N l (0 : K4 → A) :=
  ⟨.zero, .zero, fun _ _ => .const _⟩

variable [Module K A] [Prices A] [Cart A]
         [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem add (hf : Hard p N l f) (hg : Hard p N l g) : Hard p N l (f+g) :=
  ⟨hf.toProfile.add hg.toProfile, hf.within.add hg.within, fun x s =>
    (hf.hol x s).add (hg.hol x s)⟩

theorem neg (hf : Hard p N l f) : Hard p N l (-f) :=
  ⟨hf.toProfile.neg, hf.within.neg, fun x s => (hf.hol x s).neg⟩

theorem sub (hf : Hard p N l f) (hg : Hard p N l g) : Hard p N l (f-g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → K4 → A}
    (hf : ∀ i ∈ s, Hard p N l (f i)) : Hard p N l (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (Hard p N l) (fun _ _ => add) zero hf

theorem fun_sum {ι : Type*} {s : Finset ι} {f : K4 → ι → A}
    (hf : ∀ i ∈ s, Hard p N l (fun X => f X i)) :
    Hard p N l (fun X => ∑ i ∈ s, f X i) :=
  (sum (f := fun i X => f X i) hf).cong fun _ => Finset.sum_apply ..

theorem const_smul {R' : Type*} [Monoid R'] [DistribMulAction R' A]
    [SMulCommClass K R' A] [SMulCommClass KC R' A]
    (hf : Hard p N l f) (c : R') : Hard p N l (c • f) :=
  ⟨hf.toProfile.const_smul c, hf.within.mono (fun _ e => congrArg (c • ·) e |>.trans (smul_zero _)),
   fun x s => (hf.hol x s).linear (c • LinearMap.id)⟩

theorem linear [Arcs B] [Reps B T]
    [AddCommGroup B] [Module K B] [Prices B] [Cart B] [Module KC B]
    [AddCommGroup T] [Module ℝ T] [RepsCart B T]
    [IsScalarTower K KC A] [IsScalarTower K KC B]
    (hf : Hard p N l f) (L : A →ₗ[KC] B) : Hard p N l (fun X => L (f X)) :=
  ⟨hf.toProfile.linear L, hf.within.mono (fun _ e => (congrArg L e).trans (map_zero L)),
    fun x s => (hf.hol x s).linear (L.restrictScalars K)⟩

end Hard

theorem Label.Syn.q (e : l.Syn l') : l.q = l'.q := congrArg Prod.snd e.1

theorem Label.Syn.b (e : l.Syn l') : l.b = l'.b := congrArg Prod.fst e.1

theorem Label.Syn.pitch (e : l.Syn l') : l.pitch = l'.pitch := congrArg₂ (·/·) e.b e.q

private theorem pitch_neg (l : Label) : (-l).pitch = l.pitch := neg_div_neg_eq _ _

variable [Arcs A] [Reps A S]

namespace Hard

theorem syn [Zero A] [SMul KC A] (hf : Hard p N l f) (e : l.Syn l') :
    Hard p N l' f := by
  refine ⟨hf.toProfile.syn e, ?_, fun x s => ?_⟩
  · rw [← e.q, ← e.pitch]; exact hf.within
  · rw [← e.pitch]; exact hf.hol x s

theorem conjKC {f : K4 → KC} (hf : Hard p N l f) :
    Hard p N (-l) (fun X => conj (f X)) := by
  refine ⟨hf.toProfile.conjKC, ?_, fun x s => ?_⟩
  · rw [pitch_neg]
    exact hf.within.neg_q.mono fun _ e => (congrArg conj e).trans (map_zero _)
  · rw [pitch_neg]
    exact (hf.hol x s).linear (starLinearEquiv K).toLinearMap

theorem bar {f : MF} (hf : Hard p N l f) : Hard p N (-l) (bar f) :=
  matrix fun _ _ => (hf.entry ..).conjKC

theorem keepOff {f : MF} (hf : Hard p N l f) (a) : Hard p N l (keepOff a f) := by
  refine matrix fun i j => ?_
  by_cases e : i = a ∨ j = a
  · simp only [keepOff_apply, ite_eq_left e]
    exact zero
  · simp only [keepOff_apply, ite_eq_right e]
    exact hf.entry i j

end Hard

/-! ## Widths -/

namespace Window

section
variable [Zero A] [SMul KC A]

theorem syn (hf : Window P R l f) (e : l.Syn l') : Window P R l' f :=
  ⟨hf.toProfile.syn e, e.q ▸ hf.within, fun x s => e.q ▸ hf.hol x s⟩

theorem hol' (hf : Window P R l f) (x s : K) :
    Hol (onSlice f) (Roc.width P l.q x ×ˢ disc R s) :=
  hf.hol ..

theorem mono (hf : Window P R l f) {P' R'} (hp : P ≤ P') (hr : R ≤ R') :
    Window P' R' l f :=
  ⟨hf.toProfile, hf.within.widen hp, fun x s =>
    (hf.hol x s).mono (prod_mono (fun _ h => High.mono h hp) (disc_anti hr))⟩

theorem of_uniform (hl : Low (P-2*r) l.q) (hr : r ≤ R) (hf : UniformZ r f)
    (h : Flo l f) (hs : Within P l.q f) :
    Window P R l f :=
  ⟨⟨⟨_,hf⟩,hs.short hl.ne_zero,h⟩,hs,fun _ _ =>
    (hol_slice_of_disc (hf.hol _)).mono (prod_mono ((Roc.width_sub hl).trans
      (disc_anti (by linarith only))) (disc_anti hr))⟩

theorem hol_disc (hf : Window P R l f) (hq : Price (P-2*r) l.q) (x s : K) :
    Hol (onSlice f) (disc r x ×ˢ disc R s) :=
  (hf.hol' x s).mono (prod_mono
    ((disc_anti (by linarith only)).trans (Roc.sub_width hq)) Subset.rfl)

end

section
variable [ElemTheory] [AddCommGroup A] [Module K A] [Prices A] [Cart A]
         [Module KC A] [IsScalarTower K KC A]

private theorem uniform_aux (hf : Flo l f) (hl : Lifts f)
    (h : ∀ x s, Hol (onSlice f) (Roc.width P l.q x ×ˢ disc R s))
    (hr : R ≤ r) (hb : Price (-r) l.b) (hq : Price (-r) l.q)
    (hp : P ≤ r) :
    UniformZ r f :=
  ⟨hl, fun _ => hf.hol_disc
    ((h ..).mono (prod_mono ((disc_anti (by linarith only [hp])).trans (Roc.sub_width hq))
      (disc_anti hr))) hb hq⟩

theorem uniform (hf : Window P R l f) (hp : P ≤ r) (hr : R ≤ r)
    (hb : Price (-r) l.b) (hq : Price (-r) l.q) :
    UniformZ r f :=
  uniform_aux hf.flo hf.reg.lifts hf.hol' hr hb hq hp

theorem build (hq : l.q ≠ 0) (hl : Lifts f) (hf : Flo l f)
    (hw : Within P l.q f)
    (hh : ∀ x s, Hol (onSlice f) (Roc.width P l.q x ×ˢ disc R s)) :
    Window P R l f := by
  refine ⟨⟨?_, hw.short hq, hf⟩, hw, hh⟩
  obtain ⟨a,ha⟩ := ZoomCalc.exists_price l.b
  obtain ⟨b,hb⟩ := ZoomCalc.exists_price l.q
  exact ⟨max (max P R) (max (-a) (-b)), uniform_aux hf hl hh (by simp)
    (ha.mono (by rw [neg_le]; simp)) (hb.mono (by rw [neg_le]; simp)) (by simp)⟩

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem D [AddCommGroup S] [Module ℝ S] [RepsCart A S] [SMulCommClass K KC A]
    (hf : Window P R l f) (hq : l.q ≠ 0) (i) :
    Window P R l (Cal.D i f) := by
  refine ⟨hf.toProfile.D i, hf.within.D i, fun x s => ?_⟩
  change Hol _ (Roc.width P l.q x ×ˢ _)
  obtain ⟨_,e⟩ := exists_exact hq
  rw [Roc.width_eq e]
  apply hf.flo.hol_D
  rw [← Roc.width_eq e]
  exact hf.hol' ..

theorem jet4 {f : MF} (hf : Window P R l f) (hq : l.q ≠ 0) :
    Window P R l (jet4 f) :=
  pi (jet4_induction (Window P R l) hf.entry (fun h => h.D hq))

end
end Window

/-! ## Multipliers -/

namespace Window

variable [Ring A] [Module K A] [Prices A] [Cart A]
         [AddCommGroup S] [Module ℝ S] [RepsCart A S]

section
variable [Arcs B] [Reps B T]
         [AddCommGroup B] [Module K B] [Prices B] [Cart B] [MulAction KC B]
         [AddCommGroup T] [Module ℝ T] [RepsCart B T]
         [Module A B] [IsScalarTower K A B] [SMulCommClass K A B] [SMulCommClass KC A B]
         {g : K4 → B}

theorem still_smul (hg : Window P R l g)
    (hr : Reg f) (hf : Still f) (hh : ∀ x s, Hol (onSlice f) (Roc.width P l.q x ×ˢ disc R s)) :
    Window P R l (fun X => f X • g X) :=
  ⟨hg.toProfile.still_smul hf hr, hg.within.mono (fun _ e => by rw [e,smul_zero]),
   fun x s => (hh x s).smul' (hg.hol x s)⟩

theorem sleeve_smul (hg : Window P R l g)
    (hf : Sleeve r R f) (hq : Low (P-2*r) l.q) :
    Window P R l (fun X => f X • g X) :=
  hg.still_smul hf.reg hf.still fun x s =>
    (hf.hol x s).mono (prod_mono ((Roc.width_sub hq).trans
      (disc_anti (by linarith only))) Subset.rfl)

variable [SMul KC A] [IsScalarTower KC A B]

theorem flo_smul (hg : Window P R l g)
    (hr : Reg f) (hf : Flo l' f)
    (hh : ∀ x s, Hol (onSlice f) (Roc.width P l.q x ×ˢ disc R s))
    (hz : l'.q = 0) :
    Window P R (l'+l) (fun X => f X • g X) := by
  have e : (l'+l).q = l.q := show l'.q+l.q = _ by rw [hz,zero_add]
  refine ⟨hg.toProfile.flo_smul hf hr, ?_, fun x s => ?_⟩
  · rw [e]
    exact hg.within.mono (fun _ h => by rw [h,smul_zero])
  · rw [e]
    exact (hh x s).smul' (hg.hol x s)

theorem smul_sleeve (hf : Window P R l f)
    (hg : Sleeve r R g) (hq : Low (P-2*r) l.q) :
    Window P R l (fun X => f X • g X) :=
  ⟨hf.toProfile.smul_still hg.still hg.reg, hf.within.mono (fun _ e => by rw [e,zero_smul]),
    fun x s => (hf.hol x s).smul' ((hg.hol x s).mono (prod_mono
      ((Roc.width_sub hq).trans (disc_anti (by linarith only))) Subset.rfl))⟩

theorem smul (hf : Window P R l f) (hg : Window P R l' g)
    {a} (hq : Price a l.q) (hq' : Price a l'.q) (hs : Low a (l+l').q) :
    Window P R (l+l') (fun X => f X • g X) := by
  refine ⟨hf.toProfile.smul hg.toProfile, ?_, fun x s => ?_⟩
  · intro X h
    change Price (-P) ((l.q+l'.q) * _)
    beta_reduce at h
    rw [add_mul]
    refine (hf.within X ?_).add (hg.within X ?_)
    · rintro e
      exact h (by rw [e, zero_smul])
    · rintro e
      exact h (by rw [e, smul_zero])
  · exact ((hf.hol' x s).mono (prod_mono ((Roc.width_sub hs).trans (Roc.sub_width hq))
      Subset.rfl)).smul' ((hg.hol' x s).mono (prod_mono
        ((Roc.width_sub hs).trans (Roc.sub_width hq')) Subset.rfl))

end

variable [MulAction KC A] [IsScalarTower K A A] [SMulCommClass K A A]
         [SMulCommClass KC A A]

theorem sleeve_mul (hg : Window P R l g) (hf : Sleeve r R f) (hq : Low (P-2*r) l.q) :
    Window P R l (fun X => f X * g X) :=
  hg.sleeve_smul hf hq

variable [IsScalarTower KC A A]

theorem mul_sleeve (hf : Window P R l f) (hg : Sleeve r R g) (hq : Low (P-2*r) l.q) :
    Window P R l (fun X => f X * g X) :=
  hf.smul_sleeve hg hq

theorem mul (hf : Window P R l f) (hg : Window P R l' g)
    {a} (hq : Price a l.q) (hq' : Price a l'.q) (hs : Low a (l+l').q) :
    Window P R (l+l') (fun X => f X * g X) :=
  hf.smul hg hq hq' hs

end Window

/-! ## Reversal, dilation -/

theorem Roc.width_neg (q x : K) : Roc.width P (-q) x = Roc.width P q x := by
  simp only [width, neg_mul, high_neg_iff]

theorem Window.conjKC {f : K4 → KC} (hf : Window P R l f) :
    Window P R (-l) (fun X => conj (f X)) := by
  refine ⟨hf.toProfile.conjKC, ?_, fun x s => ?_⟩
  · exact hf.within.neg_q.mono fun _ e => (congrArg conj e).trans (map_zero _)
  · change Hol _ (Roc.width P (-l.q) _ ×ˢ _)
    rw [Roc.width_neg]
    exact (hf.hol' x s).linear (starLinearEquiv K).toLinearMap

theorem rev_sec4 (x s : K) :
    rev (section4 x s) = section4 x (-s) := by
  funext i
  fin_cases i <;> simp [rev,section4]

omit [Reps A S] in
theorem hol_slice_rev {u : Set K} {s} (hf : Hol (onSlice f) (u ×ˢ disc R (-s))) :
    Hol (onSlice (fun X => f (rev X))) (u ×ˢ disc R s) := by
  unfold onSlice
  simp only [rev_sec4]
  refine hf.comp (.pair (.fst .id) (.neg (.snd .id))) (fun _ h => ⟨h.1, ?_⟩)
  rw [mem_disc, neg_sub_neg]
  exact (mem_disc.mp h.2).sub_symm

theorem Window.pre_rev [Zero A] [SMul KC A] (hf : Window P R l f) :
    Window P R (-l) (fun X => f (rev X)) := by
  refine ⟨hf.toProfile.pre_rev, fun X => hf.within.neg_q (rev X), fun x s => ?_⟩
  change Hol _ (Roc.width P (-l.q) _ ×ˢ _)
  rw [Roc.width_neg]
  exact hol_slice_rev (hf.hol' ..)

theorem Sleeve.pre_rev (hf : Sleeve r R f) : Sleeve r R (fun X => f (rev X)) :=
  ⟨hf.still.pre_rev, hf.reg.pre_rev.lifts, fun _ _ => hol_slice_rev (hf.hol ..)⟩

theorem dil_sec4 (a x s : K) : dil a (section4 x s) = section4 (a*x) s := by
  funext i
  fin_cases i <;> simp [dil,dilWeight,section4]

omit [Reps A S] in
theorem hol_slice_dil {a : K} {u v s : Set K} (hf : Hol (onSlice f) (v ×ˢ s))
    (h : MapsTo (a * ·) u v) :
    Hol (onSlice (fun X => f (dil a X))) (u ×ˢ s) := by
  unfold onSlice
  simp only [dil_sec4]
  exact hf.comp (f := fun z : K × K => (a*z.1,z.2))
    (.pair (.mul (.const a) (.fst .id)) (.snd .id)) (fun _ hz => ⟨h hz.1, hz.2⟩)

theorem Window.pre_dil [Zero A] [SMul KC A] (hf : Window P R l f) {a} (ha : a ≠ 0) :
    Window P R (l.pen a) (fun X => f (dil a X)) := by
  have e (x) : (l.pen a).q * x^2 = l.q * (a*x)^2 := by
    change a^2 * _ * _ = _
    ring
  refine ⟨hf.toProfile.pre_dil ha, fun X h => ?_, fun x s => ?_⟩
  · rw [e]
    exact hf.within (dil a X) h
  · refine hol_slice_dil (hf.hol (a*x) s) (fun z hz => ?_)
    change High P (l.q * (a*z - a*x)^2)
    rw [← mul_sub, ← e]
    exact hz

theorem Sleeve.pre_dil (hf : Sleeve r R f) {a : K} {r'} (ha : Price (r-r') a) :
    Sleeve r' R (fun X => f (dil a X)) := by
  refine ⟨hf.still.pre_dil a, (hf.reg.pre_dil a).lifts, fun x s => ?_⟩
  refine hol_slice_dil (hf.hol (a*x) s) (fun z hz => ?_)
  change High r (a*z - a*x)
  rw [← mul_sub]
  simpa only [sub_add_cancel] using ha.mul_high (mem_disc.mp hz)

namespace Window
variable {f : MF}

theorem bar (hf : Window P R l f) : Window P R (-l) (bar f) :=
  matrix fun _ _ => (hf.entry ..).conjKC

theorem revF (hf : Window P R l f) : Window P R (-l) (revF f) :=
  matrix fun i j => (hf.pre_rev.entry i j).const_smul _

theorem penF (hf : Window P R l f) {a} (ha : a ≠ 0) :
    Window P R (l.pen a) (penF a f) :=
  matrix fun i j => ((hf.pre_dil ha).entry i j).const_smul _

theorem penDen (hf : Window P R l f) {a} (ha : a ≠ 0) :
    Window P R (l.pen a) (penDen a f) :=
  matrix fun i j => ((hf.pre_dil ha).entry i j).const_smul _

theorem keepOff (hf : Window P R l f) (a) : Window P R l (keepOff a f) := by
  refine matrix fun i j => ?_
  by_cases e : i = a ∨ j = a
  · simp only [keepOff_apply, ite_eq_left e]
    exact zero
  · simp only [keepOff_apply, ite_eq_right e]
    exact hf.entry i j

end Window

/-! ## Modulation -/

namespace Label

def carrier (l : Label) (X : K4) : KC :=
  KC.phase (l.b * X 0 + l.q * X 1 + l.ell * X 3)

theorem carrier_section (l : Label) (x s) :
    carrier l (section4 x s) = KC.phase (l.ell * s) := by
  simp [carrier,section4]

theorem flo_carrier (l : Label) : Flo l l.carrier := by
  intro X y u k _
  simp only [carrier,smul_eq_mul,ph, ← KC.phase_add, Pi.add_apply]
  change KC.phase (l.b*(X 0+y) + l.q*(X 1+u) + l.ell*(X 3+2*K.pi*k)) = _
  congr 1
  ring

variable [ElemTheory]

theorem reg_carrier (l : Label) : Reg l.carrier := by
  let L : K4 →ₗ[K] K := l.b • LinearMap.proj 0 + l.q • LinearMap.proj 1 +
    l.ell • LinearMap.proj 3
  exact Reg.phase.pre_linear L

theorem hol_slice_carrier (h : Price (-R) l.ell) (u : Set K) (s : K) :
    Hol (onSlice l.carrier) (u ×ˢ disc R s) := by
  unfold onSlice
  simp only [carrier_section]
  refine (hol_phase (l.ell*s)).comp (.mul (.const _) (.snd .id)) (fun _ hz => ?_)
  rw [mem_disc, ← mul_sub]
  exact (h.mul_high hz.2).mono (neg_add_cancel _).ge

end Label

theorem Window.carrier_smul [ElemTheory] [AddCommGroup A] [Module K A] [Prices A] [Cart A]
    [Module KC A] [IsScalarTower K KC A] [SMulCommClass K KC A]
    [AddCommGroup S] [Module ℝ S] [RepsCart A S]
    (hf : Window P R l f) (hq : l'.q = 0) (h : Price (-R) l'.ell) :
    Window P R (l'+l) (fun X => l'.carrier X • f X) :=
  hf.flo_smul l'.reg_carrier l'.flo_carrier
    (fun _ _ => Label.hol_slice_carrier h ..) hq

namespace Frame
variable (t : Frame)

theorem carrier_lab (ν) (X) :
    (t.lab ν).carrier X = KC.phase (ν.1 * t.t X + ν.2 * t.z X) := by
  simp only [Label.carrier, Label.b, Label.q, Label.ell, lab, Frame.t, z]
  congr 1
  ring

theorem modulate_carrier (δ f) :
    t.modulate δ f = fun X => (t.lab (δ,0)).carrier X • f X := by
  funext X
  simp only [modulate, carrier_lab, zero_mul, add_zero]

theorem lab_delta (δ) :
    t.lab (δ,0) = ((t.α*(t.ct*δ),0),t.τ*δ) := by
  simp only [lab,mul_zero,add_zero]

end Frame

theorem Window.modulate [ElemTheory] {f : MF} {t : Frame} {δ}
    (hf : Window P R l f) (h : Price (-R) (t.τ*δ)) :
    Window P R (t.lab (δ,0)+l) (t.modulate δ f) := by
  rw [t.modulate_carrier, t.lab_delta]
  exact hf.carrier_smul rfl h

/-! ## Closure -/

section
omit [Reps A S]
variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]

theorem band_hol_approx [Arcs B] {s} {f : B → A}
    (h : ∀ a : ℝ, ∃ g, Hol g s ∧ Price a (f-g)) : Hol f s := by
  intro x hx hs
  apply arc_of_approx
  intro _ _ a
  obtain ⟨_,hg,ha⟩ := h a
  exact ⟨_, hg hx hs, fun _ _ => ha _⟩

theorem Within.of_approx {q : K} (h : ∀ a : ℝ, ∃ g, Within P q g ∧ Price a (f-g)) :
    Within P q f := by
  intro X hn
  by_contra e
  apply hn
  refine eq_of_price fun a => ?_
  obtain ⟨g,hg,ha⟩ := h a
  rw [← hg.eq_zero e]
  exact ha _

theorem Flo.of_approx [Module KC A] [PriceSMul KC A]
    (h : ∀ a : ℝ, ∃ g, Flo l g ∧ Price a (f-g)) : Flo l f := by
  intro X y u k hk
  refine eq_of_price fun a => ?_
  obtain ⟨g,hg,ha⟩ := h a
  refine Price.sub_trans (ha _) ?_
  rw [hg _ _ _ _ hk, ← smul_sub, ← zero_add a]
  exact (Price.phase _).smul (ha X).sub_symm

variable {μ : MeasureZ B} {f : B → K4 → A}

theorem Within.integral {q : K} (hf : ∀ t ∈ μ.set, Within P q (f t)) :
    Within P q (fun X => ∫ᶻ t, f t X ∂μ) := by
  intro X hn
  by_contra e
  apply hn
  exact (integralZ_congr' (g := fun _ => 0) (fun t ht => (hf t ht).eq_zero e)).trans
    (integralZ_zero _)

theorem Flo.integral [Module KC A] [SMulCommClass K KC A]
    (hf : ∀ t ∈ μ.set, Flo l (f t)) :
    Flo l (fun X => ∫ᶻ t, f t X ∂μ) := by
  intro X y u k hk
  let L : A →ₗ[K] A := ph l y u k • LinearMap.id
  exact (integralZ_congr' (fun _ ht => hf _ ht _ _ _ _ hk)).trans
    (map_integralZ μ (fun t => f t X) L).symm

end

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
         [AddCommGroup S] [Module ℝ S] [RepsCart A S]

variable [Reps B T] {μ : MeasureZ B}

theorem band_lifts_integral [GenericTheory] [μ.Finite] {f : B → K4 → A}
    (hl : LiftsOn (Function.uncurry f) (μ.set ×ˢ univ)) :
    Lifts (fun X => ∫ᶻ t, f t X ∂μ) :=
  (hl.comp (.pair (.snd .id) (.fst .id)) (fun _ h => ⟨h.2,h.1⟩)).integralZ_finite

theorem band_hol_integral [IntegrationTheory] [μ.Finite] {f : B → K4 → A}
    (hl : LiftsOn (Function.uncurry f) (μ.set ×ˢ univ))
    {E : Type} [Arcs E] {v : E → K4} {s}
    (hf : ∀ t ∈ μ.set, Hol (fun x => f t (v x)) s) :
    Hol (fun x => ∫ᶻ t, f t (v x) ∂μ) s :=
  fun _ hx hs => arc_integralZ_finite (fun _ ht => hf _ ht hx hs)
    (fun _ _ => hl.comp (.pair .id (.const _)) (fun _ ht => ⟨ht, trivial⟩))

namespace Window
variable [ElemTheory] [Module KC A] [IsScalarTower K KC A]

theorem of_approx [PriceSMul KC A] (hq : l.q ≠ 0)
    (h : ∀ a : ℝ, ∃ g, Window P R l g ∧ Price a (f-g)) :
    Window P R l f := by
  apply build hq
  · refine LiftsOn.limit fun a => ?_
    obtain ⟨_,hg,ha⟩ := h a
    exact ⟨_,hg.reg.lifts, fun _ _ => (ha _).sub_symm⟩
  · exact .of_approx (fun a => let ⟨_,hg,ha⟩ := h a; ⟨_,hg.flo,ha⟩)
  · exact .of_approx (fun a => let ⟨_,hg,ha⟩ := h a; ⟨_,hg.within,ha⟩)
  · intro x s
    refine band_hol_approx fun a => ?_
    obtain ⟨_,hg,ha⟩ := h a
    exact ⟨_,hg.hol' x s, fun _ => ha _⟩

theorem integral [GenericTheory] [IntegrationTheory] [μ.Finite] {f : B → K4 → A}
    (hq : l.q ≠ 0)
    (hl : LiftsOn (Function.uncurry f) (μ.set ×ˢ univ))
    (hf : ∀ t ∈ μ.set, Window P R l (f t)) :
    Window P R l (fun X => ∫ᶻ t, f t X ∂μ) :=
  build hq (band_lifts_integral hl) (.integral fun _ h => (hf _ h).flo)
    (.integral fun _ h => (hf _ h).within)
    (fun x s => band_hol_integral hl fun _ h => (hf _ h).hol' x s)

end Window

theorem Window.boxed [ElemTheory] {w a : ℝ}
    (hp : P ≤ w) (hr : R ≤ w)
    (hb : Price (-w) l.b) (hq : Price (-w) l.q) (hl : Low a l.q) :
    Rest.Boxed ((-P-a)/2) w (Window P R l) :=
  ⟨.zero,fun h X e => Roc.price_of_energy hl (h.within X e),
    fun h => h.uniform hp hr hb hq⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
