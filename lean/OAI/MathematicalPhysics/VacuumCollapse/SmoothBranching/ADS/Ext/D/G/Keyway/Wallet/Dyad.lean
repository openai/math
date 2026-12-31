module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Lustre
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Wallet.Pose

/-!
# Woven polarization coefficients
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Wallet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Head Geo DSL Lyre Grade Grade.Therapy
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] [Camera] [Flute] [E.Size]

variable {i : Issue} {o : Clinic i} {t : Order o}

variable (w : Wallet t)

variable [Pen.Press] {ζ : Slip}

abbrev perch := w.y.skin.perch t.h
abbrev upper := w.perch.upper
abbrev lower := w.perch.lower
abbrev frame := w.perch.frame
abbrev tiny := w.perch.tiny
abbrev quarter := w.perch.quarter
abbrev volume := w.perch.volume
abbrev amplitude (a : Coord K) : K := clipInv w.tiny (w.quarter a)

namespace Fabric

omit [Pen.Press]
variable {w} {D : Coord K → Prop}
variable {X R : Type} [Arcs X] [Reps X R] {f : Site → X}

theorem restrict (h : w.Fabric D f) {D' : Coord K → Prop} (m : ∀ a, D' a → D a) :
    w.Fabric D' f where
  lift := h.lift.mono fun _ => m _
  calm a := h.calm ⟨a.trail,fun _ x => m _ (a.all x)⟩
  deck d p x y := h.deck d p (m _ x) (m _ y)

theorem image {Y S : Type} [Arcs Y] [Reps Y S]
    (h : w.Fabric D f) {g : X → Y} (l : LiftsOn g (f '' chairs D))
    (a : Hol g (f '' chairs D)) : w.Fabric D (fun x => g (f x)) :=
  h.mapOn (U := f '' chairs D) (fun _ hx => ⟨_,hx,rfl⟩) l a

variable {a b : Site → K} {ι : Type}

theorem ofK (h : w.Fabric D a) : w.Fabric D (fun x => (a x : KC)) :=
  h.map (g := fun x => (x : KC)) (.ofK .id) (fun _ v _ => v.ofK)

theorem negK (h : w.Fabric D a) : w.Fabric D (fun x => -a x) :=
  h.map (g := fun x => -x) (.neg .id) (.neg .id)

theorem addK (h : w.Fabric D a) (k : w.Fabric D b) : w.Fabric D (fun x => a x + b x) :=
  (h.pair k).map (g := fun x => x.1 + x.2) (.add (.fst .id) (.snd .id)) (.add (.fst .id) (.snd .id))

theorem mulK (h : w.Fabric D a) (k : w.Fabric D b) : w.Fabric D (fun x => a x * b x) :=
  (h.pair k).map (g := fun x => x.1 * x.2) (.mul (.fst .id) (.snd .id)) (.mul (.fst .id) (.snd .id))

theorem sumK {g : ι → Site → K} {s : Finset ι}
    (h : ∀ i ∈ s, w.Fabric D (g i)) : w.Fabric D (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (w := w) (D := D) (0 : K))
  | @insert i s e ih =>
    simp only [Finset.sum_insert e]
    exact (h i (Finset.mem_insert_self ..)).addK
      (ih fun j m => h j (Finset.mem_insert_of_mem m))

theorem prodK {g : ι → Site → K} {s : Finset ι}
    (h : ∀ i ∈ s, w.Fabric D (g i)) : w.Fabric D (fun x => ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (const (w := w) (D := D) (1 : K))
  | @insert i s e ih =>
    simp only [Finset.prod_insert e]
    exact (h i (Finset.mem_insert_self ..)).mulK
      (ih fun j m => h j (Finset.mem_insert_of_mem m))

variable [Fintype ι] {g : Site → Matrix ι ι K}

theorem mat_mulK {g' : Site → Matrix ι ι K} (h : w.Fabric D g) (k : w.Fabric D g') :
    w.Fabric D (fun x => g x * g' x) :=
  matrix fun i j => sumK (s := Finset.univ) fun l _ => (h.entry i l).mulK (k.entry l j)

theorem detK [DecidableEq ι] (h : w.Fabric D g) : w.Fabric D (fun x => (g x).det) := by
  simp only [Matrix.det_apply']
  exact sumK fun _ _ => mulK (const _) (prodK fun _ _ => h.entry _ _)

theorem inverse [ArcTheory] {p} (h : w.Fabric D a)
    (price : ∀ x ∈ chairs D, ExactPrice p (a x)) : w.Fabric D (fun x => (a x)⁻¹) :=
  h.image (g := (·⁻¹))
    (.inv .id (by rintro _ ⟨_,m,rfl⟩; exact (price _ m).low.ne_zero))
    (.inv .id (Set.forall_mem_image.mpr price))

theorem adjugate [DecidableEq ι] (h : w.Fabric D g) :
    w.Fabric D (fun x => (g x).adjugate) := by
  refine matrix fun i j => ?_
  simp only [Matrix.adjugate_apply]
  refine detK (matrix fun k l => ?_)
  by_cases e : k = j
  · simp only [Matrix.updateRow_apply, ite_eq_left e]; exact const _
  · simp only [Matrix.updateRow_apply, ite_eq_right e]; exact h.entry k l

theorem inv [DecidableEq ι] [ArcTheory] {p} (h : w.Fabric D g)
    (price : ∀ x ∈ chairs D, ExactPrice p (g x).det) :
    w.Fabric D (fun x => (g x)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact matrix fun i j => (h.detK.inverse price).mulK (h.adjugate.entry i j)

theorem sqrt [ElemTheory] {p} (h : w.Fabric D a)
    (price : ∀ x ∈ chairs D, ExactPrice p (a x)) :
    w.Fabric D (fun x => K.sqrt (a x)) := by
  have t := Set.forall_mem_image.mpr (show ∀ x ∈ chairs D, (ExactPrice p) (a x) from price)
  refine h.image (g := K.sqrt) (.sqrt .id) ?_
  intro y v d
  have n := t _ (d zero_mem_delta)
  exact v.sqrt n.low fun _ m => (t _ (d m)).price.sub n.price

end Fabric

namespace Cert

variable {w} (r : w.Cert ζ)

include r

section

variable [Travel]

theorem frame : w.Fabric w.Pane (fun x => w.frame (seat x)) where
  deck _ p hx _ := p.pol hx
  calm k := by
    change Arc (w.wing.pol 0 ∘ _)
    rw [← r.wing]
    exact (r.traction.route.view k.trail).pol
  lift := by
    obtain ⟨_,_,_,q,_⟩ := r.lucid.clear
    exact q.pol.lifts.comp (.pair (.const 0) (.pair (.const 0) (seat_lifts.restrict _)))
      (fun _ _ => trivial)

theorem upper : w.Fabric w.Pane (fun x => w.upper (seat x)) :=
  r.frame.mat_mulK (g' := fun x => (w.frame (seat x))ᵀ)
    (Fabric.matrix fun i j => r.frame.entry j i)

end

variable [CameraLaw] [Heads] [ArcTheory] [ElemTheory] {a : Coord K}

theorem lustre (ha : w.Pane a) : Lustre (w.lower a) (w.upper a) (w.frame a) := by
  have l := (r.shot 0 a.1).bright.lustre (r.mem_axis ha 0)
  let k := (r.shot 0 a.1).a (Solo.axis a.2)
  change Lustre (w.lower k) (w.upper k) (w.frame k) at l
  rwa [show k = a from r.a_axis ..] at l

theorem lower_eq (ha : w.Pane a) : w.lower a = (w.upper a)⁻¹ :=
  (Matrix.inv_eq_left_inv (r.lustre ha).inv).symm

theorem lower_price (ha : w.Pane a) : ExactPrice 0 (w.lower a).det := by
  rw [r.lower_eq ha, Matrix.det_nonsing_inv]
  simpa using (r.lustre ha).det.inv

theorem lower_nonneg (ha : w.Pane a) : 0 ≤ (w.lower a).det := by
  rw [r.lower_eq ha, Matrix.det_nonsing_inv]
  rw [Ring.inverse_eq_inv]
  apply inv_nonneg_of_nonneg
  rw [← (r.lustre ha).pol, Matrix.det_mul, Matrix.det_transpose]
  exact mul_self_nonneg _

theorem small (ha : w.Pane a) : ExactPrice 0 (K.sqrt (w.lower a).det) := by
  simpa only [zero_div] using (r.lower_price ha).sqrt (r.lower_nonneg ha)

theorem quarter_price (ha : w.Pane a) : ExactPrice 0 (w.quarter a) :=
  (zero_div (2:ℝ)) ▸ ((r.small ha).sqrt (K.sqrt_nonneg _))

theorem volume_price (ha : w.Pane a) : ExactPrice 0 (w.volume a) := by
  have h := (r.quarter_price ha).pow 2
  rw [mul_zero] at h
  exact h

theorem vol_sq (ha : w.Pane a) : w.volume a ^ 2 = (w.lower a).det := by
  change ((K.sqrt (K.sqrt _) ^ 2)^2) = _
  rw [K.sq_sqrt (K.sqrt_nonneg _), K.sq_sqrt (r.lower_nonneg ha)]

theorem amp_eq (ha : w.Pane a) : w.amplitude a = (w.quarter a)⁻¹ := by
  have p : Price (i.y.f * 100) w.tiny := .mon _
  exact clipInv_of_le ((p.high (mul_pos r.credible.ready.f_pos (by norm_num))).abs_lt
    (r.quarter_price ha).low).le

theorem amp_price (ha : w.Pane a) : ExactPrice 0 (w.amplitude a) := by
  rw [r.amp_eq ha]
  simpa using (r.quarter_price ha).inv

variable [Travel]

theorem lower : w.Fabric w.Pane (fun x => w.lower (seat x)) :=
  (r.upper.inv (fun _ hx => (r.lustre hx).det)).congr (fun _ hx => (r.lower_eq hx).symm)

theorem quarter : w.Fabric w.Pane (fun x => w.quarter (seat x)) :=
  (r.lower.detK.sqrt (fun _ hx => r.lower_price hx)).sqrt (fun _ hx => r.small hx)

theorem vol : w.Fabric w.Pane (fun x => w.volume (seat x)) := by
  change w.Fabric w.Pane (fun x => w.quarter (seat x) ^ 2)
  simp only [sq]
  exact r.quarter.mulK r.quarter

theorem amp : w.Fabric w.Pane (fun x => w.amplitude (seat x)) :=
  (r.quarter.inverse (fun _ hx => r.quarter_price hx)).congr (fun _ hx => (r.amp_eq hx).symm)

/-! ### The two kinds of polarization coefficients -/

open Gen

variable {d : V2 K}

omit [CameraLaw] [Heads] [ArcTheory] [ElemTheory] in
theorem stretch : w.Fabric w.Pane (fun x => stretch (w.upper (seat x)) d) := by
  unfold Gen.stretch Matrix.mulVec dotProduct
  exact Fabric.sumK fun _ _ => (Fabric.const _).mulK (Fabric.sumK fun _ _ =>
    (r.upper.entry _ _).mulK (Fabric.const _))

variable (p : Price 0 d) (e : Low 0 (d 0))
include p e

theorem inv_stretch : w.Fabric w.Pane (fun x => (Gen.stretch (w.upper (seat x)) d)⁻¹) :=
  r.stretch.inverse (fun _ hx => (r.lustre hx).stretch p e)

theorem turn : w.Fabric w.Pane (fun x => turn (w.upper (seat x)) (w.frame (seat x)) d) := by
  have t (i) : w.Fabric w.Pane (fun x => ((w.frame (seat x))ᵀ *ᵥ d) i) := by
    unfold Matrix.mulVec dotProduct
    exact Fabric.sumK fun j _ => (r.frame.entry j i).mulK (Fabric.const _)
  have m : w.Fabric w.Pane (fun x => rot (w.frame (seat x)) d) := by
    refine Fabric.matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact t 0
    · exact (t 1).negK
    · exact t 1
    · exact t 0
  exact Fabric.matrix fun i j => (r.inv_stretch p e).mulK ((m.mat_mulK m).entry i j)

open Dict
variable {σ : Type} [Fintype σ]

theorem spin (k : Word σ) :
    w.Fabric w.Pane (fun x => Synth.spin (w.upper (seat x)) (w.frame (seat x)) d k) :=
  Fabric.prodK (s := Finset.univ) fun j _ => (r.turn p e).entry (k j) 0

theorem physical (u g) (k : Word σ) :
    w.Fabric w.Pane (fun x => Synth.physical u g (w.upper (seat x)) (w.frame (seat x)) d k) := by
  unfold Synth.physical
  exact ((Fabric.const _).mulK (r.inv_stretch p e)).mulK (r.spin p e k)

theorem optical [DecidableEq σ] (I u g h) (k : Word σ) :
    w.Fabric w.Pane (fun x => Synth.optical I u g h (w.upper (seat x)) (w.frame (seat x)) d k) := by
  unfold Synth.optical
  exact ((Fabric.const _).mulK r.stretch).mulK (r.spin p e k)

end Cert

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Wallet
