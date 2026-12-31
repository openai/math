module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Stream
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Seat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Profiles of individual beams

Reflecting proof, ADS hcell. The slit derived from two transverse
profiles gives different observables depending on the scalar
weight and width. We record estimates on those basic expressions and
their differences. Then, under `Paint and response identities`,
we realize the principal expressions as sums of these, justifying
in particular the meridional integrals and derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow KArith

section
open ZoomCalc Ultra

variable [Zoom]

abbrev Wire := K → K

def pluck (a : Wire) (f : Sheet) (y φ : K) := a φ * f y φ

def ray (m w : Wire) (u v : Pattern KC) : Sheet :=
  pluck m (wind w (duet u v))

/-- Density of one orbital on the diagonal. -/
def flash (m w : Wire) (u v : Pattern KC) : Sheet :=
  ray (m*w) w u v

def spinPlane (u : Pattern KC) : Pattern KC := fun φ => KC.I • u φ
def upPlane (v : Pattern KC) : Pattern KC := fun φ => up (v φ)

/-- Rise current, in the two-state version. -/
def streak (m w : Wire) (u v : Pattern KC) : Sheet :=
  ray m w (spinPlane u) (upPlane v)

def stretch (f : Sheet) (y φ : K) := f y φ + y * mer f y φ

def glint (m w : Wire) (u : Pattern KC) (dm r : Wire) : Sheet :=
  flash dm w u u + pluck r (stretch (flash m w u u))

def gleamQ (m w : Wire) (u v : Pattern KC) : Sheet :=
  flash m w u v - pluck (collect (duet u v)) (flash m w u u)

/-- Density variation. `r` here is the fractional variation of width parameter `w`,
which here measures inverse thickness. `v` is projected off `u` in the expression. -/
def shimmer (m w : Wire) (u : Pattern KC) (dm r : Wire) (v : Pattern KC) : Sheet :=
  glint m w u dm r + (2:K) • gleamQ m w u v

structure WireOK (p : ℝ) (b : Budget) (n : ℕ) (M : K) (m : Wire) : Prop where
  ribbon : Ribbon p m
  fret : Fret b n M m

variable {p : ℝ} {b : Budget} {n : ℕ} {M N : K}
  {m w : Wire}

theorem WireOK.mono (h : WireOK p b n M m) (a : M ≲ₖ[b] N) : WireOK p b n N m :=
  ⟨h.ribbon, h.fret.mono a⟩

theorem WireOK.const {c} (a : c ≲ₖ[b] M) : WireOK p b n M (fun _ => c) :=
  ⟨.const _, .const a⟩

theorem Spool.ok (h : Spool p b n w) : WireOK p b n 1 w := ⟨h.ribbon, h.fret⟩

variable [IntegrationTheory] [GenericTheory]

theorem WireOK.sub (h : WireOK p b n M m) (k : WireOK p b n M w) :
    WireOK p b n M (m-w) :=
  ⟨h.ribbon.sub k.ribbon, h.fret.sub k.fret⟩

variable [Wispy b]

theorem WireOK.mul (h : WireOK p b n M m) (k : WireOK p b n N w) :
    WireOK p b n (M*N) (m*w) :=
  ⟨h.ribbon.mul k.ribbon, h.fret.mul k.fret⟩

namespace Spool

theorem change (h : Spool p b n w)
    (l : Lifts m) (v : ∀ x, m x ≲ₖ[b] 1)
    (s : ∀ x y, m y - m x ≲ₖ[b] w y - w x)
    (g : K → K) (lg : Lifts g) (vg : ∀ x, g x ≲ₖ[b] 1)
    (e : ∀ x y, (m y - m x) - g x*(w y - w x) ≲ₖ[b] (w y - w x)^2) :
    Fret b n 1 m := by
  refine ⟨l, v, fun i t x => (s ..).trans (h.fret.step i t x), ?_⟩
  intro i t
  have r := (h.fret.cost i t).mul lg vg
  rw [one_mul] at r
  refine (r.add (Toll.ofVal ((hop_lift l t).sub r.lifts) ?_)).eq
    (fun _ => (add_sub_cancel ..).symm)
  intro x
  rw [one_mul]
  have a := h.step (by omega) x (-t)
  rw [← sub_eq_add_neg] at a
  refine Air.asK (((e ..).trans ((h.step (by omega) x t).pow 2)).add
    ((e ..).trans ((a.trans (.neg .rfl)).pow 2))) ?_
  unfold hop
  karith

omit [Wispy b] in
theorem plus (h : Spool p b n w) (k : Spool p b n m) :
    Spool p b n (w+m) :=
  ⟨h.ribbon.add k.ribbon, fun x => add_pos (h.pos x) (k.pos x),
    fun x => (h.lower x).trans (.of_le (h.pos x).le (le_add_of_nonneg_right (k.pos x).le)),
    h.fret.add k.fret⟩

omit [IntegrationTheory] [GenericTheory] in
theorem exact' (h : Spool p b n w) (x) : ExactPrice 0 (w x) := by
  kgrow [h.lower x, h.val x, wisp_le b]

theorem inverse [ArcTheory] (h : Spool p b n w) :
    Spool p b n (fun x => (w x)⁻¹) := by
  have val x : (w x)⁻¹ ≲ₖ[b] 1 := by kgrow [h.lower x]
  have l := h.ribbon.lifts.inv (fun x _ => (h.pos x).ne')
  refine ⟨⟨fun x _ t => congrArg Inv.inv (h.ribbon.periodic _ t), l, ?_⟩,
    fun x => inv_pos.mpr (h.pos x),
    fun x => by kgrow [h.lower x, h.val x], ?_⟩
  · intro x g a s
    exact (h.ribbon.hol x a s).inv (fun _ _ => (h.exact' _).price) (h.exact' _).low
  · refine h.change l val ?_ (fun x => -((w x)⁻¹^2)) (l.pow 2).neg
      (fun x => by kgrow [val x]) ?_
    · intro x y
      rw [inv_sub_inv (h.pos y).ne' (h.pos x).ne', ← neg_sub (w y)]
      kgrow [h.lower x, h.lower y]
    · intro x y
      have e : (w y)⁻¹ - (w x)⁻¹ - -((w x)⁻¹^2)*(w y-w x) =
          ((w x)⁻¹^2)*(w y)⁻¹*(w y-w x)^2 := by
        field_simp [(h.pos x).ne', (h.pos y).ne']
        karith
      rw [e]
      kgrow [val x, val y]

theorem root [ElemTheory] (h : Spool p b n w) :
    Spool p b n (fun x => K.sqrt (w x)) := by
  let f x := K.sqrt (w x)
  have pos x : 0 < f x := K.sqrt_pos.mpr (h.pos x)
  have hi x : f x ≲ₖ[b] 1 := by unfold f; kgrow [h.val x]
  have lo x : 1 ≲ₖ[b] f x := by unfold f; kgrow [h.lower x, h.pos x]
  have l : Lifts f := h.ribbon.lifts.sqrt
  refine ⟨⟨fun x _ t => congrArg _ (h.ribbon.periodic _ t), l, ?_⟩, pos, lo, ?_⟩
  · intro x g a s
    exact (h.ribbon.hol x a s).sqrt (h.exact' _).low
      (fun _ _ => (h.exact' _).price.sub (h.exact' _).price)
  have a x : w x = (f x)^2 := (K.sq_sqrt (h.pos x).le).symm
  have d x y : f y - f x ≲ₖ[b] w y - w x := by
    have v : 1 ≲ₖ[b] f y + f x :=
      (lo y).trans (.of_le (pos _).le (le_add_of_nonneg_right (pos x).le))
    rw [a x, a y, sq_sub_sq]
    kgrow [v]
  refine h.change l hi d (fun x => (2*f x)⁻¹)
    (((LiftsOn.const _).mul l).inv (fun x _ => mul_ne_zero two_ne_zero (pos x).ne'))
    (fun x => by kgrow [lo x]) ?_
  intro x y
  have t := inv_mul_cancel₀ (mul_ne_zero two_ne_zero (pos x).ne')
  have e : f y - f x - (2*f x)⁻¹ * (w y - w x)
      = -(2*f x)⁻¹ * (f y - f x)^2 := by
    rw [a y, a x]
    karith [t * (f y - f x)]
  rw [e]
  kgrow [d x y, lo x]

theorem root_sub [ArcTheory] [ElemTheory] (h : Spool p b n w) (k : Spool p b n m)
    (t : Fret b n M (w-m)) :
    Fret b n M (fun φ => K.sqrt (w φ) - K.sqrt (m φ)) := by
  have a := h.root.plus k.root
  have s := a.inverse.fret.mul t
  rw [one_mul] at s
  refine s.eq fun φ => ?_
  apply Eq.symm
  apply (inv_mul_eq_iff_eq_mul₀ (a.pos φ).ne').mpr
  simp only [Pi.sub_apply, Pi.add_apply, ← sq_sub_sq, K.sq_sqrt (h.pos _).le, K.sq_sqrt (k.pos _).le]

end Spool

variable [ArcTheory] [TransferTheory] [FilterTheory]
  {f g : Sheet} {u v : Pattern KC} {k : ℕ}

theorem Pour.pluck' (h : Pour p b n k M f) (l : WireOK p b n N m) :
    Pour p b n k (N*M) (pluck m f) :=
  h.mul l.ribbon l.fret

theorem Pour.pluck1 (h : Pour p b n k M f) (l : WireOK p b n 1 m) :
    Pour p b n k M (pluck m f) := (h.pluck' l).mono (by rw [one_mul])

theorem Pour.pluck2 (h : Pour p b n k 1 f) (l : WireOK p b n N m) :
    Pour p b n k N (pluck m f) := (h.pluck' l).mono (by rw [mul_one])

theorem Run.stretch' (h : Run p b n M f) : Run p b n M (stretch f) :=
  h.add h.mer'.y_mul

variable [RibbonTheory]

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem Pour.wire (h : Pour p b n k M f) : WireOK p b n M (collect f) :=
  ⟨h.warp.collect', h.collect'⟩

theorem slit_ok (h : Brook p b n 1 u) (l : Brook p b n M v) (pos : 0 ≤ p) :
    Run p b n M (duet u v) :=
  (h.sound l pos).mono (by rw [one_mul])

theorem ray_run (h : WireOK p b n M m) (s : Spool p b n w)
    (a : Brook p b n 1 u) (c : Brook p b n N v) (pos : 0 ≤ p) (l : 1 ≤ n) :
    Run p b n (M*N) (ray m w u v) :=
  (Run.spin (slit_ok a c pos) s l pos).pluck' h

theorem flash_run (h : WireOK p b n M m) (s : Spool p b n w)
    (a : Brook p b n 1 u) (c : Brook p b n N v) (pos : 0 ≤ p) (l : 1 ≤ n) :
    Run p b n (M*N) (flash m w u v) :=
  (ray_run (h.mul s.ok) s a c pos l).mono (by rw [mul_one])

theorem flash_one (h : WireOK p b n 1 m) (s : Spool p b n w)
    (a : Brook p b n 1 u) (c : Brook p b n N v) (pos : 0 ≤ p) (l : 1 ≤ n) :
    Run p b n N (flash m w u v) :=
  (flash_run h s a c pos l).mono (by rw [one_mul])

theorem streak_one (h : WireOK p b n 1 m) (s : Spool p b n w)
    (a : Brook p b n 1 u) (c : Brook p b n 1 v) (pos : 0 ≤ p) (l : 1 ≤ n) :
    Run p b n 1 (streak m w u v) :=
  (ray_run h s a.turn c.climb pos l).mono (by rw [one_mul])

variable {dm r : Wire}

theorem glint_run (h : WireOK p b n 1 m) (s : Spool p b n w)
    (a : Brook p b n 1 u) (d : WireOK p b n M dm) (e : WireOK p b n M r)
    (pos : 0 ≤ p) (l : 1 ≤ n) :
    Run p b n M (glint m w u dm r) :=
  ((flash_run d s a a pos l).mono (by rw [mul_one])).add
    ((Run.stretch' (flash_one h s a a pos l)).pluck2 e)

theorem gleam_pour (h : WireOK p b n 1 m) (s : Spool p b n w)
    (a : Brook p b n 1 u)
    (c : Pour p b n k M (duet u v))
    (wound : Pour p b n k M (wind w (duet u v)))
    (pos : 0 ≤ p) (l : 1 ≤ n) :
    Pour p b n k M (gleamQ m w u v) :=
  (wound.pluck1 ((h.mul s.ok).mono (by rw [one_mul]))).sub
    ((flash_one h s a a pos l).pluck2 c.wire)

omit [RibbonTheory] in
theorem Pour.twice (h : Pour p b n k M f) : Pour p b n k M ((2:K) • f) :=
  (h.scale 2).mono (by kgrow [])

theorem shimmer_run (h : WireOK p b n 1 m) (s : Spool p b n w)
    (a : Brook p b n 1 u)
    (d : WireOK p b n M dm) (e : WireOK p b n M r) (c : Brook p b n M v)
    (pos : 0 ≤ p) (l : 1 ≤ n) :
    Run p b n M (shimmer m w u dm r v) :=
  (glint_run h s a d e pos l).add (gleam_pour h s a (slit_ok a c pos)
    (Run.spin (slit_ok a c pos) s l pos) pos l).twice

theorem shimmer_low [Pack.KIPTheory] [SobTheory] {q} (qp : 0 ≤ q) (qr : q ≤ p)
    (h : WireOK p thin 1 1 m) (s : Spool p thin 1 w)
    (a : Brook p thin 1 1 u) (aw : Wet p 0 1 4 u)
    (d : WireOK p thin 1 1 dm) (e : WireOK p thin 1 1 r)
    (c : Wet p q 0 4 v) (cl : Wet p q 1 3 v) :
    Pour p thin 1 2 1 (shimmer m w u dm r v) := by
  have al : Wet p 0 0 4 u := ⟨aw.web, aw.val, fun i => by omega⟩
  have pos := qp.trans qr
  have j := (aw.cut (by decide : 2+1 ≤ 4)).sound cl qp qr le_rfl
  have j' := al.sound (k := 3) c qp qr (by decide)
  exact (glint_run h s a d e pos le_rfl).add (gleam_pour h s a j
    (j.wind' j' (fun i => by omega) s le_rfl pos) pos le_rfl).twice

end

/-! ### Comparing profiles -/

section
open ZoomCalc Ultra

variable [Zoom]

structure TwinW (p : ℝ) (b : Budget) (n : ℕ) (ε : K) (a a' : Wire) : Prop where
  left : WireOK p b n 1 a
  right : WireOK p b n 1 a'
  diff : Fret b n ε (a-a')

structure TwinS (p : ℝ) (b : Budget) (n : ℕ) (ε : K) (w w' : Wire) : Prop where
  left : Spool p b n w
  right : Spool p b n w'
  diff : Fret b n ε (w-w')

structure TwinB (p : ℝ) (b : Budget) (n : ℕ) (ε : K) (u u' : Pattern KC) : Prop where
  left : Brook p b n 1 u
  right : Brook p b n 1 u'
  diff : Brook p b n ε (u-u')

structure Twin (p : ℝ) (b : Budget) (n : ℕ) (ε : K) (f g : Sheet) : Prop where
  left : Run p b n 1 f
  right : Run p b n 1 g
  diff : Run p b n ε (f - g)

variable {p : ℝ} {b : Budget} {n : ℕ} {ε : K}
  {m m' w w' : Wire} {u u' v v' : Pattern KC} {f f' g g' : Sheet}

theorem TwinS.wire (h : TwinS p b n ε w w') : TwinW p b n ε w w' :=
  ⟨h.left.ok, h.right.ok, h.diff⟩

variable [IntegrationTheory] [GenericTheory] [Wispy b]

theorem TwinW.mul (h : TwinW p b n ε m m') (k : TwinW p b n ε w w') :
    TwinW p b n ε (m*w) (m'*w') :=
  ⟨(h.left.mul k.left).mono (by rw [one_mul]), (h.right.mul k.right).mono (by rw [one_mul]),
    (((h.diff.mul k.left.fret).mono (by rw [mul_one])).add
      ((h.right.fret.mul k.diff).mono (by rw [one_mul]))).eq
        (fun φ => by simp only [Pi.sub_apply, Pi.mul_apply]; karith)⟩

variable [ArcTheory]

theorem TwinS.root [ElemTheory] (h : TwinS p b n ε w w') :
    TwinS p b n ε (fun φ => K.sqrt (w φ)) (fun φ => K.sqrt (w' φ)) :=
  ⟨h.left.root, h.right.root, h.left.root_sub h.right h.diff⟩

omit [Wispy b] in
theorem TwinB.spin (h : TwinB p b n ε u u') :
    TwinB p b n ε (spinPlane u) (spinPlane u') :=
  ⟨h.left.turn, h.right.turn, by simpa [smul_sub] using! h.diff.turn⟩

omit [IntegrationTheory] [GenericTheory] [Wispy b] in
theorem TwinB.climb [RibbonTheory] (h : TwinB p b n ε u u') :
    TwinB p b n ε (upPlane u) (upPlane u') :=
  ⟨h.left.climb, h.right.climb,
    (show (fun φ => up ((u-u') φ)) = upPlane u - upPlane u' from
        funext fun φ => funext (up_minus (h.left.web.band φ) (h.right.web.band φ) 1)) ▸ h.diff.climb⟩

variable [TransferTheory] [FilterTheory]

omit [Wispy b] in
theorem Twin.sub (h : Twin p b n ε f f') (k : Twin p b n ε g g') :
    Twin p b n ε (f-g) (f'-g') :=
  ⟨h.left.sub k.left, h.right.sub k.right, by rw [sub_sub_sub_comm]; exact h.diff.sub k.diff⟩

theorem Twin.pluck' (h : Twin p b n ε f f') (k : TwinW p b n ε m m') :
    Twin p b n ε (pluck m f) (pluck m' f') :=
  ⟨h.left.pluck1 k.left, h.right.pluck1 k.right,
    ((h.diff.pluck1 k.left).add (h.right.pluck2
      ⟨k.left.ribbon.sub k.right.ribbon, k.diff⟩)).eq (fun y φ => by
        simp only [Pi.sub_apply, pluck]; karith)⟩

theorem Twin.wind' (h : Twin p b n ε f f') (k : TwinS p b n ε w w')
    (a : 0 ≤ p) (l : 1 ≤ n) :
    Twin p b n ε (wind w f) (wind w' f') :=
  ⟨Run.spin h.left k.left l a, Run.spin h.right k.right l a,
    ((Run.spin h.diff k.left l a).add
      ((Run.twin h.right k.left k.right k.diff l a).mono (by rw [mul_one]))).eq
      (fun y φ => by simp only [Pi.sub_apply, wind]; karith)⟩

variable [RibbonTheory]

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem Twin.collect' (h : Twin p b n ε f f') :
    TwinW p b n ε (collect f) (collect f') :=
  ⟨(h.left (k := 0)).wire, (h.right (k := 0)).wire,
    ((h.diff (k := 0)).collect').eq (fun _ => (integralZ_sub ..).symm)⟩

section
variable (h : TwinW p b n ε m m') (s : TwinS p b n ε w w')
  (j : TwinB p b n ε u u') (k : TwinB p b n ε v v')
  (a : 0 ≤ p) (l : 1 ≤ n)
include j k a

theorem duet_twin : Twin p b n ε (duet u v) (duet u' v') :=
  ⟨slit_ok j.left k.left a, slit_ok j.right k.right a,
    (((j.diff.sound k.left a).mono (by rw [mul_one])).add (slit_ok j.right k.diff a)).eq
      (fun _ _ => slit_diff ..)⟩

include h s l

theorem ray_twin : Twin p b n ε (ray m w u v) (ray m' w' u' v') :=
  ((duet_twin j k a).wind' s a l).pluck' h

theorem streak_twin : Twin p b n ε (streak m w u v) (streak m' w' u' v') :=
  ray_twin h s j.spin k.climb a l

theorem flash_twin : Twin p b n ε (flash m w u v) (flash m' w' u' v') :=
  ray_twin (h.mul s.wire) s j k a l

theorem gleam_twin : Twin p b n ε (gleamQ m w u v) (gleamQ m' w' u' v') :=
  (flash_twin h s j k a l).sub
    ((flash_twin h s j j a l).pluck' (duet_twin j k a).collect')

end

end

/-! ### Meridional integrals and parity -/

section
open ZoomCalc Ultra Pack

variable [Zoom]

theorem reindex : Cart.Reindex (fun x : K × K => arr2 x.2 x.1) := by
  exact ⟨{ toFun := fun i => if i.1=0 then .inr () else .inl ()
           invFun := fun s => Sum.elim (fun _ => ⟨1, ()⟩) (fun _ => ⟨0, ()⟩) s
           left_inv := by rintro ⟨i, _⟩; fin_cases i <;> rfl
           right_inv := by rintro (_|_) <;> rfl },
    by rintro _ ⟨i, _⟩; fin_cases i <;> rfl⟩

variable [IntegrationTheory] {p q : ℝ}

theorem slit_sum {u v : Y → KC} (h : Band p u) (j : Band q v) :
    (∫ᶻ y, slit u v y) = (kip2 u v).re := by
  have s z (nz : pairZ (u z) (v z) ≠ 0) : Price (-p) z :=
    h.support _ (fun e => nz (by simp [e]))
  rw [kip2_re, ← volumeZ_reindex reindex
    (integrableZ_volumeZ.mpr ⟨h.lifts.pairZ j.lifts, _, s⟩)]
  refine (volumeZ_prod (integrableZ_volumeZ.mpr
    ⟨(deck LiftsOn.id.snd LiftsOn.id.fst).post (h.lifts.pairZ j.lifts), -p,
      fun z nz => ⟨(s _ nz).apply 1, (s _ nz).apply 0⟩⟩)).symm

theorem line_scale {f : K → K} (l : IntegrableZ f volumeZ)
    {a} (h : 0 < a) :
    a * (∫ᶻ x, f (a*x)) = ∫ᶻ x, f x := by
  simpa only [show Nat.card (Cart.Index K) = 1 from (show Nat.card Unit = 1 from Nat.card_unique),
    pow_one, abs_of_pos h] using! volumeZ_scale l h.ne'

theorem Warp.int {f : Sheet} (h : Warp p f) (φ) :
    IntegrableZ (fun y => f y φ) volumeZ :=
  integrableZ_volumeZ.mpr ⟨h.strip φ, 0,
    fun _ nz => by_contra fun k => nz (h.off k φ)⟩

variable [GenericTheory] {u v : Pattern KC} {m w : Wire}

theorem collect_flash {φ} (a : Band 0 (u φ)) (d : Band q (v φ)) (pos : 0 < w φ) :
    collect (flash m w u v) φ = m φ * (kip2 (u φ) (v φ)).re := by
  have i : IntegrableZ (slit (u φ) (v φ)) volumeZ :=
    (duet_warp (.const a) (.const d) (le_max_left ..) (le_max_right ..)).int φ
  rw [← slit_sum a d, ← line_scale i pos, ← mul_assoc, ← integralZ_const_mul]
  rfl

theorem collect_gleam {φ} (a : Band 0 (u φ)) (d : Band q (v φ))
    (unit : (kip2 (u φ) (u φ)).re = 1) (pos : 0 < w φ) :
    collect (gleamQ m w u v) φ = 0 := by
  simp only [collect, gleamQ, pluck, Pi.sub_apply, integralZ_sub, integralZ_const_mul]
  change collect _ φ - (∫ᶻ y, slit (u φ) (v φ) y) * collect _ φ = _
  rw [slit_sum a d, collect_flash a d pos, collect_flash a a pos, unit]
  karith

omit [GenericTheory] in
theorem flash_pos {φ} (a : Band 0 (u φ)) (h : 0 ≤ m φ) (k : 0 ≤ w φ) (y) :
    0 ≤ flash m w u u y φ :=
  mul_nonneg (mul_nonneg h k)
    (volumeZ_nonneg (sl_int a a _) (fun _ => pairZ_self_nonneg _))

variable [ArcTheory] [TransferTheory] [FilterTheory]

omit [GenericTheory] in
theorem Warp.stretch_zero {f : Sheet} (h : Warp p f) (φ) :
    collect (stretch f) φ = 0 := by
  have d (y) : HasDifZ (fun y => y*f y φ) y 1 (stretch f y φ) := by
    simpa only [one_mul] using! (HasDifZ.id.mul (h.has y φ))
  have e : mer (fun y φ => y*f y φ) = stretch f :=
    funext fun y => funext fun ψ => by
      simpa only [one_mul] using! (HasDifZ.id.mul (h.has y ψ)).difZ
  exact volumeZ_dif (h.y_mul.int φ) ((e ▸ h.y_mul.y : Warp p (stretch f)).int φ) d

theorem collect_shimmer {φ} (a : Band 0 (u φ)) (d : Band q (v φ))
    (unit : (kip2 (u φ) (u φ)).re = 1) (pos : 0 < w φ)
    (h : Warp p (flash m w u u)) (dm r) :
    collect (shimmer m w u dm r v) φ = dm φ := by
  simp only [collect, shimmer, glint, pluck, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    integralZ_add, integralZ_const_mul]
  change collect _ φ + r φ * collect _ φ + 2 * collect _ φ = _
  rw [collect_flash a a pos, h.stretch_zero, collect_gleam a d unit pos, unit]
  karith

end

section
open ZoomCalc Ultra Pack

variable [Zoom] {p : ℝ} {u u' v v' : Pattern KC} {m m' w w' : Wire} {φ ψ : K}

theorem flash_here (a : m φ = m' ψ) (d : w φ = w' ψ) (h : u φ = u' ψ) (j : v φ = v' ψ) (y) :
    flash m w u v y φ = flash m' w' u' v' y ψ := by
  simp only [flash, ray, pluck, wind, duet, Pi.mul_apply, a, d, h, j]

theorem streak_here (a : m φ = m' ψ) (d : w φ = w' ψ) (h : u φ = u' ψ) (j : v φ = v' ψ) (y) :
    streak m w u v y φ = streak m' w' u' v' y ψ := by
  simp only [streak, ray, pluck, wind, duet, spinPlane, upPlane, a, d, h, j]

theorem gleam_here (a : m φ = m' ψ) (d : w φ = w' ψ) (h : u φ = u' ψ) (j : v φ = v' ψ) (y) :
    gleamQ m w u v y φ = gleamQ m' w' u' v' y ψ := by
  simp only [gleamQ, Pi.sub_apply, flash, ray, pluck, collect, wind, duet, Pi.mul_apply, a, d, h, j]

theorem flash_even {c : K} (k : c^2 = 1)
    (h : ∀ x y, u φ (arr2 x (-y)) = c • u φ (arr2 x y)) (y) :
    flash m w u u (-y) φ = flash m w u u y φ := by
  simp only [flash, ray, pluck, wind, duet, slit, mul_neg, h, pairZ_smul_left, pairZ_smul_right]
  simp only [← mul_assoc, ← sq, k, one_mul]

variable [ArcTheory]

theorem streak_zero (b : Band p (u φ)) (h : ∀ z, (u φ z).im = 0) (y) :
    streak m w u u y φ = 0 := by
  have d z : (up (u φ) z).im = 0 := by
    have t := (((b.holAt z).hasDifZ (arr2 0 1)).linear KC.imₗ).difZ
    rw [show (fun z => KC.imₗ (u φ z)) = (fun _ => 0) from funext h] at t
    exact t.symm.trans (HasDifZ.const _).difZ
  simp [streak, ray, pluck, wind, duet, slit, spinPlane, upPlane, pairZ_kc, KC.mul_re, h, d]

end

/-!
# Paint and response identities

Reflecting proof, ADS hcell. Express the principal density and
current observables in terms of the normalized transverse profiles.
The density observable takes the real-pairing projection of the
oscillator response automatically.
-/

section
open Pack ZoomCalc Ultra
open scoped ComplexConjugate

section
variable [Zoom]

abbrev Plane := Y → KC

def lerp (u v : Plane) (g : K → K) (t : K) : Plane :=
  t • v + g t • u

variable {u v r s : Plane} {g : K → K} {p : ℝ}

theorem lerp_band (h : Band p u) (k : Band p v) (g t) :
    Band p (lerp u v g t) :=
  (k.const_smul t).add (h.const_smul (g t))

theorem lerp_I (g t) : KC.I • lerp u v g t = lerp (KC.I • u) (KC.I • v) g t := by
  simp only [lerp, smul_add, smul_comm KC.I]

theorem slit_comm (u v y) : slit u v y = slit v u y :=
  integralZ_congr' fun _ _ => pairZ_comm ..

theorem slit_left (u v r g t y) :
    slit (lerp u v g t) r y = t * slit v r y + g t * slit u r y := by
  simp only [slit, lerp, Pi.add_apply, Pi.smul_apply, pairZ_add_left, pairZ_smul_left,
    integralZ_add, integralZ_const_mul]

theorem slit_right (u v r g t y) :
    slit r (lerp u v g t) y = t * slit r v y + g t * slit r u y := by
  rw [slit_comm, slit_left, slit_comm v, slit_comm u]

def cap (v : Plane) (t : K) := K.sqrt (1 - (kip2 (t • v) (t • v)).re)

@[simp] theorem cap_zero (v) : cap v 0 = 1 := by simp [cap]

@[simp] theorem orbit_zero (u v) : lerp u v (cap v) 0 = u := by simp [lerp]

theorem cap_d [ElemTheory] (v) : HasDifZ (cap v) 0 1 0 := by
  unfold cap
  simp only [kip2_real_left, kip2_real_right, KC.smul_re]
  have h : HasDifZ (fun t : K => t) 0 1 1 := .id
  have c := (HasDifZ.const (1:K)).sub (h.mul (h.mul (.const (kip2 v v).re)))
  refine (c.sqrt (by simp)).congr_value ?_
  simp

theorem aff_d (x y : K) : HasDifZ (fun t => x + t*y) 0 1 y :=
  ((HasDifZ.const (x := (0:K)) (v := 1) x).add (HasDifZ.id.mul (.const y))).congr_value (by karith)

theorem sqrt_d [ElemTheory] {x : K} (y) (a : 0 < x) :
    HasDifZ (fun t => K.sqrt (x + t*y)) 0 1 (y/(2*x) * K.sqrt x) := by
  refine ((aff_d x y).sqrt (by simpa)).congr_value ?_
  simp only [zero_mul, add_zero]
  field_simp [a.ne', (K.sqrt_pos.mpr a).ne']
  rw [K.sq_sqrt a.le]

theorem aff_pos {x : K} (y) (a : 0 < x) :
    ∀ᶠ t in nhdsZ (0:K), 0 < x + t*y := by
  have l : LimZ (nhdsZ (0:K)) (fun t => t*(y/x)) 0 := by
    simpa only [zero_mul] using ((LimZ.id (x := (0:K))).mul (.const (y/x)))
  refine (l.high 0).mono fun t h => ?_
  rw [sub_zero, ← mul_div_assoc] at h
  have m : -1 < t*y/x := by kgrow [h]
  karith [(lt_div_iff₀ a).mp m]

theorem sit (c t y : K) : c • arr2 t y = arr2 (c*t) (c*y) := by
  funext i
  fin_cases i <;> rfl

variable [IntegrationTheory]

theorem slit_holAt (h : Band p u) (k : Band p v) (y) :
    HolAt (slit u v) y := by
  have a := hol_integralZ
    (fun x _ => (slit_hol h y x).bilinear (slit_hol k y x) pairZLinear)
    (fun _ _ => sl_int h k _)
  exact ⟨_, a⟩

variable [ArcTheory]

omit [IntegrationTheory] in
theorem lerp_up (h : Band p u) (k : Band p v) (g t) :
    up (lerp u v g t) = lerp (up u) (up v) g t := by
  funext z
  exact ((((k.holAt z).hasDifZ _).const_smul t).add
    (((h.holAt z).hasDifZ _).const_smul (g t))).difZ

theorem lerp_d {y : K → K} {z} (d : HasDifZ y 0 1 z)
    (h : Band p u) (k : Band p v) (a : Band p r) (b : Band p s)
    (D : HasDifZ g 0 1 0) (e : g 0 = 1) :
    HasDifZ (fun t => slit (lerp u v g t) (lerp r s g t) (y t))
      0 1 (slit v r (y 0) + slit u s (y 0) + difZ (slit u r) (y 0) z) := by
  simp only [slit_left]
  simp only [slit_right]
  have col {w} (f : Band p w) :=
    (HasDifZ.id.mul (d.comp (slit_holAt f b _))).add
      (D.mul (d.comp (slit_holAt f a _)))
  refine ((HasDifZ.id.mul (col k)).add (D.mul (col h))).congr_value ?_
  simp only [e, one_mul, zero_mul, zero_add, add_zero, add_assoc]

theorem flash_mer {φ} {u : Pattern KC} {m w : Wire} (h : Band p (u φ)) (y) :
    mer (flash m w u u) y φ =
      (m φ * w φ) * difZ (slit (u φ) (u φ)) (w φ * y) (w φ) := by
  have d : HasDifZ (fun y => w φ * y) y 1 (w φ) :=
    (HasDifZ.id.const_smul _).congr_value (mul_one _)
  exact ((d.comp (slit_holAt h h _)).const_smul _).difZ

end

variable [Request] [Design] [Block] {u v : Plane} {p : ℝ}

theorem cross_smul (t : K) (u v) :
    across u (t • v) = t • across u v := by
  simp only [across, alongside, kip2_real_right, smul_sub, smul_assoc]

theorem cross_band (h : Band p u) (k : Band p v) :
    Band p (across u v) := k.sub (h.const_smul (kip2 u v))

theorem slit_cross (u v y) :
    slit u (across u v) y = slit u v y - (kip2 u v).re * slit u u y := by
  rw [slit, slit, slit, ← integralZ_const_mul, ← integralZ_sub]
  refine integralZ_congr' fun x _ => ?_
  simp only [across, alongside, Pi.sub_apply, Pi.smul_apply, pairZ_kc, smul_eq_mul,
    KC.mul_re, KC.mul_im, KC.sub_re, KC.sub_im]
  karith

variable [Loom]

def squint (x : Vars) (i : Clr) (j : Fin 2) (φ : K) := K.sqrt (x.f i j φ)

def glows (x : Vars) (i : Clr) (j : Fin 2) :=
  flash (x.m i j) (squint x i j) (x.u i j) (x.u i j)

def dazzle (x : Vars) (i : Clr) (j : Fin 2) :=
  streak (x.m i j) (squint x i j) (x.u i j) (x.u i j)

def droop (x z : Vars) (i : Clr) (j : Fin 2) (φ : K) :=
  z.f i j φ / (2 * x.f i j φ)

def wink (x z : Vars) (i : Clr) (j : Fin 2) (v : Pattern KC) :=
  shimmer (x.m i j) (squint x i j) (x.u i j) (z.m i j) (droop x z i j) v

def blinking (x : Vars) (i : Clr) (j : Fin 2) (v : Pattern KC) :=
  streak (x.m i j) (squint x i j) v (x.u i j) +
  streak (x.m i j) (squint x i j) (x.u i j) v

def cross (u v : Pattern KC) : Pattern KC := fun φ => across (u φ) (v φ)

def rowQ (s : Seat) (x : Vars) (i : Clr) (j : Fin 2) (y φ : K) :=
  ∫ᶻ t, s.leafEnergy x i j φ (arr2 t y)

def rowL (s : Seat) (x : Vars) (i : Clr) (j : Fin 2) (y φ : K) :=
  ∫ᶻ t, s.leafRise x i j φ (arr2 t y)

variable {s : Seat} {x z : Vars} {i : Clr} {j : Fin 2} {φ : K}

theorem naked_eq (b : |s.β i| = 1) (a : 0 < x.f i j φ) :
    s.naked x i j φ = fun t => x.u i j φ (squint x i j φ • t) := by
  funext t
  simp only [Menu.naked, Bowl.phys, Menu.bowl, Bowl.D, qDil, b, one_mul, Pi.smul_apply,
    inv_inv, squint, smul_smul, inv_mul_cancel₀ (K.sqrt_pos.mpr a).ne', one_smul]

def orbit (u v : Plane) := lerp u v (cap v)

theorem atZu {v} (e : across (s.base.u i j φ) (z.u i j φ) = v) (t : K) :
    (s.atZ (t • z)).u i j φ = orbit (s.base.u i j φ) v t := by
  simp only [Seat.atZ, Vars.smul_u, Pi.smul_apply, cross_smul, e]
  rfl

theorem atZ_zero (s : Seat) : s.atZ 0 = s.base := by
  simp [Seat.atZ, across, alongside]

variable [IntegrationTheory]

theorem rowQ_eq (b : |s.β i| = 1) (a : 0 < x.f i j φ)
    (h : Band p (x.u i j φ)) (y) :
    rowQ s x i j y φ = glows x i j y φ := by
  let w := squint x i j φ
  have e : x.f i j φ = w^2 := (K.sq_sqrt a.le).symm
  change _ = (x.m i j φ * w) * slit _ _ (w*y)
  rw [slit, ← line_scale (sl_int h h _) (show 0 < w from K.sqrt_pos.mpr a), ← mul_assoc, ← integralZ_const_mul]
  refine integralZ_congr' fun t _ => ?_
  simp only [Seat.leafEnergy, naked_eq b a, sit, pairZ_kc]
  rw [KC.normSq_apply, e]
  karith

variable [ArcTheory]

omit [IntegrationTheory] in
theorem up_naked (b : |s.β i| = 1) (a : 0 < x.f i j φ)
    (h : Band p (x.u i j φ)) (z) :
    difZ (s.naked x i j φ) z (arr2 0 1) =
      squint x i j φ • up (x.u i j φ) (squint x i j φ • z) := by
  rw [naked_eq b a,
    ((HasDifZ.id.const_smul _).comp (h.holAt _)).difZ]
  exact (((h.holAt _).hasDifZ _).dir_smul _).difZ

theorem rowL_eq [GenericTheory] (b : |s.β i| = 1) (a : 0 < x.f i j φ)
    (h : Band p (x.u i j φ)) (y) :
    rowL s x i j y φ = dazzle x i j y φ := by
  change _ = x.m i j φ * slit (KC.I • x.u i j φ) (up _) _
  have wp : 0 < squint x i j φ := K.sqrt_pos.mpr a
  have l : Band p (KC.I • x.u i j φ) := h.const_smul KC.I
  have r : Band p (up (x.u i j φ)) := h.difZ _
  rw [slit, ← line_scale (sl_int l r _) wp,
    ← mul_assoc, ← integralZ_const_mul]
  refine integralZ_congr' fun t _ => ?_
  rw [Seat.leafRise, up_naked b a h, naked_eq b a, sit]
  simp [sit, pairZ_kc, KC.mul_re, KC.mul_im]
  karith

variable [ElemTheory]

theorem dazzle_d [GenericTheory] {v : Pattern KC}
    (e : across (s.base.u i j φ) (z.u i j φ) = v φ)
    (h : Band p (s.base.u i j φ)) (l : Band p (v φ))
    (zm : z.m = 0) (zf : z.f = 0) (y) :
    HasDifZ (fun t : K => dazzle (s.atZ (t • z)) i j y φ)
      0 1 (blinking s.base i j v y φ) := by
  have m (t : K) : (s.atZ (t • z)).m = s.base.m := by simp [Seat.atZ, zm]
  have w (t : K) : squint (s.atZ (t • z)) i j φ = squint s.base i j φ := by
    simp [squint, Seat.atZ, zf]
  simp only [dazzle, blinking, streak, ray, pluck, wind, duet, m, w, spinPlane, upPlane,
    atZu e, orbit, lerp_I, lerp_up h l, Pi.add_apply]
  refine ((lerp_d (.const _) (h.const_smul KC.I) (l.const_smul KC.I)
    (h.difZ _) (l.difZ _) (cap_d _) (cap_zero _)).const_smul _).congr_value ?_
  rw [(HasDifZ.dir_zero _ _).difZ, add_zero, smul_eq_mul, mul_add]
  rfl

omit [Loom] in
theorem glimmer {u v : Pattern KC} (h : Band p (u φ)) (l : Band p (v φ))
    {m w dm r : Wire} {a b : K → K}
    (ma : a 0 = m φ) (wb : b 0 = w φ)
    (da : HasDifZ a 0 1 (dm φ)) (db : HasDifZ b 0 1 (r φ * w φ))
    (y) :
    let g := orbit (u φ) (across (u φ) (v φ))
    HasDifZ (fun t => a t * b t * slit (g t) (g t) (b t*y))
      0 1 (shimmer m w u dm r v y φ) := by
  dsimp only [orbit]
  have path : HasDifZ (fun t => b t * y) 0 1 ((r φ * y) • w φ) :=
    (db.mul (.const y)).congr_value (by rw [smul_eq_mul]; karith)
  have c := cross_band h l
  refine (((da.mul db).mul (lerp_d path h c h c (cap_d _) (cap_zero _)))).congr_value ?_
  have drop := (((slit_holAt h h (w φ*y)).hasDifZ (w φ)).dir_smul (r φ*y)).difZ
  simp only [smul_eq_mul] at drop
  simp only [wb, ma, orbit_zero, drop, slit_comm (across _ _), slit_cross,
    shimmer, glint, gleamQ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, pluck, stretch,
    flash_mer h, smul_eq_mul]
  simp only [collect, flash, ray, pluck, wind, duet, slit_sum h l, Pi.mul_apply]
  karith

theorem glows_d {v : Pattern KC}
    (e : across (s.base.u i j φ) (z.u i j φ) = across (s.base.u i j φ) (v φ))
    (a : 0 < s.base.f i j φ) (h : Band p (s.base.u i j φ)) (l : Band p (v φ)) (y) :
    HasDifZ (fun t : K => glows (s.atZ (t • z)) i j y φ)
      0 1 (wink s.base z i j v y φ) := by
  simp only [glows, flash, ray, pluck, wind, duet, Pi.mul_apply, atZu e, wink]
  refine glimmer h l ?_ ?_ ?_ ?_ y
  · rw [zero_smul, atZ_zero]
  · rw [zero_smul, atZ_zero]
  · exact aff_d (s.base.m i j φ) _
  · exact sqrt_d (z.f i j φ) a

theorem rowQ_d {v : Pattern KC}
    (e : across (s.base.u i j φ) (z.u i j φ) = across (s.base.u i j φ) (v φ))
    (b : |s.β i| = 1) (a : 0 < s.base.f i j φ)
    (h : Band p (s.base.u i j φ)) (l : Band p (v φ)) (y) :
    HasDifZ (fun t : K => rowQ s (s.atZ (t • z)) i j y φ)
      0 1 (wink s.base z i j v y φ) := by
  refine (glows_d e a h l y).congr ((aff_pos (z.f i j φ) a).mono fun t pos =>
    (rowQ_eq (p := p) b ?_ ?_ y).symm)
  · exact pos
  rw [atZu e]
  exact lerp_band h (cross_band h l) _ _

theorem rowL_d [GenericTheory] {v : Pattern KC}
    (e : across (s.base.u i j φ) (z.u i j φ) = v φ)
    (b : |s.β i| = 1) (a : 0 < s.base.f i j φ)
    (h : Band p (s.base.u i j φ)) (l : Band p (v φ))
    (zm : z.m = 0) (zf : z.f = 0) (y) :
    HasDifZ (fun t : K => rowL s (s.atZ (t • z)) i j y φ)
      0 1 (blinking s.base i j v y φ) := by
  refine (dazzle_d e h l zm zf y).congr ((aff_pos (z.f i j φ) a).mono fun t pos =>
    (rowL_eq (p := p) b ?_ ?_ y).symm)
  · exact pos
  rw [atZu e]
  exact lerp_band h l _ _

end

/-! ## Summing the colors -/

open Pack ZoomCalc Ultra Finset

variable [Request] [Design] [Block] [Loom] {ι : Type*}

structure Lens (s : Seat) (i : Clr) : Prop where
  beta : |s.β i| = 1
  pos (j φ) : 0 < s.base.f i j φ
  band (j φ) : Band 0 (s.base.u i j φ)

/-- Registration of active orbital colors among the broad states
(no assertion about the satellite). -/
structure Cast (I : Finset ι) (c : ι → Clr) (s : Seat) : Prop where
  inJ : Set.InjOn c I
  nz (i) : i ∈ I → c i ≠ 0
  off {i} : i ≠ 0 → i ∉ I.image c → s.base.m i = 0
  lens (i) : i ∈ I → Lens s (c i)

/-- Can replace the orbital variation by `v` for computing the
response at a color. -/
structure Looking (s : Seat) (z : Vars) (i : Clr) (v : Sheets) : Prop where
  band (j φ) : ∃ p, Band p (v j φ)
  same (j φ) : across (s.base.u i j φ) (z.u i j φ) = across (s.base.u i j φ) (v j φ)

structure CastZ (I : Finset ι) (c : ι → Clr) (s : Seat) (z : Vars) (v : ι → Sheets) : Prop where
  off {i} : i ≠ 0 → i ∉ I.image c → z.m i = 0
  look (i) : i ∈ I → Looking s z (c i) (v i)

variable {s : Seat} {z : Vars} {i : Clr} {I : Finset ι} {c : ι → Clr}

namespace Cast

variable (h : Cast I c s)

include h

theorem broad {f : Clr → K} (a : ∀ i, i ≠ 0 → i ∉ I.image c → f i = 0) :
    ∑ i ∈ univ.erase 0, f i = ∑ i ∈ I, f (c i) :=
  (sum_subset (fun _ m => by
    obtain ⟨i, j, rfl⟩ := mem_image.mp m
    exact mem_erase.mpr ⟨h.nz _ j, mem_univ _⟩) (fun i j => a i (mem_erase.mp j).1)).symm.trans
      (sum_image h.inJ)

theorem share (lam) (f : Clr → K) (a : ∀ i, i ≠ 0 → i ∉ I.image c → f i = 0) :
    ∑ i, (if i = 0 then lam else 1) * f i =
    lam * f 0 + ∑ i ∈ I, f (c i) := by
  rw [← add_sum_erase _ _ (mem_univ 0), ite_eq_left rfl, ← h.broad a]
  exact congrArg (_ + ·) (sum_congr rfl fun i m => by rw [ite_eq_right (mem_erase.mp m).1, one_mul])

section
variable (lam : K) {z : Vars} (off : ∀ i, i ≠ 0 → i ∉ I.image c → z.m i = 0)
include off

theorem fade (i) (a : i ≠ 0) (b : i ∉ I.image c) : (s.atZ z).m i = 0 := by
  change s.base.m i + z.m i = 0
  rw [h.off a b, off _ a b, add_zero]

theorem shareQ (y φ) :
    s.paint lam z y φ = lam * ∑ j, rowQ s (s.atZ z) 0 j y φ +
      ∑ i ∈ I, ∑ j, rowQ s (s.atZ z) (c i) j y φ := by
  apply h.share
  intro i a b
  simp [Seat.leafEnergy, h.fade off i a b]

theorem shareL (y φ) :
    s.paintL lam z y φ = lam * ∑ j, rowL s (s.atZ z) 0 j y φ +
      ∑ i ∈ I, ∑ j, rowL s (s.atZ z) (c i) j y φ := by
  apply h.share
  intro i a b
  simp [Seat.leafRise, h.fade off i a b]

theorem shareU (y φ) :
    s.paintU lam z y φ = lam * ∑ j, s.β 0 * rowQ s (s.atZ z) 0 j y φ +
      ∑ i ∈ I, ∑ j, s.β (c i) * rowQ s (s.atZ z) (c i) j y φ := by
  simp only [Seat.paintU, Seat.sweep, integralZ_const_mul]
  apply h.share
  intro i a b
  simp [Seat.leafEnergy, h.fade off i a b]

end

variable [IntegrationTheory]

theorem paint :
    s.paint 0 0 = ∑ i ∈ I, ∑ j, glows s.base (c i) j := by
  funext y φ
  simp only [h.shareQ _ (z := 0) (by intros; rfl), atZ_zero, zero_mul, zero_add, Finset.sum_apply]
  refine sum_congr rfl fun i a => sum_congr rfl fun j _ => ?_
  have l := h.lens i a
  exact rowQ_eq l.beta (l.pos ..) (l.band ..) y

theorem paintU :
    s.paintU 0 0 = ∑ i ∈ I, ∑ j, s.β (c i) • glows s.base (c i) j := by
  funext y φ
  simp only [h.shareU _ (z := 0) (by intros; rfl), atZ_zero, zero_mul, zero_add, Finset.sum_apply]
  refine sum_congr rfl fun i a => sum_congr rfl fun j _ => ?_
  have l := h.lens i a
  rw [rowQ_eq l.beta (l.pos ..) (l.band ..)]
  rfl

theorem paintL [ArcTheory] [GenericTheory] :
    s.paintL 0 0 = ∑ i ∈ I, ∑ j, dazzle s.base (c i) j := by
  funext y φ
  simp only [h.shareL _ (z := 0) (by intros; rfl), atZ_zero, zero_mul, zero_add, Finset.sum_apply]
  refine sum_congr rfl fun i a => sum_congr rfl fun j _ => ?_
  have l := h.lens i a
  exact rowL_eq l.beta (l.pos ..) (l.band ..) y

end Cast

variable {v : ι → Sheets}

theorem CastZ.fade (k : CastZ I c s z v) (t : K) (i) (a : i ≠ 0) (b : i ∉ I.image c) :
    (t • z).m i = 0 := by simp [k.off a b]

variable [IntegrationTheory] [ArcTheory] [ElemTheory]

theorem Lens.wink_d (l : Lens s i) {u} (k : Looking s z i u) (j y φ) :
    HasDifZ (fun t : K => rowQ s (s.atZ (t • z)) i j y φ)
      0 1 (wink s.base z i j (u j) y φ) := by
  obtain ⟨p, b⟩ := k.band j φ
  exact rowQ_d (k.same ..) l.beta (l.pos ..)
    ((l.band ..).mono (le_max_left ..) (le_max_left ..))
    (b.mono (le_max_right ..) (le_max_right ..)) y

namespace Cast

variable (h : Cast I c s) (k : CastZ I c s z v)
include h k

theorem bright_d (y φ) :
    HasDifZ (fun t : K => ∑ i ∈ I, ∑ j, rowQ s (s.atZ (t • z)) (c i) j y φ)
      0 1 (∑ i ∈ I, ∑ j, wink s.base z (c i) j (v i j) y φ) :=
  .sum fun i a => .sum fun j _ => (h.lens i a).wink_d (k.look i a) j y φ

theorem traceQ :
    s.traceQ 0 z = ∑ i ∈ I, ∑ j, wink s.base z (c i) j (v i j) := by
  funext y φ
  simp only [Seat.traceQ, h.shareQ _ (k.fade _), mul_zero, zero_mul, zero_add, Finset.sum_apply]
  exact (h.bright_d k y φ).difZ

theorem traceU :
    s.traceU 0 z = ∑ i ∈ I, ∑ j, s.β (c i) • wink s.base z (c i) j (v i j) := by
  funext y φ
  simp only [Seat.traceU, h.shareU _ (k.fade _), mul_zero, zero_mul, zero_add, Finset.sum_apply]
  apply HasDifZ.difZ
  exact .sum fun i a => .sum fun j _ =>
    ((h.lens i a).wink_d (k.look i a) j y φ).const_smul _

theorem trace_sat (l : Lens s 0) {u} (j : Looking s z 0 u) :
    s.traceQ 1 z =
      ∑ j, glows s.base 0 j +
      ∑ i ∈ I, ∑ j, wink s.base z (c i) j (v i j) := by
  funext y φ
  simp only [Seat.traceQ, h.shareQ _ (k.fade _), mul_one, Finset.sum_apply, Pi.add_apply]
  refine HasDifZ.difZ (.add ?_ (h.bright_d k y φ))
  refine (HasDifZ.id.mul (.sum (fun x _ => l.wink_d j x y φ))).congr_value ?_
  simp only [one_mul, zero_mul, add_zero, zero_smul, atZ_zero, rowQ_eq l.beta (l.pos _ φ) (l.band _ φ)]

theorem traceL [GenericTheory] (zm : z.m = 0) (zf : z.f = 0) :
    s.traceL 0 z =
      ∑ i ∈ I, ∑ j, blinking s.base (c i) j (cross (s.base.u (c i) j) (v i j)) := by
  funext y φ
  simp only [Seat.traceL, h.shareL _ (k.fade _), mul_zero, zero_mul, zero_add, Finset.sum_apply]
  refine HasDifZ.difZ (.sum fun i a => .sum fun j _ => ?_)
  have l := h.lens i a
  have d := k.look i a
  obtain ⟨p, b⟩ := d.band j φ
  have g := (l.band j φ).mono (le_max_left _ p) (le_max_left _ p)
  exact rowL_d (d.same j φ) l.beta (l.pos ..) g
    (cross_band g (b.mono (le_max_right ..) (le_max_right ..))) zm zf y

end Cast

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens
