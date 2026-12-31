module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Flat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Phys.Recording -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Stage

-- internal

/-!
# Leading wave pairing

For a leading amplitude, read matching on the diagonal and physical
far asymptotics (converting to literal radiation profiles), and deduce
equality of the two tips (subtraction convention). Also the inner
Helmholtz plane formula in terms of the incoming tip.

API `Corner.pairing` at end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false
noncomputable section

open ER Focus Focus.Rows Coil

-- begin internal

namespace Phys
open Veil Quartic
open scoped Accelerate
set_option synthInstance.maxSize 512

variable {h : Hub} {z : Tick} {i : Tone}

def QuietAmp (h : Hub) (z : Tick) (c : Coil) : Prop :=
  ∀ f, ∀ i : Tone, i.tick < z → ∀ l, Vanishes (f.zone h) (c.amp f l) i

theorem quietAmp {c : ℋ Coil} (lower : ∀ s i, i.tick < z → Agrees h c (Coil.rest h) s i) :
    Ev (QuietAmp h z c) := by
  unfold QuietAmp
  apply Ev.forall_finite.mpr
  intro f
  apply gather_lt
  intro i hi
  apply Ev.forall_finite.mpr
  intro l
  exact (lower (.front f (.amp l)) i hi).mono fun a _ hx =>
    (a hx).trans (by cases f <;> rfl)

variable {a : ℝ} {m w : Sheet}

theorem calm_first (link : Link h a z z m w) (ha : 0 < a)
    (hi : i.tick ≤ z) (q : ∀ j : Tone, j.tick < i.tick → Vanishes h.punct m j) :
    CalmFar h i.n (coef i w) := by
  refine ⟨link.right i hi, fun j hj => ?_⟩
  rw [← cell_self i]
  have x := link.joint (down hi hj.le) hi i.k
  apply (x.cross.zero_iff ha).mp
  suffices e : Set.EqOn (cell j i.k i.δ m) 0 h.punct by
    rw [← x.left.term_congr e, term_zero]
    rfl
  rw [cell]
  split
  · rename_i ok
    have l : (Tone.ofNK j i.k i.δ).tick < i.tick :=
      lt_of_le_not_ge ⟨by simpa [Tone.n_ofNK ok] using hj.le, le_rfl⟩
        (fun e => hj.not_ge (by simpa [Tone.n_ofNK ok] using e.1))
    exact fun y hy => q _ l y hy
  · exact fun _ _ => rfl

def lit (h : Hub) (c : Coil) (i : Tone) (l : IdS) (x : Pt) : ℂ :=
  (rho x)⁻¹ •
    (cis (i.k * rho x * (coef 0 (c.mix h .inner) x).re) *
      coef i (c.amp .inner l) x)

variable {c : Coil}

theorem signal_lead (q : QuietAmp h i.tick c) (l : IdS) :
    Set.EqOn (signal h c i l) (coef i (c.amp .inner l)) h.cyl :=
  fun x hx => signal_of_first h fun j hj => q .inner j hj l x hx

namespace Recording
variable (s : Recording h i.tick c)
include s

theorem lit_mean (k : i.k = 0) {x : Pt}
    (T : Trace) (l : IdS) (hx : x ∈ h.cyl) :
    lit h c i l x = output i T l (x 0) (X.tail x) := by
  simp [lit, s.ahush l i le_rfl k x hx, output, plane, k]

variable (hk : i.k ≠ 0) (q : QuietAmp h i.tick c)
include hk q

theorem free_lead : Free h c i := by
  refine s.free le_rfl (by rintro rfl; exact hk rfl) fun l => ?_
  have p := muteSweep s.good highLaw h.open_cyl Set.Subset.rfl
  refine p.force_ok (c := fun _ => c) (fun l j hj k _ hx => ?_)
    (fun l => p.ports (c := fun _ => c) l fun _ hj => s.feed_mute hj l) l hk
  exact s.silent hj.le k hx fun t ht => q .inner t (ht.trans_lt hj) l _ hx

theorem lit_eq (l : IdS) :
    Set.EqOn (lit h c i l) (coef i (c.physical h l)) h.cyl := by
  intro x hx
  have im := Ev.const_iff.mp s.origin.reality x hx
  have re : (base h c x).re = rho x * (coef 0 (c.mix h .inner) x).re := by
    simp [base, Coil.offset, Face.const, coef_C_mul]
  rw [s.fast le_rfl hk l hx, Pi.mul_apply, Pi.mul_apply, signal_lead q l hx]
  have a : ((base h c x).re : ℂ) = base h c x := Complex.ext rfl (by simp [im])
  rw [lit, mul_assoc (i.k : ℝ), ← re]
  simp [cis, turn, ri, Complex.real_smul, mul_assoc, a, mul_left_comm]

theorem first {T U : Trace} (b : Pair h c i T U) : Glint h c i T U where
  incoming := b.incoming
  outgoing := b.outgoing
  fades B l p near := by
    rw [← sub_add_sub_cancel (receive h c B i l) (signal h c i l)]
    apply (s.received le_rfl hk l p near _).add
    obtain ⟨_, ha, r⟩ := s.lock
    have calm := calm_first (r.link s.outer s.toBare (.amp l)) ha le_rfl
      (fun j hj => q .outer j hj l)
    exact (b.read s le_rfl near l calm).congr (p.mem.mono fun hx =>
      (eq_germ (signal_lead q l) h.open_cyl hx.1).sub .rfl)

end Recording
end Phys
open Phys

-- end internal

public section
open scoped Real

/-- In a leading wave the incoming and outgoing tips (subtraction convention)
agree, and the first inner amplitude is given by the plane formula. -/
theorem pairing {h : Hub} {K : Scale} {c : ℋ Coil} {z : Tick}
    (hh : h.Good) (hc : Works h K c z)
    (lower : ∀ s i, i.tick < z → Agrees h c (Coil.rest h) s i)
    {T U : ℋ Tip} (ht : Tip.OK h K z T) (hu : Tip.OK h K z U)
    (wave : ∀ l (i : Tone), i.tick = z → Ev (∀ x ∈ h.punct,
      coef i (c.amp .outer l) x =
      liftTip h .incoming (T i.k) x l - liftTip h .outgoing (U i.k) x l))
    (i : Tone) (hi : i.tick = z) :
    Ev (Set.EqOn (T i.k) (U i.k) h.unit) ∧
    ∀ l, Ev (∀ x ∈ h.cyl,
      (rho x)⁻¹ •
        (Quartic.cis (i.k * rho x * (coef 0 (c.mix h .inner) x).re) *
         coef i (c.amp .inner l) x) =
      Quartic.plane i.k
        (fun d => Complex.I * (↑(i.k : ℝ) / (2 * π)) * T i.k (X.cons (x 0) d) l)
        (X.tail x)) := /-impl-/ by
  have scene := record hh hc
  change _ ∧ ∀ l, Ev (∀ x ∈ h.cyl, lit h c i l x = output i (T i.k) l (x 0) (X.tail x))
  subst z
  rw [← Ev.forall_finite, ← Ev.and_iff]
  by_cases k : i.k = 0
  · evt [scene, ht.mean i rfl k, hu.mean i rfl k] with s a b
    rw [k]
    exact ⟨fun _ hx => (a _ hx).trans (b _ hx).symm,
      fun l _ hx => s.lit_mean k _ l hx⟩
  have q : Ev (Pair h c i (T i.k) (-U i.k)) := by
    have w : Ev (∀ l, ∀ x ∈ h.punct, _) :=
      Ev.forall_finite.mpr fun l => wave l i rfl
    evt [w, tip_cap hh (ht.good i rfl), tip_cap hh (hu.good i rfl)] with w t u
    exact pair_sub t u w
  evt [scene, q, quietAmp lower] with s q w
  have g := s.first k w q
  have fr := s.free_lead k w
  exact ⟨fun _ hx => neg_injective (g.profile_rule s le_rfl k fr hx).symm,
    fun l _ hx => (s.lit_eq k w l hx).trans (g.plane_rule s le_rfl k fr l hx)⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
