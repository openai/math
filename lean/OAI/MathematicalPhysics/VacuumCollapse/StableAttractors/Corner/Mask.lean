module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Plot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Stage

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

-- internal

set_option autoImplicit false

noncomputable section

/-!
# Harmonic masks preserving a matching solution

The following operations on coils preserve the specification `Works`:

* `spin`: angle translation.
* `primal`: suppress variation.
* `probe`: over a quiet primal solution, suppress all but the
  first harmonics of a variation. With an even order we do not
  even need a preexisting solution at the variation tick.

Backend: all are instances of `Mask`, a character law on the
harmonic and variation degree. In particular it commutes with
products, with `inset` (even without regularity), and altogether
with reading the equation coefficients. For probes we exploit
that primal coefficients vanish outside the mean.
-/

open ER Veil Focus Focus.Rows

variable {h : Hub} {K : Scale} {c : ℋ Coil} {z : Tick}

@[expose] public section

namespace Coil

/-- Angle translation. -/
def spin (c : Coil) (θ : ℝ) : Coil :=
  fun l => ⟨fun i x => i.cis θ * coef i (c l) x⟩

/-- Suppress all variations. -/
def primal (c : Coil) : Coil :=
  fun s => ⟨fun i => if i.δ then 0 else coef i (c s)⟩

/-- Retain only the two first harmonics in a variation. -/
def probe (c : Coil) : Coil :=
  fun s => ⟨fun i => if i.δ = false ∨ |i.k| = 1 then coef i (c s) else 0⟩

/-- The primal expansion is at rest through order n. -/
def PrimalRest (h : Hub) (c : ℋ Coil) (n : ℕ) : Prop :=
  ∀ l i, i.tick ≤ ⟨n, false⟩ → Agrees h c (rest h) l i

end Coil
end

-- begin internal

section

open scoped Accelerate

variable {f : Face} {n : ℕ} {i : Tone}

section
open Finset
variable {u v u' v' : Sheet} {S : Set Pt}
variable {w : W} {k : ℤ} {δ : Bool}

/-- `val` is the multiplier; `ok` says the *unmasked* fields
might be nonzero here. The shift law suffices as in any tone
product at least one tone must be primal (see `mix`). -/
structure Mask where
  val : ℤ → Bool → ℂ
  ok : ℤ → Bool → Prop
  origin : ok 0 false
  value : val 0 false = 1
  opp (k : ℤ) (δ : Bool) : val (-k) δ = star (val k δ)
  shift {k k' : ℤ} {δ : Bool} : ok k false → ok k' δ →
    ok (k+k') δ ∧ val (k+k') δ = val k false * val k' δ

namespace Mask
variable (M : Mask)

theorem mix {i j l : Tone} (e : Tone.Mix i j l) : M.ok i.k i.δ → M.ok j.k j.δ →
    M.ok l.k l.δ ∧ M.val l.k l.δ = M.val i.k i.δ * M.val j.k j.δ := by
  have d : i.δ = false ∧ l.δ = j.δ ∨ j.δ = false ∧ l.δ = i.δ := by
    have := e.d; revert this
    cases i.δ <;> cases j.δ <;> cases l.δ <;> decide
  rw [← e.k]
  rcases d with d|d
  · rw [d.1, d.2]; exact M.shift
  · rw [d.1, d.2, add_comm, mul_comm]; exact fun a b => M.shift b a

def apply (u : Sheet) : Sheet :=
  ⟨fun i => M.val i.k i.δ • coef i u⟩

theorem cell_apply : cell n k δ (M.apply u) = M.val k δ • cell n k δ u := by
  rcases scheduled n k δ with ⟨i, rfl, rfl, rfl⟩|bad
  · rw [cell_self, cell_self]; rfl
  · simp [cell_nil bad]

structure Rel (S : Set Pt) (z : Tick) (u v : Sheet) : Prop where
  low : Muted S z (fun k δ => ¬ M.ok k δ) u
  eq {i : Tone} (_ : i.tick ≤ z) {x : Pt} (_ : x ∈ S) :
    coef i v x = M.val i.k i.δ * coef i u x

variable {M}

theorem Rel.calm (p : Calm S z u) : M.Rel S z u u := by
  have iff (i : Tone) : ¬excited i.k i.δ ↔ i.k = 0 ∧ i.δ = false := by simp [excited]
  refine ⟨fun i hi b => p.hush i hi ?_, ?_⟩
  · by_contra k
    rw [iff] at k
    rw [k.1, k.2] at b
    exact b M.origin
  · intro i hi x hx
    by_cases k : excited i.k i.δ
    · rw [p.hush i hi k x hx, mul_zero]
    · rw [iff] at k
      rw [k.1, k.2, M.value, one_mul]

theorem Rel.add (p : M.Rel S z u v) (q : M.Rel S z u' v') :
    M.Rel S z (u+u') (v+v') where
  low := p.low.add q.low
  eq {i} hi {x} hx := by
    simp [p.eq hi hx, q.eq hi hx, mul_add]

theorem Rel.mul (p : M.Rel S z u v) (q : M.Rel S z u' v') :
    M.Rel S z (u*u') (v*v') where
  low := p.low.mul q.low fun _ _ _ m b => not_and_or.mp fun ⟨x, y⟩ => b (M.mix m x y).1
  eq {i} hi {x} hx := by
    simp only [coef_mul, Finset.sum_apply, Pi.mul_apply, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have m := Tone.mem_splits.mp ha
    rw [p.eq (m.le_left.trans hi) hx, q.eq (m.le_right.trans hi) hx]
    by_cases b : M.ok a.1.k a.1.δ
    · by_cases c : M.ok a.2.k a.2.δ
      · rw [(M.mix m b c).2]; ring
      · rw [q.low _ (m.le_right.trans hi) c x hx]; simp
    · rw [p.low _ (m.le_left.trans hi) b x hx]; simp

theorem Rel.ang (p : M.Rel S z u v) : M.Rel S z (angDer u) (angDer v) where
  low := p.low.ang
  eq {i} hi {x} hx := by
    simp [coef_angDer, p.eq hi hx, mul_left_comm]

theorem Rel.vec (p : M.Rel S z u v) (s : Fin 4) (o : IsOpen S) :
    M.Rel S z (f.vec s u) (f.vec s v) where
  low := p.low.vec s o
  eq {i} hi {x} hx := by
    have e : Set.EqOn (coef i v) (M.val i.k i.δ • coef i u) S := fun _ hy => p.eq hi hy
    rw [coef_vec, coef_vec, Z_germ (eq_germ e o hx), Z_eval, Z_eval, fderiv_const_smul_field]
    rfl

theorem spatial_smul (b : ℂ) : spatial n (b • w) = b • spatial n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    have e (i) : meanD i (b • w) = b • meanD i w := by
      ext
      unfold meanD pd
      simp_rw [fderiv_const_smul_field]
      exact intervalIntegral.integral_smul b _
    ext
    simp only [Pi.smul_apply, spatial, e, ih, smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

theorem inset_apply : inset (M.apply u) = M.apply (inset u) := by
  ext
  simp_rw [← cell_self, inset_cell, cell_apply, spatial_smul, inset_cell, smul_sum]

theorem ofSmooth_apply (f : Face) : f.ofSmooth (M.apply u) = M.apply (f.ofSmooth u) := by
  cases f
  · rfl
  · exact inset_apply

theorem pass (hh : h.Good) :
    Pass h (fun _ : Bool => f) (fun u => M.Rel (f.zone h) z (u false) (u true)) where
  atom r := .calm ((atom_twin hh r).calm f z)
  add := Rel.add
  mul := Rel.mul
  ang := Rel.ang
  vec s _ e := Rel.vec e s Face.open_zone

end Mask

end

/-- At every harmonic that might survive the mask, require a full
solution through its tick. -/
structure CanMask (h : Hub) (K : Scale) (z : Tick) (c : ℋ Coil) (M : ℋ Mask) : Prop where
  good : h.Good
  works (i : Tone) (_ : i.tick ≤ z) :
    Scene h K (through i.tick) c ∨ Ev (M.val i.k i.δ = 0)
  bd (k : ℤ) (δ : Bool) : K.g.Dom (M.val k δ) 1
  low (l : Strand) (i : Tone) (_ : i.tick ≤ z) :
    Ev (¬ M.ok i.k i.δ → Vanishes (l.zone h) (c l) i)

def masked (M : Mask) (c : Coil) : Coil := fun l => M.apply (c l)

variable {M : ℋ Mask}

theorem masked_coef (M : Mask) (c : Coil) (l : Strand) :
    coef i (masked M c l) = M.val i.k i.δ • coef i (c l) := rfl

theorem masked_real {l : Strand} (M : Mask) (c : Coil) (S : Set Pt)
    (e : RealTone S (c l) i ∨ M.val i.k i.δ = 0) :
    RealTone S (masked M c l) i := by
  intro x hx
  rw [masked_coef, masked_coef]
  rcases e with e|e
  · simp [M.opp, e x hx]
  · simp [M.opp, e]

theorem not_origin (e : Ev (M.val i.k i.δ = 0)) : i ≠ 0 := by
  rintro rfl
  simp [Mask.value] at e

namespace CanMask
variable (p : CanMask h K z c M)
include p

theorem read (f : Face) (r : Read) :
    Ev (M.Rel (f.zone h) z (c.read h f r) ((masked M c).read h f r)) := by
  have low : Ev (∀ l, Muted (l.zone h) z (fun k δ => ¬ M.ok k δ) (c l)) :=
    Ev.forall_finite.mpr fun l => gather (p.low l)
  evt [low] with q
  refine (Mask.pass p.good).read (pair c (masked M c)) (fun l => ?_)
    (fun l => ⟨q (.front f l), fun {_} _ {_} _ => rfl⟩) r
  change M.Rel _ z (f.ofSmooth _) (f.ofSmooth (M.apply _))
  rw [Mask.ofSmooth_apply]
  exact ⟨(q (.bg l)).lift f, fun {_} _ {_} _ => rfl⟩

theorem bg (hi : i.tick ≤ z) : Coil.Background h K (masked M c) i := by
  rcases p.works i hi with q|e
  · have b := q.bg i le_rfl
    constructor
    · intro l
      evt [b.slot l] with s
      exact ⟨masked_real _ _ _ (.inl s.1), fun t x hx => by simp [masked_coef, s.2 t x hx]⟩
    · exact fun l => (Regular.const (p.bd i.k i.δ)).mul (b.regular l)
    · intro l hin
      evt [b.base l hin] with s
      intro x hx
      rw [masked_coef, Pi.smul_apply, s x hx]
      by_cases i = 0
      · subst i; simp [Mask.value]
      · simp [zero_tickδ hin ‹_›]
  · constructor
    · intro l
      evt [e] with e
      exact ⟨masked_real _ _ _ (.inr e), fun _ x _ => by simp [masked_coef, e]⟩
    · intro l
      apply Regular.zero.congr h.open_dom
      evt [e] with e
      intro x _
      simp [masked_coef, e]
    · intro l hin
      have d := zero_tickδ hin (not_origin e)
      evt [e] with e
      intro x _
      rw [masked_coef, e]
      simp [d]

theorem stamps (f : Face) (hi : i.tick ≤ z) : Stamps h K f i (masked M c) := by
  intro l
  rcases p.works i hi with q|e
  · have s := q.stamps f i le_rfl l
    refine ⟨s.toImprint.smul p.good (p.bd _ _), fun a => ?_⟩
    evt [s.pin a] with t
    intro x hx
    rw [masked_coef, Pi.smul_apply, t hx]
    by_cases i = 0
    · subst i; simp [Mask.value]
    · simp [a.hom ‹_›]
  · apply (Stamp.zero (not_origin e)).congr
    evt [e] with e
    intro x _
    simp [masked_coef, e]

theorem cast (f : Face) : Cast h K f z (masked M c) :=
  ⟨fun _ => p.bg, fun _ => p.stamps f⟩

theorem honest (f : Face) (hi : i.tick ≤ z) : Honest h f i (masked M c) := by
  intro l
  rcases p.works i hi with q|e
  · exact (q.honest f i le_rfl l).mono fun s => masked_real _ _ _ (.inl s)
  · exact e.mono fun s => masked_real _ _ _ (.inr s)

theorem wave (f : Face) (hi : i.tick ≤ z) : Wave h f i (masked M c) := by
  intro l
  rcases p.works i hi with q|e
  · evt [q.fullWave f le_rfl l, p.read f (f.live l)] with t s
    intro x hx
    rw [s.eq hi hx, t x hx, mul_zero]
  · evt [e, p.read f (f.live l)] with t s
    intro x hx
    rw [s.eq hi hx, t, zero_mul]

theorem eik (f : Face) (hi : i.tick ≤ z) : Eik h f i (masked M c) := by
  intro B
  rcases p.works i hi with q|e
  · evt [q.eik f i le_rfl B, p.read f (.eik B),
      (q.read p.good (f := f) (i := i) le_rfl (.eik B)).plain] with t s u
    exact (t.clm u (timesCLM (M.val i.k i.δ))).congr (u.clm _) fun _ hx => (s.eq hi hx).symm
  · evt [e, p.read f (.eik B), ((p.cast f).read p.good (.eik B) _ hi).plain] with t s u
    exact .vanish u (by intro x hx; simp [s.eq hi hx, t])

/-- Apply a mask through tick `z` to a solution on the required ticks. -/
theorem scene : Scene h K (through z) (masked M c) where
  bg _ := p.bg
  stamps f _ := p.stamps f
  honest f _ := p.honest f
  wave f _ hi _ := p.wave f hi
  eik f _ := p.eik f
  seam n m δ s t k l := by
    -- If no tone at the larger order then matching is automatic by parity.
    -- Otherwise apply the hypothesis there.
    rcases scheduled (max n m) k δ with ⟨i, hi, hk, hd⟩|a
    · have hz : Tick.mk (max n m) δ ≤ z := ⟨max_le s.1 t.1, s.2⟩
      have ht : i.tick = ⟨max n m, δ⟩ := by rw [hi, hd]; rfl
      rcases p.works i (ht.symm ▸ hz) with q|e
      · rw [ht] at q
        evt [q.seam n m δ ⟨le_max_left .., le_rfl⟩ ⟨le_max_right .., le_rfl⟩ k l] with u
        simp only [masked, Mask.cell_apply]
        exact u.smul _
      · evt [e] with e
        rw [← hk, ← hd] at e
        simp only [masked, Mask.cell_apply, e, zero_smul]
        exact .zero
    · evt [(p.cast .outer).fabric.bare, (p.cast .inner).fabric.bare] with q r
      have u := (q.front l).cellwise (n := n) (δ := δ) (k := k) s
      have v := (r.front l).cellwise (n := m) (δ := δ) (k := k) t
      rcases le_total n m with e|e
      · rw [max_eq_right e] at a
        exact .mk_zero u v (term_bad u e a) (by rw [cell_nil a, term_zero]; rfl)
      · rw [max_eq_left e] at a
        exact .mk_zero u v (by rw [cell_nil a, term_zero]; rfl) (term_bad v e a)

end CanMask

def spinMask (θ : ℝ) : Mask where
  val k _ := Complex.exp (Complex.I * k * θ)
  ok _ _ := True
  origin := trivial
  value := by simp
  opp k _ := by simp [← Complex.exp_conj]
  shift _ _ := ⟨trivial, by simp [mul_add, add_mul, Complex.exp_add]⟩

def primalMask : Mask where
  val _ δ := if δ then 0 else 1
  ok _ _ := True
  origin := trivial
  value := rfl
  opp _ δ := by cases δ <;> simp
  shift _ _ := ⟨trivial, by simp⟩

def probeMask : Mask where
  val k δ := if δ = false ∨ |k| = 1 then 1 else 0
  ok k δ := δ = false → k = 0
  origin _ := rfl
  value := by simp
  opp k δ := by rw [abs_neg]; split <;> simp
  shift a b := by rw [a rfl, zero_add]; exact ⟨b, by simp⟩

theorem mask_probe (hh : h.Good)
    (quiet : Coil.PrimalRest h c z.n)
    (q : ∀ i : Tone, i.tick ≤ z → (i.δ = false ∨ |i.k| = 1) → Scene h K (through i.tick) c) :
    Coil.Works h K (Coil.probe c) z := by
  have e : Coil.probe = masked probeMask := by
    funext c l; apply Rows.ext; intro i
    rw [masked_coef]
    change (if _ then _ else _) = _
    simp only [probeMask]
    split <;> simp
  have p : CanMask h K z c probeMask := by
    refine ⟨hh, ?_, fun _ _ => Gauge.Dom.const _, ?_⟩
    · intro i hi
      by_cases a : i.δ = false ∨ |i.k| = 1
      · exact .inl (q i hi a)
      · exact .inr (Ev.all (ite_eq_right a))
    · intro l i hi
      apply evIf
      intro n
      obtain ⟨d, k⟩ := Classical.not_imp.mp n
      evt [quiet l i ⟨hi.1, d.le⟩] with a
      intro x hx
      rw [a hx, rest_fast k]
      rfl
  rw [e]
  exact p.scene.spec

end

-- end internal

public section

namespace Coil

/-- Translate all harmonics. -/
theorem Works.spin_spec (hc : Works h K c z) (hh : h.Good) (θ : ℋ ℝ) :
    Works h K (spin c θ) z := /-impl-/ by
  have p : CanMask h K z c (spinMask θ) := {
    good := hh
    works := fun _ hi => .inl (hc.scene.mono fun _ _ r => le_trans r hi)
    bd := fun k _ => Gauge.Dom.of_le (by evt []; simp [spinMask, Complex.norm_exp])
    low := fun _ _ _ => Ev.all fun b => (b trivial).elim }
  exact p.scene.spec

/-- A primal solution extends trivially by zero variation. -/
theorem Works.primal_spec {n : ℕ} (hc : Works h K c ⟨n, false⟩) (hh : h.Good) :
    Works h K c.primal ⟨n, true⟩ := /-impl-/ by
  have e : primal = masked primalMask := by
    funext c l; apply Rows.ext; intro i
    rw [masked_coef]
    change (if i.δ then _ else _) = _
    cases i.δ <;> simp [primalMask]
  have p : CanMask h K ⟨n, true⟩ c primalMask := {
    good := hh
    works := by
      intro i hi
      cases t : i.δ
      · exact .inl (hc.scene.mono fun _ _ r =>
          le_trans r (show i.tick ≤ _ from ⟨hi.1, t.le⟩))
      · exact .inr (by simp [primalMask])
    bd := fun _ _ => Gauge.Dom.const _
    low := fun _ _ _ => Ev.all fun b => (b trivial).elim }
  rw [e]
  exact p.scene.spec

/-- Restrict variation to first harmonics. -/
theorem Works.probe_spec (hc : Works h K c z) (hh : h.Good) (hp : PrimalRest h c z.n) :
    Works h K c.probe z := /-impl-/
  mask_probe hh hp fun _ hi _ => hc.scene.mono fun _ _ r => le_trans r hi

/-- Same, exploiting that at even order there is no such tone. -/
theorem Before.probe_even {n : ℕ} (hc : Before h K c ⟨n, true⟩)
    (hh : h.Good) (hp : PrimalRest h c n) (he : Even n) :
    Works h K c.probe ⟨n, true⟩ := /-impl-/ by
  refine mask_probe hh hp fun i hi s => hc.scene.mono fun _ _ r =>
    lt_of_le_of_lt r (lt_of_le_of_ne hi ?_)
  intro e
  obtain ⟨rfl, d⟩ : i.n = n ∧ i.δ = true := Tick.mk.inj e
  have t := i.admits
  have s := s.resolve_left (by simp [d])
  obtain ⟨_, he⟩ := he
  rw [abs_eq (by decide : (0 : ℤ) ≤ 1)] at s
  omega

end Coil
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
