module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.X.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamMass
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Power
import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Utility

/-!
# Rigidity even on many single edges
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.X

open Set Studio Gait

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : Point}

/-- Uniqueness of left stream given right stream on a single edge,
if the edge is sufficiently massive and both sides are at a tiny level. -/
def Anchored (O : Orchestra K E) (width : ℕ → ℝ) : Prop :=
  ∀ {x y : ℕ}, x ≠ y → ∀ {l : Label K}, l.Valid → width y < l.e.flip.mass →
    ∀ {w : Level}, w.tiny → ∀ {u u' v}, u ∈ ((music O w).tune x).tame →
      u' ∈ ((music O w).tune x).tame → v ∈ ((music O w).tune y).tame →
        O.Eqn x y l u v → O.Eqn x y l u' v → u = u'

/-- A valid edge with zero lag index, narrower support and large flipped mass. -/
def Strong (width : ℕ → ℝ) (y : ℕ) (l : Label K) : Prop :=
  l.Valid ∧ l.lag = 0 ∧ (∃ c h, l.e.Sash (c-0.01) (c+0.01) h) ∧ width y + 1 ≤ l.e.flip.mass

/-- Sparsely tested systems. If each vertex in `A` is tested as root
of at least one strong edge, the equations themselves improve regularity
to the slow level. -/
structure Catch (O : Orchestra K E) (width : ℕ → ℝ) : Prop where
  strong {x y : ℕ} (ne : x ≠ y) {η} (span : Span η) :
    ∃ l ∈ edges η x y (K := K), Strong width y l
  fast (A : Finset ℕ) (t : ℕ → ℕ → Set (Label K))
    (legal : ∀ x y, ∀ l ∈ t x y, x ≠ y ∧ l.Valid)
    (watch : ∀ x ∈ A, ∃ y ∈ A, ∃ l ∈ t x y, Strong width y l) (v : Level) :
    (music O v).Ready A t ∧
      ∀ z, (music O v).Solution A t z ↔ O.standard.Solution A t z

structure Locks (O : Orchestra K E) (width : ℕ → ℝ) : Prop extends Catch O width where
  left : Anchored O width

theorem Locks.right {O : Orchestra K E} {width} (h : Locks O width) (r : Recovery O)
    {x y : ℕ} (ne : x ≠ y) {l : Label K} (valid : l.Valid) (mass : width x < l.e.mass)
    {w : Level} (tiny : w.tiny) {u v v'} (hu : u ∈ ((music O w).tune x).tame)
    (hv : v ∈ ((music O w).tune y).tame) (hv' : v' ∈ ((music O w).tune y).tame)
    (p : O.Eqn x y l u v) (p' : O.Eqn x y l u v') : v = v' := by
  have t := valid.sash.flip
  rw [show -(l.c+0.06) = -l.c-0.06 by ring,show -(l.c-0.06) = -l.c+0.06 by ring] at t
  obtain ⟨s,g,e⟩ := valid_of_postcard (e:=l.e.flip) ⟨_,_,t⟩
  exact h.left ne.symm g (by rwa [e, Seam.flip_flip]) tiny hv hv' hu
    (r.reverse ne valid g w tiny hu hv e p)
    (r.reverse ne valid g w tiny hu hv' e p')

/-- One can realize heavy white edges, hence uniqueness in both directions if
`Locks` and `Recovery`. -/
theorem filled {x y : ℕ} (ne : x ≠ y) {η c s : ℝ} (span : Span η)
    (pos : 0 < s) (len : 2*s < η) (width : ℕ → ℝ) :
    ∃ l ∈ edges η x y (K := K), (∀ z, l.e z ≠ 0 ↔ |z.1.toAdd - c| < s) ∧
      width x < l.e.mass ∧ width y < l.e.flip.mass := by
  have sml : 2*s < Real.log 2 :=
    len.trans_le (span.2.trans ((show (0.08:ℝ) ≤ 1-2⁻¹ by norm_num).trans
      (Real.one_sub_inv_le_log_of_pos (by norm_num))))
  obtain ⟨e,b,v,-,set,bare,m,n⟩ := REC.high_edge_exact K c (half_pos pos) (half_lt_self pos)
    sml (max (width x) (width y) + 1) 0
  have white : White η e := by
    refine ⟨c-s,c+s,by linarith,by linarith,v.nonneg,fun z => ?_,bare⟩
    rw [set, abs_lt, mem_Ioo]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  obtain ⟨l,t,rfl⟩ := white.exists_label (span.2.trans (by norm_num))
  exact ⟨l,⟨ne,t,white⟩,set,
    (le_max_left _ _).trans_lt ((lt_add_one _).trans_le m),
    (le_max_right _ _).trans_lt ((lt_add_one _).trans_le n)⟩

open scoped ENNReal

private theorem common_radius {X : Type} [AddCommGroup X] [Module E.R X] (B : ACloud E X)
    {D} (cp : E.Compact D) (all : ∀ x ∈ D, x ∈ B.tame) {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ r, ∀ x ∈ D, B.fee x r ≤ c := by
  rcases cp with rfl|⟨x,rfl⟩
  · exact ⟨0,fun _ h => h.elim⟩
  obtain ⟨r,f⟩ := all x (MulAction.mem_orbit_self x) c hc
  refine ⟨r,?_⟩
  rintro _ ⟨m,rfl⟩
  exact (B.fee_smul ..).trans f

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
/-- Even taking a union of growth levels inside the cost condition
doesn't increase the solution set. -/
theorem Recovery.white_union {O : Orchestra K E} (h : Recovery O)
    {η} (span : Span η) {A : Finset ℕ} (many : 2 ≤ A.card) (z : O.standard.Score) :
    (O.standard.Plays A (edges η) z ∧
      ∀ c : ℝ≥0∞, 0 < c → ∃ v r, (music O v).stage.fee z r ≤ c) ↔ O.solved A z := by
  constructor
  · rintro ⟨p,g⟩
    refine (h.ready A).tame.mp ?_
    intro c hc
    have ch := ENNReal.half_pos hc.ne'
    obtain ⟨v,r,low⟩ := g _ ch
    have tame : ∀ x ∈ (classic O v η A).ball r, x ∈ (O.auditorium A).tame :=
      fun _ hx => (h.ready A).tame.mpr
        ((h.tame_classic span many v _).mp (ACloud.bounded _ hx))
    obtain ⟨s,f⟩ := common_radius _ (ACloud.compact _ _) tame ch
    refine ⟨s,(E.payBind low ?_).trans (ENNReal.add_halves c).le⟩
    intro m hit
    simp only [mul_smul]
    apply f
    rw [classic,(h.ready_classic span many v).ball]
    exact ⟨hit,O.standard.plays_move p m⟩
  · intro s
    have a := (h.white span many .slow z).mpr s
    exact ⟨a.2,fun c hc => ⟨.slow,a.1 c hc⟩⟩
