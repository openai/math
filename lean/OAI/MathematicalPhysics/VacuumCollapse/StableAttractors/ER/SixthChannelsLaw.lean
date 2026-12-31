module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsRepeat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear

/-!
# Locality, shifts, repeated versus single law

`Match D τ u v`: the fields agree, as germs on `D`, after shifting
the first one. This is preserved by any local operations on fields
that commute with time shifts. If feedback also propagates matching,
and base settings match, matching goes through residuals.

Typical applications: `Channels.localize`, `Seamed.localize`,
`Seamed.start`, `Periodic.move`. For seamed settings with Λ=0,
the repeated and single laws agree on the closed first block:
`(hs.start hz).F (Match.refl u)` gives germ agreement of the
residuals there. In the periodic case the linearized residual of the
repeated law commutes with period shifts:
`((hp.move t hpos m).linF (Match.shifted u) (Match.shifted v)).shift_eq`.
No regularity assumptions on inputs.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open Set Filter Topology

variable {D : Set (X 4)} {τ : ℝ}
variable {E : Type}

/-- Agreement as ambient germs: on `D` for the second field,
on the time-translate by `τ` of that region for the first. -/
def Match (D : Set (X 4)) (τ : ℝ) (u v : X 4 → E) : Prop :=
  ∀ x ∈ D, shift τ u =ᶠ[𝓝 x] v

/-- Match the fields of the effective settings. -/
structure FrozenLink (D : Set (X 4)) (τ : ℝ) (s s' : Frozen) : Prop where
  a : Match D τ s.a s'.a
  lam : Match D τ s.lam s'.lam
  f : Match D τ s.f s'.f

/-- Base fields match; feedback maps send matching inputs to matching
outputs. Allows comparing different laws or expressing a law's locality. -/
structure LawLink (D : Set (X 4)) (τ : ℝ) (s s' : Law) : Prop where
  base : FrozenLink D τ s.base s'.base
  ia : ∀ {u v}, Match D τ u v → Match D τ (s.ia u) (s'.ia v)
  cap : ∀ {u v}, Match D τ u v → Match D τ (s.cap u) (s'.cap v)
  ic : ∀ {u v}, Match D τ u v → Match D τ (s.ic u) (s'.ic v)
  /-- Offsets need not agree for Λ=0. -/
  offsets : (∀ {u v}, Match D τ u v → Match D τ (s.ilog u) (s'.ilog v))
    ∨ (s.base.lam = 0 ∧ s'.base.lam = 0)

namespace Match

variable {F H : Type}

variable {u v : X 4 → E}

theorem of_eq (h : shift τ u = v) : Match D τ u v :=
  fun _ _ => h ▸ EventuallyEq.rfl

theorem refl (u : X 4 → E) : Match D 0 u u := of_eq (shift_zero _)

theorem shifted (u : X 4 → E) : Match D τ u (shift τ u) := of_eq rfl

theorem at0 (h : Match D 0 u v) {x} (hx : x ∈ D) : u =ᶠ[𝓝 x] v := by
  simpa only [shift_zero] using h x hx

theorem eqOn (h : Match D 0 u v) : EqOn u v D :=
  fun _ hx => (h.at0 hx).self_of_nhds

theorem shift_eq (h : Match univ τ u v) : shift τ u = v :=
  funext fun x => (h x trivial).self_of_nhds

theorem mono (h : Match D τ u v) {D' : Set (X 4)} (hs : D' ⊆ D) :
    Match D' τ u v := fun x hx => h x (hs hx)

theorem zero [Zero E] : Match D τ (0 : X 4 → E) 0 := of_eq rfl

theorem map (h : Match D τ u v) (f : E → F) :
    Match D τ (fun x => f (u x)) (fun x => f (v x)) :=
  fun x hx => (h x hx).mono fun _ => congrArg f

theorem map₂ (h : Match D τ u v) {a b : X 4 → F} (ha : Match D τ a b)
    (f : E → F → H) :
    Match D τ (fun x => f (u x) (a x)) (fun x => f (v x) (b x)) :=
  fun x hx => ((h x hx).and (ha x hx)).mono fun _ hy => congrArg₂ f hy.1 hy.2

theorem add [Add E] (h : Match D τ u v) {a b} (ha : Match D τ a b) :
    Match D τ (u+a) (v+b) := h.map₂ ha (· + ·)

theorem sub [Sub E] (h : Match D τ u v) {a b} (ha : Match D τ a b) :
    Match D τ (u-a) (v-b) := h.map₂ ha (· - ·)

theorem pair (h : Match D τ u v) {a b : X 4 → F} (ha : Match D τ a b) :
    Match D τ (fun x => (u x, a x)) (fun x => (v x, b x)) :=
  h.map₂ ha Prod.mk

theorem pi {ι : Type} [Finite ι] {u v : X 4 → ι → E}
    (h : ∀ i, Match D τ (fun x => u x i) (fun x => v x i)) :
    Match D τ u v := by
  intro x hx
  have q : ∀ᶠ y in 𝓝 x, ∀ i, shift τ u y i = v y i :=
    eventually_all.mpr fun i => h i x hx
  exact q.mono fun _ => funext

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pd (h : Match D τ u v) (i) : Match D τ (pd i u) (pd i v) := by
  intro x hx
  rw [← pd_shift]
  exact pd_congr_ev i (h x hx)

theorem grad (h : Match D τ u v) : Match D τ (grad4 u) (grad4 v) :=
  pi fun i => h.pd i

theorem hes (h : Match D τ u v) : Match D τ (hes4 u) (hes4 v) :=
  pi fun i => pi fun j => (h.pd j).pd i

end Match

namespace FrozenLink

variable {s s' ds ds' : Frozen}
variable (l : FrozenLink D τ s s')
include l

theorem data : Match D τ s.data s'.data :=
  ((l.a.pair l.a.grad).pair l.lam).map₂ l.f fun p =>
    Data.mk p.1.1 p.1.2 p.2

variable {g g' h h' : TenF} {v v' : VecF}
variable (hg : Match D τ g g')
include hg

theorem input : Match D τ (s.input g) (s'.input g') :=
  ((hg.pair hg.grad).pair hg.hes).map₂ l.data fun p =>
    Inp.mk p.1.1 p.1.2 p.2

theorem C : Match D τ (s.C g) (s'.C g') :=
  (l.input hg).map fun j => j.C j.u

theorem ein : Match D τ (s.ein g) (s'.ein g') :=
  (l.input hg).map fun j => j.ein j.u

theorem stress : Match D τ (s.stress g) (s'.stress g') :=
  (l.input hg).map fun j => j.stress j.u

theorem F : Match D τ (s.F g) (s'.F g') :=
  (l.input hg).map fun j => j.F j.u j.r

theorem B (hv : Match D τ v v') : Match D τ (s.B g v) (s'.B g' v') :=
  (l.input hg).map₂ (hv.pair hv.grad) fun j p => Raw.B j.g j.u j.a p.1 p.2

theorem J (hv : Match D τ v v') : Match D τ (s.J g v) (s'.J g' v') :=
  (l.input hg).map₂ (hv.pair hv.grad) fun j p => Raw.J j.g j.p j.z p.1 p.2

theorem div (hh : Match D τ h h') : Match D τ (s.div g h) (s'.div g' h') :=
  (l.input hg).map₂ (hh.pair hh.grad) fun j p =>
    Raw.div j.u (Raw.gamma j.u (Raw.physD j.g j.p j.z)) p.1 p.2

theorem xF (hv : Match D τ v v') : Match D τ (s.xF g v) (s'.xF g' v') :=
  (l.input hg).map₂ ((hv.pair hv.grad).pair hv.hes) fun j p =>
    j.xF j.u j.r p.1.1 p.1.2 p.2

theorem cF (hv : Match D τ v v') : Match D τ (s.cF g v) (s'.cF g' v') :=
  (l.input hg).map₂ ((hv.pair hv.grad).pair hv.hes) fun j p =>
    j.cF j.u j.r p.1.1 p.1.2 p.2

variable (ld : FrozenLink D τ ds ds') (hh : Match D τ h h')
include ld hh

theorem varC : Match D τ (s.varC g ds h) (s'.varC g' ds' h') :=
  (l.input hg).map₂ (ld.input hh) fun j => j.linC j.u

theorem varEin : Match D τ (s.varEin g ds h) (s'.varEin g' ds' h') :=
  (l.input hg).map₂ (ld.input hh) fun j => j.linEin j.u

theorem varStress : Match D τ (s.varStress g ds h) (s'.varStress g' ds' h') :=
  (l.input hg).map₂ (ld.input hh) fun j => j.linStress j.u

theorem varF : Match D τ (s.varF g ds h) (s'.varF g' ds' h') :=
  (l.input hg).map₂ (ld.input hh) fun j => j.linF j.u j.r

end FrozenLink

private theorem pre_lam_zero {s : Law} (h : s.base.lam = 0) (u) : (s.pre u).lam = 0 := by
  funext x
  simp [Law.pre, h]

private theorem varPre_lam_zero {s : Law} (h : s.base.lam = 0) (u v) :
    (s.varPre u v).lam = 0 := by
  funext x
  simp [Law.varPre, pre_lam_zero h]

namespace LawLink

variable {s s' : Law} {g g' h h' : TenF} {v v' : VecF}
variable (l : LawLink D τ s s') (hg : Match D τ g g')
include l hg

theorem pre : FrozenLink D τ (s.pre g) (s'.pre g') := by
  refine ⟨l.base.a.add (l.ia hg), ?_, l.base.f.add (l.cap hg)⟩
  rcases l.offsets with h | ⟨h, h'⟩
  · exact l.base.lam.map₂ (h hg) fun x y => x * Real.exp (2*y)
  · rw [pre_lam_zero h, pre_lam_zero h']; exact .zero

theorem C : Match D τ (s.C g) (s'.C g') :=
  (l.pre hg).C hg

theorem B (hv : Match D τ v v') : Match D τ (s.B g v) (s'.B g' v') :=
  ((l.pre hg).B hg hv).add (l.ic hv)

theorem J (hv : Match D τ v v') : Match D τ (s.J g v) (s'.J g' v') :=
  (l.pre hg).J hg hv

theorem freeze : FrozenLink D τ (s.freeze g) (s'.freeze g') :=
  ⟨(l.pre hg).a, (l.pre hg).lam, (l.pre hg).f.sub (l.ic (l.C hg))⟩

theorem stress : Match D τ (s.stress g) (s'.stress g') :=
  (l.freeze hg).stress hg

theorem F : Match D τ (s.F g) (s'.F g') :=
  (l.freeze hg).F hg

theorem xF (hv : Match D τ v v') : Match D τ (s.xF g v) (s'.xF g' v') :=
  ((l.freeze hg).xF hg hv).add
    (hg.map₂ (l.ia (l.J hg hv)) fun x a =>
      normalizer x • Raw.mv (invTen x) (Raw.b a))

theorem cF (hv : Match D τ v v') : Match D τ (s.cF g v) (s'.cF g' v') :=
  ((l.freeze hg).cF hg hv).sub
    (hg.map₂ ((l.freeze hg).div hg (l.ic hv)) fun x d => (2 * normalizer x) • d)

variable (hh : Match D τ h h')
include hh

theorem varPre : FrozenLink D τ (s.varPre g h) (s'.varPre g' h') := by
  refine ⟨l.ia hh, ?_, l.cap hh⟩
  rcases l.offsets with eqn | ⟨h₁, h₂⟩
  · exact (l.pre hg).lam.map₂ (eqn hh) fun x y => 2 * x * y
  · rw [varPre_lam_zero h₁, varPre_lam_zero h₂]; exact .zero

theorem linC : Match D τ (s.linC g h) (s'.linC g' h') :=
  (l.pre hg).varC hg (l.varPre hg hh) hh

theorem varFreeze : FrozenLink D τ (s.varFreeze g h) (s'.varFreeze g' h') :=
  ⟨(l.varPre hg hh).a, (l.varPre hg hh).lam,
    (l.cap hh).sub (l.ic (l.linC hg hh))⟩

theorem linStress : Match D τ (s.linStress g h) (s'.linStress g' h') :=
  (l.freeze hg).varStress hg (l.varFreeze hg hh) hh

theorem linF : Match D τ (s.linF g h) (s'.linF g' h') :=
  (l.freeze hg).varF hg (l.varFreeze hg hh) hh

end LawLink

theorem FrozenLink.refl (s : Frozen) : FrozenLink D 0 s s :=
  ⟨.refl _, .refl _, .refl _⟩

theorem Match.at0_iff {u v : X 4 → E} :
    Match D 0 u v ↔ ∀ x ∈ D, u =ᶠ[𝓝 x] v := by
  simp only [Match, shift_zero]

variable {s : Settings} {d t P : ℝ} {k : ℕ∞} {W : Set (X 4)}

section Channels
variable {ι : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {cs : List (Channel ι E)} {u v : X 4 → ι → ℝ}

theorem ChannelsOn.localize (h : ChannelsOn k W d cs)
    (hD : ∀ x ∈ D, sampleSet W d x ⊆ D) (hu : Match D 0 u v) :
    Match D 0 (response cs u) (response cs v) :=
  Match.at0_iff.mpr fun x hx => h.germ_congr (hu.eqOn.mono (hD x hx))

theorem RepeatOn.localize (h : RepeatOn k W d t P cs)
    (hD : ∀ x ∈ D, repeatSample P W d x ⊆ D) (hu : Match D 0 u v) :
    Match D 0 (responseRep t P cs u) (responseRep t P cs v) :=
  Match.at0_iff.mpr fun x hx => h.germ_congr (hu.eqOn.mono (hD x hx))

theorem RepeatOn.to_single (h : RepeatOn k W d t P cs)
    (m : ℤ) (hD : ∀ x ∈ D, sampleSet W d x ⊆ D)
    (hw : ∀ x ∈ D, x 0 ∈ Icc t (t+P)) (hu : Match D (m*P) u v) :
    Match D (m*P) (responseRep t P cs u) (response cs v) := by
  intro x hx
  rw [← responseRep_shift cs h.pos]
  exact (h.base _ (hw x hx)).trans (h.toChannelsOn.germ_congr
    (fun y hy => (hu y (hD x hx hy)).self_of_nhds))

end Channels

namespace Settings

theorem Channels.localize (h : s.Channels k W d)
    (hD : ∀ x ∈ D, sampleSet W d x ⊆ D) : LawLink D 0 s.law s.law :=
  ⟨.refl _, h.auxCh_on.localize hD, h.cap_on.localize hD,
    h.constraint_on.localize hD, .inl (h.scale_on.localize hD)⟩

theorem Seamed.localize (h : s.Seamed k W d t P)
    (hD : ∀ x ∈ D, repeatSample P W d x ⊆ D) :
    LawLink D 0 (s.repeated t P) (s.repeated t P) :=
  ⟨.refl _, h.aux.localize hD, h.cap.localize hD,
    h.constraint.localize hD, .inl (fun _ => .zero)⟩

theorem lam_zero (hz : s.Lambda = 0) : s.base.lam = 0 := by
  funext x
  exact (congrArg (· * _) hz).trans (zero_mul _)

theorem Periodic.grad (hp : s.Periodic P) :
    shift P (grad4 s.ell) = grad4 s.ell := by
  obtain ⟨a, ha⟩ := hp.ell
  rw [← grad4_shift, funext ha]
  funext x i
  simp [grad4, pd]

theorem Periodic.base_a (hp : s.Periodic P) :
    shift P s.base.a = s.base.a :=
  let g : Match univ P (grad4 s.ell) (grad4 s.ell) := Match.of_eq hp.grad
  (((g.pair (.of_eq hp.conn)).pair (.of_eq hp.T)).map₂ (.of_eq hp.b)
    fun p => Raw.aux p.1.1 p.1.2 p.2).shift_eq

theorem Periodic.base (hp : s.Periodic P) (m : ℤ) :
    FrozenLink D (m*P) s.base s.base :=
  ⟨.of_eq (shift_periods hp.base_a m), lam_zero hp.Lambda ▸ Match.zero,
    .of_eq (shift_periods hp.f m)⟩

/-- The repeated laws commute with period shifts exactly, globally,
even without regularity, support or integrability assumptions. -/
theorem Periodic.move (hp : s.Periodic P) (t) (hpos : 0 < P) (m : ℤ) :
    LawLink univ (m*P) (s.repeated t P) (s.repeated t P) := by
  refine ⟨hp.base m, ?_, ?_, ?_, .inl fun _ => .zero⟩
  all_goals
    intro u v h
    rw [← h.shift_eq]
    exact Match.of_eq (responseRep_shift _ hpos m _).symm

namespace Seamed

variable (h : s.Seamed k W d t P)
include h

private theorem to_single_aux (m : ℤ)
    (hD : ∀ x ∈ D, sampleSet W d x ⊆ D) (hw : ∀ x ∈ D, x 0 ∈ Icc t (t+P))
    (hz : s.Lambda = 0) (hb : FrozenLink D (m*P) s.base s.base) :
    LawLink D (m*P) (s.repeated t P) s.law :=
  ⟨hb, h.aux.to_single m hD hw, h.cap.to_single m hD hw,
   h.constraint.to_single m hD hw, .inr ⟨lam_zero hz, lam_zero hz⟩⟩

/-- Restrict to any region of the m-th block closed under readings,
compared to the single law on the corresponding base region. -/
theorem local_block (hp : s.Periodic P) (m : ℤ)
    (hD : ∀ x ∈ D, sampleSet W d x ⊆ D) (hw : ∀ x ∈ D, x 0 ∈ Icc t (t+P)) :
    LawLink D (m*P) (s.repeated t P) s.law :=
  h.to_single_aux m hD hw hp.Lambda (hp.base m)

/-- Repeated-single comparison as germs through both seams of
any translated block. -/
theorem block (hp : s.Periodic P) (m : ℤ) :
    LawLink {x | x 0 ∈ Icc t (t+P)} (m*P) (s.repeated t P) s.law :=
  h.local_block hp m (fun _ _ y hy => Ioo_subset_Icc_self (h.window y hy.1)) (fun _ => id)

/-- On the first block periodicity isn't needed. Λ=0 matters because
`ilog` (primitive not gradient) isn't included in the repeated law. -/
theorem start (hz : s.Lambda = 0) :
    LawLink {x | x 0 ∈ Icc t (t+P)} 0 (s.repeated t P) s.law := by
  have h0 : (↑(0 : ℤ) : ℝ) * P = 0 := by simp
  exact h0 ▸ h.to_single_aux 0 (fun _ _ y hy => Ioo_subset_Icc_self (h.window y hy.1))
    (fun _ => id) hz (h0 ▸ FrozenLink.refl _)

end Seamed
end Settings

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
