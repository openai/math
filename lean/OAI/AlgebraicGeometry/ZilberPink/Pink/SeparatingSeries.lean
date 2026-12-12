module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PeakLaw

/-!
# Producing SeparatingForms
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set OAI.NumberTheory.Transcendence.MumfordTate PurePeriod Filter Topology Analytic

namespace Peak

variable {s : PureDomain} {L : FlagLine s} (p : Peak L) {Γ : Subgroup s.G} (w : SummableAction Γ)
variable [CManifold s.D]

include p w

lemma vector_form :
    ∃ (M : FlagLine s), ∃ f, M.VForm Γ f ∧ ∃ x, f x ≠ 0 := by
  obtain ⟨q⟩ := p.major w 1
  obtain ⟨j⟩ := s.nonempty
  have hj : coef Γ j j 1 ≠ 0 := by simp [coef]
  obtain ⟨n,hn,hey⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).eventually
    ((eventually_ge_atTop q.m).and ((p.flashes w (small_coef Γ j j) 1).eventually_ne hj))).exists
  let t := FlagLinePower.tall L n
  refine ⟨_,_,q.vector t hn j, (1 : s.G) • s.o,fun e => ?_⟩
  have a : p.reach t 1 (coef Γ j j) ((1 : s.G) • s.o) = 0 :=
    congrArg (fun A => A j) e
  rw [q.reach_eq t hn (small_coef Γ j j)] at a
  exact smul_ne_zero hey ((t.zero _).not.mpr (spark_ne _ _)) a

lemma has (x) : ∃ n, (FlagLinePower.high L n).Has Γ x := by
  obtain ⟨h,-,rfl⟩ := s.trans s.o x
  obtain ⟨q⟩ := p.major w h
  obtain ⟨n,hn,hey⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).eventually
    ((eventually_ge_atTop q.m).and ((p.flashes w (small_one Γ) h).eventually_ne one_ne_zero))).exists
  let t := FlagLinePower.tall L n
  refine ⟨n,_,q.scalar t hn,?_⟩
  rw [q.reach_eq t hn (small_one Γ)]
  exact smul_ne_zero hey ((t.zero _).not.mpr (spark_ne _ _))

lemma sep (x y) (off : ∀ k ∈ Γ, k • x ≠ y) :
    ∃ n, (FlagLinePower.high L n).Sep Γ x y := by
  obtain ⟨g,-,rfl⟩ := s.trans s.o x
  obtain ⟨h,-,rfl⟩ := s.trans s.o y
  obtain ⟨q⟩ := p.major w g
  obtain ⟨r⟩ := p.major w h
  have diag := (p.flashes w (small_one Γ) h).mul (p.flashes w (small_one Γ) g)
  have away := (p.fades_off w (small_one Γ) (h := g) h
    (fun k hk e => off _ (inv_mem hk) (inv_smul_eq_iff.mpr e.symm))).mul
    (p.fades_off w (small_one Γ) g off)
  have e := (diag.sub away).eventually_ne (show (1:ℂ)*1 - 0*0 ≠ 0 by simp)
  obtain ⟨n,nq,nr,hey⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).eventually
    ((eventually_ge_atTop q.m).and ((eventually_ge_atTop r.m).and e))).exists
  let t := FlagLinePower.tall L n
  refine ⟨n,_, ((q.scalar t nq).smul (p.raw h (2^n) (fun _ : Γ => 1) h)).sub
    ((r.scalar t nr).smul (p.raw g (2^n) (fun _ : Γ => 1) h)), ?_,?_⟩
  · rw [q.reach_eq t nq (small_one Γ),r.reach_eq t nr (small_one Γ),smul_smul,smul_smul,← sub_smul]
    exact smul_ne_zero hey ((t.zero _).not.mpr (spark_ne _ _))
  · rw [q.reach_eq t nq (small_one Γ),r.reach_eq t nr (small_one Γ),smul_comm,sub_self]

lemma glow : SeparatingForms s Γ :=
  ⟨p.vector_form w, FlagLinePower.high L,p.has w,p.sep w,
    fun _ _ => (FlagLinePower.double _).has,fun _ _ _ => (FlagLinePower.double _).sep⟩
