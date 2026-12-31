module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Locate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Purse
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Purse.Toll
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
# Warranty by spanning
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

namespace Purse

open Lab Supply
variable {I : Type} {U : UFrame I} {G : Galaxy g K}
variable {f : Purse U G} {i : ℕ} (h : f.Valid i)
variable (p : ∀ A : Face, A → ℂ) (hp : ∀ A, p A ∈ A.cone.tube)
variable (q : Pole g K)
variable {b : Spark g} (hb : b.Short) (hi : b.slot = i)

variable (f b) in
/-- State with guaranteed budget over the runway. -/
def Assured (u : (q.orbit G).V) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ k v, q.Runway G k v →
    (f.budget p).All q v (q.atLag k b) (q.back G k u) (L / q.amp k v)

include h hp hb hi

private lemma triangle {k v n} (ss : q.Site k v) (hn : 0 < (n:ℕ)) :
    f.Triangle q v ((q.atLag k b).palette U) ((n:ℝ) • p b.face) :=
  h.triangle ss.fresh (hi ▸ (ss.plain hb).abs_pal)
    (scale_in (hp b.face) (by exact_mod_cast hn))

private lemma shifted {l} (hl : l ∈ (q.spanChoice G).basis) :
    f.Assured p q b (q.z G l) := by
  obtain ⟨a,ha⟩ := exists_fresh hb
  obtain ⟨L,hL,cost⟩ := h.raw q ha.short (ha.slot.trans hi)
  obtain ⟨C,hC,toll⟩ := h.toll (a := b) (b := q.atLag l a)
    ha.disjoint.symm hi (ha.slot.trans hi) (hp b.face) (Lab.base_mem a.face.cone)
  refine ⟨C * L * g.amp (q.lag l), mul_pos (mul_pos hC hL) (g.amp_pos _), ?_⟩
  intro k v here
  have later := here.later l hl
  have e : (q.atLag l a).atTurn (q.lag k) = q.atLag (k+l) a := by
    simp only [Pole.atLag,Pole.lag,Spark.atTurn_atTurn,Lists.highLag_add,add_comm]
  have alpha : q.amp (k+l) v = q.amp k v / g.amp (q.lag l) := by
    rw [Pole.amp, Pole.lag, Lists.highLag_add, ← sub_sub, g.amp_sub]
    rfl
  have ee : C * L * g.amp (q.lag l) / q.amp k v = C * (L / q.amp (k+l) v) := by
    rw [alpha, div_div_eq_mul_div]
    ring
  rw [q.back_z, ee]
  have wage := cost _ _ later
  rw [← e] at wage
  intro n hn
  rw [mul_div_assoc]
  apply toll here.site.fresh (here.site.plain hb) (e.symm ▸ later.plain ha.short)
    (by exact_mod_cast hn) (div_pos (div_pos hL (q.amp_pos ..)) (by positivity))
  exact wage n hn

private lemma zero : f.Assured p q b 0 := by
  refine ⟨1,one_pos,fun k v here n hn => ?_⟩
  rw [map_zero]
  have t := triangle h p hp q hb hi here.site hn
  exact t.mono t.zero (div_pos (div_pos one_pos (q.amp_pos ..)) (by positivity)).le

lemma Valid.assured (u) : f.Assured p q b u := by
  have hu := SetLike.ext_iff.mp (q.spanChoice G).span u |>.mpr Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨l,hl,rfl⟩ := m
    exact shifted h p hp q hb hi hl
  | zero => exact zero h p hp q hb hi
  | add x y _ _ hx hy =>
    obtain ⟨L,hL,u⟩ := hx
    obtain ⟨M,hM,w⟩ := hy
    refine ⟨L+M, add_pos hL hM, fun k v here n hn => ?_⟩
    rw [map_add,add_div,add_div]
    exact (Purse.triangle h p hp q hb hi here.site hn).add (u _ _ here _ hn) (w _ _ here _ hn)
  | smul a x _ hx =>
    obtain rfl|ha := eq_or_ne a 0
    · rw [zero_smul]
      exact zero h p hp q hb hi
    obtain ⟨L,hL,u⟩ := hx
    refine ⟨‖a‖*L, mul_pos (norm_pos_iff.mpr ha) hL, fun k v here n hn => ?_⟩
    rw [map_smul, mul_div_assoc, mul_div_assoc]
    exact (Purse.triangle h p hp q hb hi here.site hn).smul (u _ _ here _ hn) a

omit hb hi in
theorem Valid.warrant : (f.budget p).Warrant i :=
  fun q _ hb hi u => assured h p hp q hb hi u

end Purse
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
