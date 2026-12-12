module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FlagLineSpace
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveModelAlg
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FrameCover
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.FlagLineAlg

/-!
# A single separating FlagLine
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec AG _root_.AlgebraicGeometry.PSpace
variable {s : PureDomain} {V : PeriodQuotient s}
namespace SNCModel

variable (C : SNCModel V) (L : FlagLine s)

/-- Evaluation of Forms in SNCModel scalar units. -/
def evalSection (x : V.X) : Module.Dual ℂ (L.formSpace V.Γ) :=
  (LinearMap.proj (C.u x)).comp
    ((C.LSpace L).subtype.comp (C.formEquiv L).symm.toLinearMap)

lemma evalSection_zero (d) (f : L.formSpace V.Γ) :
    C.evalSection L (V.p d) f = 0 ↔ f.val d = 0 := by
  change C.extendSection L f.val (C.p d) = 0 ↔ _
  rw [← C.beam_zero_iff L, C.beam_extendSection (L.form f)]

lemma local_evalSection (B : HasHeckeForms V) (x : V.X) :
    ∃ t : V.X → ℂ, (∀ᶠ y in znhds x, t y ≠ 0) ∧
      ∀ f, MorphAt (fun y => C.evalSection L y f * t y) x := by
  obtain ⟨e,h⟩ := C.af B (C.u x)
  obtain ⟨i,hi⟩ : ∃ i, L.ray (e (C.u x)) i ≠ 0 := by
    by_contra! hn; exact L.ray_ne h.unit (funext hn)
  exact ⟨_, (C.openImm.morph.morphAt x).tendsto.eventually (h.ray_open hi), fun f =>
    ((h.lamp (C.hl_extendSection (L.form f))).apply i).comp (C.openImm.morph.morphAt _)⟩

private lemma uniform {D X : Type} [Var X] (p : D → X) (A : Set D) (P : ℕ → D → Prop)
    (step : ∀ n d, P n d → P (n+1) d)
    (h : ∀ d ∈ A, ∃ n, ∀ᶠ y in znhds (p d), ∀ e, p e = y → P n e) :
    ∀ᶠ n in atTop, ∀ d ∈ A, P n d := by
  let S n := {y | ∀ e, p e = y → P n e}
  let := zar X
  have k := TopologicalSpace.NoetherianSpace.isCompact (p '' A)
  have m : Monotone S := monotone_nat_of_le_succ fun n _ hy e eq => step n e (hy e eq)
  obtain ⟨n,hn⟩ := k.elim_directed_cover
    (fun n => interior (S n)) (fun _ => isOpen_interior)
    (by
      rintro _ ⟨d,hd,rfl⟩
      obtain ⟨n,t⟩ := h d hd
      exact mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr t⟩)
    (Monotone.directed_le (fun _ _ t => interior_mono (m t)))
  exact (eventually_ge_atTop n).mono fun _ t d hd =>
    m t (interior_subset (hn (mem_image_of_mem _ hd))) d rfl

include C in
private lemma persistent (B : HasHeckeForms V) {d} (h : L.Has V.Γ d) :
    ∀ᶠ y in znhds (V.p d), ∀ e, V.p e = y → L.Has V.Γ e := by
  obtain ⟨q,hq,n⟩ := h
  let f : L.formSpace V.Γ := ⟨q,hq⟩
  obtain ⟨t,ht,a⟩ := C.local_evalSection L B (V.p d)
  filter_upwards [eventually_ne (a f)
    (mul_ne_zero (mt (C.evalSection_zero L d f).mp n) (self_of_znhds ht :))] with y hy
  rintro e rfl
  exact ⟨q,hq,mt (C.evalSection_zero L e f).mpr (left_ne_zero_of_mul hy)⟩

include C in
private lemma pair (B : HasHeckeForms V) {d e}
    (h : L.Sep V.Γ d e) (k : L.Has V.Γ e) :
    ∀ᶠ y in znhds (V.p d,V.p e), ∀ a : s.D × s.D,
      (V.p a.1,V.p a.2) = y → L.Sep V.Γ a.1 a.2 := by
  obtain ⟨_,hf,ne,ze⟩ := h
  obtain ⟨_,hg,n⟩ := k
  let f : L.formSpace V.Γ := ⟨_,hf⟩
  let g : L.formSpace V.Γ := ⟨_,hg⟩
  obtain ⟨t,ht,m⟩ := C.local_evalSection L B (V.p d)
  obtain ⟨s',hs,o⟩ := C.local_evalSection L B (V.p e)
  let D (p : V.X × V.X) :=
    C.evalSection L p.2 g * C.evalSection L p.1 f - C.evalSection L p.2 f * C.evalSection L p.1 g
  have i q := (m q).comp (f := Prod.fst) (x := (V.p d,V.p e)) (morph_fst.morphAt _)
  have j q := (o q).comp (f := Prod.snd) (x := (V.p d,V.p e)) (morph_snd.morphAt _)
  have r : MorphAt (fun p => D p * (t p.1 * s' p.2)) (V.p d,V.p e) :=
    (((j g).mul (i f)).sub
      ((j f).mul (i g))).congr
        (.of_forall fun p => by dsimp [D]; ring)
  have dn : D (V.p d,V.p e) ≠ 0 := by
    dsimp only [D]
    rw [(C.evalSection_zero L e f).mpr ze,zero_mul,sub_zero]
    exact mul_ne_zero (mt (C.evalSection_zero ..).mp n) (mt (C.evalSection_zero ..).mp ne)
  filter_upwards [eventually_ne r (mul_ne_zero dn
    (mul_ne_zero (self_of_znhds ht :) (self_of_znhds hs :)))] with y hy
  rintro ⟨a,b⟩ rfl
  let k := C.evalSection L (V.p b)
  let q := k g • f - k f • g
  refine ⟨_,L.form q,mt (C.evalSection_zero L a q).mpr ?_,(C.evalSection_zero L b q).mp ?_⟩
  · unfold q
    rw [map_sub,map_smul,map_smul]
    exact left_ne_zero_of_mul hy
  · simp [q,k,mul_comm]

include C in
lemma focal (B : HasHeckeForms V) :
    ∃ L : FlagLine s, (∀ d, L.Has V.Γ d) ∧
      ∀ d e, V.p d ≠ V.p e → L.Sep V.Γ d e := by
  obtain ⟨L,h,k,m,succ⟩ := B.glow.2
  have a := uniform V.p univ (fun n => (L n).Has V.Γ) m (by
    intro d _
    obtain ⟨n,hn⟩ := h d
    exact ⟨n,persistent C _ B hn⟩)
  have b := uniform (fun p : s.D × s.D => (V.p p.1,V.p p.2))
    {p | V.p p.1 ≠ V.p p.2} (fun n p => (L n).Sep V.Γ p.1 p.2)
    (fun _ _ => succ _ _ _) (by
      rintro ⟨d,e⟩ hd
      obtain ⟨i,hi⟩ := k d e fun _ hg he => hd ((V.fiber d e).mpr ⟨_,hg,he⟩)
      obtain ⟨n,hn,le⟩ := (a.and (eventually_ge_atTop i)).exists
      have p : Monotone (fun j => (L j).Sep V.Γ d e) :=
        monotone_nat_of_le_succ (fun _ => succ _ _ _)
      exact ⟨n,pair C _ B (p le hi) (hn e trivial)⟩)
  obtain ⟨n,hn,r⟩ := (a.and b).exists
  exact ⟨_,fun d => hn d trivial,fun d e => r (d,e)⟩

end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
