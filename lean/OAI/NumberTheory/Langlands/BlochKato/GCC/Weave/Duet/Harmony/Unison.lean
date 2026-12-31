module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Intervals
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Ladder.Unique

/-!
# Pinning intertwiners
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open LieTheory.Langlands

open Function
open scoped RealInnerProductSpace

variable {G P : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [Group P] [TopologicalSpace P] [IsCompactLie P]
  {T : SubTor G} {S : SubTor P} {r : G → P → Prop}

variable [HWTheory.{0}] [ConnectedSpace G] [ConnectedSpace P]
  {D : Duet T S r} {A : T.Chamber} {B : S.Chamber}

namespace Duet.Harmony
variable (h : D.Harmony A B) (p : Harp A) (q : Harp B) {X : UDual G} {Y : UDual P}

def key : Ladder.Key (strings A) T.coroot (strings B) S.coroot where
  d := D.d
  root := h.stringsEquiv
  root_d _ _ := D.inner _ _
  coroot a := D.coroot (note_root a)

def Tunes (X : UDual G) (Y : UDual P) (e : X.Space →ₗ[ℂ] Y.Space) : Prop :=
  (listen p X.urep).Respects (h.key.pull (listen q Y.urep)) e

theorem performs (m : Matched r X Y) :
    ∃ e : X.Space ≃ₗ[ℂ] Y.Space, h.Tunes p q X Y e := by
  obtain ⟨v,nv,hv⟩ := p.high X
  obtain ⟨w,nw,hw⟩ := q.high Y
  let L := h.key.pull (listen q Y.urep)
  have k : L.High (A.highest X) w := by
    refine ⟨fun x => ?_,fun a => hw.up _⟩
    change (listen q Y.urep).ht (D.d x) w = _
    rw [hw.wt,← h.high m,D.inner]
  obtain ⟨e,he,_⟩ := Ladder.unique (fun a => A.strict_rho D.max _ (note_pos a))
    (p.simple X) (h.key.simple (q.simple Y)) hv k nv nw
  exact ⟨e,he⟩

def Floor : Subgroup (G × P) where
  carrier := {z | ∀ X Y e, h.Tunes p q X Y e → ∀ v, e (X.act z.1 v) = Y.act z.2 (e v)}
  one_mem' := by
    intro X Y e _ v
    rw [Prod.fst_one, Prod.snd_one, map_one,map_one]; rfl
  mul_mem' := by
    intro a b ha hb X Y e t v
    rw [Prod.fst_mul,Prod.snd_mul,map_mul,map_mul, Module.End.mul_apply,Module.End.mul_apply,
      ha X Y e t,hb X Y e t]
  inv_mem' := by
    intro a ha X Y e t v
    have k := ha X Y e t (X.act a.1⁻¹ v)
    rw [X.urep.act_apply_act_inv] at k
    rw [k,Prod.snd_inv,Y.urep.act_inv_apply_act,Prod.fst_inv]

theorem closed : IsClosed (h.Floor p q : Set (G × P)) := by
  change IsClosed {z : G × P | ∀ X Y e, h.Tunes p q X Y e → ∀ v, e (X.act z.1 v) = Y.act z.2 (e v)}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun X => isClosed_iInter fun Y => isClosed_iInter fun e =>
    isClosed_iInter fun _ => isClosed_iInter fun v =>
    isClosed_eq (e.continuous_of_finiteDimensional.comp
      ((X.urep.continuous_act v).comp continuous_fst))
      ((Y.urep.continuous_act _).comp continuous_snd)

theorem accord (z) (hz : z ∈ h.Floor p q) : Agrees r z.1 z.2 := by
  intro X Y m
  obtain ⟨e,he⟩ := h.performs p q m
  have eq : e.conj (X.act z.1) = Y.act z.2 := by
    apply LinearMap.ext
    intro v
    exact (hz X Y _ he _).trans (congrArg _ (e.apply_symm_apply v))
  change X.urep.char _ = Y.urep.char _
  rw [← X.urep.char_rep,← Y.urep.char_rep]
  change LinearMap.trace ℂ _ (X.act z.1) = LinearMap.trace ℂ _ (Y.act z.2)
  rw [← eq,LinearMap.trace_conj']

private theorem step (x : LieAlg G) (y : LieAlg P)
    (k : ∀ X Y e, h.Tunes p q X Y e → ∀ v, e (X.diffAct x v) = Y.diffAct y (e v))
    (t : ℝ) :
    (LieAlg.exp (t • x),LieAlg.exp (t • y)) ∈ h.Floor p q := by
  intro X Y e he v
  change e (X.act (LieAlg.exp _) v) = Y.act (LieAlg.exp _) (e v)
  rw [X.urep.act_exp,Y.urep.act_exp,map_smul,map_smul]
  refine exp_intertwine e _ _ (fun w => ?_) _
  change e (t • X.diffAct x w) = t • Y.diffAct y (e w)
  rw [← k X Y e he]
  exact (e.restrictScalars ℝ).map_smul _ _

theorem cartan (x : T.h) :
    (LieAlg.exp x.val,LieAlg.exp (D.d x).val) ∈ h.Floor p q := by
  simpa only [one_smul] using step h p q x.val (D.d x).val
    (fun X Y e t v => by rw [hears_h _ p,hears_h _ q,map_smul,t.ht]; rfl) 1

theorem re (a) (t : ℝ) :
    (LieAlg.exp (t • (p.e a).re),LieAlg.exp (t • (q.e (h.stringsEquiv a)).re)) ∈ h.Floor p q :=
  step h p q _ _ (fun _ _ _ k v => by rw [hears_re,hears_re,map_smul,map_sub,k.up,k.dn]; rfl) t

theorem im (a) (t : ℝ) :
    (LieAlg.exp (t • (p.e a).im),LieAlg.exp (t • (q.e (h.stringsEquiv a)).im)) ∈ h.Floor p q :=
  step h p q _ _ (fun _ _ _ k v => by rw [hears_im,hears_im,map_smul,map_add,k.up,k.dn]; rfl) t

end Duet.Harmony
end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
