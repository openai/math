module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.AdjointWeights
public import OAI.AlgebraicGeometry.ZilberPink.Pink.TriangularWeights
import OAI.NumberTheory.Transcendence.Groups.Lie.Generate
import OAI.AlgebraicGeometry.ZilberPink.Pink.GroupQuotients
import OAI.NumberTheory.Transcendence.Groups.Structure.JordanGroup

/-!
# Interplay of weights and Lie actions

In a representation of the group under the type restrictions:

* the group respects W
* U acts by identity plus a map strictly lowering both colors
* in particular, any compatible real structure is a 'mirror'

We use the Groups Lie theory heavily here.

-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix DirectSum DeligneAction

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp

/-- A representation over ℂ. -/
structure AlgebraicAction (G : QGrp) (V : Type) [AddCommGroup V] [Module ℂ V] where
  act : Representation ℂ G V
  regular : CoeffRegular act

namespace AlgebraicAction
variable {G : QGrp} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (r : G.AlgebraicAction V)

def lit (h : Hodge G) : DeligneAction V where
  act := r.act.comp h.hom
  regular := r.regular.comp h.regular

variable [FiniteDimensional ℂ V] {h : Hodge G}

abbrev d := lieDeriv r.act r.regular.vRegular

lemma d_comm (g : G) (X : G.lie) (v : V) :
    r.act g (r.d X v) = r.d (G.ad g X) (r.act g v) := by
  rw [ad, adjointRep_apply, d, lieDeriv_conj, Module.End.mul_apply,
    ← Module.End.mul_apply (r.act g⁻¹), ← map_mul, inv_mul_cancel, map_one]
  rfl

lemma d_piece {i j : HodgeIndex} {X : G.lie} {v : V}
    (hX : X ∈ h.adj.piece i) (hv : v ∈ (r.lit h).piece j) :
    r.d X v ∈ (r.lit h).piece (i+j) := by
  refine (r.lit h).mem_piece.mpr fun t => ?_
  have ev : r.act (h t) v = _ := (r.lit h).mem_piece.mp hv t
  change r.act _ _ = _
  rw [r.d_comm,h.adj_mem_piece.mp hX _,ev,map_smul r.d, LinearMap.smul_apply, map_smul,
    DeligneAction.char_add, smul_smul]

lemma d_part (p : HodgeIndex → Prop) (X : G.lie) (hp : HodgeIndex → Prop) (hq : HodgeIndex → Prop)
    (hX : X ∈ part h.adj.piece p)
    (he : ∀ i, p i → h.adj.piece i ≠ ⊥ → ∀ j, hp j → hq (i+j))
    (v : V) (hv : v ∈ part (r.lit h).piece hp) :
    r.d X v ∈ part (r.lit h).piece hq := by
  refine part_induction hX ?_ (by simp) ?_
  · intro i hi Y hY
    by_cases h0 : Y = 0
    · simp [h0]
    refine part_induction hv ?_ (by simp) ?_
    · intro j hj w hw
      exact le_part _ (i+j)
        (he i hi ((Submodule.ne_bot_iff _).mpr ⟨Y,hY,h0⟩) j hj)
        (r.d_piece hY hw)
    · intro _ _ ha hb
      rw [map_add]; exact add_mem ha hb
  · intro _ _ ha hb
    rw [map_add,LinearMap.add_apply]; exact add_mem ha hb

lemma stable_W (hc : G.Conn) (ht : h.Types) (n : ℤ) :
    RepStable r.act ((r.lit h).W n) := by
  rw [G.closed.repStable_iff_lieDeriv hc r.regular]
  intro X
  refine r.d_part (fun _ => True) X _ _ (by rw [h.adj.internal.part_top]; trivial) ?_
  intro i _ hne j hj
  obtain ⟨Y,hY,h0⟩ := (Submodule.ne_bot_iff _).mp hne
  have := h.types_iff.mp ht i Y hY h0
  dsimp
  omega

lemma diff_mem {N : Subgroup (GL G.n ℂ)} (hn : N ≤ G.sub)
    (hz : ZClosed (N : Set (GL G.n ℂ))) (hc : ZConnected (N : Set (GL G.n ℂ)))
    (M P : Submodule ℂ V) (hle : P ≤ M)
    (hm : ∀ X ∈ G.slice N, ∀ v ∈ M, r.d X v ∈ P)
    (v : V) (hv : v ∈ M) (g : G) (hg : g.val ∈ N) : r.act g v - v ∈ P := by
  have hd := r.regular.comp (regular_subgroup_inclusion hn)
  have step (X : lieOf N) (w) (hw : w ∈ M) :
      lieDeriv _ hd.vRegular X w ∈ P := by
    rw [lieDeriv_comp r.act r.regular.vRegular _ (regular_subgroup_inclusion hn)]
    refine hm _ ?_ _ hw
    change (lieMap _ (regular_subgroup_inclusion hn) X).val ∈ lieOf N
    rw [coe_lieMap_inclusion]
    exact X.property
  have stable := (hz.repStable_iff_lieDeriv hc hd M).mpr
    (fun _ _ hw => hle (step _ _ hw))
  exact (hz.rep_diff_mem_iff hc hd P v).mpr
    (fun g X => step X _ (stable g hv)) ⟨g.val,hg⟩

variable {U : Subgroup (GL G.n ℂ)}

lemma lowers_W (hs : h.Shape U) (n : ℤ) :
    ∀ v ∈ (r.lit h).W n, ∀ g : G, g.val ∈ G.W →
      r.act g v - v ∈ (r.lit h).W (n-1) := by
  refine r.diff_mem (unipotentRadical_le _) G.theory.radical_closed
    (G.theory.radical_unipotent.connected G.theory.radical_closed) _ _ ((r.lit h).splits.monoW (by omega)) ?_
  rw [← hs.mid]
  intro X hX
  refine r.d_part _ X _ _ hX ?_
  intro i hi _ j hj
  dsimp; omega

lemma dims_U (hs : h.Shape U) (hle : U ≤ G.W) (hz : ZClosed (U : Set (GL G.n ℂ)))
    (g : G) (hg : g.val ∈ U) :
    (r.lit h).Dims (r.act g - 1) := by
  have hu : Unipotent U := fun _ hx => G.theory.radical_unipotent (hle hx)
  intro k v hv
  let M := part (r.lit h).piece (fun i => i.1 ≤ k.1 ∧ i.2 ≤ k.2)
  have lem : (r.lit h).piece k ≤ M := le_part _ _ ⟨le_rfl,le_rfl⟩
  refine r.diff_mem (hle.trans (unipotentRadical_le _)) hz (hu.connected hz) M _
    (part_mono _ (fun _ hi => ⟨hi.1.le, hi.2.le⟩)) ?_ v (lem hv) g hg
  rw [← hs.low]
  intro X hX
  refine r.d_part _ X _ _ hX ?_
  intro i hi hne j hj
  obtain ⟨Y,hY,h0⟩ := (Submodule.ne_bot_iff _).mp hne
  have := hs.test hY h0
  dsimp only [below, Prod.fst_add, Prod.snd_add]
  omega

lemma mirror (hs : h.Shape U)
    (hle : U ≤ G.W) (hz : ZClosed (U : Set (GL G.n ℂ)))
    (hr : ∀ s, ((G.gal cc (h s))⁻¹ * h (twist cc s.swap)).val ∈ U)
    (c : V →ₗ⋆[ℂ] V) (hc : Function.Involutive c)
    (hcc : ∀ (g : G) v, c (r.act g v) = r.act (G.gal cc g) (c v)) :
    (r.lit h).Mirror c where
  invol := hc
  compat t := by
    let u := h (twist cc t.swap)
    let g := (h t)⁻¹ * G.gal cc u
    have hg : g.val ∈ U := by
      have e : twist cc (twist cc t.swap).swap = t := by
        exact Prod.ext (Units.ext (star_star (t.1 : ℂ))) (Units.ext (star_star (t.2 : ℂ)))
      have ht := hr (twist cc t.swap)
      rw [e] at ht
      apply (inv_mem_iff (G := GL G.n ℂ)).mp
      change g⁻¹.val ∈ U
      simpa [g,_root_.mul_inv_rev] using ht
    refine ⟨_,r.dims_U hs hle hz g hg,fun v => ?_⟩
    change r.act (h t) ((r.act g - 1) (c v) + c v) = c (r.act u v)
    rw [LinearMap.sub_apply, Module.End.one_apply, sub_add_cancel, ← Module.End.mul_apply,
      ← map_mul,hcc]
    rw [show h t * g = G.gal cc u from mul_inv_cancel_left ..]
