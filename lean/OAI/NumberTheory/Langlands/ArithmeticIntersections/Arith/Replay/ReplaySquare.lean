module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replay.ReplayPB
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ESquare.ESquareBack
public import OAI.CategoryTheory.Langlands.TensorResolveAPI.ResolveAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LiftBundle
import OAI.NumberTheory.Langlands.ResolveLift
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful

/-!
# Coherent playback
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replay

open CategoryTheory.Langlands

open scoped Ac Topology Swing
open Filter Stalks

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {R : I → Arith}
  {T L W D : Arith} {s : Map T L} {s' : Map W D}


variable {u : ALim U R s} {v : ALim (pool U V) (raws R J) s'}

local notation "Λ" => stream U V

namespace Tape

variable (p : Tape u v)

namespace Play

variable {p} (P : p.Play)

abbrev Obj := P.F ⋙ₜ act Λ T.objT

theorem playback :
    echo u.closed v.closed ⋙ₜ v.b ⋙ₜ P.Obj ≋ₜ u.b ⋙ₜ T.objT ⋙ₜ constant Λ T.C := by
  unfold Obj
  rw [← TFun.seq_assoc v.b, ← TFun.seq_assoc]
  refine (P.echo_law.post _).trans ?_
  rw [TFun.seq_assoc, constant_act]

private theorem generic_square :
    P.Obj ⋙ₜ act Λ (T.ηT ⋙ₜ s.gT) ≋ₜ W.objT ⋙ₜ W.ηT ⋙ₜ p.wideG := by
  have a : T.objT ⋙ₜ T.ηT ≋ₜ T.genT := ⟨T.genFiberTI⟩
  have b : W.objT ⋙ₜ W.ηT ≋ₜ W.genT := ⟨W.genFiberTI⟩
  rw [Obj, TFun.seq_assoc, act_seq, ← TFun.seq_assoc, ← TFun.seq_assoc W.objT]
  exact (((a.post _).act Λ).pre _).trans (P.cell.trans (b.symm.post _))

private theorem reflect_monic {X Y : Fixed Λ T.B} {f : Mor X Y}
    (h : ((act Λ (T.genT ⋙ₜ s.gT)).map f).Monic) :
    ((act Λ T.objT).map f).Monic := by
  cases f using morElim
  exact monic_mk.mpr ((monic_mk.mp h).mono fun σ a =>
    (Bundle.monic_map_iff (X σ) (Y σ) _).mp (s.faithfulG.of_map_monic a))

private theorem relExact : W.objT.RelExact P.Obj.toAF where
  rightExact := by
    intro _ _ _ _ _ h
    exact ⟨(P.short h).exact,(P.short h).epic⟩
  mono := by
    intro X Y f h
    obtain ⟨j⟩ := P.cell.symm
    have a : ((W.genT ⋙ₜ p.wideG).map f).Monic :=
      p.wide_geo.exact.map_monic ((Bundle.monic_map_iff X Y _).mpr h)
    exact reflect_monic (a.of_iso (j.app X) (j.app Y) (j.natural f))

theorem coherent [TensorResolveAPI] :
    ∃ c : TFun W.C (Fixed Λ T.C), c.Exact ∧ W.objT ⋙ₜ c ≋ₜ P.Obj ∧
      (c ⋙ₜ eFiber Λ T) ⋙ₜ act Λ s.gT ≋ₜ W.ηT ⋙ₜ p.wideG := by
  have a : (act Λ (T.ηT ⋙ₜ s.gT)).Exact :=
    exact_map fun _ => T.exact.seq s.exactG

  have b : (W.ηT ⋙ₜ p.wideG).Exact := W.exact.seq p.wide_geo.exact
  obtain ⟨q⟩ := P.generic_square
  obtain ⟨c,hc,k,e,_⟩ := W.resolves_obj.lift_exact_over_t
    P.relExact a.rightExact b.rightExact q
  refine ⟨c,hc,⟨k⟩, ?_⟩
  rw [TFun.seq_assoc, show eFiber Λ T = act Λ T.ηT from rfl, act_seq]
  exact ⟨e⟩

theorem degree {c : TFun W.C (Fixed Λ T.C)} (hc : c.Exact)
    (k : W.objT ⋙ₜ c ≋ₜ P.Obj) (X) :
    ∀ᶠ σ in Λ, T.deg (c X σ) = W.deg X := by
  have onB (A : W.B) : ∀ᶠ σ in Λ, T.deg (c (W.obj A) σ) = W.deg (W.obj A) := by
    filter_upwards [P.stats A 0, k.iso_ae A] with σ h ⟨i⟩
    exact (T.deg_iso i).trans h.1
  obtain ⟨A,f,hf⟩ := W.resolves_obj.cover X
  have h : ShortExactA f.ker.incl f := ⟨f.ker.incl_monic, f.exact_ker,hf⟩
  have : IsBundle (W.obj A) := Bundle.isBundle A
  have := IsBundle.of_monic f.ker.incl_monic
  filter_upwards [onB A, onB (Bundle.of f.ker.obj), (shows _).short (shows _) (hc h)] with σ a b k
  apply add_left_cancel (a := W.deg f.ker.obj)
  rw [← W.deg_exact h]
  exact (congrArg (· + _) b.symm).trans ((T.deg_exact k).symm.trans a)

end Play

end Tape

/-- Playback from flat to the original limit, recovering all bundles obtained
by repeating a family along the outer index. -/
theorem replay [Serre.Available.{0}] [TensorFactorAPI.{0}] [TensorResolveAPI]
    [Coherent T] [IsDense W] [Trimmed W]
    (u : ALim U R s) (v : ALim (pool U V) (raws R J) s') :
    ∃ e : ESquare Λ W T,
      echo u.closed v.closed ⋙ₜ v.b ⋙ₜ W.objT ⋙ₜ e.c ≋ₜ u.b ⋙ₜ T.objT ⋙ₜ constant Λ T.C := by
  obtain ⟨p⟩ : Nonempty (Tape u v) := tape_exists
  obtain ⟨P⟩ := p.play
  obtain ⟨c,hc,k,⟨q⟩⟩ := P.coherent
  have hH : (c ⋙ₜ eFiber Λ T).Exact := hc.seq (exact_map (fun _ => T.exact))
  obtain ⟨g,hg,⟨j⟩⟩ := ESquare.narrow p.wide_geo hH q
  refine ⟨{
    c := c
    g := g
    fiber := j
    exactC := hc
    exactG := hg.exact
    rank := hg.length
    deg := P.degree hc k
    bundle := ?_
    tilt := ?_
  }, ((k.pre _).pre _).trans P.playback⟩
  · intro X _
    filter_upwards [k.iso_ae (Bundle.of X)] with σ ⟨i⟩
    have : IsBundle (P.Obj (Bundle.of X) σ) := Bundle.isBundle (P.F (Bundle.of X) σ)
    exact IsBundle.of_monic i.hom_monic
  · intro A x
    filter_upwards [k.iso_ae A, P.stats A x] with σ ⟨i⟩ t _
    exact (Bundle.tiltSup_iso _ _ i [] x).symm.trans t.2

/-- The only required compatibility of a map to the flat limit:
on sequences of bundles, as a functor into the coherent category. -/
theorem diagonal_return [Serre.Available.{0}] [TensorFactorAPI.{0}] [TensorResolveAPI]
    [U.CI] [Coherent T] [IsDense T] [Trimmed T] [IsDense W] [Trimmed W]
    (u : ALim U R s) (v : ALim (pool U V) (raws R J) s')
    {S : Arith} {d : Map T S} {f : Map S W} (hf : f.Strong)
    (h : echo u.closed v.closed ⋙ₜ v.b ⋙ₜ W.objT ≋ₜ u.b ⋙ₜ T.objT ⋙ₜ d.cT ⋙ₜ f.cT) :
    d.HasRet := by
  obtain ⟨e,k⟩ := replay u v
  let P := d.cT ⋙ₜ f.cT ⋙ₜ e.c
  have a : T.objT ⋙ₜ P ≋ₜ T.objT ⋙ₜ constant Λ T.C := by
    apply (roofs u).reflect
    have hh := h.post e.c
    simp only [TFun.seq_assoc] at hh
    exact hh.symm.trans k
  have hP : P.Exact := d.exactC.seq (f.exactC.seq e.exactC)
  have hc : (constant Λ T.C).Exact :=
    exact_point fun _ => by intro _ _ _ _ _ h; exact h
  obtain ⟨q⟩ := a
  obtain ⟨t,_⟩ := T.resolves_obj.lift_ti hP.rightExact hc.rightExact q
  exact ⟨_, Λ, inferInstance, inferInstance, (e.pre f hf).returned t⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replay
