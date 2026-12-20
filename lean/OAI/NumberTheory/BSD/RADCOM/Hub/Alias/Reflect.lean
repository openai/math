module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Upgrade
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Reflect

/-!
# Reflecting candidate conditions

A Map to a candidate, equivalent on coherent and generic categories,
is strong. Pulling back along a generic aliasing (isofibration) we
get a candidate, and a trim.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Alias

open Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR Filter

variable {W V : Coh}

section
variable [W.Strict] [V.Strict] (F : Map W V) [F.c.CutSurj]
variable {A : W.C.Ob} {X : W.G.Cut}

theorem lift_reg {Y} (a : W.Bundle A) (v : V.Reg (F.c.ob A) Y) :
    ∃ X, W.Reg A X ∧ F.g.cut X = Y := by
  obtain ⟨_, u, rfl⟩ := v.lift
  obtain ⟨_, t, rfl⟩ := F.c.cut_surjT u
  rw [F.eta_cut]
  exact ⟨_, ⟨by wt, _, t, rfl⟩, rfl⟩

theorem reg_iff (a : W.Bundle A) (x : X ≤ (W.η.ob A).full) :
    W.Reg A X ↔ V.Reg (F.c.ob A) (F.g.cut X) := by
  refine ⟨F.reg, fun v => ?_⟩
  obtain ⟨_, r, e⟩ := lift_reg F a v
  rwa [← (F.g.cut_injT r.le x).mp e]

include F in
theorem reflect_dense [V.Dense] : W.Dense where
  visible h := by
    refine ⟨h, Metric.mem_closure_iff.mpr (fun ε hε => ?_)⟩
    obtain ⟨_, v, d⟩ := Metric.mem_closure_iff.mp
      ((F.host h).visible.mem_closure) ε hε
    obtain ⟨_, r, rfl⟩ := lift_reg F h.bundle v
    exact ⟨_, r, by rwa [F.dist_cut h.le r.le] at d⟩

include F in
theorem reflect_metric [V.Metric] [F.g.CutSurj] : W.Metric where
  complete := F.g.reflect_complete
  bdd b := by
    obtain ⟨c, h⟩ := Metric.bdd (F.bundle b)
    exact ⟨c, fun X x => by rw [← F.deg x]; exact h (F.reg x)⟩
  closed {A} a := by
    have c := Metric.closed (F.bundle a)
    have cont := (F.g.lipschitzOn_cut (F.g.dom_all (W.η.ob A))).continuousOn
      |>.comp continuous_fst.continuousOn
        (s := {p : W.G.Cut × ℝ | p.1 ≤ (W.η.ob A).full}) (fun _ h => h)
      |>.prodMk continuous_snd.continuousOn
    have h := cont.preimage_isClosed_of_isClosed (isClosed_le continuous_fst continuous_const) c
    refine (congrArg IsClosed ?_).mp h
    ext ⟨x,y⟩
    exact ⟨fun ⟨u,v,d⟩ =>
      let r := (reg_iff F a u).mpr v
      ⟨r, d.trans (F.deg r).le⟩, fun ⟨r,d⟩ =>
        ⟨r.le, F.reg r, d.trans (F.deg r).ge⟩⟩

def strong : Strong W V where
  toMap := F
  P_fin {A} a _ p t _ u := by
    have score (X) (r : W.Reg A X) :
        ((V.D (F.c.ob A)).penalize (p.map F.g.cut)).score (-t) (F.g.cut X) =
          ((W.D A).penalize p).score (-t) X := by
      have k : (p.map F.g.cut).loss (F.g.cut X) = p.loss X := by
        apply Finset.sum_congr rfl
        intro i _
        change p.w i * (len (F.g.cut X) - len (F.g.cut X ⊓ F.g.cut (p.tgt i))) = _
        rw [← F.g.cut_infT r.le (u i), F.len_cut r.le,
          F.len_cut (inf_le_left.trans r.le)]
      change V.deg (F.c.ob A) _ - (p.map F.g.cut).loss (F.g.cut X) - -t * len (F.g.cut X) = _
      rw [F.deg r, F.len_cut r.le, k]; rfl
    unfold Deg.P Deg.H
    apply congrArg sSup
    apply Set.Subset.antisymm
    · rintro _ ⟨_, v, rfl⟩
      obtain ⟨_, r, rfl⟩ := lift_reg F a v
      exact ⟨_, r, (score _ r).symm⟩
    · rintro _ ⟨_, r, rfl⟩
      exact ⟨_, F.reg r, score _ r⟩

end

@[instance_reducible]
def core [Reflection] [W.Strict] [V.Core] [W.G.FreeShape] (F : Map W V)
    [F.c.CutSurj] [F.g.CutSurj] : W.Core :=
  let := reflect_metric F
  let := Reflection.tilt (strong F)
  { free := inferInstance }

theorem reflect_trimmed [W.Core] [V.Core] [V.Trimmed] (F : Strong W V)
    [F.c.IsEquiv] [F.g.IsEquiv] [F.g.IsoFib] :
    W.Trimmed where
  interval X := by
    obtain ⟨_, _, _, f, b, k, o, i⟩ := Trimmed.interval (F.g.ob X)
    obtain ⟨_, a, rfl⟩ := (Strong.WeakTrim.of_equiv F).bundle b.bundle
    have u := b.le
    rw [F.eta_ob] at u o
    obtain ⟨_, t, rfl⟩ := F.g.cut_surjT (k.trans u)
    obtain ⟨_, v, rfl⟩ := F.g.cut_surjT u
    rw [← F.g.ob_cellT t v] at o
    obtain ⟨_, p, rfl⟩ := F.g.arr_surjT o
    exact ⟨_, _, _, _, ⟨a, v⟩, (F.g.cut_le_cutT t v).mp k, p,
      (F.g.iso_arr_iffT _).mp i⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Alias
