module

public import OAI.NumberTheory.BSD.RADCOM.C10.First.Lower
public import OAI.NumberTheory.BSD.RADCOM.C10.Rec.WingReturn
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Lift
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Rank
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Cost
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic
import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis

/-!
# Rotor secants at a stage

Integrate the rotor inequalities, then return the turned template to
an extension of the original stage.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Wing

variable {s : Kit} {Ω : Samples} {D C : Type} {a : D → C}
variable [Fintype D] (S : Stage s Ω a)

@[expose] public def cost (U : S.Tpl) (t : ℝ) : ℝ :=
  ∑ i : D, S.F 0 (QMat.unitCol i) U t t

@[instance_reducible] def frame : Frame D :=
  ⟨S.I,S.P,S.B,S.X,S.legal⟩

lemma base (z : ℝ) : S.base (z • 1) = S.X + z • S.B.cov := by
  rw [Geo.base,HMat.smul_push,HMat.one_push]

def split : (frame S).Split a :=
  ⟨S.pos,S.c,S.pins,S.X_color,S.B_color⟩

variable {S} {T : Stage s Ω a}

def frameExt (e : S.Ext T) : Ext (frame S) (frame T) 0 :=
  ⟨e.geo.pe,e.geo.free,by rw [zero_smul,add_zero]; exact e.geo.X_eq,e.geo.B_eq⟩

omit [Fintype D] in
lemma pad_cont {f g : Frame D} {z} (e : Ext f g z) (u : Ω → HMat f.I) (hu : Continuous u) :
    ∀ i j, Continuous (fun ω => e.pad (u ω) i j) := by
  apply (HMat.continuous_iff_apply (f := fun ω => e.pad (u ω))).mp
  unfold Ext.pad
  exact (HMat.pullL (QMat.select e.pe.anc)).continuous.comp hu

variable {p : Params D} (r : Rotor s (frame S) p.z)

@[instance_reducible]
def rotorStage : Stage s Ω a where
  I := r.plane.I
  P := r.plane.P
  pos := (r.split (split S)).choose.pos
  c := (r.split (split S)).choose.c
  X := r.plane.X
  noise ω := r.ext.pad (S.noise ω)
  B := r.plane.B
  pins := (r.split (split S)).choose.pins
  X_color := (r.split (split S)).choose.X_color
  B_color := (r.split (split S)).choose.B_color
  noise_nonneg ω := HMat.pull_nonneg (S.noise_nonneg ω) _
  noise_cont := pad_cont r.ext _ S.continuous_noise
  legal := r.plane.legal
  toScale := S.tensor r.W r.pos

def rotorExt : (S.shift p.z p.z_pos.le).Ext (rotorStage r) where
  geo := {
    pe := r.ext.pe
    free := r.ext.free
    color := (r.split (split S)).choose_spec
    X_eq := r.ext.X_eq.trans (base S p.z).symm
    B_eq := r.ext.B_eq
    noise_eq := fun _ => rfl
  }
  amp := .tensor _ _ r.pos

lemma rotorLift (U : S.Tpl) : (rotorExt r).lift U = r.lift U :=
  Term.fat_tensor (U.lift r.ext.pe) r.W

lemma rotorCov (ω) (z : ℝ) : (rotorStage r).cov (z • 1) ω = r.cov (S.noise ω) z := by
  rw [Geo.cov, base]; rfl

lemma descend {r' x : ℝ} {f : Ω → ℝ} (h : Spread Ω r' x f)
    (r d : ℝ) (hd : 0 < d) (e : r' = r*d) :
    Spread Ω r x (fun ω => f ω / d) :=
  ⟨h.integrable.div_const _, by
    rw [MeasureTheory.integral_div, ← h.eq, e, ← mul_assoc, mul_div_cancel_right₀ _ hd.ne']⟩

lemma ascend {r x : ℝ} {f : Ω → ℝ} (h : Spread Ω r x f)
    (r' d : ℝ) (e : r' = r*d) :
    Spread Ω r' x (fun ω => d * f ω) :=
  ⟨h.integrable.const_mul _, by
    rw [MeasureTheory.integral_const_mul, ← h.eq, e]; ring⟩

variable [s.Law] {r} {t : ℝ} {e : S.Ext T} {U : S.Tpl}
variable (g : ∀ ω, Good p t (frameExt e) r (S.noise_nonneg ω) U)
include g

lemma close (V : S.Tpl) :
    (rotorStage r).dist 0 (r.turn U) ((rotorExt r).lift V) ≤
      S.dist 0 U V + (S.ρ 0 V - S.ρ (p.z • 1) V) + p.ε * S.total := by
  refine Spread.le S.r_pos (descend
    ((rotorStage r).spread_dist (rotorStage r).zero_mem_dom _ _) _ _ r.pos rfl)
    (((S.spread_dist S.zero_mem_dom U V).add
      ((S.spread_ρ S.zero_mem_dom V).sub (S.spread_ρ (S.smul_one_mem_dom p.z_pos.le) V))).add
      (S.spread_total.const_mul _)) ?_

  intro ω
  have hc := rotorCov r ω 0
  rw [zero_smul] at hc
  rw [rotorLift, hc, Geo.cov, Geo.base_zero, Geo.cov, base]
  exact (g ω).close V

lemma initial :
    (rotorStage r).ρ 0 (r.turn U) ≤ S.ρ 0 U + p.ε * S.total := by
  have h := close g U
  rw [S.dist_self, zero_add] at h
  have hz := (rotorStage r).zero_mem_dom
  have hm := (rotorStage r).ρ_mono hz
  have d := (sub_le_sub (hm le_sup_left) (hm inf_le_right)).trans
    (show (rotorStage r).dist 0 _ _ ≤ _ from h)
  rw [(rotorExt r).ρ_lift hz, S.shift_ρ, add_zero] at d
  linarith

omit g in
lemma spread_cost (T : Stage s Ω a) (V : T.Tpl) {b : ℝ} (hb : 0 ≤ b) :
    Spread Ω T.r (cost T V b) (fun ω => (frame T).cost (T.cov 0 ω) b V) :=
  Spread.sum _ fun _ _ => T.spread_F T.zero_mem_dom _ V hb hb

lemma secant (ht : p.t < t) (V : T.Tpl) :
    (rotorStage r).ρ 0 (r.turn U) - (rotorStage r).ρ ((p.δ - p.z) • 1) (r.turn U) ≤
      p.δ * (1+p.c) * (p.bound s * cost T V t - (p.bound s - 1) * cost T V p.t) +
      (1+p.bound s) * T.dist 0 (e.lift U) V + 2*p.ε * S.total := by
  have h := ((S.spread_ρ S.zero_mem_dom U).sub
    (descend ((rotorStage r).spread_ρ
      ((rotorStage r).smul_one_mem_dom (sub_nonneg.mpr p.z_lt.le)) (r.turn U)) _ _ r.pos rfl)).sub
    (S.spread_total.const_mul p.ε)

  have k := Spread.le T.r_pos (ascend h _ _ e.amp.r_eq)
    (((((spread_cost T V (p.t_nonneg.trans ht.le)).const_mul (p.bound s)).sub
      ((spread_cost T V p.t_nonneg).const_mul (p.bound s - 1))).const_mul
      (p.δ * (1 + p.c))).add
      ((T.spread_dist T.zero_mem_dom (e.lift U) V).const_mul (1+p.bound s)))
    (fun ω => by
      rw [rotorCov, Geo.cov, Geo.base_zero, Geo.cov, Geo.base_zero, e.geo.noise_eq]
      exact (g ω).loss e.amp.toFat V)
  linear_combination k + initial g

omit g in
/-- Integrated rotor secant. The higher penalty is chosen before the
comparison term and even before its extension. -/
public lemma returned_secant [s.RotorLaw] [s.WingReturn]
    (S : Stage s Ω a) (p : Params D) (U : S.Tpl) :
    ∃ t > p.t, ∀ {T : Stage s Ω a} (e : S.Ext T) (V : T.Tpl),
      ∃ (A : Stage s Ω a) (f : S.Ext A) (Y : A.Tpl),
        (∀ W : S.Tpl, A.dist 0 Y (f.lift W) ≤ S.dist 0 U W +
          2 * (S.ρ 0 W - S.ρ (p.z • 1) W) + p.ε * S.total) ∧
        A.ρ 0 Y - A.ρ ((p.δ - p.z) • 1) Y ≤
          p.δ * (1+p.c) * (p.bound s * cost T V t - (p.bound s - 1) * cost T V p.t) +
          (1+p.bound s) * T.dist 0 (e.lift U) V + 2*p.ε * S.total := by
  obtain ⟨t,ht,h⟩ := Kit.RotorLaw.exists_rotor (s := s) (frame S) p
  refine ⟨t,ht,fun e V => ?_⟩
  obtain ⟨r,g⟩ := h (frameExt e)
  obtain ⟨A,f,Y,hY,d⟩ := Kit.WingReturn.reset S p.z_pos (rotorExt r) (r.turn U)
  have hg (ω) := g (S.noise_nonneg ω) U
  refine ⟨A,f,Y,fun W => ?_,?_⟩
  · linear_combination d W + close hg W
  · rw [hY _ le_rfl, hY _ (smul_nonneg (sub_nonneg.mpr p.z_lt.le) zero_le_one)]
    exact secant hg ht V

end OAI.NumberTheory.BSD.RADCOM.C10.Wing
