module
public import OAI.NumberTheory.EllipticRank.Low.Spool
public import OAI.NumberTheory.RankCircuits.Rich.Tokens
public import OAI.NumberTheory.EllipticRank.Oracle.Base

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

variable {t : Tune r.G r.L}

variable {s : Spool h} [Sized h t]

open Oracle Filter

private theorem twoway {L : Scale} {I : NSA.Obj} {f : I → L.R} (low : Low L)
    (z : I → Read) (hz : IsInternal z)
    (e : ∀ i, master.eval (z i) =ₐ[L.v] (f i).val)
    (safe : ∀ᶠ ω in master.around, ∀ i, L.Mod (ω.eval (z i))) :
    TwoWay f :=
  ⟨Reward.of_eval low z e (safe.mono (fun _ h i => low.guarded (h i))) hz,
   Reward.of_eval low (fun i => -z i)
    (fun i => by rw [Observer.eval_neg]; rtrop [e i])
    (safe.mono (fun _ h i => by rw [Observer.eval_neg]; exact low.guarded (by trop only [h i])))
    (by obtain ⟨_,rfl⟩ := hz; is_internal)⟩

theorem Tune.norm_approx {G L : Scale} (t : Tune G L)
    {x : ℝˢ} {y : G.R} (e : x =ₐ[G.v] y.val) :
    x / t.unit.val =ₐ[G.v] (y / t.unit).val := by
  rw [Scale.R.val_div]
  suffices G.Tiny (x / t.unit.val - y.val / t.unit.val) by trop
  rw [← sub_div]
  rtrop

/-- Length after subtracting baseline. -/
private theorem length_diff {G L : Scale} (t : Tune G L)
    {I : NSA.Obj} {u v w : I → G.R} (low : Low L)
    (r : Readout v (fun i x => u i ≤ x ∧ x ≤ w i))
    (base : Global u)
    (fits : ∀ i, t.Fits (v i - u i))
    (wide : ∀ i, t.Fits (w i - u i)) :
    TwoWay (fun i => t.score (v i - u i)) := by
  obtain ⟨q,hq⟩ := base
  obtain ⟨z,hz,a⟩ := r

  refine twoway low (fun i => t.unit.val⁻¹ • (z i - iconst _ (q i)))
    (by is_internal) ?_ ?_
  · intro i
    simp only [Observer.eval_smul, Observer.eval_sub, Observer.eval_const]
    rw [mul_comm, ← div_eq_mul_inv]
    have e := (fits i).span
    unfold Tune.Span at e
    have b := t.norm_approx
      (show master.eval (z i) - q i =ₐ[G.v] (v i - u i).val from by rtrop [hq i,hz i])
    trop only [e,b,show G.Mod L.v from t.le]
  · refine a.mono (fun ω h i => ?_)
    simp only [Observer.eval_smul, Observer.eval_sub, Observer.eval_const]
    rw [mul_comm, ← div_eq_mul_inv]
    obtain ⟨m,l,u'⟩ := h i
    have m' := (wide i).of_le (sub_nonneg.mpr l) (by gcongr)
    unfold Tune.Fits at m'
    have b := t.norm_approx
      (show ω.eval (z i) - q i =ₐ[G.v] (G.res (ω.eval (z i)) - u i).val from by rtrop [hq i])
    trop only [m',b,show G.Mod L.v from t.le]

theorem Compiler.twoWay (q : Compiler h.B)
    {I : NSA.Obj.{3}} {P : Probe} (g : I → P) (A : P → r.sig.Wire)
    {U : ∀ i, Film h (A (g i))} {d}
    (run : q.Fast d (fun i => (U i).montage.zone))
    (low : Low r.L) (hg : IsInternal g) (hA : Legal A := by legal) :
    TwoWay (fun i => (U i).len t) :=
  length_diff t low
    (q.window g (fun p => (h.box (A p)).den) (fun p => (h.box (A p)).num)
      hg (by legal) run (by legal) (by legal) (fun _ => (h.box _).le)
      (fun i => ⟨(U i).montage.lo, (U i).montage.hi⟩))
    ((show Legal (fun p => (h.box (A p)).den.dim) from by legal).global.pull g hg)
    (fun i => (U i).fits_dim) (fun i => Sized.fits (A (g i)))

theorem Spool.Stock.twoWay
    {I : NSA.Obj.{3}} {P : Probe} (g : I → P) (A : P → r.sig.Wire)
    {U : ∀ i, Film h (A (g i))} (hU : s.Stock U)
    (low : Low r.L) (hg : IsInternal g) (hA : Legal A := by legal) :
    TwoWay (fun i => (U i).len t) :=
  s.compiler.twoWay g A (hU.rush.montage g A hg s.cap s.cap_nonneg s.capped) low hg
