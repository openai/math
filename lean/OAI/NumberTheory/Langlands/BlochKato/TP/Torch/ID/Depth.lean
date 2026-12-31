module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Track
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Prefix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EdgeLocal
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DarkOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-! Depth of a negative pin twist -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
open ArithmeticIntersections FundamentalCurve Arith
open scoped Ac

private lemma lower {R : Arith} [R.GroupingEval] [R.TraceKit]
    (A : R.Bundle) (U : Sb A.obj) {x : ℝ} (hx : 0 ≤ x) {u v : R.Place}
    (e : u.Eval) (hs : v.SectorOf u) (he : e.Picks v)
    (le : U ≤ A.dark (v.path (-x))) :
    e.Lower U x := by
  let q := (v.shiftUnit A.obj).inv ≫ₐ v.proj (-x) 0 A.obj
  have hp : q.Epic := (IsoA.inv_epic _).seq (v.proj_epic _ _ _)
  have k : U.proj.ker ≤ q.ker := by
    rw [Sb.ker_proj]
    apply le.trans
    change A.shadow (A.form.shift v (-x)) ≤ _
    rw [← v.range_lower (neg_nonpos.mpr hx),Mor.range_le_ker_iff]
    simp [Place.lower,q,Mor.seq_assoc]
  obtain ⟨g,hg⟩ := U.proj_epic.exists_desc q k
  have epi : g.Epic := by
    rw [← hg] at hp
    exact hp.of_seq
  refine le_antisymm (e.trace_le_of_epic U.proj_epic x) (le_trans ?_ (e.trace_le_of_epic epi x))
  have kt := v.killed_reduce (-x) 0 A.obj
  rw [show width (-x) 0 = x by simp [width,hx]] at kt
  have over := hs.eval.over_iff_part.mpr ⟨he,rfl⟩

  rw [e.trace_bundle, e.trace_eq_len (hs.under.killed kt), over _ kt.isLocal,
    TraceKit.len_reduce,zero_sub,neg_neg,TraceKit.trace_bundle]

open Tower Level

lemma pinLower [HaveSpectrum] [HaveStabCompat] {B : Base} [B.Valid] [B.R.NeutralTensor]
    [B.R.TraceKit] [B.R.GroupingEval]
    {T : Tower B} [T.Valid] (read : Pin.Read T)
    (A : B.R.Bundle) (p : Pin) (hp : 0 ≤ p) (i : Option Nat.Primes)
    (e : (B.compact i).Eval) :
    e.Lower (A.shadow ((-pinLine B p).form +ᵥ A.form)) (p.asEval e) := by
  obtain ⟨F,hf⟩ := p.eventually_galois.exists
  have h := (artin T F).le_full
  let v := ((full : T.Level).compactPt i e).sector h
  have hv : hue F v = i := by simp [v,hue_sector]
  let x := p.down F v
  have hx : 0 ≤ x := hp _
  have tr := tracks read.archMatch i
  rw [read.eval h hf]
  apply lower _ _ hx e (tr.offshoot hv) (tr.picks h e)
  have t : (B.place F v).twist x ≤ pinLine B p := by
    rw [pinLine_through B hf]; exact raw_term B _ _ hp
  have z : (B.place F v).twist (-x) ≤ 0 := by
    rw [Place.twist_neg]; exact neg_nonpos.mpr (Place.twist_nonneg _ hx)
  have b : -pinLine B p ≤ (B.place F v).twist (-x) := by
    rw [Place.twist_neg]; exact neg_le_neg t
  exact A.dark_mono b z

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
