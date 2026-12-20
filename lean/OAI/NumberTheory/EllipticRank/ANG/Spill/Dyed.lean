module

public import OAI.NumberTheory.EllipticRank.ANG.Spill.Peel
public import OAI.NumberTheory.EllipticRank.ANG.Spill.Dress

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open LEX.Env Filter

variable {k : Sector ι} {f : Face ι} {m : ℕ} [NeZero m]

variable [Spectrum.WAPI] {τ : E.lex.Trace} {X : Exact E.Ω}

variable [Finite A] {n : ℕ} {z : Sector ι} {T : SKU E.K A}
    {ideal : E.Ω → A → ZMod m} {x fog : E.Ω → A → ℤ}
    {H L r w fee : ℝ}

private abbrev readMod (m : ℕ) (i : A) (x : E.Ω → A → ℤ) := fun u => (x u i : ZMod m)

private lemma to_shade
    (est : Estate E.kit) (g : τ.Good X) (hl : 0 ≤ L) (hh : 2 ≤ H)
    (p : Peel z k n) (hw : 0 ≤ w)
    (max : ∀ i, w * (H^3)^n * Real.exp (T.width i) ≤ Real.exp L)
    (b : Fits T w x) (t : Typed k x) (color : Colorful fog)
    (live : τ.Live X x) (ghost : τ.Live X fog)
    (price : τ.H X fog ≤ fee)
    (ink : ∀ᶠ c in E.lex.charts, Inky E.a z T r c.gallery ((x+fog) ∘ c.emb))
    (fresh : n = 0 → ∀ᶠ c in E.lex.charts, ∀ i,
      Crisp E.a k c.gallery (fun u => x (c.emb u) i))
    (tracks : ∀ i, Agree (fun u => ideal u i) (proj z (readMod m i (x+fog)))) :
    Shaded τ X z T r (w * (H^3)^n)
      (fee + n * (Nat.card A * (spillage L H * (E.D / E.Z)))) ideal := by
  induction p generalizing x fog w fee with
  | refl =>
    rw [pow_zero, mul_one,Nat.cast_zero,zero_mul,add_zero]
    refine ⟨x,fog,t,b,color,live,ghost,price,
      (ink.and (fresh rfl)).mono (fun _ h => Inky.wash h.1 h.2), ?_⟩
    intro i
    have tx : Typed z (readMod m i x) := t.map fun x => (x i : ZMod m)
    have cy : Colorful (readMod m i fog) := color.map fun x => (x i : ZMod m)
    specialize tracks i
    rw [show readMod m i (x+fog) = readMod m i x + readMod m i fog from
      funext fun _ => Int.cast_add ..] at tracks
    refine ((tracks.trans (proj_add z tx.color cy)).sub (proj_of_typed tx).symm).trans ?_
    apply Agree.of_eq
    rw [add_sub_cancel_left]
  | @step k f n s p ih =>
    have rise : 1 ≤ H^3 := one_le_pow₀ (by linarith)
    rw [pow_succ', ← mul_assoc] at max ⊢
    obtain ⟨y,d,ty,td,by',ly,le,pr,j⟩ := s.dress est hw hl hh (fun i =>
      le_trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ rise)) (Real.exp_pos _).le) (max i))
      b t g live
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_left_comm,
        add_comm ((n:ℝ) * _)]
    have e : y + (fog + (x-y-d)) = (x+fog)-d := by abel
    refine ih (by positivity) max by' ty (color.add ((t.color.sub ty.color).sub td.color))
      ly (ghost.map₂ le (·+·)) ((fee_add g ghost le).trans (add_le_add price pr))
      ?_ (fun _ => j.mono fun _ h i => (h i).1) ?_
    · rw [e]
      filter_upwards [ink,j] with c hc h
      exact hc.discard (Y := d ∘ c.emb) (fun i => (h i).2) (s.out p.le)
    · rw [e]
      intro i
      rw [show readMod m i (x+fog-d) = readMod m i (x+fog) - readMod m i d from
        funext fun _ => Int.cast_sub ..]
      have ca : Colorful (readMod m i (x+fog)) := (t.color.add color).map fun x => (x i : ZMod m)
      have ta : Typed s.r (readMod m i d) := td.map fun x => (x i : ZMod m)
      refine (tracks i).trans ((proj_sub z ca ta.color).trans ?_).symm
      simpa only [sub_zero] using (Agree.refl (proj z (readMod m i (x+fog)))).sub
        (agree_zero.mpr (proj_orthogonal ta (s.ortho p.le)))

variable [PrismAPI] [IsGalois ℚ E.K] [Nonempty ι]
  {l : Sector ι} {δ : ℝ} {y : E.Ω → ℤ}

/-- Dial-independent single product. -/
theorem dyed (est : Estate E.kit) (g : τ.Good X)
    (hl : 0 ≤ L) (hh : 2 ≤ H) (hw : 0 ≤ w)
    (max : ∀ i, w * (H^3)^(2 * Fintype.card ι) * Real.exp (T.width i) ≤ Real.exp L)
    (live : τ.Live X x) (live' : τ.Live X y)
    (c : Clear k T r w x) (a : Flake l y)
    (box : ∃ c w, z.carrier = rect c w) (h : Grazes k l z δ)
    (hn : 0 ≤ δ) (hs : δ ≤ 1/2) :
    Shaded τ X z T (r + 2*δ) (w * (H^3)^(2 * Fintype.card ι))
      ((2 * Fintype.card ι : ℝ) * (Nat.card A * (spillage L H * (E.D / E.Z))))
      (stroke z m x y) := by
  obtain ⟨K,n,b,d,p,s,e⟩ := peel_path k l box
  have u : w * (H^3)^n ≤ w * (H^3)^(2 * Fintype.card ι) := by
    gcongr; exact one_le_pow₀ (by linarith)
  refine Shaded.mono (to_shade (x := mix x y) est g hl hh p hw
    (fun i => (mul_le_mul_of_nonneg_right u (Real.exp_pos _).le).trans (max i))
    ?_ ?_ .zero (live.map₂ live' (fun x y i => x i * y)) (live_const fun _ _ => rfl)
    (g.H_zero fun _ _ => rfl).le ?_ (fun e => (s.ne' e).elim) ?_) le_rfl u ?_
  · intro v i
    rw [mix, Int.cast_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (a.fits v)).trans (c.fits v i)
  · exact ((c.typed.mono b).pair (a.typed.mono d)).map (fun v i => v.1 i * v.2)
  · rw [add_zero]
    filter_upwards [c.lit,a.haze] with chart cx ay
    exact pmix_inky (est.forward _) cx ay h hn hs
  · intro i
    rw [add_zero]
    apply Agree.of_eq
    unfold stroke
    apply congrArg (proj z)
    exact funext fun _ => (Int.cast_mul ..).symm
  · have := div_pos E.D_pos E.Z_pos
    rw [zero_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast e) (by unfold spillage; positivity)

end OAI.NumberTheory.EllipticRank.ANG
