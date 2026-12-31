module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Reel.Activation
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Warp

/-!
# Reading-scale covariance; turning an axis
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open scoped Ac

variable {R : Ac.{0}} [Tensor R]

namespace Reel

open Combinatorics.Langlands

variable {S : WireSys R} {K : Type} [TopologicalSpace K] [MeasurableSpace K]

variable {p q : ℝ → WinRead S} {s : ℝ} {U : R}

def adjust (s : ℝ) (f : S.pred U → S.pred U) : KeyIn S U → KeyIn S U :=
  Sum.map f (s * ·)

variable {α : Type}

private lemma trial (x : LatExpr α) (a : α → KeyIn S U) :
    ∃ t : PPTrial S.pred ℝ U, ∀ (f : ∀ {X}, S.pred X → S.pred X)
      (g : ℝ → ℝ) (p : WinRead S),
      p.trial t f g = x.eval (watch p ∘ Sum.map f g ∘ a) := by
  induction x with
  | leaf k =>
    simp only [LatExpr.eval_leaf, Function.comp_apply]
    cases a k with
    | inl b => exact ⟨.cut b,fun _ _ _ => rfl⟩
    | inr b => exact ⟨.mark b,fun _ _ _ => rfl⟩
  | sup _ _ i j =>
    obtain ⟨u,h⟩ := i
    obtain ⟨v,k⟩ := j
    exact ⟨u.sup v,fun f g p => congrArg₂ (· ⊔ ·) (h f g p) (k f g p)⟩
  | inf _ _ i j =>
    obtain ⟨u,h⟩ := i
    obtain ⟨v,k⟩ := j
    exact ⟨u.inf v,fun f g p => congrArg₂ (· ⊓ ·) (h f g p) (k f g p)⟩

lemma watch_warp {f : ∀ {X}, S.pred X → S.pred X}
    (h : WinRead.Warp p q f s) (d)
    (x : LatExpr α) (a : α → KeyIn S U) :
    rk (rev (x.eval (watch (p d) ∘ a))) =
      rk (rev (x.eval (watch (q (s*d)) ∘ adjust s f ∘ a))) := by
  have size : rk (⊤ : (q (s*d)).pred U) = s * rk (⊤ : (p d).pred U) :=
    h.val d (.top : PPTrial S.pred ℝ U) id id
  obtain ⟨t,ht⟩ := trial x a
  have b := h.val d t id id
  rw [WinRead.val,WinRead.val,ht,ht,Sum.map_id_id,Function.id_comp] at b
  change rk (x.eval (watch (q (s*d)) ∘ adjust s f ∘ a)) = _ at b
  rw [rk_rev,rk_rev,size,b,← mul_sub,mul_div_mul_left _ _ h.pos.ne']

lemma emb_put (f : S.Emb S) (W : Cartridge → R) {X Y : Ctx Cartridge} (e : X.Emb Y) (x) :
    f (put W S.ten e x) = put W S.ten e (f x) :=
  f.compat.insert e W x

variable [Group K] [BorelSpace K] [IsTopologicalGroup K]
  {z : Reel S K}

/-- Film translated, clear cuts fixed. -/
structure Turn (z : Reel S K) (f : S.Emb S) (a : TimeGroup K) : Prop where
  clear {U : R} {x : S.pred U} (h : z.clear.mem x) : f x = x
  film {c : Cartridge} (hc : 0 < c.width) (A) : f (z.film c A) = z.film c (A.right a)

variable {I C : Type} [Finite I] [Finite C]
    {f : S.Emb S} (i : I) (a : I → TimeGroup K)
    (ho : ∀ j, j ≠ i → a j = 1)

variable (h : z.Valid) (u : z.Turn f (a i))
include h u ho

open TimeGroup (scale)

lemma signal_adjust (r : Line z.σ (ExceptOne i) C) (k) :
    adjust (scale (a i)) (fun x => f x) (z.signal i r k) =
      z.signal i r (k.byPad (.refl _) (.refl _) a) := by
  have fixed (g) : adjust (scale (a i)) (fun x => f x) (.inl (z.cut r g)) = .inl (z.cut r g) :=
    congrArg Sum.inl (u.clear (h.cut ..))
  cases k with
  | axis j t =>
    simp only [Seed.byPad, Function.Embedding.refl_apply]
    by_cases n : j = i
    · subst j; rw [signal_axis,signal_axis]; rfl
    rw [ho j n,TimeGroup.scale_one,one_mul,signal,dite_eq_right n]
    exact fixed _
  | rail => exact fixed _
  | packet j c A =>
    simp only [Seed.byPad, Function.Embedding.refl_apply]
    by_cases n : j = i
    · subst j; rw [signal_packet,signal_packet]
      change Sum.inl (f (z.base ..)) = Sum.inl (z.base ..)
      rw [base,emb_put,u.film (r.v.pos c)]
      rfl
    rw [ho j n,show A.right 1 = A by ext; simp,signal,dite_eq_right n]
    exact fixed _

lemma cue_adjust (r : Line z.σ (ExceptOne i) C) :
    adjust (scale (a i)) (fun x => f x) ∘ z.cue i r =
      z.cue i r ∘ Stage.padKey (.refl _) (.refl _) a := by
  funext k
  cases k with
  | bot => exact congrArg Sum.inl (u.clear z.clear.top)
  | top => exact congrArg Sum.inl (u.clear z.clear.bot)
  | lit => exact signal_adjust i a ho h u r _

omit h u ho in
lemma dual_map {β : Type} (x : LatExpr α) (j : α → β) :
    (x.map j).dual = x.dual.map j := by
  induction x <;> simp [LatExpr.dual, *]

lemma turn (l m : Line z.σ I C)
    (hw : ∀ j, m.w j = scale (a j) * l.w j) (hv : l.v = m.v) (hs : l.shade = m.shade)
    (gp : ∀ d, (p d).Good d) (gq : ∀ d, (q d).Good d)
    (w : WinRead.Warp p q (fun x => f x) (scale (a i))) :
    (z.play i (l.erase i) (p (l.w i))).PadScores
      (z.play i (m.erase i) (q (m.w i))) (.refl _) (.refl _) a := by
  have e : l.erase i = m.erase i := by
    refine Line.ext (Shape.ext (funext fun j => ?_)) hv
      (congrArg (· ∘ Subtype.val) hs)
    change l.w j = m.w j
    rw [hw,ho _ j.property, TimeGroup.scale_one,one_mul]
  rw [e,hw]
  intro x
  rw [play_score _ _ _ (gp _),play_score _ _ _ (gq _),watch_warp w,
    cue_adjust i a ho h u,dual_map,LatExpr.eval_map]
  rfl

end Reel

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
