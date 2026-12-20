module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.RuleDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleSplit
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Slope
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Row
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Basic
import OAI.NumberTheory.BSD.RADCOM.C13.MixedRank

/-!
# Call comparison for mixed pencil steps by factoring rows
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation


open Sheet

variable {T : Tower} [T.Laws]

section factor
variable {C : Sheet}

/-- Factor an arrow through g. -/
private def Factors (X Y : C.Ob) (g f : C.Arr) : Prop :=
  ∃ p, (p :ₒ X ⟶ Y) ∧ g ⊚ p = f

private lemma Factors.copair {X₁ X₂ Y : C.Ob} {f₁ f₂ g}
    (h₁ : Factors X₁ Y g f₁) (h₂ : Factors X₂ Y g f₂) :
    Factors (X₁ ⊞ X₂) Y g (f₁.copair f₂) := by
  obtain ⟨p₁, hp₁, rfl⟩ := h₁
  obtain ⟨p₂, hp₂, rfl⟩ := h₂
  exact ⟨_, hp₁.copair hp₂, Arr.comp_copair g (by wt)⟩

private lemma Factors.neg {X Y : C.Ob} {f g} (h : Factors X Y g f) :
    Factors X Y g (-f) := by
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨_, hp.neg, Arr.comp_neg ..⟩

variable {F : Pen T C} {a b c d : HMat ℕ} {s t : T.A}
variable (h : F.Act) (ha : a ∈ F.dom) (hc : c ∈ F.dom) (hd : d ∈ F.dom)
variable (p : T.Pencil (c-d) s t) (st : (c-d).Step)
variable (lt : ∃ r : ℝ, 2 < r ∧ r • (c-d) ≤ c-a)
include h ha hc hd p st lt

omit h ha hc hd p st lt in
private lemma negneg (f : C.Arr) : - -f = f := by
  ext <;> simp

private lemma factors_map {u} (hu : u ∈ T.H (c-a)) :
    Factors (F.obj a) (F.obj d ⊞ F.obj d) (F.rowMap d c s t) (F.map a c u) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := T.pencil_lift p st hu lt
  rw [show c-a-(c-d) = d-a by abel] at hx hy
  rw [add_comm, h.map_add ha hc (T.comp_mem p.right hy) (T.comp_mem p.left hx)]
  refine ⟨(-F.map a d y).pair (F.map a d x), by wt, ?_⟩
  rwₒ [Pen.rowMap, Arr.copair_pair, Arr.comp_neg, Arr.neg_comp, negneg,
    h.map_comp ha hd hc hy p.right, h.map_comp ha hd hc hx p.left]

private lemma factors_rows {s₁ t₁ s₂ t₂} (hb : b ∈ F.dom)
    (p₁ : T.Pencil (b-a) s₁ t₁) (p₂ : T.Pencil (c-b) s₂ t₂) :
    Factors ((F.obj a ⊞ F.obj a) ⊞ (F.obj a ⊞ F.obj a)) (F.obj d ⊞ F.obj d) (F.rowMap d c s t)
      (F.rowMap b c s₂ t₂ ⊚ (F.rowMap a b s₁ t₁ ⊞ F.rowMap a b s₁ t₁)) := by
  suffices h' : ∀ u ∈ T.H (c-b),
      Factors (F.obj a ⊞ F.obj a) (F.obj d ⊞ F.obj d) (F.rowMap d c s t)
        (F.map b c u ⊚ F.rowMap a b s₁ t₁) by
    rwₒ [Pen.rowMap.eq_def _ b c, Arr.copair_plus, Arr.neg_comp]
    exact (h' _ p₂.right).neg.copair (h' _ p₂.left)
  intro u hu
  rwₒ [Pen.rowMap.eq_def _ a b, Arr.comp_copair, Arr.comp_neg,
    h.map_comp ha hb hc p₁.right hu, h.map_comp ha hb hc p₁.left hu]
  exact (factors_map h ha hc hd p st lt (T.comp_mem hu p₁.right)).neg.copair
    (factors_map h ha hc hd p st lt (T.comp_mem hu p₁.left))

end factor

variable {W : Coh} [W.Metric] [W.Strict]
variable {F : Pen T W.C} (h : F.Lex) (hb : F.Bun)
variable {m : Meter (HMat ℕ)}
variable (hm : ∀ u, ∀ ⦃x⦄, x ∈ F.dom → m.c u x = (W.slope (F.obj x)).call (-u))
include h hb hm

private lemma backward {b d}
    (hx : b-d-d ∈ F.dom) (hd : Step F.supp d) (u) :
    b-d ∈ F.dom ∧ b ∈ F.dom ∧
    ∃ s t, T.Pencil (b-(b-d)) s t ∧
      W.callDefect (F.rowMap (b-d) b s t) (-u) = back (m.c u) b d := by
  obtain ⟨s,t,p⟩ := T.exists_pencil hd.step
  have y := h.add_step hx hd.on hd.step
  rw [sub_add_cancel] at y
  have z := h.add_step y hd.on hd.step
  rw [sub_add_cancel] at z
  refine ⟨y,z,s,t,by simpa,?_⟩
  rw [Pen.rowMap_eq_row, sub_sub_cancel, h.callDefect_row hb hx hd.on hd.step p,
    sub_add_cancel, sub_add_cancel, back, hm u hx, hm u y, hm u z, add_comm]

private lemma compare {L M J b}
    (l : Step F.supp L) (n : Step F.supp M) (j : Step F.supp J)
    (lt : ∃ r : ℝ, 2 < r ∧ r • J ≤ L+M) (u)
    (hJ : b-J-J ∈ F.dom) (hM : b-M-M ∈ F.dom) (hL : b-M-L-L ∈ F.dom) :
    0 ≤ back (m.c u) b J ∧
    back (m.c u) b J ≤ 2 * back (m.c u) (b-M) L + back (m.c u) b M := by
  obtain ⟨d,c,s,t,p,eq⟩ := backward h hb hm hJ j u
  obtain ⟨a,-,s₁,t₁,p₁,eq₁⟩ := backward h hb hm hL l u
  obtain ⟨b',-,s₂,t₂,p₂,eq₂⟩ := backward h hb hm hM n u
  obtain ⟨r,hr,er⟩ := factors_rows h.toAct a c d p (by simpa using j.step)
    (by rw [sub_sub_cancel, show b-(b-M-L) = L+M by abel]; exact lt) b' p₁ p₂
  have A := (hb a).plus (hb a)
  have B := (hb b').plus (hb b')
  have D := (hb d).plus (hb d)
  have h₁ := F.rowMap_on (b-M-L) (b-M) s₁ t₁
  rw [← eq, ← eq₁, ← eq₂, two_mul, ← W.callDefect_plus A (hb b') A (hb b') h₁ h₁]
  refine ⟨W.callDefect_nonneg D (hb c) (F.rowMap_on ..) _, ?_⟩
  rw [add_comm]
  refine le_trans ?_ (W.callDefect_comp_le (A.plus A) B (h₁.plus h₁) (F.rowMap_on ..) _)
  rw [← er]
  exact W.le_callDefect_comp (A.plus A) D hr (F.rowMap_on ..) _

/-- Mixed-step comparison, by choice and lifting of pencil rows. -/
private theorem mixed_of_lex {p v} {c : Color}
    (hp : Row F.supp c p) (hv : Row F.supp c v) :
    MixedStep F.dom p.sq v.sq (p.cross v) m := by
  intro s hs b u
  apply compare h hb hm (hp.sq.smul (by positivity)) (hv.sq.smul (by positivity))
  · have k := ((hp.smul s).add hv).sq.smul (inv_nonneg.mpr hs.le)
    rw [QMat.sq_add, QMat.sq_rat_smul, QMat.rat_smul_cross, smul_add, smul_add,
      smul_smul, pow_two, inv_mul_cancel_left₀ hs.ne',
      smul_smul, inv_mul_cancel₀ hs.ne', one_smul, add_right_comm] at k
    exact k
  · refine ⟨5/2,by norm_num,?_⟩
    rw [← Rat.cast_ofNat (α := ℝ) 5, ← Rat.cast_ofNat (α := ℝ) 2, ← Rat.cast_div,
      Rat.cast_smul_eq_qsmul]
    refine le_trans (smul_le_smul_of_nonneg_left (add_le_add_left
      (add_le_add_right (QMat.cross_le_rat p v hs) _) _) (by norm_num)) ?_
    exact le_of_eq (by module)

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Metric]

private theorem icall {A : W.C.Ob} {X Y} (x : W.Reg A X) (y : W.Reg A Y)
    (l : X ≤ Y) (u : ℝ) :
    iCall A X Y u = ((W.D A).seg X Y).call (-u) := by
  rw [← x.slope_cell y l]
  rfl

private theorem interval : IntervalRule W where
  sound {A X Y} x y l := by
    have sg := x.segment y l
    dsimp
    rw [← sg.mass, ← show (W.D A).deg = W.deg A from rfl, ← sg.moment]
    let p := (W.D A).seg X Y
    constructor
    · intro u
      rw [icall x y l, mul_comm u _, ← neg_neg u, mul_neg, ← sub_eq_add_neg, neg_neg (-u)]
      exact p.moment_sub_le_call _
    · have h := p.put_neg_tail.add_const p.moment
      rw [zero_add] at h
      apply h.congr'
      apply Filter.Eventually.of_forall
      intro u
      beta_reduce
      rw [icall x y l, p.put_eq]
      dsimp [p]; ring
  grade {A X Y Z} x y z l u := by
    have sg := x.segment y l
    rw [icall x y l, sg.call]
    have h1 := x.bundle.good.score_supermod x (y.inf z) (-u)
    rw [← inf_assoc, inf_eq_left.mpr l] at h1
    have h2 := sg.score_le ⟨x.sup (y.inf z), le_sup_left, sup_le l inf_le_left⟩ (-u)
    simp only [Deg.score, Coh.D_deg] at h1 h2 ⊢
    linarith only [h1,h2]
  ambient a u := by rw [icall a.reg_bot a.reg_full bot_le, a.fullOn.seg]; rfl
  put x h := by
    have k := x.bundle.good.score_le_H 0 x
    rw [x.bundle.slope_put] at h
    simp only [Deg.score, Coh.D_deg] at k
    linarith only [h,k]

variable {T : Tower} {F : Pen T W.C} {X Y : HMat ℕ → W.G.Cut}

omit [W.Metric] in
private theorem sat (x : Lex F X) : F.LexCut (F.sat X) :=
  x.lex.sat x.reg

omit [W.Metric] in
private theorem separated [T.BasicLaws] (xy : Pair F X Y) (h : F.Lex) :
    (F.satCell X Y).Separated :=
  (sat xy.lo).cell (sat xy.hi).toStable h.toSeparated

private theorem call_bot (x : Lex F X) (u) {b} (hb : b ∈ F.dom) :
    call F ⊥ X u b = (W.slope ((F.pre X).obj b)).call (-u) := by
  have k := x.reg hb
  change iCall _ ⊥ _ _ = _
  rw [icall k.bundle.reg_bot k bot_le, ← k.slope_pre]
  rfl

variable [T.Laws] [W.Strict] [W.Linear KB] [Pen.Steps]

private theorem mixed {m u t} (h : Mixed F m u t)
    (rk : ∀ ⦃X⦄, Lex F X →
      ∀ ⦃b⦄, b ∈ F.dom → ∀ ⦃b'⦄, b' ∈ F.dom → b.onSet m = b'.onSet m →
        len (X b) = len (X b')) :
    MixedRule F m u where
  rank x := rk x
  bot := ⟨h.bun.regCut_bot, h.lex.gen.toSeparated.flatCut_bot⟩
  full := ⟨h.bun.regCut_full, h.ex.gen.flatCut_full⟩
  mono xy _ hb _ hb' le s := (separated xy h.lex).call_mono (xy.lo.reg.satCell _) (-s) hb hb' le
  slice hb := {
    toEx := h.ex.slice (by rw [h.supp]; exact Finset.subset_union_right) _
    toLinear := h.linear.slice _ _
    disjoint := by simp
    tail := .zero
    supp := by simp
    dom := by
      ext x
      rw [mixedDom.mem_empty_left]
      exact ⟨And.left, fun hw => ⟨hw, by rw [add_comm]; exact h.twist hb hw⟩⟩
    bun := h.bun.slice ..
  }
  ambient_affine hb _ hx := by
    simp only [d2, diff, deg_full]
    linarith only [h.ex.d_affine hb (by rw [h.supp]; exact hx.on) hx.step]
  rank_affine {X} x _ hb _ hx := by
    have k := x.flat.rank_affine h.lex.gen F.gen.isLocal_loc hb
      (by rw [Pen.gen_supp,h.supp]; exact hx.on) hx.step
    change len (X _) + len (X _) = 2 * len (X _) at k
    simp only [d2, diff]; linarith only [k]
  convex x _ hb _ hd s := by
    rw [← h.supp] at hd
    have k := h.add_step hb hd.on hd.step
    simp only [d2, diff]
    rw [call_bot x s hb, call_bot x s k, call_bot x s (h.add_step k hd.on hd.step)]
    have e := ((sat x).sub h.lex).call_convex x.reg.pre hb hd.on hd.step (-s)
    linarith only [e]
  mixedStep x _ _ _ hp hv := by
    apply mixed_of_lex ((sat x).sub h.lex) x.reg.pre (fun s _ => call_bot x s)
      (hp.mono ?_) (hv.mono ?_)
    · change m ⊆ F.supp; rw [h.supp]; exact Finset.subset_union_left
    · change u ⊆ F.supp; rw [h.supp]; exact Finset.subset_union_right
  slow {X Y} xy a ha d hd pos s := by
    let G := F.satCell X Y
    have hb := h.twist ha hd
    have re {z} (hz : z ∈ F.dom) :
        W.r (G.obj z) = len (Y z) - len (X z) :=
      (xy.lo.reg hz).r_cell (xy.hi.reg hz) (xy.le hz)
    have de {z} (hz : z ∈ F.dom) :
        W.d (G.obj z) = F.cutDeg Y z - F.cutDeg X z :=
      (xy.lo.reg hz).d_cell (xy.hi.reg hz) (xy.le hz)
    have e : a.onSet m = (a+d).onSet m := by
      rw [HMat.onSet_add, hd.on.onSet_eq_zero h.disjoint.symm, add_zero]
    have eq : W.r (G.obj a) = W.r (G.obj (a+d)) := by
      rw [re ha, re hb, rk xy.lo ha hb e, rk xy.hi ha hb e]
    apply le_trans ((separated xy h.lex).call_sub_le (xy.lo.reg.satCell _) ha hb
      (le_add_of_nonneg_right pos) eq (-s))
    rw [de ha, de hb, sub_sub_sub_comm]
    exact le_rfl

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

public theorem ruleService [Pen.Steps] : RuleService where
  interval _ := interval
  mixed {T _ W _ _ _ _ F m u t} h := by
    have ex : F.gen.MixedEx m u t := ⟨h.ex.gen,h.supp,h.dom⟩
    exact mixed h (fun _ x _ ha _ hb => ex.cut_eq F.gen.isLocal_loc x.lex ha hb)

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
