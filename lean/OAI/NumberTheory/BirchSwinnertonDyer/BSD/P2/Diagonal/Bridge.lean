module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.Ruler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Jet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Display

/-!
## Ordinary to synthetic: the reference bridge

For level inclusions at a single sufficiently large pole on a wire, the
display law lets us prove them in a literal model over a sufficiently
large number field. We just use the level-length identity twice, for
the LHS and the meet of the two sides.

Here we also prepare score expressions for pins and patterns, then
illustrate with the total vanishing rule.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Diagonal

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count Canvas SharedCat _root_.CategoryTheory CategoryTheory Filter

variable {ι : Type} {B : Canvas} {P : ι → Pencil}

abbrev Expr (P : ι → Pencil) := Term (Marker P)

open Classical in
/-- Depth score for a fee. For zero we want a constant high value. -/
def credit (c : Pole) : Expr P :=
  if 0 < c then .atom (.pin c) else .const 1

def toll (c : Pole) : Expr P := (credit c).shift (-1)

section Limit
variable {i : ι}

/-- Rate of satisfaction of a pattern (capped at 1). -/
def target (i : ι) (D : Pattern (P i)) : Expr P :=
  D.support.toList.foldr (fun x e => Term.inf (.scale (.atom (.jet i x)) (D x : ℝ)⁻¹) e) (.const 1)

variable {L : Type*} [CompleteLattice L] [Score.HasGap L]


lemma level_target (v : Marker P → Score L) {D : Pattern (P i)}
    (hf : ∀ x, (v (.jet i x)).level 0 = ⊤)
    (hD : 0 ≤ D) {t : ℚ} (ht : t ≤ 1) :
    ((target i D).eval v).level t = band (fun x => v (.jet i x)) (t • D) := by
  apply eq_of_forall_le_iff
  intro y
  rw [le_band]
  let join (x : (P i).Point) (e : Expr P) : Expr P :=
    .inf (.scale (.atom (.jet i x)) (D x : ℝ)⁻¹) e
  have fold (l : List (P i).Point) (hl : ∀ x ∈ l, 0 < D x) :
      y ≤ ((l.foldr join (.const 1)).eval v).level t ↔
        ∀ x ∈ l, y ≤ (v (.jet i x)).level ((t • D) x) := by
    induction l with
    | nil => simp [Score.level_const, show (t : ℝ) ≤ 1 by exact_mod_cast ht]
    | cons x l ih =>
      simp only [List.mem_cons, forall_eq_or_imp] at *
      have hx : 0 < (D x : ℝ)⁻¹ := inv_pos.mpr (Rat.cast_pos.mpr hl.1)
      simp [join, Score.level_scale _ hx, ih hl.2]
  rw [target, fold D.support.toList ?_]
  · constructor
    · intro h x
      by_cases hx : D x = 0
      · simp [hx,hf]
      exact h x (by simpa)
    · exact fun h x _ => h x
  · simpa [Finset.mem_toList] using
      (show ∀ x, D x ≠ 0 → 0 < D x from fun x hx => lt_of_le_of_ne (hD x) (Ne.symm hx))

end Limit

lemma eventual_valid {p : Pole} (hp : p.IsPin) : ∀ᶠ F in atTop, p.Valid F :=
  (Pole.eventually_atLevel p).mono fun _ h => ⟨hp,h⟩

lemma regularize_full {L : Type*} [CompleteLattice L] {g : ℝ → L}
    (hg : ∀ t ≤ 0, g t = g 0) : (regularize g).level 0 = ⊤ := by
  by_cases h : Regular g
  · apply top_unique
    rw [← (regularize g).exhaustive]
    apply iSup_le
    intro t
    rcases le_total 0 t with h|ht
    · exact (regularize g).antitone h
    rw [h.level,hg _ ht]
  · simp [regularize,h]

abbrev paint (u : Factorial) (F : Level) : Canvas := ⟨u,F,1,zero_lt_one⟩

section
variable [Fintype ι] [DecidableEq ι]
variable (B) (P) (a : ι → ℚ) {q c : Pole} {i : ι}

lemma canvas_full (q i x) : (B.jetScore P a q i x).level 0 = ⊤ := by
  apply regularize_full
  intro t ht
  have eq : rows t = rows 0 := by
    funext n
    rw [rows,Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ht)]
    simp [rows]
  rw [eq]

/-- At pole q, read with pin depression c. -/
abbrev ledge (q c : Pole) : Subobject (B.obj P a q) :=
  roomCut (B.coords P a) B.F q (q-c)

lemma ledge_zero (hq : q.Valid B.F) : ledge B P a q 0 = ⊤ := by
  rw [ledge,sub_zero,roomCut_self hq]

lemma ledge_anti {d : Pole} (hq : q.Valid B.F) (hc : c.Valid B.F) (hd : d.Valid B.F)
    (hn : 0 ≤ c) (h : c ≤ d) :
    ledge B P a q d ≤ ledge B P a q c :=
  roomCut_mono hq (hq.sub hd) (hq.sub hc) (sub_le_sub_left h _) (sub_le_self _ hn)

lemma credit_canvas (hq : q.Valid B.F) (hc : c.Valid B.F) (hn : 0 ≤ c)
    {u : ℝ} (hu : 0 ≤ u) (le : u ≤ 1) :
    ((credit c).eval (B.mark P a q)).level u = ledge B P a q (u • c) := by
  rcases hn.eq_or_lt with rfl|h
  · simp [credit,Score.level_const,le,ledge_zero _ _ _ hq]
  · simp [credit,h,Canvas.mark,pinScore_level hq hc h,ledge,posPart_eq_self.mpr hu]

lemma toll_canvas (hq : q.Valid B.F) (hc : c.Valid B.F) (hn : 0 ≤ c) :
    ((toll c).eval (B.mark P a q)).level 0 = ledge B P a q c := by
  simpa [toll] using credit_canvas B P a hq hc hn zero_le_one le_rfl

lemma target_canvas (q) {D : Pattern (P i)} (hD : 0 ≤ D) {t : ℚ} (ht : t ≤ 1) :
    ((target i D).eval (B.mark P a q)).level t = band (B.jetScore P a q i) (t • D) :=
  level_target (B.mark P a q) (canvas_full B P a q i) hD ht

end

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {W : Wire C} {u : Factorial} {p q c : Pole} {r : ℝ}
variable {J : ∀ i, (P i).Point → Score (Subobject (W.obj p))}

lemma credit_wire (J) (hw : W.HasLengths r) (hc : c.IsPin) (hn : 0 ≤ c)
    {u : ℝ} (hu : 0 ≤ u) (le : u ≤ 1) :
    ((credit c).eval (W.mark P p J)).level u = W.clipCut p (p-u • c) := by
  rcases hn.eq_or_lt with rfl|h
  · simp [credit,Score.level_const,le]
  · simp [credit,h,W.mark_pin P p J hc,Wire.depth_level_clip (hw.below p) h,posPart_eq_self.mpr hu]

lemma toll_wire (J) (hw : W.HasLengths r) (hc : c.IsPin) (hn : 0 ≤ c) :
    ((toll c).eval (W.mark P p J)).level 0 = W.clipCut p (p-c) := by
  simpa [toll] using credit_wire (p:=p) J hw hc hn zero_le_one le_rfl

lemma target_wire (J) {i : ι} (hf : ∀ x, (J i x).level 0 = ⊤)
    {D : Pattern (P i)} (hD : 0 ≤ D) {t : ℚ} (ht : t ≤ 1) :
    ((target i D).eval (W.mark P p J)).level t = band (J i) (t • D) :=
  level_target (W.mark P p J) hf hD ht

lemma exists_pin_width (p : Pole) : ∃ q : Pole, q.IsPin ∧ q.width = p.width :=
  ⟨_,Pole.isPin_H.smul p.width,by rw [Pole.width_smul, Pole.width_H, mul_one]⟩

variable [∀ i, (P i).IsArith]

lemma eventual_marker (m : Marker P) : ∀ᶠ F in atTop, m.AtLevel F := by
  cases m with
  | pin d => exact d.eventually_atLevel.mono fun _ h _ => h
  | jet i x => exact (P i).eventually_goodPoint x

lemma eventual_points {i : ι} (S : Finset (P i).Point) :
    ∀ᶠ F in atTop, ∀ x ∈ S, (P i).GoodPoint x F :=
  (eventually_all_finset _).mpr fun x _ => (P i).eventually_goodPoint x

variable [Fintype ι] {a : ι → ℚ} {i : ι}

section
variable [DecidableEq ι]

lemma ratio_size (h : W.Displays P p J u a r) (ha : ∀ i, 0 < a i)
    (hq : q.IsPin) (he : q.width = p.width) (e : Expr P) :
    ∀ᶠ F in atTop, ∀ t, size ((e.eval (W.mark P p J)).level t) =
      r / volume a * size ((e.eval ((paint u F).mark P a q)).level t) := by

  filter_upwards [eventual_valid hq, (eventually_all_finset e.vars).mpr
    (fun m _ => eventual_marker m)] with F hv hm t
  rw [h, size_eval (C := paint u F) a hv hm,he, show (paint u F).c = 1 from rfl,
    div_one, ← mul_assoc, div_mul_cancel₀ _ (volume_pos ha).ne']

/-- Reference bridge, at arbitrary levels. -/
lemma bridge (h : W.Displays P p J u a r) (ha : ∀ i, 0 < a i)
    (hq : q.IsPin) (he : q.width = p.width) {e d : Expr P} {s t : ℝ}
    (le : ∀ᶠ F in atTop, ((e.eval ((paint u F).mark P a q)).level s) ≤
      (d.eval ((paint u F).mark P a q)).level t) :
    (e.eval (W.mark P p J)).level s ≤ (d.eval (W.mark P p J)).level t := by
  obtain ⟨F,h₁,h₂,h₃⟩ := (le.and ((ratio_size h ha hq he e).and
    (ratio_size h ha hq he (e.inf (d.shift (s-t)))))).exists
  specialize h₂ s
  specialize h₃ s
  simp only [Term.eval, Score.level_inf, Score.level_shift, sub_sub_cancel,
    inf_eq_left.mpr h₁] at h₃
  exact inf_eq_left.mp (eq_of_le_of_size_le inf_le_left (h₂.trans h₃.symm).le)

end

lemma total_wire (h : W.Displays P p J u a r) (ha : ∀ i, 0 < a i)
    (hf : ∀ x, (J i x).level 0 = ⊤)
    {D : Pattern (P i)} (hd : a i ≤ Pattern.mass D) :
    band (J i) D = ⊥ := by
  classical
  wlog hn : 0 ≤ D generalizing D
  · simpa only [band_sup, band_zero hf, top_inf_eq] using
      this (hd.trans (Pattern.mass_mono (le_sup_right (a := 0)))) le_sup_left
  obtain ⟨q,hq,he⟩ := exists_pin_width p
  have : ((target i D).eval (W.mark P p J)).level (↑(1:ℚ)) ≤
      ((Term.const 0).eval (W.mark P p J)).level 1 := by
    apply bridge h ha hq he
    filter_upwards [eventual_valid hq,eventual_points D.support] with F hv hg
    rw [target_canvas _ _ _ _ hn le_rfl, one_smul,
      band_eq (canvas_full _ _ _ _ _), Finset.inf_eq_iInf,
      iInf_jetScore_eq_bot (C:=paint u F) hv hg]
    · exact bot_le
    · rw [Pattern.mass_def,Finsupp.sum] at hd
      exact_mod_cast hd
  rw [target_wire J hf hn le_rfl, one_smul] at this
  norm_num at this
  exact this

lemma continuous_jet (h : W.Displays P p J u a r) (ha : ∀ i, 0 < a i)
    (x : (P i).Point) : Continuous (J i x).level := by
  classical
  obtain ⟨q,hq,he⟩ := exists_pin_width p
  obtain ⟨F,hv,hg,hs⟩ := ((eventual_valid hq).and (((P i).eventually_goodPoint x).and
    (ratio_size h ha hq he (.atom (.jet i x))))).exists
  apply continuous_antitone (J i x).antitone
  simp only [Term.eval, Wire.mark_jet, Canvas.mark] at hs
  rw [funext hs]
  exact continuous_const.mul (continuous_size.comp (jetScore_continuous hv hg))

end BSD.P2.Diagonal

/-!
### Encoding a family of gated splittings

We want to transfer statements like
`x ≤ J ∩ [f ≥ a] + J ∩ [g ≥ b]` for all nonnegative a,b
with a+b ≤ 1, at an extra gate `J = [j ≥ 0]`.
To incorporate it we clamp both f and g by a large multiple
of j, plus 1. This way the score-level assertions we actually
transfer need only the meet-plus language.
-/

namespace BSD.P2.Diagonal

open SharedCat Filter Topology

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
variable {f g j : Score L} {x : L}

def CanPart (x : L) (j f g : Score L) : Prop :=
  ∀ K : ℝ, 0 < K →
    x ≤ (((j.scale K).shift 1 ⊓ f) + ((j.scale K).shift 1 ⊓ g)).level 1

lemma CanPart.join (h : CanPart x j f g) {a b : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1) :
    x ≤ (j.level 0 ⊓ f.level a) ⊔ (j.level 0 ⊓ g.level b) := by
  have ht := j.tendsto_level_left 0
  apply ge_of_tendsto ((ht.inf_nhds tendsto_const_nhds).sup_nhds (ht.inf_nhds tendsto_const_nhds))
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
  have hk : 0 < (-t)⁻¹ := inv_pos.mpr (neg_pos.mpr ht)
  apply (h _ hk).trans
  apply (Score.level_add_le_sup (by exact_mod_cast hab : (a:ℝ) + b ≤ 1)).trans
  simp only [Score.level_inf, Score.level_shift, Score.level_scale _ hk, div_inv_eq_mul]
  have gate {s : ℚ} (hs : 0 ≤ s) : j.level (((s:ℝ)-1) * (-t)) ≤ j.level t :=
    j.antitone (by linarith [mul_nonpos_of_nonneg_of_nonpos (Rat.cast_nonneg.mpr hs) ht.le])
  exact sup_le_sup (inf_le_inf (gate ha) le_rfl) (inf_le_inf (gate hb) le_rfl)

open _root_.CategoryTheory CategoryTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Pencil} [∀ i, (P i).IsArith]
variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {W : Wire C} {u : Factorial} {p q : Pole} {r : ℝ} {a : ι → ℚ}
variable {J : ∀ i, (P i).Point → Score (Subobject (W.obj p))}

lemma bridge_part (h : W.Displays P p J u a r) (ha : ∀ i, 0 < a i)
    (hq : q.IsPin) (he : q.width = p.width) {z j f g : Expr P}
    (le : ∀ᶠ F in atTop, let v := (paint u F).mark P a q
      CanPart ((z.eval v).level 0) (j.eval v) (f.eval v) (g.eval v)) :
    let v := W.mark P p J
    CanPart ((z.eval v).level 0) (j.eval v) (f.eval v) (g.eval v) := by
  intro v K hK
  let gate := (j.scale K).shift 1
  exact bridge h ha hq he (e:=z) (d:=(gate.inf f).add (gate.inf g)) (t:=1)
    (le.mono fun _ hl => hl K hK)

end BSD.P2.Diagonal

end OAI.NumberTheory.BirchSwinnertonDyer
