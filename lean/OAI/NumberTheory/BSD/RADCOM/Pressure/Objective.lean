module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Pens

/-!
# Penalized objective identities
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR Set

variable {L ι : Type*} [Fintype ι]

section
variable [Min L] [Len L] (D : Deg L ℝ) (p : Pens ι L)

@[simp] lemma reg_penalize {x : L} : (D.penalize p).Reg x ↔ D.Reg x := .rfl
lemma deg_penalize (x : L) : (D.penalize p).deg x = D.deg x - p.loss x := rfl

lemma pObj_eq_score (t : ℝ) (x : L) :
    D.pObj p t x = (D.penalize p).score (-t) x := by
  simp only [pObj, score, deg_penalize]
  ring

lemma P_eq_sSup (t : ℝ) :
    D.P p t = sSup (D.pObj p t '' {x | D.Reg x}) := by
  rw [show D.pObj p t = (D.penalize p).score (-t) from funext (D.pObj_eq_score p t)]
  rfl

lemma popt_iff_opt {t : ℝ} {x : L} :
    D.POpt p t x ↔ (D.penalize p).Opt (-t) x := by
  rw [POpt, pObj_eq_score]
  rfl

lemma pObj_add_width (t s : ℝ) (x : L) :
    D.pObj p (t + s) x = D.pObj p t x + s * len x := by
  simp only [pObj]
  ring

lemma pObj_sub_pObj (t s : ℝ) (x : L) :
    D.pObj p t x - D.pObj p s x = (t - s) * len x := by
  simp only [pObj]
  ring

@[simp] lemma pObj_restrict (r : L → Prop) (t : ℝ) (x : L) :
    (D.restrict r).pObj p t x = D.pObj p t x := rfl

lemma pObj_shift (c t : ℝ) (x : L) :
    (D.shift c).pObj p t x = D.pObj p (t + c) x := by
  simp only [pObj, shift, plus]
  ring

lemma P_congr {κ : Type*} [Fintype κ]
    {D E : Deg L ℝ} {p : Pens ι L} {q : Pens κ L} {t s : ℝ}
    (reg : ∀ x, D.Reg x ↔ E.Reg x)
    (eq : ∀ x, D.Reg x → D.pObj p t x = E.pObj q s x) :
    D.P p t = E.P q s := by
  rw [P_eq_sSup, P_eq_sSup]
  have h : {x | D.Reg x} = {x | E.Reg x} := Set.ext reg
  rw [← h]
  exact congrArg sSup (Set.EqOn.image_eq eq)

lemma P_shift (c t : ℝ) :
    (D.shift c).P p t = D.P p (t + c) :=
  P_congr (fun _ ↦ .rfl) (fun _ _ ↦ D.pObj_shift ..)

lemma Same.P_eq {D E : Deg L ℝ} (h : D.Same E) (p : Pens ι L) (t : ℝ) :
    D.P p t = E.P p t := by
  refine P_congr h.iff fun x hx ↦ ?_
  rw [pObj, pObj, h.eq hx]

lemma P_loss_congr {κ : Type*} [Fintype κ]
    {p : Pens ι L} {q : Pens κ L} {t : ℝ}
    (h : ∀ x, D.Reg x → p.loss x = q.loss x) :
    D.P p t = D.P q t :=
  P_congr (fun _ ↦ .rfl) (fun x hx ↦ by rw [pObj, pObj, h x hx])

end

section
variable [ValLat L] {κ : Type*} [Fintype κ]
variable (D : Deg L ℝ) (p : Pens ι L) (q : Pens κ L)

private lemma struct_eq {M : Type*} {D E : Deg M ℝ}
    (h : D.Reg = E.Reg) (f : ∀ x, D.deg x = E.deg x) : D = E := by
  replace f := funext f
  cases D; cases E
  cases h; cases f
  rfl

@[simp] lemma penalize_empty : D.penalize .empty = D := by
  refine struct_eq rfl fun _ ↦ ?_
  simp [deg_penalize]

lemma penalize_append : D.penalize (p.append q) = (D.penalize p).penalize q := by
  refine struct_eq rfl fun _ ↦ ?_
  simp [deg_penalize, sub_add_eq_sub_sub]

lemma pObj_empty (t : ℝ) (x : L) :
    D.pObj .empty t x = D.deg x + t * len x := by simp [pObj]

@[simp] lemma P_empty (t : ℝ) : D.P .empty t = D.H (-t) := by simp [P]

lemma pObj_append (t : ℝ) (x : L) :
    D.pObj (p.append q) t x = D.pObj p t x - q.loss x := by
  simp [pObj, sub_add_eq_sub_sub]

lemma pObj_push (w : ℝ) (y : L) (t : ℝ) (x : L) :
    D.pObj (p.push w y) t x = D.pObj p t x - w * gap x y := by
  simp [pObj, sub_add_eq_sub_sub]

lemma pObj_single (w : ℝ) (y : L) (t : ℝ) (x : L) :
    D.pObj (.single w y) t x = D.deg x + t * len x - w * gap x y := by
  simp [pObj]

lemma P_append (t : ℝ) :
    D.P (p.append q) t = (D.penalize p).P q t := by
  simp only [P, penalize_append]

@[simp] lemma P_reindex_equiv (t : ℝ) (e : κ ≃ ι) :
    D.P (p.reindex e) t = D.P p t :=
  D.P_loss_congr fun _ _ ↦ p.loss_reindex_equiv ..

lemma P_push_zero (y : L) (t : ℝ) :
    D.P (p.push 0 y) t = D.P p t :=
  D.P_loss_congr fun _ _ ↦ by simp

lemma P_push_host {y : L} (hy : ∀ ⦃x⦄, D.Reg x → x ≤ y) (w t : ℝ) :
    D.P (p.push w y) t = D.P p t :=
  D.P_loss_congr fun _ hx ↦ by simp [gap_of_le (hy hx)]

lemma P_map_inf {y : L} (hy : ∀ ⦃x⦄, D.Reg x → x ≤ y) (t : ℝ) :
    D.P (p.map (· ⊓ y)) t = D.P p t :=
  D.P_loss_congr fun _ hx ↦ p.loss_map_inf (hy hx)

lemma clampedObj_eq (t : ℝ) (a b : L) (R : ℝ) (x : L) :
    D.clampedObj p t a b R x = D.pObj p t x - R * (gap a x + gap x b) := by
  rw [clampedObj, pObj_push, pObj_push, pObj_add_width,
    show gap a x = len a - len x + gap x a from
      sub_eq_iff_eq_add.mp (gap_sub_rev ..)]
  ring

lemma pinCost_pObj (y : L) (t s : ℝ) (x : L) :
    t * len y - D.pObj (.single (t + s) y) t x =
      -D.deg x + t * gap y x + s * gap x y := by
  rw [pObj_single, show gap y x = len y - len x + gap x y from
    sub_eq_iff_eq_add.mp (gap_sub_rev ..)]
  ring

end

section Law
variable [ValLat L] [OrderBot L]
variable {D : Deg L ℝ} {p : Pens ι L}

lemma Law.penalize (h : D.Law) (hp : p.Nonneg) : (D.penalize p).Law where
  sup := h.sup
  inf := h.inf
  bot := h.bot
  deg_bot := by simp [deg_penalize, h.deg_bot]
  supermod {x y} hx hy := by
    simp only [deg_penalize]
    linarith only [h.supermod hx hy, hp.loss_submod x y]

lemma Law.supermod_pObj (h : D.Law) (hp : p.Nonneg)
    (t : ℝ) {x y : L} (hx : D.Reg x) (hy : D.Reg y) :
    D.pObj p t x + D.pObj p t y ≤ D.pObj p t (x ⊓ y) + D.pObj p t (x ⊔ y) := by
  simp only [pObj]
  linarith only [h.supermod hx hy, hp.loss_submod x y, congrArg (t * ·) (len_val x y)]

omit [OrderBot L] in
lemma penalize_increment (D : Deg L ℝ) (hp : p.Nonneg) :
    D.Increment (D.penalize p) (-p.mass) 0 where
  iff _ := .rfl
  lower {x y} _ _ h := by
    rw [deg_penalize, deg_penalize, ← gap_of_ge h]
    linarith only [hp.loss_sub_le y x]
  upper _ _ h := by
    rw [deg_penalize, deg_penalize]
    linarith only [hp.loss_mono h]

variable [TopologicalSpace L] [ContinuousInf L] [ContinuousLen L]

lemma Good.penalize (h : D.Good) (hp : p.Nonneg) : (D.penalize p).Good where
  toLaw := h.toLaw.penalize hp
  bdd := h.bdd.imp fun _ hc _ hx ↦ (sub_le_self _ (hp.loss_nonneg _)).trans (hc hx)
  host := h.host
  closed := by
    have hf : Continuous (fun x : L × ℝ ↦ (x.1, x.2 + p.loss x.1)) :=
      continuous_fst.prodMk (continuous_snd.add (Pens.continuous_loss continuous_const continuous_fst))
    simp only [reg_penalize, deg_penalize, le_sub_iff_add_le]
    exact h.closed.preimage hf

lemma FullOn.penalize {x : L} (h : D.FullOn x) (hp : p.Nonneg) :
    (D.penalize p).FullOn x where
  toGood := h.toGood.penalize hp
  top := h.top
  le := h.le

lemma Weak.penalize (h : D.Weak) (hp : p.Nonneg) : (D.penalize p).Weak where
  toLaw := h.toLaw.penalize hp
  bdd := h.bdd.imp fun _ hc _ hx ↦ (sub_le_self _ (hp.loss_nonneg _)).trans (hc hx)
  host := h.host
  usc := by
    have hf : Continuous (fun x ↦ -p.loss x) := (Pens.continuous_loss continuous_const continuous_id).neg
    show UpperSemicontinuousOn (fun x ↦ D.deg x - p.loss x) {x | D.Reg x}
    simpa only [sub_eq_add_neg] using h.usc.add hf.continuousOn.upperSemicontinuousOn

lemma Weak.usc_pObj (h : D.Weak) (p : Pens ι L) (t : ℝ) :
    UpperSemicontinuousOn (D.pObj p t) {x | D.Reg x} := by
  have hl : Continuous (fun x : L ↦ t * len x) := continuous_const.mul continuous_len
  have hf : Continuous (fun x ↦ -p.loss x) := (Pens.continuous_loss continuous_const continuous_id).neg
  unfold pObj
  simp only [sub_eq_add_neg]
  exact (h.usc.add hl.continuousOn.upperSemicontinuousOn).add
    hf.continuousOn.upperSemicontinuousOn

end Law

lemma Good.weak [Lattice L] [OrderBot L] [TopologicalSpace L]
    {D : Deg L ℝ} (h : D.Good) : D.Weak where
  toLaw := h.toLaw
  bdd := h.bdd
  host := h.host
  usc := by
    rw [upperSemicontinuousOn_iff_preimage_Ici]
    intro b
    exact ⟨_, h.closed.preimage (continuous_id.prodMk (continuous_const (y := b))),
      Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.1, h⟩, fun h ↦ h.2⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Deg
