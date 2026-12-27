module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.RankDecay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.ArrowRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Watch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Fare


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits SharedCat
open P2 P3.Vol BSD.Bound

variable {C : Context} {W : WX C} {X Y : Daylit W}

namespace Crossing

variable (e : Crossing W) (f : Cut W.P)

/-- Place the pole fee on y. -/
abbrev pay : Cut W.T := LegTwist.pinCut e.y f

/-- The fee covers this prescription, at resolution r. -/
def Buys (i : W.α) (g : Ticks) (r : ℝ) (φ : ℝ → ℝ) : Prop :=
  Printed g (e.p i) φ ∧
    ∃ w, Pole.uniform w ≤ f.val i ∧ Paid (e.p i) (|r|+g.loss) w φ

end Crossing

/-- Increase by the fee, then mark. -/
def sound (m : X ⟶ Y) (e : Crossing W) (f : Cut W.P) (d : W.T) :
    (Γ X).obj d ⟶ (Γ Y).obj (d + (e.pay f).val) :=
  (Γ X).map (homOfLE (le_add_of_nonneg_right (e.pay f).property)) ≫
    (Γmap m).app _

/-- The estimate at d. -/
structure Sounding (m : X ⟶ Y) (e : Crossing W) (f : Cut W.P) (d : W.T) : Prop where
  sun : Sunlit Y
  watches : Watches Y e.x e.y
  source : ∃ R, Nonempty (Sample X d R)
  middle : ∃ S, Nonempty (Sample X (d+(e.pay f).val) S)
  target : ∃ T, Nonempty (Sample Y (d+(e.pay f).val) T)
  split : IsSplitMono ((Γmap m).app (d+(e.pay f).val))
  bound : ∃ P : Growth, ∀ {R S T} (r : Sample X d R)
    (s : Sample X (d+(e.pay f).val) S) (t : Sample Y (d+(e.pay f).val) T)
    (i : W.α) (g : Ticks) (N : ℝ) (φ : ℝ → ℝ)
    (z : End ((W.arch.eval i).obj T)) (q : (W.arch.eval i).obj T ⟶ (W.arch.eval i).obj T),
    e.Buys f i g N φ →
    (sun.pane watches t i).Law (e.when i) z (fun x y => φ (x-y)) →
    s.shot t i ((Γmap m).app _) ≫ q = 0 →
    Ban.arrowRank (r.shot t i (sound m e f d) ≫ z.coeHom ≫ q) ≤
      Pane.shade P (W.b.u i) g N

variable {I : Type*}

/-- A trim exponent r has been requested. -/
abbrev weather (v : I → ℝ) (p : I × ℝ) : ℝ := |v p.1| + |p.2|

lemma mild (v : I → ℝ) : Poly (weather v) (fun p => v p.1) :=
  (Poly.refl _).of_le' (fun _ => le_add_of_nonneg_right (abs_nonneg _))

lemma gust (v : I → ℝ) : Poly (weather v) (fun p => p.2) :=
  (Poly.refl _).of_le' (fun _ => le_add_of_nonneg_left (abs_nonneg _))

/-- To each trim exponent r a mesh (bin operation), imitating z through requested
accuracy N, with room for a polynomial in r as well as the budget.
Allow also giving up altogether if N itself is polynomial in these.

On one sampled section of Y, after optional reindexing. -/
def Forecast (e : Crossing W) (f : Cut W.P) (v N : I → ℝ) (a : I → W.α)
    (h : Sunlit Y) (w : Watches Y e.x e.y)
    {d T} (t : Sample Y d T)
    (z : ∀ i, End ((W.arch.eval (a i)).obj T)) : Prop :=
  ∃ (g : I × ℝ → Ticks) (z' : ∀ p : I × ℝ, End ((W.arch.eval (a p.1)).obj T))
    (M : I → ℝ) (c : I × ℝ → ℝ),
    Moderate v M ∧
    Poly (weather v) c ∧
    Weight (weather v) (fun p => -N p.1) (fun p => (z p.1 - z' p).coeHom) ∧
    ∀ p, c p < N p.1 →
      (g p).loss ≤ M p.1 ∧
      ∃ φ, e.Buys f (a p.1) (g p) p.2 φ ∧
        (h.pane w t (a p.1)).Law (e.when (a p.1)) (z' p) (fun x y => φ (x-y))

/-- Prescription at accuracy N on each sample. -/
def Predicts (e : Crossing W) (f : Cut W.P) (N : W.α → ℝ) (b : Y ⟶ Y) : Prop :=
  ∀ (h : Sunlit Y) (w : Watches Y e.x e.y) {d T} (t : Sample Y d T),
    Forecast e f W.b.u N (fun i => i) h w t (fun i => t.see i b)

open Filter in
/-- Balance rank and weight by summing successive differences. -/
lemma barometer {P : Probe} [P.Saturated] {x y : I → Ban ℝ P} (hx : ∀ i, (x i).Finite)
    {v N : I → ℝ} {F : ∀ i, x i ⟶ y i}
    {A : ∀ p : I × ℝ, x p.1 ⟶ y p.1} {c : I × ℝ → ℝ} {b : I → ℝ}
    (wt : Weight v (fun _ => 0) F)
    (err : Weight (weather v) (fun p => -N p.1) (fun p => F p.1 - A p))
    (hc : Poly (weather v) c) (hb : Poly v b)
    (low : ∀ p, c p < N p.1 → Ban.arrowRank (A p) ≤ Real.exp (b p.1 - |p.2| / 8)) :
    Weight v (fun i => -N i) F := by
  let u (p : I × ℕ) := |v p.1| + p.2
  have h : Poly u (fun p => v p.1) :=
    (Poly.refl u).of_le' (fun _ => le_add_of_nonneg_right (Nat.cast_nonneg _))
  have j : Poly u (fun p => p.2) := (Poly.refl u).of_le' (by simp [u])
  let r (p : I × ℕ) := 8 * (b p.1 + p.2 + 1)
  have hr : Poly u r :=
    (Poly.const _ _).mul (((h.trans (hb.comp Prod.fst)).add j).add (.const _ _))
  let ι (p : I × ℕ) := (p.1,r p)
  have hw : Poly u (fun p => weather v (ι p)) := h.abs.add hr.abs
  let δ (p : I × ℕ) := max (c (ι p)) (p.2 : ℝ)
  have hδ : Poly u δ := (hw.trans (hc.comp ι)).max j
  let B (p : I × ℕ) : x p.1 ⟶ y p.1 := if δ p < N p.1 then A (ι p) else 0
  have cheap (p) : Ban.arrowRank (B p) ≤ Real.exp (- (p.2 : ℝ) - 1) := by
    unfold B
    split
    · next k =>
        refine (low (ι p) (lt_of_le_of_lt (le_max_left ..) k)).trans (Real.exp_le_exp.mpr ?_)
        change b p.1 - |r p| / 8 ≤ _
        unfold r
        linarith [le_abs_self (8 * (b p.1 + p.2 + 1))]
    · rw [Ban.arrowRank_zero (hx _)]
      positivity
  have error : Weight u (fun p => -N p.1) (fun p => F p.1 - B p) := by
    apply ScaledWeight.cases (fun p => δ p < N p.1)
    · refine (((err.reindex ι).mono hw).reindex Subtype.val).congr ?_
      rintro ⟨p,k⟩
      change _ = F p.1 - B p
      rw [show B p = A (ι p) by exact ite_eq_left k]
    · refine ScaledWeight.congr ((((wt.reindex Prod.fst).mono h).reindex Subtype.val).of_le_add
        (hδ.comp Subtype.val) ?_) ?_
      · rintro ⟨p,k⟩
        change 0 ≤ -N p.1 + δ p
        linarith
      · rintro ⟨p,k⟩
        change F p.1 = F p.1 - B p
        rw [show B p = 0 by exact ite_eq_right k, sub_zero]
  have jump (i : I) (n : ℕ) :
      Ban.arrowRank ((F i - B (i,n+1)) - (F i - B (i,n))) ≤ Real.exp (-scale 0 * n) := by
    rw [sub_sub_sub_cancel_left]
    refine (Ban.arrowRank_sub (hx i) ..).trans
      ((add_le_add (cheap (i,n)) (cheap (i,n+1))).trans ?_)
    dsimp only
    rw [scale_zero,neg_one_mul]
    calc
      _ ≤ Real.exp (- (n : ℝ) - 1) + Real.exp (- (n : ℝ) - 1) :=
        add_le_add le_rfl (Real.exp_le_exp.mpr (by push_cast; linarith))
      _ ≤ Real.exp (- (n : ℝ) - 1) * Real.exp 1 := by
        rw [← mul_two]
        gcongr
        linarith [Real.add_one_le_exp 1]
      _ = _ := by rw [← Real.exp_add, sub_add_cancel]
  obtain ⟨G,hG,lim,-⟩ := ScaledWeight.exists_limit_rank (v := v) (w := fun i => -N i)
    (F := fun i n => F i - B (i,n)) (fun _ => Ban.arrowRank)
    (fun i => Ban.costRank (hx i)) error jump
  refine hG.congr (fun i => tendsto_nhds_unique (lim i) ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (N i))] with n hn
  have k : N i ≤ δ (i,n) := hn.trans (le_max_right ..)
  rw [show B (i,n) = 0 by exact ite_eq_right k.not_gt,sub_zero]

lemma finite_eval (W : WX C) (i : W.α) (R : W.arch.Cat) :
    ((W.arch.eval i).obj R).Finite :=
  W.arch.finite_eval i R C.R.W.finite

namespace Sounding
variable {e : Crossing W} {f : Cut W.P} {d : W.T} {m : X ⟶ Y}
  (h : Sounding m e f d)

/-- The gain on hard precision. -/
lemma balance {R T}
    (r : Sample X d R) (t : Sample Y (d+(e.pay f).val) T)
    {q : (Γ Y).obj (d+(e.pay f).val) ⟶ (Γ Y).obj (d+(e.pay f).val)}
    (hq : (Γmap m).app _ ≫ q = 0)
    {v N : I → ℝ} {a : I → W.α} (ha : Poly v (fun i => W.b.u (a i)))
    {z : ∀ i, End ((W.arch.eval (a i)).obj T)}
    (wt : Weight v (fun _ => 0) (fun i => (z i).coeHom))
    (play : Forecast e f v N a h.sun h.watches t z) :
    Weight v (fun i => -N i)
      (fun i => r.shot t (a i) (sound m e f d) ≫ (z i).coeHom ≫ t.shot t (a i) q) := by
  obtain ⟨S,⟨s⟩⟩ := h.middle
  obtain ⟨P,cost⟩ := h.bound
  obtain ⟨g,z',M,c,hM,hc,err,k⟩ := play
  let l i := r.shot t (a i) (sound m e f d)
  let n i := t.shot t (a i) q
  have hl : Weight v (fun _ => 0) l := ((W.arch.weight_eval _).reindex a).mono ha
  have hn : Weight v (fun _ => 0) n := ((W.arch.weight_eval _).reindex a).mono ha
  let A (p : I × ℝ) := l p.1 ≫ (z' p).coeHom ≫ n p.1
  refine barometer (fun i => finite_eval W (a i) R) (A := A)
    ((hl.comp (wt.comp hn)).of_le (by simp)) ?_ hc ((ha.abs.add hM.ell).growth P) ?_
  · refine ScaledWeight.congr
      ((((hl.reindex Prod.fst).mono (mild v)).comp
       (err.comp ((hn.reindex Prod.fst).mono (mild v)))).of_le (by simp)) ?_
    intro p
    unfold A
    rw [End.coeHom_sub, Preadditive.sub_comp, Preadditive.comp_sub]
  · intro p cheap
    obtain ⟨loss,φ,buys,law⟩ := k p cheap
    refine (cost r s t _ _ _ _ _ _ buys law ?_).trans ?_
    · unfold n
      rw [← s.shot_comp,hq,s.shot_zero]
    · refine Real.exp_le_exp.mpr (sub_le_sub_right
        (P.mono (add_le_add le_rfl ?_)) _)
      unfold ell
      apply Real.log_le_log (by positivity)
      rw [abs_of_nonneg (g p).loss_nonneg]
      exact add_le_add le_rfl (loss.trans (le_abs_self _))

variable {b : Y ⟶ Y} {N : W.α → ℝ} (pb : Predicts e f N b)
include h pb

lemma vanishing (q : (Γ Y).obj (d+(e.pay f).val) ⟶ (Γ Y).obj (d+(e.pay f).val))
    (hq : (Γmap m).app _ ≫ q = 0) :
    (Obj.change (W.arch.atPrec N).toPrec).map
      (sound m e f d ≫ (Γmap b).app _ ≫ q) = 0 := by
  obtain ⟨R,⟨r⟩⟩ := h.source
  obtain ⟨T,⟨t⟩⟩ := h.target
  rw [← RepBy.send_inj (r.change _) (t.change _), RepBy.send_zero, RepBy.change_send]
  apply (W.arch.atPrec_zero h.sun.light _ _).mpr
  refine (h.balance r t hq (Poly.refl _) (W.arch.weight_eval _)
    (pb h.sun h.watches t)).congr ?_
  intro i
  change r.shot t i _ ≫ (t.see i b).coeHom ≫ t.shot t i q = r.shot t i _
  rw [t.see_coeHom, ← t.shot_comp, ← r.shot_comp]

/-- Thus the operation descends at d, after paying, to precision N. -/
lemma descends (_nn : ∀ i, 0 ≤ N i) :
    ∃ a : (Γ X).obj d ⟶ (Γ X).obj (d+(e.pay f).val),
      (Obj.change (W.arch.atPrec N).toPrec).map (a ≫ (Γmap m).app _) =
        (Obj.change (W.arch.atPrec N).toPrec).map
          (sound m e f d ≫ (Γmap b).app _) := by
  let i := (Γmap m).app (d+(e.pay f).val)
  obtain ⟨⟨⟨p,hp⟩⟩⟩ := h.split
  have sq : i ≫ (𝟙 _ - p ≫ i) = 0 := by
    rw [Preadditive.comp_sub,Category.comp_id,← Category.assoc,show i ≫ p = 𝟙 _ from hp,
      Category.id_comp,sub_self]
  have z := h.vanishing pb _ sq
  rw [← Category.assoc,Preadditive.comp_sub,Category.comp_id,Functor.map_sub,
    sub_eq_zero,← Category.assoc] at z
  exact ⟨_,z.symm⟩

end Sounding

namespace Crossing

variable (e : Crossing W) (f : Cut W.P)

/-- Full payment (all prescriptions), with resolution N and the grid loss.
For hard precision N. -/
def Ticket (g : W.α → Ticks) (N : W.α → ℝ) : Prop :=
  ∀ i, ∃ w, Pole.uniform w ≤ f.val i ∧ Fare (e.p i) (|N i| + (g i).loss) w

variable {e f} {g : W.α → Ticks} {N : W.α → ℝ}

lemma Ticket.buys (pay : e.Ticket f g N) (i : W.α) {φ : ℝ → ℝ}
    (h : Printed (g i) (e.p i) φ) :
    e.Buys f i (g i) (N i) φ :=
  let ⟨w,le,k⟩ := pay i
  ⟨h,w,le,k.any φ⟩

end Crossing

variable {e : Crossing W} {f : Cut W.P}

/-- Step test version: can ask for precision even polynomial in the
trim exponent covered by the fee. -/
lemma Forecast.binned {a : I → W.α} {v N R : I → ℝ}
    {h : Sunlit Y} {w : Watches Y e.x e.y} {d T} {t : Sample Y d T}
    {z : ∀ i, End ((W.arch.eval (a i)).obj T)}
    {g : I → Ticks} (hg : Moderate v (fun i => (g i).loss))
    (prec : Poly (fun i => |v i| + max (R i) 0) N)
    (bins : ∀ i, ∃ φ,
      (h.pane w t (a i)).Law (e.when (a i)) (z i) (fun x y => φ (x-y)) ∧
      Printed (g i) (e.p (a i)) φ ∧
      ∃ k, Pole.uniform k ≤ f.val (a i) ∧ Paid (e.p (a i)) (R i + (g i).loss) k φ) :
    Forecast e f v N a h w t z := by
  obtain ⟨P,k⟩ := prec
  refine ⟨(fun p => g p.1), (fun p => z p.1), _,_,hg,
    (Poly.refl (weather v)).growth P, ?_, ?_⟩
  · simp only [sub_self, End.coeHom_zero]
    exact ScaledWeight.zero
  intro p cheap
  have le : |p.2| ≤ R p.1 := by
    by_contra! lt
    apply cheap.not_ge
    refine (le_abs_self _).trans ((k p.1).trans (P.mono ?_))
    rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (le_max_right _ _))]
    exact add_le_add le_rfl (max_le lt.le (abs_nonneg _))
  obtain ⟨φ,law,print,k,hk,pay⟩ := bins p.1
  exact ⟨le_rfl,φ,⟨print,k,hk,pay.mono (add_le_add le le_rfl)⟩,law⟩

lemma Predicts.of_stripe {g : W.α → Ticks} {N R : W.α → ℝ}
    (k : QSlot.Killed Y e.cut) (hg : Ticks.Allowed W.b.u g)
    (prec : Poly (fun i => |W.b.u i| + max (R i) 0) N)
    (pay : ∀ i, ∃ w, Pole.uniform w ≤ f.val i ∧
      Paid (e.p i) (R i + (g i).loss) w (fun s => lamp (s ∈ (g i).stripe))) :
    Predicts e f N (stripe Y e.x e.y g) := by
  intro h w d T t
  refine .binned hg.loss prec (fun i =>
    ⟨(fun s => lamp (s ∈ (g i).stripe)),
      (h.stripe_law w hg t i).restricts (h.covered e k w t i), ?_, pay i⟩)
  intro x _ y _ b
  simp [Ticks.stripe,b]


/-- A posted rate buys φ while the total of trim exponent plus grid loss
is up to requested N — modulo a polynomial (absorbing, for instance,
the constant and span term of `Paid`). Set φ=id for all prescriptions. -/
def Crossing.Rate (e : Crossing W) (f : Cut W.P) (N : W.α → ℝ)
    (φ : W.α → ℝ → ℝ) : Prop :=
  ∃ δ, Poly W.b.u δ ∧
    ∀ i, ∃ w, Pole.uniform w ≤ f.val i ∧ Paid (e.p i) (N i - δ i) w (φ i)

namespace Predicts
variable {N : W.α → ℝ} (k : QSlot.Killed Y e.cut)
include k

/-- Switched exponential. Use `sel` e.g. id plus (coarse) stripe times tint c.
Its law is then immediate by the law algebra. Fine grid g is to be chosen
so (switched) *rounded* exponential agrees across the unpaid contacts. -/
lemma switched_grid
    (g : W.α × ℝ → Ticks) {M : W.α → ℝ} (m : Moderate W.b.u M)
    (width : ∀ p, (g p).h ≤ 1)
    (loss : ∀ p, (g p).loss ≤ M p.1)
    {c : W.α × ℝ → ℝ} (small : Poly (weather W.b.u) c)
    (mesh : ∀ p, Real.log (g p).h ≤ - N p.1 + c p)
    (a : ℝ) (φ : W.α → ℝ → ℝ) (sel : Y ⟶ Y)
    (law : ∀ (h : Sunlit Y) (w : Watches Y e.x e.y) {d T} (t : Sample Y d T) (i : W.α),
      (h.pane w t i).Law (e.when i) (t.see i sel) (fun x y => φ i (x-y)))
    (pay : ∀ p, c p < N p.1 → e.Buys f p.1 (g p) p.2
      (fun s => φ p.1 s * Real.exp (a * (g p).round s))) :
    Predicts e f N ((xp Y e.y (-a) ≫ xp Y e.x a) ≫ sel) := by
  intro h w d T t
  refine ⟨g,(fun p => t.see p.1 sel * (h.pane w t p.1).xps (g p) a),_,_,m,small,?_,
    fun p cp => ⟨loss p,_,pay p cp,(law h w t p.1).mul
      ((h.xps_law w t p.1 _ a).restricts (h.covered e k w t p.1))⟩⟩
  have wt : Weight W.b.u (fun _ => 0) (fun i => (t.see i sel).coeHom) :=
    W.arch.weight_eval _
  have ok : Ticks.Allowed (W.b.u ∘ Prod.fst) g := by
    refine ⟨(Moderate.const _ 1).of_le' (fun p => ?_), (m.comp Prod.fst).of_le' (fun p => ?_)⟩
    · rw [abs_of_pos (g p).pos]; exact width p
    · rw [abs_of_nonneg (g p).loss_nonneg]; exact loss p
  have err := ((h.xp_error w Prod.fst ok width t a).comp (wt.reindex Prod.fst)).mono (mild _)
  refine ScaledWeight.congr (err.of_le_add small (by simpa using mesh)) ?_
  intro p
  dsimp only
  rw [t.see_comp _ _ sel,← mul_sub,End.coeHom_mul]

/-- In particular, with a single grid at requested accuracy and trim exponent N. -/
lemma switched {g : W.α → Ticks} (hg : Ticks.Allowed W.b.u g)
    (gh : ∀ i, (g i).h ≤ 1)
    (mesh : ∀ i, Real.log (g i).h ≤ - N i) (a : ℝ)
    (φ : W.α → ℝ → ℝ) (sel : Y ⟶ Y)
    (law : ∀ (h : Sunlit Y) (w : Watches Y e.x e.y) {d T} (t : Sample Y d T) (i : W.α),
      (h.pane w t i).Law (e.when i) (t.see i sel) (fun x y => φ i (x-y)))
    (pay : ∀ i, e.Buys f i (g i) (N i)
      (fun s => φ i s * Real.exp (a * (g i).round s))) :
    Predicts e f N ((xp Y e.y (-a) ≫ xp Y e.x a) ≫ sel) := by
  refine switched_grid k _ hg.loss (fun p => gh p.1) (fun _ => le_rfl)
    ((gust _).abs) (fun p => (mesh _).trans (le_add_of_nonneg_right (abs_nonneg _)))
    a φ sel law ?_
  intro p cp
  obtain ⟨print,w,hw,paid⟩ := pay p.1
  exact ⟨print,w,hw,paid.mono (add_le_add (cp.le.trans (le_abs_self _)) le_rfl)⟩

lemma of_xp (hN : Moderate W.b.u N)
    (a : ℝ) (rate : e.Rate f N (fun _ s => s)) :
    Predicts e f N (xp Y e.y (-a) ≫ xp Y e.x a) := by
  obtain ⟨δ,hδ,pay⟩ := rate
  let c (p : W.α × ℝ) := |p.2| + |δ p.1|
  let g (p : W.α × ℝ) : Ticks :=
    ⟨0, Real.exp (-max (N p.1 - c p) 0), Real.exp_pos _⟩
  have hc : Poly (weather W.b.u) c :=
    (gust _).abs.add ((mild _).trans (hδ.abs.comp Prod.fst))
  have mesh' p : Real.log (g p).h = -max (N p.1 - c p) 0 := Real.log_exp _
  have loss p : (g p).loss = max (N p.1 - c p) 0 := by simp [Ticks.loss,mesh']
  rw [← Category.comp_id (xp _ _ _ ≫ _)]
  refine switched_grid k g hN.abs
    (fun _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right ..)))
    ?_ hc ?_ a (fun _ _ => 1) _ ?_ ?_
  · intro p
    rw [loss]
    exact max_le ((sub_le_self _ (show 0 ≤ c p by unfold c; positivity)).trans
      (le_abs_self _)) (abs_nonneg _)
  · intro p
    rw [mesh']
    linarith [le_max_left (N p.1 - c p) 0]
  · intro h w d T t i
    rw [t.see_id]
    exact Pane.Law.one (h.covered e k w t i)
  · intro p cp
    obtain ⟨w,hw,fare⟩ := pay p.1
    refine ⟨?_,w,hw,(Fare.any fare _).mono ?_⟩
    · intro x _ y _ b
      simp only [Ticks.round,b]
    · rw [loss,max_eq_left (sub_nonneg.mpr cp.le)]
      unfold c
      linarith [le_abs_self (δ p.1)]

end Predicts
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time
