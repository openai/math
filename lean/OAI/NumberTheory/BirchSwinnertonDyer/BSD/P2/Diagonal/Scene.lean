module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.LiteralSplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.DiskStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Lifting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Glue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TaylorRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Display

/-!
## Calculating on a one-coordinate canvas

We model root order by the direction of a pin at one cell of places.
An ordinary test at list index I gives, at each *pair* of rows, a
section of the pencil, additive eventually for the pairs filter:
take difference of any literal representatives.
Membership in score levels incurs actual valuation
and vanishing bounds on these sections.

Here we prove the dictionary including the return from literal
bounds on a disk value to a score-level inequality. Vanishing
through a jet depth actually implies *strict* inequality on
multiplicities eventually, by the one-row trick.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal

open Canvas _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter
open _root_.CategoryTheory CategoryTheory SharedCat
open Pencil (HighRoot GaussLB highRoot_iff)

/-- Unit pin for a place at field level F. -/
def here (v : AbsPlace) (F : Level) := (Cell.place F (v.res F)).pole

lemma here_pos (v F) : 0 < here v F := Cell.pole_pos _
lemma here_pin (v F) : (here v F).IsPin := Cell.isPin_place _ _
lemma here_valid (v F) : (here v F).Valid F :=
  ⟨here_pin _ _, (Cell.place F (v.res F)).atLevel⟩

open Classical in
lemma here_apply (v F w) : here v F (.inl w) = if w.res F = v.res F then 1 else 0 :=
  Cell.place_pole_inl ..
@[simp] lemma here_self (v F) : here v F (.inl v) = 1 := by simp [here_apply]

/-- Constant as a family on one coordinate. -/
abbrev single {α : Type*} (x : α) : Unit → α := fun _ => x

structure Scene (P : Pencil) (a : ℚ) where
  B : Canvas
  q : Pole
  valid : q.Valid B.F
  v : AbsPlace

namespace Scene
variable {P : Pencil} {a : ℚ} (S : Scene P a) {I : Index}

abbrev obj := S.B.obj (single P) (single a) S.q
abbrev Test (I : Index) := S.obj.Test I
abbrev pairs (I : Index) := Count.pairs (S.B.scale Unit) I
abbrev coords := S.B.coords (single P) (single a)
abbrev jet := S.B.jetScore (single P) (single a) S.q ()
abbrev root := pinScore S.coords S.B.F S.q (here S.v S.B.F)
abbrev scale {I : ℕ → Type} (z : Count.Pair I) : ℝ := z.n.factorial
lemma scale_pos {I : ℕ → Type} (z : Count.Pair I) : 0 < scale z := by unfold scale; positivity

def lift (f : S.Test I) := (roomRead_surj S.valid f).choose

lemma bound_lift (f : S.Test I) :
    BB (S.B.scale Unit) S.B.F S.q (S.lift f) :=
  (roomRead_surj S.valid f).choose_spec.1
lemma read_lift (f : S.Test I) :
    roomRead S.coords S.B.F S.q I (S.lift f) = f :=
  (roomRead_surj S.valid f).choose_spec.2

/-- Difference sections. -/
def diff (f : S.Test I) (z : Count.Pair I) : P.USec :=
  inflate (single P) (degrees (single P) (single a) z.n) (delta (S.lift f) z)

lemma diff_pure (f : S.Test I) (z) :
    (S.diff f z).Pure (single (P.power a z.n.factorial)) :=
  pure_inflate (single P) (degrees (single P) (single a) z.n) _

lemma diff_add (f g : S.Test I) :
    ∀ᶠ z in S.pairs I, S.diff (f+g) z = S.diff f z + S.diff g z := by
  have e := (roomRead_eq (c:=S.coords) S.valid (S.bound_lift (f+g))
    ((S.bound_lift f).add (S.bound_lift g))).mp
      (by rw [roomRead_add S.valid (S.bound_lift f) (S.bound_lift g),
        S.read_lift,S.read_lift,S.read_lift])
  filter_upwards [(cost_sub_zero_iff_pairs ..).mp e] with z hz
  rw [diff,hz,delta_add,map_add]
  rfl

lemma fits_power (P : Pencil) {I : ℕ → Type} (z : Count.Pair I) (ha : 0 < a) :
    Fits P (P.power a z.n.factorial) (scale z) a :=
  (P.power_upper ha.le _).trans (mul_comm ..).le

lemma diff_zero (I) :
    ∀ᶠ z in S.pairs I, S.diff 0 z = 0 := by
  filter_upwards [S.diff_add (0 : S.Test I) 0] with z hz
  simpa using hz

private lemma exact_depress {n x} (hx : Exact (S.B.scale Unit) S.B.F S.q n x) (r : ℝ) :
    Exact (S.B.scale Unit) S.B.F (S.q - r⁺ • here S.v S.B.F) n x ↔
      S.v.abs x ≤ (S.B.scale Unit).rad n (S.q (.inl S.v) - r) := by
  constructor
  · intro h
    have := h.2 S.v
    rw [Pole.sub_apply,Pole.smul_apply,here_self,mul_one] at this
    exact this.trans ((S.B.scale Unit).rad_mono n (sub_le_sub_left (le_posPart r) _))
  · intro h
    rcases le_total r 0 with hr|hr
    · simpa [posPart_eq_zero.mpr hr]
    refine ⟨hx.1,fun w => ?_⟩
    rw [posPart_eq_self.mpr hr,Pole.sub_apply,Pole.smul_apply,here_apply]
    split
    · rename_i he
      rw [mul_one,S.valid.2.place he]
      have e (y : S.B.F) : w.abs y = S.v.abs y := by
        rw [w.abs_coe,S.v.abs_coe,he]
      exact le_trans (e ⟨x,hx.1⟩).le h
    · simpa using hx.2 w

/-- Root score is relative to top. -/
def offset := S.q (.inl S.v)

lemma in_root (f : S.Test I) (r) :
    In f (S.root.level r) ↔
      ∀ᶠ z in S.pairs I, HighRoot S.v (S.diff f z) (scale z * (r-S.offset)) := by
  conv_lhs =>
    rw [← S.read_lift f, in_pinScore S.valid (here_valid ..) (here_pos ..) (S.bound_lift f)]
  apply eventually_congr
  filter_upwards [BB.pairs_exact S.coords (I:=I) (S.bound_lift f) S.valid] with z hz
  simp only [fun j => S.exact_depress (hz j) r, highRoot_iff]
  refine (all_coeff_inflate (single P) (degrees (single P) (single a) z.n)
    (delta (S.lift f) z)
    (fun x => S.v.abs x ≤ (S.B.scale Unit).rad z.n (S.q (.inl S.v)-r))
    (by rw [map_zero]; exact (Scale.rad_pos ..).le)).symm.trans ?_
  have e : -(scale z * (r-S.offset)) = scale z * (S.q (.inl S.v) - r) := by
    unfold offset
    ring
  rw [e]
  simp only [Sec.uni_apply,diff]
  constructor
  · exact fun h m => h (fun _ => m)
  · exact fun h m => h (m ())

def HighAt (f : S.Test I) (x : P.Point) (l h : ℝ) :=
  ∀ᶠ z in S.pairs I, GaussLB S.v (S.diff f z) x l (scale z * (h-S.offset))

variable {x y : P.Point} {l m h : ℝ} {D : Pattern P}

lemma highAt_zero (I) : S.HighAt (0 : S.Test I) x l h := by
  filter_upwards [S.diff_zero I] with z hz using fun hn => (hn hz).elim

lemma highAt_add (hv : P.Sound S.v) (hl : 0 ≤ l)
    {f g : S.Test I} (hf : S.HighAt f x l h) (hg : S.HighAt g x l h) :
    S.HighAt (f+g) x l h := by
  filter_upwards [hf,hg,S.diff_add f g] with z hf hg e
  rw [e]
  exact hf.add hv hl hg (S.diff_pure _ _) (S.diff_pure _ _)

variable [P.IsArith]

lemma zeros_gt (hx : P.GoodPoint x S.B.F)
    {f : S.Test I} {u} (hf : In f ((S.jet x).level u)) :
    ∀ᶠ z in S.pairs I, S.diff f z ≠ 0 → scale z * u < (S.diff f z).zeros x := by
  have hh := (Rows.rows S.B u).add_one
  rw [← S.read_lift f] at hf
  have h := (in_jetCut (P:=single P) (a:=single a) (i:=()) (I:=I)
    S.valid hx hh (S.bound_lift f)).mp (by rw [← jetScore_level_eq S.valid hx hh]; exact hf)
  filter_upwards [h] with z h hn
  rw [vanish_iff_order, ← diff,
    ← (S.diff_pure f z).zeros_eq hn] at h
  apply (Nat.lt_floor_add_one _).trans_le
  exact_mod_cast h

lemma highAt_piece (hl : 0 ≤ l) (hx : P.GoodPoint x S.B.F)
    {f : S.Test I} {u} (hf : In f (S.root.level (h-l*u) ⊓ (S.jet x).level u)) :
    S.HighAt f x l h := by
  rw [in_inf, in_root] at hf
  filter_upwards [hf.1,S.zeros_gt hx hf.2] with z hr hz
  exact (hr.high hl (fun hn => (hz hn).le)).mono (by linarith)

lemma highAt_score (ha : 0 < a) (hv : P.Sound S.v) (hl : 0 ≤ l)
    (hx : P.GoodPoint x S.B.F) {e : ℝ} (he : 0 < e) {f : S.Test I}
    (hf : In f ((S.root + (S.jet x).scale l).level h)) :
    S.HighAt f x l (h-e) := by
  obtain ⟨M⟩ := Stencil.exists_stencil ha hl he
  obtain ⟨g,hg,rfl⟩ := in_finset_sup.mp (hf.mono (M.primal _ _
    (canvas_full S.B (single P) (single a) S.q () x)
    (jetScore_end (P:=single P) (a:=single a) (i:=()) S.valid hx) _))
  exact Finset.sum_induction _ (fun f => S.HighAt f x l (h-e))
    (fun _ _ => S.highAt_add hv hl) (S.highAt_zero _)
    (fun _ hu => S.highAt_piece hl hx (hg _ hu))

abbrev expandBox (P : Pencil) (a : ℚ) (n : ℕ) :=
  inflate (single P) (degrees (single P) (single a) n)

omit [P.IsArith] in
lemma diff_read {z : Lists I (Box (single P) (single a))}
    (hz : BB (S.B.scale Unit) S.B.F S.q z) :
    ∀ᶠ r in S.pairs I,
      S.diff (S.B.read _ _ S.q I z) r = expandBox P a r.n (delta z r) := by
  have h := (roomRead_eq (c:=S.coords) S.valid (S.bound_lift _) hz).mp (S.read_lift _)
  exact ((cost_sub_zero_iff_pairs ..).mp h).mono fun r hr => congrArg _ hr

omit [P.IsArith] in
lemma aisle_eq {n} (m : Box (single P) (single a) n) (z) :
    aisle () m z = expandBox P a n z := by
  apply Sec.uni_injective
  dsimp only [aisle,LinearMap.coe_mk,AddHom.coe_mk]
  rw [expand_uni, ← slice_inflate, Sec.slice_unit]

omit [P.IsArith] in
lemma expand_repeat {n z} (L : Unary P)
    (h : P.At (P.power a n.factorial) (L (expandBox P a n z))) :
    expandBox P a n ((repeatOn _ _ () n L).mulVec z) = L (expandBox P a n z) := by
  refine (congrArg _ ?_).trans (inflate_restrict (single P) (degrees (single P) (single a) n) h)
  apply aisle_ext (i:=())
  intro m
  rw [aisle_repeat _ _ _ (by rw [aisle_eq]; exact h),aisle_eq, aisle_eq]
  symm
  exact inflate_restrict _ _ h

abbrev stage (c : Pole) : Subobject S.obj :=
  ledge S.B (single P) (single a) S.q c

/-- Extract each root-vs-jet cut using the lifting operator. -/
lemma extract (hl : 0 ≤ l) (hx : P.GoodPoint x S.B.F)
    {u : ℚ} {c : Pole} (hc : c.Valid S.B.F) (cn : 0 ≤ c)
    (hs : ∀ᶠ n in (S.B.scale Unit).f,
      ∃ L, Lifts S.v x u S.B.F c (P.power a n.factorial) n.factorial L)
    {f : S.Test I} (hf : S.HighAt f x l h) (he : In f (S.stage c)) :
    In f (S.root.level (h-l*u) ⊔ (S.jet x).level u) := by
  have : ∃ L : ℕ → Unary P, ∀ᶠ n in (S.B.scale Unit).f,
      Lifts S.v x u S.B.F c (P.power a n.factorial) n.factorial (L n) :=
    ⟨fun _ => Classical.epsilon _, hs.mono fun _ h => Classical.epsilon_spec h⟩
  obtain ⟨L,sp⟩ := this
  obtain ⟨z,hz,rfl⟩ := (in_ledge S.valid hc cn _).mp he
  have hz' := hz.mono (sub_le_self _ cn)
  let w := run (fun n => repeatOn (single P) (single a) () n (L n)) z
  have hw : BB (S.B.scale Unit) S.B.F S.q w := by
    rw [show S.q = c + (S.q - c) by abel]
    exact (repeatOn_bound (sp.mono fun _ h => h.tint)).act hz S.coords.slow
  have good := (pairs_tendsto _ I.val).eventually sp
  have eq : ∀ᶠ r in S.pairs I, expandBox P a r.n (delta w r) =
      L r.n (expandBox P a r.n (delta z r)) := by
    filter_upwards [good] with r hr
    rw [show w = _ from rfl,delta_run]
    exact expand_repeat _ (hr.pure (pure_inflate _ _ _))
  refine in_sup.mpr ⟨S.B.read _ _ S.q I w,S.B.read _ _ S.q I (z-w),?_,?_,?_⟩
  · rw [in_root]
    filter_upwards [hf,S.diff_read hz', S.diff_read hw,good,eq] with r hf ez ew hr eq
    rw [ez] at hf
    rw [ew,eq,show scale r * (h-l*u-S.offset) = scale r * (h-S.offset) - scale r * u * l by ring]
    exact hr.high (pure_inflate _ _ _) hl hf
  · apply (in_jetScore S.valid hx (hz'.sub hw) _).mpr
    filter_upwards [good,eq] with r hr eq
    rw [vanish_iff_order,rows_cast,delta_sub,map_sub,eq]
    exact hr.rows (pure_inflate _ _ _)
  · unfold Canvas.read
    rw [roomRead_sub (c:=S.B.coords (single P) (single a)) (I:=I) S.valid hz' hw]
    abel

abbrev phi (x : P.Point) (l : ℝ) := S.root + (S.jet x).scale l

/-- Field/cost prerequisites for each mesh lift. -/
def Funded (v : AbsPlace) (y : P.Point) (a u : ℚ) (c : Pole) (F : Level) :=
  ∃ b : Pole, b.Valid F ∧ 0 ≤ b ∧ b ≤ c ∧
    ∀ᶠ n : ℕ in atTop, ∃ L, Lifts v y u F b (P.power a n.factorial) n.factorial L

omit [P.IsArith] in
lemma fund (ha : 0 < a) {v} (hv : P.Sound v)
    {e : ℝ} (M : Stencil a m e) (y : P.Point) :
    ∃ c : Pole, c.IsFee ∧ ∀ᶠ F in atTop, ∀ u ∈ M.nodes, Funded v y a u c F := by
  choose b hb cert using fun u : M.nodes =>
    exists_lifts hv y u ha (M.range _ u.2).1 (M.range _ u.2).2
  refine ⟨∑ u, b u,
    Finset.sum_induction _ _ (fun _ _ h h' => h.add h') .zero (fun u _ => hb u),
    (eventually_all_finset _).mpr fun u hu => ?_⟩
  let i : M.nodes := ⟨u,hu⟩
  filter_upwards [cert i,eventual_valid (hb i).pin] with F cert vf
  exact ⟨_,vf,(hb i).nonneg,
    Finset.single_le_sum (fun j _ => (hb j).nonneg) (Finset.mem_univ _),cert⟩

lemma secant {ι : Type*} [Fintype ι] {x : ι → P.Point} {l h : ι → ℝ}
    (ha : 0 < a) (hv : P.Sound S.v)
    {j e : ℝ} (d : DiskLaw P S.v a x l h y m j) (hl : ∀ i, 0 ≤ l i)
    (hx : ∀ i, P.GoodPoint (x i) S.B.F) (hy : P.GoodPoint y S.B.F)
    (M : Stencil a m e) {c : Pole} (hc : c.Valid S.B.F)
    (fund : ∀ u ∈ M.nodes, Funded S.v y a u c S.B.F) (s : ℝ) :
    S.stage c ⊓ (⨅ i, (S.phi (x i) (l i)).level (h i+s)) ≤
      (S.phi y m).level (j+s-e-e) := by
  apply le_trans _ (M.dual S.root (S.jet y)
    (canvas_full S.B (single P) (single a) S.q () y)
    (jetScore_end (P:=single P) (a:=single a) (i:=()) S.valid hy) (j+s-e))
  apply Finset.le_inf
  intro u hu
  obtain ⟨b,vb,bn,le,cert⟩ := fund u hu
  apply le_of_in
  intro I f hf
  rw [in_inf,in_iInf] at hf
  refine S.extract M.length hy vb bn (cert.filter_mono S.B.u.toFilter_le) ?_
    (hf.1.mono (ledge_anti _ _ _ S.valid vb hc bn le))
  filter_upwards [eventually_all.mpr (fun i => S.highAt_score ha hv (hl i) (hx i) M.slack (hf.2 i))]
    with z hz hn
  have e' (j' : ℝ) : j'+s-e-S.offset = j'+(s-e-S.offset) := by ring
  simp only [e'] at hz ⊢
  exact d (fits_power _ z ha) (scale_pos z) (S.diff_pure _ _) hn (fun i => hz i hn)

end Scene

/-! ### Transfer to levels on a wire -/

namespace Ruler

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {W : Wire C} {P : Pencil} {a : ℚ} (X : Ruler P a W)
variable {p q : Pole} {F : Level} {v : AbsPlace} {D : Pattern P}

abbrev phi (v : AbsPlace) (F : Level) (p : Pole) (x : P.Point) (l : ℝ) :=
  W.depth p (here v F) + (X.jet p x).scale l

private def ready (e : Expr (single P)) (F : Level) := ∀ m ∈ e.vars, m.AtLevel F

private lemma ready_inf (e d : Expr (single P)) :
    ready (e.inf d) F ↔ ready e F ∧ ready d F := by simp [ready, or_imp, forall_and]

private abbrev marks (p : Pole) := W.mark (single P) p (fun _ => X.jet p)

private lemma ratio (hq : q.Valid F) (he : q.width = p.width)
    {e} (hr : ready e F) :
    size ((e.eval (X.marks p)).level 0) =
      X.factor / volume (single a) *
        size ((e.eval ((paint X.u F).mark (single P) (single a) q)).level 0) := by
  have ha : ∀ i, 0 < single a i := fun _ => X.pos
  have ar : ∀ i, (single P i).IsArith := fun _ => X.arith
  have hd : W.Displays (single P) p (fun _ => X.jet p) X.u (single a) X.factor := X.displays p
  rw [marks,hd,size_eval (C:=paint X.u F) _ hq hr,he,show (paint X.u F).c = 1 from rfl,
    div_one, ← mul_assoc,div_mul_cancel₀ _ (volume_pos ha).ne']

private lemma pull_le (hq : q.Valid F) (he : q.width = p.width) {e d}
    (hr : ready e F) (hr' : ready d F)
    (h : let m := (paint X.u F).mark (single P) (single a) q
      (e.eval m).level 0 ≤ (d.eval m).level 0) :
    (e.eval (X.marks p)).level 0 ≤ (d.eval (X.marks p)).level 0 := by
  have h₂ := X.ratio hq he hr
  have h₃ := X.ratio hq he ((ready_inf ..).mpr ⟨hr,hr'⟩)
  rw [Term.eval,Score.level_inf,Term.eval,Score.level_inf,inf_eq_left.mpr h] at h₃
  exact inf_eq_left.mp (eq_of_le_of_size_le inf_le_left (h₂.trans h₃.symm).le)

variable {ι : Type*}

private abbrev paintmark (X : Ruler P a W) (F q) :=
  (paint X.u F).mark (single P) (single a) q

private lemma pull_fin (hq : q.Valid F) (he : q.width = p.width)
    {e d} (hr : ready e F) (hr' : ready d F)
    {t : ι → Expr (single P)} (ht : ∀ i, ready (t i) F) (s : Finset ι)
    (h : (e.eval (X.paintmark F q)).level 0 ⊓
        (⨅ i ∈ s, ((t i).eval (X.paintmark F q)).level 0)
      ≤ (d.eval (X.paintmark F q)).level 0) :
    (e.eval (X.marks p)).level 0 ⊓ (⨅ i ∈ s, ((t i).eval (X.marks p)).level 0)
      ≤ (d.eval (X.marks p)).level 0 := by
  classical
  induction s using Finset.induction_on generalizing e with
  | empty =>
    simp only [Finset.notMem_empty, iInf_false, iInf_top, inf_top_eq] at h ⊢
    exact X.pull_le hq he hr hr' h
  | @insert i s _ ih =>
    rw [Finset.iInf_insert, ← inf_assoc] at h ⊢
    have H := ih ((ready_inf ..).mpr ⟨hr,ht i⟩)
    rw [Term.eval,Score.level_inf,Term.eval,Score.level_inf] at H
    exact H h

/-- Transfer secant estimate at the largest pole.
Depth and φ here are relative to that pole.
The extra pin expense allows enough room to lift the disk bound. -/
lemma secant_dsl (hv : P.Sound v) [Fintype ι]
    {x : ι → P.Point} {l h : ι → ℝ} {y : P.Point} {m j : ℝ}
    (d : DiskLaw P v a x l h y m j) (hl : ∀ i, 0 ≤ l i) (hm : 0 ≤ m)
    {ε : ℝ} (he : 0 < ε) :
    ∃ c : Pole, 0 ≤ c ∧ ∀ p, ∀ᶠ F in atTop, ∀ s,
      W.clipCut p (p-c) ⊓ (⨅ i, (X.phi v F p (x i) (l i)).level (h i+s)) ≤
        (X.phi v F p y m).level (j+s-ε-ε) := by
  have := X.arith
  have ar : ∀ i, (single P i).IsArith := fun _ => X.arith
  obtain ⟨M⟩ := Stencil.exists_stencil X.pos hm he
  obtain ⟨c,fee,fund⟩ := Scene.fund X.pos hv M y
  let entry : Expr (single P) := toll c
  refine ⟨c,fee.nonneg,fun p => ?_⟩
  obtain ⟨q,hq,eq⟩ := exists_pin_width p
  filter_upwards [eventual_valid hq,eventual_valid fee.pin,
    eventually_all.mpr (fun i => P.eventually_goodPoint (x i)),P.eventually_goodPoint y,
    (eventually_all_finset entry.vars).mpr (fun m _ => eventual_marker m), fund]
    with F hq hc hx hy (hE : ready entry F) fund s
  let S : Scene P a := ⟨paint X.u F,q,hq,v⟩
  let root : Expr (single P) := .atom (.pin (here v F))
  let node (x : P.Point) (l t) : Expr (single P) :=
    .shift (.add root (.scale (.atom (.jet () x)) l)) (-t)
  let N := node y m (j+s-ε-ε)
  have hr : ready root F := by
    intro m hm
    simp [root] at hm
    exact hm.symm ▸ (show (Marker.pin (P:=single P) (here v F)).AtLevel F from
      fun _ => (here_valid ..).2)
  have hn (x : P.Point) (hx : P.GoodPoint x F) (l t) : ready (node x l t) F := by
    intro m hm
    simp [node] at hm
    rcases hm with h|rfl
    · exact hr m h
    · exact hx
  let src i := node (x i) (l i) (h i+s)
  have srcReady i : ready (src i) F := hn _ (hx i) _ _
  have hN : ready N F := hn _ hy _ _
  have pull := X.pull_fin hq eq hE hN srcReady Finset.univ
  simp only [N,entry,src,node,root,Term.eval,marks,paintmark,Score.level_shift,
    zero_sub,neg_neg,Wire.mark_pin _ _ _ _ (here_pin v F),
    Finset.mem_univ,iInf_true] at pull
  rw [toll_wire _ X.len fee.pin fee.nonneg,
    toll_canvas (paint X.u F) _ _ hq hc fee.nonneg] at pull
  exact pull (S.secant X.pos hv d hl hx hy M hc fund s)

end Ruler
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal
