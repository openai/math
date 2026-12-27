module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Kit

/-!
# One-axis rigidity and its globalization
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

open _root_.CategoryTheory CategoryTheory Subobject SharedCat Ops

universe v u

section
variable {K : Type} [Fintype K]
  (C : Type u) [Category.{v} C] [Abelian C] [LengthInf C]
  [SubobjectComplete C] [Length.Complete (LengthInf.Fin C)]

open Engine

structure Snow (pens : K → Pencil) where
  flags {X : C} (G : Engine pens X) {p : Pole} {a : K → ℚ} (low : Low p) (wide : Wide a) :
    Marker pens → Score (UnderRoof (G.roof p a))

variable {C} {pens : K → Pencil}
  {X Y : C} {p p' q : Pole} {a b c : K → ℚ}

namespace Snow

variable (J : Snow C pens)

def jet (G : Engine pens X) (l : Low p) (w : Wide a) k x :=
  J.flags G l w (.jet k x)

def level (G : Engine pens X) (l : Low p) (w : Wide a) k x t :=
  ((J.jet G l w k x).level t).cut

def test (G : Engine pens X) (l : Low p) (w : Wide a) (e : Term (Marker pens)) t :=
  ((e.eval (J.flags G l w)).level t).cut

end Snow

variable (C)

structure Winter (pens : K → Pencil) extends Snow C pens where
  pin {X : C} (G : Engine pens X) {p a} (l : Low p) (w : Wide a) {d} (hd : d.IsPin ∧ 0 < d) :
    flags G l w (.pin d) = (G.well l a).score hd.2
  invalid {X : C} (G : Engine pens X) {p a} (l : Low p) (w : Wide a)
    {d} (hd : ¬ (d.IsPin ∧ 0 < d)) : flags G l w (.pin d) = 0
  bounds {X : C} (G : Engine pens X) {p a} (l : Low p) (w : Wide a) (k x) :
    Score.const 0 ≤ toSnow.jet G l w k x ∧ toSnow.jet G l w k x ≤ Score.const (a k)
  law (u : Factorial) {X : C} (G : Engine pens X) {p a} (l : Low p) (w : Wide a) e t :
    rsize (toSnow.test G l w e t) = G.density * area a * reference u pens a p.width e t
  move {X Y : C} {G : Engine pens X} {H : Engine pens Y} {f q c} (h : G.Link H f q c)
      {p a p' b} (l : Low p) (w : Wide a) (l' : Low p') (w' : Wide b)
      (reach : p + q ≤ p') (reach' : a + c ≤ b) (widen : a ≤ b) k x t :
    push f (toSnow.level G l w k x t) ≤ toSnow.level H l' w' k x t
  reflect {X Y : C} {G : Engine pens X} {H : Engine pens Y} {f q}
      (h : G.Link H f q 0) (monic : G.Faithful f) (width : q.width ≤ 0)
      {p a p'} (l : Low p) (w : Wide a) (l' : Low p') k x t :
    G.W p a ⊓ pull f (toSnow.level H l' w k x t) ≤ toSnow.level G l w k x t
  project {X Y : C} {G : Engine pens X} {H : Engine pens Y} {f}
      (h : G.Link H f 0 0) (epi : ∀ p a, push f (G.W p a) = H.W p a)
      {p a} (l : Low p) (w : Wide a) e t :
    push f (toSnow.test G l w e t) = toSnow.test H l w e t
  product {X Y Z : C} {G : Engine pens X} {H : Engine pens Y} {K' : Engine pens Z}
      (P : G.Pairing H K') {p a q b r} (l : Low p) (w : Wide a) (l' : Low q) (w' : Wide b)
      (l'' : Low r) (le : p+q ≤ r) k x t t' :
    P.pair (toSnow.level G l w k x t) (toSnow.level H l' w' k x t') ≤
      toSnow.level K' l'' (w.add w'.nonneg) k x (t+t')

variable {C}

omit [SubobjectComplete C] [Length.Complete (LengthInf.Fin C)] in
lemma Engine.link_id (G : Engine pens X) : G.Link G (𝟙 X) 0 0 where
  wire _ _ := by simp
  comm _ _ := by simp

namespace Winter

variable (J : Winter C pens)

lemma restrict (G : Engine pens X) (l : Low p) (w : Wide a) (l' : Low p') (le : p ≤ p') k x t :
    J.level G l w k x t = G.W p a ⊓ J.level G l' w k x t := by
  apply le_antisymm
  · refine le_inf ((J.jet ..).level t).below ?_
    simpa using J.move G.link_id l w l' w (by simpa) (by simp) le_rfl k x t
  · simpa using J.reflect G.link_id (faithful _ _) (by simp) l w l' k x t

end Winter

end

/-! ## Realization charts -/

variable {I K : Type} [Fintype K] {P : Presentation (Coord I K)}
  {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C]
  {pens : K → Pencil}

structure Chart (Tch : Teich P pens) (i : I) (X : C) where
  M : Realization P (axis i) X
  origin : Pole
  thin : origin.width = 0
  inf : ∀ p q a, wire Tch.toArithmetic M (p ⊓ q) a =
    wire Tch.toArithmetic M p a ⊓ wire Tch.toArithmetic M q a

namespace Chart

open Chassis

variable {Tch : Teich P pens} {i : I} {X Y : C}
  (G : Chart Tch i X)
  {a b : K → ℚ} {s t : Sec pens} {r : ℚ}

def markPole (p : Pole) := G.origin + clamp p

def chassis : Chassis K X where
  W p := wire Tch.toArithmetic G.M (G.markPole p)
  density := G.M.density
  density_nonneg := G.M.density_nonneg
  W_fin _ _ := (canopy ..).2
  W_size _ _ := by simp [markPole,G.thin,posPart_def]
  W_mono h := wire_mono _ _ (add_le_add_right (clamp_mono h) _)
  W_inf p q a := by rw [← G.inf]; simp [markPole,clamp_inf,add_inf]
  ops := G.M.eval.range
  comm := by
    rintro ⟨-,x,rfl⟩ ⟨-,y,rfl⟩
    exact Subtype.ext (G.M.model.commute x y).eq

def op : P.Poly →+* G.chassis.Op := G.M.eval.rangeRestrict

lemma op_arr (e) : (G.op e).arr = G.M.eval e := rfl

lemma of_bounds {e : P.Poly} {x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (h : G.M.model.Bounds (G.M.eval e) (onAxis i (charge x (side a)))) :
    G.chassis.Cost (G.op e) a (x • Pole.H) := by
  intro p b
  by_cases hb : Wide b
  · refine (Tch.push_charge_wire G.M.model (by simp) (e := e) h hx (G.markPole p) (sheet 1 b)).trans ?_
    refine le_trans (wire_eq _ _ (a := b+a) ?_).ge (wire_mono _ _ ?_ le_rfl)
    · intro k; simpa using seg_add_seg (side_nonneg hb.nonneg k) (side_nonneg ha k)
    · rw [markPole,markPole,add_assoc]
      exact add_le_add_right (clamp_add_le (.arch _) _) _
  · simp [G.chassis.W_empty hb]

private lemma cheap_letter {u} (hc : P.shift u = 0) :
    G.chassis.Cost (G.op (MvPolynomial.X u)) 0 0 := by
  rw [← zero_smul ℝ Pole.H]
  refine G.of_bounds le_rfl le_rfl ?_
  have h := G.M.model.bounds_X (l := u) (by simp [Presentation.Live,hc])
  simpa [hc] using h

private lemma near {f g : G.chassis.Op}
    (h : ∃ u v, P.shift u = 0 ∧ P.shift v = 0 ∧
      G.M.eval (MvPolynomial.X u) * G.M.eval (MvPolynomial.X v) = 1 ∧
      f.arr = g.arr * G.M.eval (MvPolynomial.X u)) : G.chassis.Near f g := by
  obtain ⟨u,v,hu,hv,h,e⟩ := h
  have e : f = g * G.op (MvPolynomial.X u) := Op.ext e
  refine ⟨⟨_, G.cheap_letter hu, e⟩, ⟨_, G.cheap_letter hv, ?_⟩⟩
  rw [e,mul_assoc,show G.op _ * G.op _ = 1 from Op.ext h,mul_one]

/-! ## Section operators -/

def principal (σ : TSec pens) (r : ℚ) : G.chassis.Op := G.op (MvPolynomial.X (Tch.principal i σ r))

open Classical in
def T (s : Sec pens) (r : ℚ) : G.chassis.Op :=
  if h : ∃ σ : TSec pens, σ.s = s then
    G.principal h.choose r
  else if r = 0 then 1 else 0

lemma T_of (σ : TSec pens) (r) : G.T σ.s r = G.principal σ r := by
  have h : ∃ τ : TSec pens, τ.s = σ.s := ⟨σ,rfl⟩
  rw [T,_root_.dite_eq_left h,TSec.ext h.choose_spec]

lemma T_arr (σ : TSec pens) (r) : (G.T σ.s r).arr = Tch.T G.M.model i σ r := by
  rw [T_of]; rfl

lemma T_zero_left (h : 0 < r) : G.T 0 r = 0 := by
  rw [T,_root_.dite_eq_right (by rintro ⟨σ,e⟩; exact σ.ne e),_root_.ite_eq_right h.ne']

@[simp] lemma T_zero (s) : G.T s 0 = 1 := by
  unfold T; split
  · exact Op.ext (Tch.T_zero G.M.model Finset.Subset.rfl _)
  · simp

lemma T_one (hr : 0 ≤ r) : G.T 1 r = 1 := by
  rw [← TSec.s_one,T_of]
  exact Op.ext (Tch.T_one G.M.model Finset.Subset.rfl hr)

lemma T_add {r' : ℚ} (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    G.chassis.Near (G.T s (r+r')) (G.T s r * G.T s r') := by
  unfold T; split
  · exact G.near (Tch.T_add G.M.model Finset.Subset.rfl _ hr hr')
  · obtain rfl|h := hr.eq_or_lt
    · simp only [zero_add, _root_.ite_true, one_mul]; exact .refl _
    · rw [_root_.ite_eq_right h.ne', _root_.ite_eq_right (add_pos_of_pos_of_nonneg h hr').ne', zero_mul]
      exact .refl _

lemma T_mul (hs : Valid a s) (ht : Valid b t) (hr : 0 ≤ r) :
    G.chassis.Near (G.T (s*t) r) (G.T s r * G.T t r) := by
  obtain rfl|h := hr.eq_or_lt
  · simp only [T_zero,one_mul]; exact .refl _
  obtain rfl|hs' := eq_or_ne s 0
  · rw [zero_mul, G.T_zero_left h, zero_mul]; exact .refl _
  obtain rfl|ht' := eq_or_ne t 0
  · rw [mul_zero, G.T_zero_left h, mul_zero]; exact .refl _
  obtain ⟨σ,_,rfl⟩ := hs.lift hs'
  obtain ⟨τ,_,rfl⟩ := ht.lift ht'
  rw [← TSec.s_mul,T_of,T_of,T_of]
  exact G.near (Tch.T_mul G.M.model Finset.Subset.rfl σ τ hr)

lemma scalar {c : Qbar} (hc : IsIntegral ℤ c) (ne : c ≠ 0) (hr : 0 ≤ r)
    {p} (hp : Low p) (a) :
    (G.T (algebraMap Qbar _ c) r).act (G.chassis.W p a) =
      G.chassis.W (p + (r:ℝ) • Pole.growth c) a := by
  rw [Op.act,← TSec.s_scalar pens hc ne,T_arr,Tch.T_scalar _ Finset.Subset.rfl hc ne hr]
  refine (Tch.push_τ_wire G.M.model (by simp) (by simp) (G.markPole p) (sheet 1 a)).trans ?_
  rw [show G.markPole p + (r:ℝ) • Pole.growth c = G.markPole (p + (r:ℝ) • Pole.growth c) from by
    rw [markPole,markPole,hp.clamped, (hp.add (low_growth hc (Rat.cast_nonneg.mpr hr))).clamped,
      add_assoc]]
  rfl

lemma uniform (hs : Valid a s) :
    ∃ c : ℝ, ∀ r, 0 ≤ r →
      G.chassis.Cost (G.T s r) (r • a) (((r:ℝ)*c) • Pole.H) := by
  obtain rfl|h := eq_or_ne s 0
  · refine ⟨0, fun r hr ↦ ?_⟩
    obtain rfl|hr := hr.eq_or_lt
    · simpa using Cost.one
    · rw [G.T_zero_left hr]; exact .zero
  obtain ⟨σ,rfl,rfl⟩ := hs.lift h
  refine ⟨Tch.height σ,fun r hr ↦ ?_⟩
  rw [T_of,principal]
  refine G.of_bounds (smul_nonneg hr hs.nonneg)
    (mul_nonneg (Rat.cast_nonneg.mpr hr) (Tch.height_nonneg _)) ?_
  rw [← widths_eq]
  exact Tch.bounds_T _ Finset.Subset.rfl σ r

/-- Binary Teich expansion in elimination form. -/
lemma T_split (hs : Valid a s) (ht : Valid a t) (hr : 0 < r) {ε : ℚ} (hε : 0 < ε)
    (p : G.chassis.Op → Prop) (zero : p 0) (add : ∀ f g, p f → p g → p (f+g))
    (term : ∀ {m n d : ℚ} {f : G.chassis.Op}, 0 ≤ m → 0 ≤ n → 0 ≤ d → d ≤ ε →
      m+n+d = r → G.chassis.Cost f (d • a) ((r:ℝ) • Pole.H) →
      p (G.T s m * G.T t n * f)) :
    p (G.T (s+t) r) := by
  have one : G.chassis.Cost 1 ((0:ℚ) • a) ((r:ℝ) • Pole.H) :=
    Cost.one.mono (by simp) (smul_nonneg (by positivity) Pole.H_nonneg)
  obtain heq|h := eq_or_ne (s+t) 0
  · rw [heq,T_zero_left _ hr]; exact zero
  obtain rfl|hs' := eq_or_ne s 0
  · simpa using term le_rfl hr.le le_rfl hε.le (by simp) one
  obtain rfl|ht' := eq_or_ne t 0
  · simpa using term hr.le le_rfl le_rfl hε.le (by simp) one
  obtain ⟨σ,_,rfl⟩ := hs.lift hs'
  obtain ⟨τ,_,rfl⟩ := ht.lift ht'
  obtain ⟨ν,rfl,eq⟩ := (hs.add ht).lift h
  obtain ⟨n,x,y,R,expansion,hR⟩ := Tch.T_split G.M.model Finset.Subset.rfl eq hr hε
  have : G.T ν.s r = ∑ e, G.T σ.s (x e) * G.T τ.s (y e) * G.op (R e) := by
    apply Op.ext
    simp only [T_arr,Op.arr_sum,Op.arr_mul,op_arr]
    exact expansion
  rw [← eq,this]
  refine Finset.sum_induction _ p add zero fun e _ ↦ ?_
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hR e
  exact term h₁ h₂ h₃ h₄ (by abel)
    (G.of_bounds (smul_nonneg h₃ hs.nonneg) (by positivity)
      (by rw [← widths_eq]; exact h₅))

/-! ## XY split -/

lemma T_Y (k) (hr : 0 ≤ r) : G.T (Sec.Y pens k) r = 1 := by
  rw [← TSec.s_Y,T_of]
  exact Op.ext (Tch.T_Y G.M.model Finset.Subset.rfl k hr)

private lemma seg_sup {x y z : ℝ} (h : x ≤ y) (h' : y ≤ z) :
    seg x y ⊔ seg y z = seg x z := by
  ext <;> simp [h,h',h.trans h']

section
variable [DecidableEq K]

lemma W_split {k} {d : ℚ} (hr : 0 ≤ r) (ed : r * (pens k).deg = d)
    (ha : 0 ≤ a k) (p) :
    G.chassis.W p (a + mark k d) =
      G.chassis.W p (a + mark k (d-a k)) ⊔ (G.T (Sec.X pens k) r).act (G.chassis.W p a) := by
  have ed' : (r:ℝ) * (pens k).deg = d := by exact_mod_cast ed
  have ha' : 0 ≤ (a k : ℝ) := Rat.cast_nonneg.mpr ha
  have hd : 0 ≤ (d : ℝ) := by rw [← ed']; positivity
  have e := Tch.wire_split G.M.model (j := (i,some k)) (by simp)
    (s := seg 0 d) (t := seg d (a k + (d : ℝ))) (seg_snd hd) i (G.markPole p) (sheet 1 a)
  rw [seg_sup hd (le_add_of_nonneg_left ha')] at e
  refine (wire_eq _ _ ?_).trans (e.trans (congrArg₂ _ (wire_eq _ _ ?_).symm ?_))
  · intro j; by_cases h : j = k <;> simp [h]
  · intro j; by_cases h : j = k <;> simp [h]
  · symm
    rw [Op.act,← TSec.s_X,T_arr,Tch.T_X _ Finset.Subset.rfl k hr,ed']
    refine (Tch.push_point_wire G.M.model (j := (i,some k)) (i := i) (by simp) (by simp)
      d (G.markPole p) (sheet 1 a)).trans ?_
    congr 1
    funext j
    by_cases h : j = (i,some k)
    · subst j; simpa using seg_add_seg ha' (le_refl (d : ℝ))
    · simp [h]

lemma cost_X (k) (hr : 0 ≤ r) :
    G.chassis.Cost (G.T (Sec.X pens k) r) (r • mark k (pens k).deg) 0 := by
  rw [← mark_smul]
  intro p b
  by_cases hb : Wide b
  · rw [add_zero,G.W_split hr rfl (hb.nonneg k)]
    exact le_sup_right
  · simp [G.chassis.W_empty hb]

lemma cost_Y (k) (hr : 0 ≤ r) :
    G.chassis.Cost (G.T (Sec.Y pens k) r) (r • mark k (pens k).deg) 0 := by
  rw [G.T_Y k hr]
  exact Cost.one.mono (smul_nonneg hr (mark_nonneg k (by positivity))) le_rfl

end

def engine : Engine pens X where
  toChassis := G.chassis
  T := G.T
  T_zero := G.T_zero
  T_zero_left := G.T_zero_left
  T_one h := by rw [G.T_one h]; exact .refl _
  T_add := G.T_add
  T_mul := G.T_mul
  cost_uniform := G.uniform
  scalar := G.scalar
  cost_X k := G.cost_X k
  cost_Y k := G.cost_Y k
  double _ {k r a} hr e p := by
    rw [G.T_Y _ hr, Op.one_act, sup_comm]
    simpa only [sub_self, mark_zero, add_zero] using (G.W_split (a := a) hr e (by rw [← e]; positivity) p).le
  toll := 1
  toll_nonneg := zero_le_one
  split := by simp only [mul_one]; exact fun hs ht ↦ G.T_split hs ht

lemma comm {G' : Chart Tch i Y} {f : X ⟶ Y} (h : Intertwines G.M G'.M f)
    (s r) :
    (G.engine.T s r).arr ≫ f = f ≫ (G'.engine.T s r).arr := by
  change (G.T s r).arr ≫ f = f ≫ (G'.T s r).arr
  unfold T; split
  · exact h.comm_X (Tch.live_principal Finset.Subset.rfl _ _)
  · split <;> simp

lemma link {G' : Chart Tch i Y} {f : X ⟶ Y}
    (h : Intertwines G.M G'.M f)
    (low : Low (G.origin - G'.origin)) :
    G.engine.Link G'.engine f (G.origin - G'.origin) 0 where
  wire p a := by
    rw [add_zero]
    refine (h.push_wire ..).trans (wire_mono _ _ ?_ le_rfl)
    unfold markPole
    apply le_trans _ (add_le_add_right (clamp_add_le low p) G'.origin)
    exact le_of_eq (by abel)
  comm _ _ := G.comm h _ _

end Chart

/-! ## The atlas centered at each wire -/

namespace Atlas

def heightPole (p : Pole) : Pole := p.width • Pole.H

lemma height_low (p) : Low (heightPole p) := .arch _

@[simp] lemma width_height (p) : (heightPole p).width = p.width := by simp [heightPole]

@[simp] lemma arch_height (x : ℝ) : heightPole (x • Pole.H) = x • Pole.H := by simp [heightPole]

def base (p : Pole) := p - heightPole p

@[simp] lemma width_base (p) : (base p).width = 0 := by simp [base]

end Atlas

structure Atlas (C : Type u) [Category.{v} C] (Tch : Teich P pens) : Prop where
  rigid : ∃ table, Tch.toArithmetic.Rigid.{v,max u v} table

namespace Atlas

variable {Tch : Teich P pens} (D : Atlas C Tch) {X Y : C}
  {i : I} (M : Realization P (axis i) X)

def chart (D : Atlas C Tch) (M : Realization P (axis i) X) (p : Pole) : Chart Tch i X where
  M := M
  origin := base p
  thin := width_base p
  inf _ _ _ := by
    obtain ⟨_,h⟩ := D.rigid
    exact (h _).wire_inf (by simp) ..

def engine (p) := (D.chart M p).engine

@[simp] lemma density (p) : (D.engine M p).density = M.density := rfl

lemma wire (p q a) :
    (D.engine M p).W q a = Grid.wire Tch.toArithmetic M (base p + clamp q) a := rfl

lemma self (p a) :
    (D.engine M p).W (heightPole p) a = Grid.wire Tch.toArithmetic M p a := by
  rw [wire,(height_low p).clamped,base,sub_add_cancel]

lemma roof (p a) :
    (D.engine M p).roof (heightPole p) a = canopy Tch.toArithmetic M p a :=
  Roof.ext (D.self ..)

lemma lower {d} (hd : 0 < d) (p a) (t : ℝ) :
    (D.engine M p).W (heightPole p - t⁺ • d) a =
      Grid.wire Tch.toArithmetic M (p - t⁺ • d) a := by
  have low := (height_low p).mono (sub_le_self _ (smul_nonneg (posPart_nonneg t) hd.le))
  rw [wire,low.clamped, ← add_sub_assoc, base, sub_add_cancel]

variable {M} {N : Realization P (axis i) Y} {f : X ⟶ Y}

lemma link {p q : Pole} (le : p ≤ q) (h : Intertwines M N f) :
    (D.engine M p).Link (D.engine N q) f (base p - base q) 0 :=
  Chart.link _ h (by
    change Low (base p - base q)
    intro x hx
    simpa [base,heightPole,hx] using le x)

lemma same (p) (h : Intertwines M N f) :
    (D.engine M p).Link (D.engine N p) f 0 0 := by simpa using D.link (p := p) le_rfl h

lemma epi (h : Intertwines M N f) (e : ∀ B, push f (M.W B) = N.W B)
    (p q a) : push f ((D.engine M p).W q a) = (D.engine N p).W q a := by
  simp only [wire,Grid.wire,Arithmetic.wire,Realization.model_gauge,
    Realization.model_W,subGauge_push]
  rw [← push_comp,h.comm_pole _ (by simp),push_comp,e]

/-! ## Gluing charts -/

open Engine
variable [SubobjectComplete C] [Length.Complete (LengthInf.Fin C)]
variable {p q : Pole} {a b : K → ℚ} (M)

variable (J : Winter C pens) (w : Wide a)

/-- Bundle to keep chart jets opaque (transport DefEq cost). -/
opaque crystal (D : Atlas C Tch) (M : Realization P (axis i) X) (J : Winter C pens)
    (w : Wide a) (p : Pole) (k : K) (x : (pens k).Point) :
    {v // v = recast (D.roof M p a)
      (J.jet (D.engine M p) (height_low p) w k x)} :=
  ⟨_,rfl⟩

def jet (w : Wide a) (p : Pole) k x :=
  (D.crystal M J w p k x).val

lemma jet_eq (p k x) :
    D.jet M J w p k x = recast (D.roof M p a)
      (J.jet (D.engine M p) (height_low p) w k x) :=
  (D.crystal M J w p k x).prop

lemma cut (p k x t) :
    ((D.jet M J w p k x).level t).cut =
      J.level (D.engine M p) (height_low p) w k x t := by
  rw [D.jet_eq]
  exact recast_cut ..

/-- Agreement with the chart at q whenever it covers p. -/
lemma glue {p q : Pole} (l : Low (p - base q)) k x t :
    ((D.jet M J w p k x).level t).cut = J.level (D.engine M q) l w k x t := by
  rw [cut]
  have link : (D.engine M p).Link (D.engine M q) (𝟙 X) (base p - base q) 0 := by
    refine Chart.link _ (Intertwines.refl _) ?_
    change Low (base p - base q)
    intro z hz
    simpa [base,heightPole,hz] using l z hz
  have incl := J.move link (height_low p) w l w
    (by unfold base; exact le_of_eq (by abel)) (by simp) le_rfl k x t
  rw [push_id] at incl
  refine eq_of_rsize incl ((J.jet ..).level t).finite ?_
  have h := fun (r s) (l : Low s) ↦ J.law default (D.engine M r) l w (.atom (.jet k x)) t
  apply ge_of_eq
  refine (h p _ (height_low p)).trans (Eq.trans ?_ (h q _ l).symm)
  simp

lemma restrict (le : p ≤ q) k x t :
    ((D.jet M J w p k x).level t).cut =
      Grid.wire Tch.toArithmetic M p a ⊓ ((D.jet M J w q k x).level t).cut := by
  have e : p - base q ≤ heightPole q := by
    rwa [sub_le_iff_le_add, base, add_sub_cancel]
  have l := (height_low q).mono e
  rw [D.glue M J w l,J.restrict _ l w (height_low q) e, cut,
    D.wire,l.clamped,add_sub_cancel]

lemma leaf (p m) :
    readLeaf (D.jet M J w p) m = recast (D.roof M p a)
      (J.flags (D.engine M p) (height_low p) w m) := by
  cases m with
  | jet => exact D.jet_eq ..
  | pin d =>
    ext t : 2
    rw [readLeaf,recast_cut]
    split
    next h =>
      rw [J.pin _ _ _ h]
      exact (D.lower M h.2 ..).symm
    next h =>
      rw [J.invalid _ _ _ h]
      rw [Score.level_zero,Score.level_zero]
      split
      · exact (D.self ..).symm
      · rfl

lemma eval (p) (e : Term (Marker pens)) (t) :
    ((e.eval (readLeaf (D.jet M J w p))).level t).cut =
      J.test (D.engine M p) (height_low p) w e t := by
  rw [funext (D.leaf M J w p),← recast_eval,recast_cut]
  rfl

lemma pushJet (le : p ≤ q) (le' : a ≤ b) (h : Intertwines M N f) k x t :
    push f (((D.jet M J w p) k x).level t).cut ≤
      ((D.jet N J (w.mono le') q k x).level t).cut := by
  rw [D.cut,D.cut]
  refine J.move (D.link le h) _ _ _ _ ?_ (by simpa) le' k x t
  rwa [← add_sub_assoc,sub_le_iff_le_add,base,base,add_sub_cancel,add_sub_cancel]

def kit (D : Atlas C Tch) (J : Winter C pens) (w : Wide a) :
    JetKit C pens Tch.toArithmetic a where
  jet M := D.jet M J w
  jet_bounds M p k x := by
    have bounds {X : C} {R S : Roof X} (h : R = S) v (c : ℝ) :
        Score.const 0 ≤ v ∧ v ≤ Score.const c →
        Score.const 0 ≤ recast h v ∧ recast h v ≤ Score.const c := by
      cases h; exact id
    rw [D.jet_eq]
    exact bounds _ _ _ (J.bounds ..)
  reference_law u _ _ M p e t := by rw [UnderRoof.size_eq,D.eval,J.law u,width_height,D.density]
  restrict_jet M := D.restrict M J w
  push_jet h _ := D.pushJet _ J w le_rfl le_rfl h
  reflect_jet h p k x t := by
    rw [D.cut,D.cut,← D.self]
    exact J.reflect (D.same p h) (faithful _ _) (by simp) ..
  projection h epi p e t := by
    rw [D.eval,D.eval]
    exact J.project (D.same p h) (D.epi h epi p) ..

def almanac (D : Atlas C Tch) (J : Winter C pens) :
    Almanac C pens Tch.toArithmetic where
  kit _ := D.kit J
  widen M p _ _ w le k x t := by
    simpa only [push_id] using! D.pushJet M J w (p := p) le_rfl le (.refl _) k x t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Atlas
