module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Output.Spectral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Winter

/-!
# Jets on the system of boxes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid


open _root_.CategoryTheory CategoryTheory Subobject Ops SharedCat Spectrum
open Entropy

structure Lamp {I K : Type} [Fintype I] [Fintype K] {P : Presentation (Coord I K)}
    {pens : K → Pencil} (T : Teich P pens) {Q : Probe.{0}} (s : Output P Q) where
  atlas : Atlas Q.RAb T
  page : Page I K

namespace Lamp

variable {I K : Type} [Fintype I] [Fintype K] {P : Presentation (Coord I K)}
  {pens : K → Pencil} {T : Teich P pens} {Q : Probe.{0}} {s : Output P Q}
  (L : Lamp T s) (i : I) {q r : Rate}

-- These definitions specialize definitionally at 1.
def x (q : Rate) := if q = 1 then (L.page.x i) else q.r * (L.page.x i)
def a (q : Rate) := if q = 1 then (L.page.a i) else q.val • (L.page.a i)

lemma x_one : L.x i 1 = (L.page.x i) := rfl
lemma a_one : L.a i 1 = (L.page.a i) := rfl

lemma x_eq (q) : L.x i q = q.r * (L.page.x i) := by unfold x; split <;> simp_all
lemma a_eq (q) : L.a i q = q.val • (L.page.a i) := by unfold a; split <;> simp_all

lemma x_pos (q) : 0 < L.x i q := by rw [L.x_eq i]; exact mul_pos q.pos (L.page.pos i)
lemma wide (q) : Wide (L.a i q) := by rw [L.a_eq i]; exact (L.page.wide i).smul q.prop

lemma x_add (q r) : L.x i (q+r) = L.x i q + L.x i r := by simp [x_eq,add_mul]
lemma a_add (q r) : L.a i (q+r) = L.a i q + L.a i r := by simp [a_eq,add_smul]

lemma x_mul (q r) : L.x i (q*r) = q.r * L.x i r := by simp [x_eq,mul_assoc]
lemma a_mul (q r) : L.a i (q*r) = q.val • L.a i r := by simp [a_eq,mul_smul]

lemma ak_mul (q r k) : (L.a i (q*r) k : ℝ) = q.r * L.a i r k := by simp [a_mul,Rate.r]

lemma x_mono : Monotone (L.x i) := by
  intro q r h
  rw [x_eq,x_eq]
  exact mul_le_mul_of_nonneg_right (Rate.le.mpr h) (L.page.pos i).le

lemma a_mono : Monotone (L.a i) := by
  intro q r h
  rw [a_eq,a_eq]
  exact smul_le_smul_of_nonneg_right h (L.page.wide i).nonneg

def p (q : Rate) : Pole := L.x i q • Pole.H

@[simp] lemma width_p (q) : (L.p i q).width = L.x i q := by simp [p]

lemma p_mono : Monotone (L.p i) := fun _ _ h ↦
  smul_le_smul_of_nonneg_right (L.x_mono i h) Pole.H_nonneg

lemma p_add (q r) : L.p i (q+r) = L.p i q + L.p i r := by simp [p,x_add,add_smul]

def scaled (q : Rate) : Page I K where
  x i := L.x i q
  pos i := L.x_pos i q
  a i := L.a i q
  wide i := L.wide i q

def box (q : Rate) := (L.scaled q).box

lemma box_add (q r) : L.box (q+r) = L.box q + L.box r := by
  funext j
  rcases j with ⟨i,_|k⟩
  · simpa [box,scaled,x_add] using (seg_add_seg (L.x_pos i q).le (L.x_pos i r).le).symm
  · simpa [box,scaled,a_add] using (seg_add_seg
      ((L.wide i q).side_pos k).le ((L.wide i r).side_pos k).le).symm

lemma box_mono : Monotone L.box :=
  fun _ _ h ↦ Box.rows_mono fun i ↦
    charge_mono (L.x_mono i h) (side_le.mpr (L.a_mono i h))

def trays : Trays s.ray :=
  s.trays L.box (fun j ↦ j.2.elim (L.page.x j.1) (fun k ↦ L.page.a j.1 k))
    (by
      rintro ⟨i,_|k⟩
      · exact L.page.pos i
      · exact (L.page.wide i).side_pos k)
    (by rintro q ⟨i,_|k⟩ <;> simp [box,scaled,x_eq,a_eq,Rate.r])

variable [DecidableEq (Coord I K)]

def axisModel (q : Rate) (J : Span) :=
  (s.realization J).freeze (Finset.subset_univ (axis i)) (L.box q)

abbrev roof (q J) :=
  canopy T.toArithmetic (L.axisModel i q J) (L.p i q) (L.a i q)

lemma roof_eq (q J) : L.roof i q J = L.trays.roof q J :=
  canopy_freeze _ _ _ (L.scaled q)

def W (q J) := wire T.toArithmetic (L.axisModel i q J)

lemma W_bot {p : Pole} (h : p.width ≤ 0) (q J a) : L.W i q J p a = ⊥ :=
  wire_bot _ _ h

lemma W_size (q J p a) :
    rsize (L.W i q J p a) = (L.axisModel i q J).density * area a * max p.width 0 :=
  rsize_wire ..

lemma W_eq (q J) : L.W i q J (L.p i q) (L.a i q) = (L.trays.roof q J).cut :=
  congrArg Roof.cut (L.roof_eq i q J)

lemma factor_scale (q r J) :
    (L.axisModel i (q*r) (q • J)).density * area (L.a i (q*r)) * q.r =
      (L.axisModel i r J).density * area (L.a i r) := by
  have h := L.trays.scale q r J
  rw [← L.W_eq i, ← L.W_eq i, W_size,W_size,width_p,width_p,
    max_eq_left (L.x_pos i _).le,max_eq_left (L.x_pos i _).le,x_mul,← mul_assoc] at h
  exact mul_right_cancel₀ (L.x_pos i _).ne' h

variable {J N : Span} {f : s.ray.X ⟶ s.ray.X}

omit [DecidableEq (Coord I K)] in
lemma int (h : Trays.Move s.ray J N f) :
    Intertwines (s.realization J) (s.realization N) f := by
  cases h with
  | low => exact s.intertwines_low ..
  | incl h => exact s.intertwines_id h
  | cut _ => exact s.intertwines_cut ..

lemma link (h : Trays.Move s.ray J N f) (l : q ≤ r) :
    Intertwines (L.axisModel i q J) (L.axisModel i r N) f := by
  rw [← Category.comp_id f]
  exact ((int h).freeze _ _).trans ((s.realization N).intertwines_freeze _
    (fun _ _ _ ↦ L.box_mono l _))

omit [DecidableEq (Coord I K)] in
lemma shift_prod (op : P.Poly) {A B C} (h : s.ray.Product A B C) :
    s.ray.Product (push (s.op op) A) B (push (s.op op) C) :=
  h.push _ (fun _ x y ↦ s.multiplier op x y)

lemma W_H (q J x a) :
    L.W i q J (x • Pole.H) a =
      s.plate J (Box.mix (axis i) (sheet x a) (L.box q)) := by
  rw [W,wire_H]; rfl

lemma shift_W {d : Pole} (hd : d.width = 0) (q J p a) :
    push (s.op (MvPolynomial.X (T.pole i d))) (L.W i q J p a) =
      L.W i q J (p+d) a :=
  T.push_τ_wire (L.axisModel i q J).model (by simp) hd p (sheet 1 a)

lemma W_product (q r J N) (p p' : Pole) {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    s.ray.Product (L.W i q J p a) (L.W i r N p' b)
      (L.W i (q+r) (J+N) (p+p') (a+b)) := by
  rcases le_total p.width 0 with h|h
  · rw [L.W_bot i h]
    intro _ _ _ hx _
    simp only [part_bot,Probe.RAb.Part.bot_apply] at hx; simp [hx]
  rcases le_total p'.width 0 with h'|h'
  · rw [L.W_bot i h']
    intro _ _ _ _ hy
    simp only [part_bot,Probe.RAb.Part.bot_apply] at hy; simp [hy]
  let m := p.width • Pole.H
  let n := p'.width • Pole.H
  have base : s.ray.Product (L.W i q J m a) (L.W i r N n b)
      (L.W i (q+r) (J+N) (m+n) (a+b)) := by
    unfold m n
    rw [W_H,W_H,← add_smul,W_H,← sheet_add h ha h' hb,box_add]
    have e (A B C D) : Box.mix (axis (K := K) i) (A+B) (C+D) =
        Box.mix (axis i) A C + Box.mix (axis i) B D := by
      funext j
      by_cases h : j ∈ axis i <;> simp [h]
    rw [e]
    exact fun _ _ _ ↦ s.plate_mul
  have w : (p-m).width = 0 := by simp [m]
  have w' : (p'-n).width = 0 := by simp [n]
  have z := (shift_prod (MvPolynomial.X (T.pole i (p'-n)))
    (shift_prod (MvPolynomial.X (T.pole i (p-m))) base).symm).symm
  rw [L.shift_W i w,L.shift_W i w',L.shift_W i w,L.shift_W i w',
    show m+n+(p-m)+(p'-n) = p+p' by abel] at z
  simpa using z

/-! ## Leaf instruction at one axis -/

abbrev Plan :=
  ∀ q J, Score (UnderRoof (L.roof i q J))

variable {L i}

def Plan.val (v : L.Plan i) (q J t) := ((v q J).level t).cut

def Plan.norm (v : L.Plan i) : L.trays.Feature :=
  fun q J ↦ recast (L.roof_eq i q J) ((v q J).scale q.r⁻¹)

lemma Plan.norm_level (v : L.Plan i) (q J t) :
    L.trays.level v.norm q t J = v.val q J t := by
  rw [Trays.level,norm,recast_cut,Score.level_scale _ (inv_pos.mpr q.pos)]
  simp [q.pos.ne',val]

structure Valid (v : L.Plan i) : Prop where
  nonneg (q : Rate) (J : Span) : Score.const 0 ≤ v q J
  bounded (q : Rate) (J : Span) : (v q J).Bounded
  move {q r : Rate} {J N : Span} {f : s.ray.X ⟶ s.ray.X} : Trays.Move s.ray J N f → q ≤ r → ∀ t,
    push f (v.val q J t) ≤ v.val r N t
  product (q r : Rate) (J N : Span) (t u) :
    s.ray.Product (v.val q J t) (v.val r N u) (v.val (q+r) (J+N) (t+u))
  scale (q r : Rate) (J : Span) (t) : rsize (v.val (q*r) (q • J) (q.r*t)) = rsize (v.val r J t)

variable {v : L.Plan i}

def Valid.leaf (h : Valid v) : L.trays.Leaf where
  flag := v.norm
  rule := ⟨0, {
    floor := by
      intro q J
      rw [Plan.norm_level,zero_mul,Plan.val,(Score.const_le_iff _).mp (h.nonneg _ _),
          UnderRoof.cut_top,L.roof_eq]
    push := by
      intro q r J N f m e t
      rw [Plan.norm_level,Plan.norm_level,zero_mul,add_zero]
      exact h.move m e t
    convex := by
      intro q r t u J N
      simp only [Plan.norm_level]
      exact h.product _ _ _ _ _ _
  }⟩
  bounded q J := by rw [Plan.norm,recast_bounded]; exact (h.bounded q J).scale _
  mean := L.trays.mean_of_scale (fun q r J t ↦ by
    simp only [Plan.norm_level]; exact h.scale ..)

lemma Valid.leaf_one (h : Valid v) (J) :
    h.leaf.flag 1 J = recast (L.roof_eq i 1 J) (v 1 J) := by
  change v.norm 1 J = _
  rw [Plan.norm,Rate.one,inv_one,Score.scale_one]

/-! ## Pole-depth leaves -/

variable (L i) {d : Pole} (hd : 0 < d)

def pole (hd : 0 < d) : L.Plan i :=
  fun q J ↦ depth T.toArithmetic (L.axisModel i q J) (L.p i q) (L.a i q) hd

lemma val_pole (q J t) :
    (L.pole i hd).val q J t = L.W i q J (L.p i q - t⁺ • d) (L.a i q) := rfl

lemma valid_pole : Valid (L.pole i hd) where
  nonneg _ _ := Well.const_le _ _
  bounded _ _ := depth_bounded ..
  move := by
    intro q r J N f h e t
    rw [val_pole,val_pole]
    exact ((L.link i h e).push_wire T.toArithmetic ..).trans (wire_mono _ _
      (sub_le_sub (L.p_mono i e) le_rfl) (L.a_mono i e))
  product q r J N t u := by
    simp only [val_pole,a_add,p_add]
    refine (L.W_product i q r J N _ _ (L.wide i _).nonneg (L.wide i _).nonneg).up
      (wire_mono _ _ ?_ le_rfl)
    rw [sub_add_sub_comm,← add_smul]
    exact sub_le_sub_left (smul_le_smul_of_nonneg_right (by simp only [posPart_def]; grind) hd.le) _
  scale q r J t := by
    simp only [val_pole,W_size,Pole.width_sub,width_p,Pole.width_smul,x_mul]
    rw [show (q.r*t)⁺ = q.r*t⁺ by simp [posPart_def,mul_max_of_nonneg _ _ q.pos.le],
      mul_assoc q.r,← mul_sub,← mul_zero q.r,← mul_max_of_nonneg _ _ q.pos.le]
    rw [← mul_assoc,L.factor_scale,mul_zero]

/-! ## Product -/

namespace Coupling

variable {q' : Probe.{0}} (s : Radiant q') (A A' B B' C : Subobject s.X)

def pair := ⨅ D : {D // s.Product A B D}, D.val

lemma iff : s.Product A B C ↔ pair s A B ≤ C := by
  have h : s.Product A B (pair s A B) := by
    intro U x y hx hy
    rw [pair,part_iInf,Probe.RAb.Part.iInf_apply]
    exact fun D ↦ D.prop hx hy
  exact ⟨fun g ↦ iInf_le (fun D : {D // s.Product A B D} ↦ D.val) ⟨_,g⟩,h.up⟩

lemma symm : pair s A B = pair s B A := by
  apply le_antisymm <;> rw [← iff] <;> exact ((iff ..).mpr le_rfl).symm

variable {A A' B B'}
lemma mono (a : A ≤ A') (b : B ≤ B') : pair s A B ≤ pair s A' B' :=
  (iff ..).mp (((iff ..).mpr le_rfl).mono a b le_rfl)

lemma left : pair s (A ⊔ A') B ≤ pair s A B ⊔ pair s A' B := by
  obtain ⟨_,h⟩ := Radiant.Product.adjoint B (pair s A B ⊔ pair s A' B)
  rw [← iff,h,sup_le_iff,← h,← h,iff,iff]
  exact ⟨le_sup_left,le_sup_right⟩

lemma right : pair s A (B ⊔ B') ≤ pair s A B ⊔ pair s A B' := by
  rw [symm,symm s A,symm s A]; exact left s

lemma empty : pair s ⊥ B ≤ C := by
  obtain ⟨_,h⟩ := Radiant.Product.adjoint B C
  rw [← iff,h]; exact bot_le

end Coupling

def engine (q J) := L.atlas.engine (L.axisModel i q J) (L.p i q)

lemma W_clamp (q J p a) : (L.engine i q J).W p a = L.W i q J (clamp p) a := by
  rw [engine,Atlas.wire]
  simp [Lamp.p,Atlas.base,W]

lemma push_op (q J) (f : (L.engine i q J).Op) {A B C} (h : s.ray.Product A B C) :
    s.ray.Product (f.act A) B (f.act C) := by
  obtain ⟨-,op,rfl⟩ := f
  exact shift_prod op h

open Chassis Engine

lemma arr (q J r N t c) :
    ((L.engine i q J).T t c).arr = ((L.engine i r N).T t c).arr := by
  change ((L.atlas.chart _ _).T t c).arr = ((L.atlas.chart _ _).T t c).arr
  rw [Chart.T,Chart.T]
  split
  · rw [Chart.principal, Chart.principal, Chart.op_arr,Chart.op_arr]; rfl
  · split <;> simp

lemma acts (q J r N) {F} (R : Site F pens) (a A) :
    ((L.engine i q J).Us R a).act A = ((L.engine i r N).Us R a).act A := by
  classical
  rw [Us,Us]
  generalize (Finset.univ : Finset K) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S ne ih =>
    rw [Finset.prod_insert ne,Finset.prod_insert ne,Op.mul_act,Op.mul_act,ih]
    rw [Op.act,U,L.arr i q J r N]
    rfl

def pairing (q r J N) : (L.engine i q J).Pairing (L.engine i r N)
    (L.engine i (q+r) (J+N)) where
  pair := Coupling.pair s.ray
  mono := Coupling.mono s.ray
  left _ _ _ := Coupling.left _
  right _ _ _ := Coupling.right _
  wire p p' a b := by
    by_cases ha : Wide a
    · by_cases hb : Wide b
      · rw [W_clamp,W_clamp,W_clamp,← Coupling.iff]
        exact (L.W_product i _ _ _ _ _ _ ha.nonneg hb.nonneg).up (wire_mono _ _
          ((clamp_add_le (low_clamp _) _).trans (clamp_mono (add_le_add_right (clamp_le _) _))) le_rfl)
      · rw [Chassis.W_empty _ hb,Coupling.symm]; exact Coupling.empty ..
    · rw [Chassis.W_empty _ ha]; exact Coupling.empty ..
  tails := by
    intro F R _ _ c d A B _ _ _ _
    rw [L.acts i (q+r) (J+N) q J R c,L.acts i (q+r) (J+N) r N R d,← Coupling.iff]
    exact L.push_op i q J ((L.engine i q J).Us R c)
      (L.push_op i r N ((L.engine i r N).Us R d) (((Coupling.iff s.ray A B _).mpr le_rfl).symm)).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Lamp
