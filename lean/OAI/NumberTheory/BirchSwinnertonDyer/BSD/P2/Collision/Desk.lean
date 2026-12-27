module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.Rows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Display
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.RadicalArith

/-! A normalized line in the reference model. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter _root_.CategoryTheory CategoryTheory
open scoped Classical

namespace BSD.P2.Collision
open SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count

def Uses (q : Marker family → Prop) (e : Expr) := ∀ a ∈ e.vars, q a
abbrev Here (F : Level) := Uses (fun a => a.AtLevel F)

lemma uses_inf (q) (e d : Expr) : Uses q (e.inf d) ↔ Uses q e ∧ Uses q d := by
  simp [Uses]; grind

lemma Uses.meet {q} {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → Expr}
    (h : ∀ i ∈ s, Uses q (f i)) : Uses q (meet s f) :=
  (all_meet hs f _ (uses_inf q)).2 h

namespace Uses
variable {q : Marker family → Prop} {e d : Expr}

lemma add (he : Uses q e) (hd : Uses q d) : Uses q (e.add d) :=
  show Uses q (e.inf d) from (uses_inf _ _ _).2 ⟨he,hd⟩

lemma scale (he : Uses q e) (r) : Uses q (e.scale r) := he

end Uses


lemma good {F : Level} (x : F) : (family ()).GoodPoint (some x) F := by
  change Pencil.line.GoodPoint _ _
  constructor
  · intro n
    simp [PowerSeries.coeff_C,PowerSeries.coeff_X]
    apply add_mem <;> split <;> simp
  · intro n; simp [PowerSeries.coeff_one]; split <;> simp
  · intro _ n; simp [PowerSeries.coeff_one]; split <;> simp

lemma here_atX {F : Level} (x : F) : Here F (atX x) := by
  simp [Here,Uses,atX]
  exact good _

lemma here_jet {F : Level} (x : F) (a) : Here F (jet a x) :=
  (here_atX x).scale _

lemma here_pin {F : Level} {d : Pole} (h : d.Valid F) : Here F (pin d) := by
  simp [Here,Uses,pin]
  exact fun _ => h.2

structure Desk where
  u : Factorial
  F : Level
  a : ℚ
  ha : 0 < a

namespace Desk

variable (D : Desk)

lemma pos : (0:ℝ) < D.a := by exact_mod_cast D.ha

abbrev widths : Unit → ℚ := fun _ => D.a

def canvas : Canvas := ⟨D.u,D.F,Canvas.volume D.widths,Canvas.volume_pos (fun _ => D.ha)⟩

abbrev σ := D.canvas.scale Unit
abbrev c := D.canvas.coords family D.widths
abbrev obj := D.canvas.obj family D.widths
abbrev read := D.canvas.read family D.widths

lemma vol : Canvas.volume D.widths / D.canvas.c = 1 := div_self D.canvas.c_pos.ne'

lemma length (p) : len (D.obj p) = p.width⁺ := by
  rw [Canvas.len_obj,posPart_of_nonneg (fun i => D.ha.le : 0 ≤ D.widths),
    D.vol,one_mul]

def cut (p) (e : Expr) := (e.eval (D.canvas.mark family D.widths p)).level


variable {D} {p d : Pole} {e b : Expr} {s t w : ℝ}

lemma size_cut (hp : p.Valid D.F) (he : Here D.F e) (t) :
    size (D.cut p e t) = reference D.u family D.widths p.width e t := by
  rw [cut,Canvas.size_eval (C := D.canvas) (e := e) D.widths hp he,D.vol,one_mul]; rfl

lemma lower (h : s ≤ t) : D.cut p e t ≤ D.cut p e s :=
  (e.eval _).antitone h

lemma scale {r} (hr : 0 < r) :
    D.cut p (e.scale r) t = D.cut p e (t/r) :=
  Score.level_scale _ hr _

lemma cut_jet (x : Qbar) :
    D.cut p (jet D.a x) t = D.cut p (atX x) (t * D.a) := by
  rw [jet,scale (inv_pos.mpr D.pos),div_inv_eq_mul]

lemma meet_iff {ι : Type*} {S : Finset ι} (hne : S.Nonempty) {X : Subobject (D.obj p)} {f : ι → Expr} :
    X ≤ D.cut p (meet S f) t ↔ ∀ i ∈ S, X ≤ D.cut p (f i) t :=
  all_meet hne f (fun e => X ≤ D.cut p e t) (fun _ _ => le_inf_iff)

lemma add_iff {X : Subobject (D.obj p)} :
    X ≤ D.cut p (e.add b) t ↔ ∀ r s, r + s < t → X ≤ D.cut p e r ⊔ D.cut p b s := by
  simp [cut,Term.eval,Score.level_add]

lemma add_least {X : Subobject (D.obj p)} (he : D.cut p e 0 = ⊤) (hb : D.cut p b 0 = ⊤)
    (h : ∀ r s, 0 < r → 0 < s → r + s < t → X ≤ D.cut p e r ⊔ D.cut p b s) :
    X ≤ D.cut p (e.add b) t := by
  refine add_iff.mpr fun r s hlt => ?_
  rcases le_or_gt r 0 with hr|hr
  · exact le_sup_of_le_left (le_trans (by rw [he]; exact le_top) (lower hr))
  rcases le_or_gt s 0 with hs|hs
  · exact le_sup_of_le_right (le_trans (by rw [hb]; exact le_top) (lower hs))
  exact h _ _ hr hs hlt

lemma atX_zero (hp : p.Valid D.F) (x : D.F) : D.cut p (atX x) 0 = ⊤ :=
  Canvas.jetScore_zero hp (good x)

lemma jet_zero (hp : p.Valid D.F) (x : D.F) : D.cut p (jet D.a x) 0 = ⊤ := by
  rw [cut_jet,zero_mul,atX_zero hp]

lemma cut_pin (hp : p.Valid D.F) (hd : d.Valid D.F) (hd' : 0 < d) (ht : 0 ≤ t) :
    D.cut p (pin d) t = roomCut D.c D.F p (p - t • d) := by
  simpa only [posPart_of_nonneg ht] using! pinScore_level (c := D.c) hp hd hd' t

lemma pin_zero (hp : p.Valid D.F) (hd : d.Valid D.F) (hd' : 0 < d) :
    D.cut p (pin d) 0 = ⊤ := by
  rw [cut_pin hp hd hd' le_rfl,zero_smul,sub_zero]; exact roomCut_self hp

lemma size_drop (hp : p.Valid D.F) (hd : d.Valid D.F) (h : d ≤ p) :
    size (roomCut D.c D.F p d) = d.width⁺ := by
  rw [size_roomCut hp hd h,← len_room]
  exact D.length _

lemma pin_bot (hp : p.Valid D.F) (hd : d.Valid D.F) (hd' : 0 < d) (ht : 0 ≤ t)
    (h : p.width ≤ t*d.width) :
    D.cut p (pin d) t = ⊥ := by
  apply size_eq_zero.mp
  rw [cut_pin hp hd hd' ht]
  change size (roomCut D.c D.F _ _) = _
  rw [size_drop hp (hp.sub (hd.smul _)) (sub_le_self _ (smul_nonneg ht hd'.le)),
    Pole.width_sub,Pole.width_smul,posPart_of_nonpos (sub_nonpos.mpr h)]

lemma report (D : Desk) (he : Here D.F e) (hb : Here D.F b)
    (h : D.cut (w • Pole.H) e s ≤ D.cut (w • Pole.H) b t) :
    LevelLe D.u D.a w e s b t := by
  have hc : Here D.F (e.inf (b.shift (s-t))) :=
    (uses_inf _ _ _).mpr ⟨he,hb⟩
  have hp : (w • Pole.H).Valid D.F := Pole.Valid.H.smul _
  have hh : D.cut (w • Pole.H) (e.inf (b.shift (s-t))) s = D.cut _ e s := by
    simp only [cut,Term.eval,Score.level_inf,Score.level_shift,sub_sub_cancel]
    exact inf_of_le_left h
  have := congrArg size hh
  rw [size_cut hp hc,size_cut hp he,Pole.width_smul,Pole.width_H,mul_one] at this
  exact this

end Desk
end BSD.P2.Collision

end OAI.NumberTheory.BirchSwinnertonDyer
