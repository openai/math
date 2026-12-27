module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Residual.Token

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
namespace BSD.P4.Wide.Residual
open Category Limits Preadditive

universe w u
variable {C : Type u} [Category.{w} C] [Preadditive C]
variable {V I : Type} [Nontrivial V]


variable {X : Wide V C} {r : Residual X}

/-- Corner poles of the two-increase square:

          b --f--→ d
          ↑        ↑ g
          a -----→ c
-/
structure Kite (r : Residual X) where
  a : Pole V
  ha : X.High a
  b : Pole V
  c : Pole V
  d : Pole V
  ab : Bump (r.p false) a b
  ac : Bump (r.p true) a c
  bd : Bump (r.p true) b d
  cd : c ≤ d

omit [Nontrivial V] in
lemma bump (r : Residual X) (i : Bool) (a) : Bump (r.p i) a (a + r.pole i) :=
  ⟨(r.pays i a).le, fun h => by simp [pole, Finsupp.single_eq_of_ne h]⟩

omit [Nontrivial V] in
lemma bump_add {v : V} {a b} (h : Bump v a b) (t) : Bump v (a+t) (b+t) :=
  ⟨add_le_add_left h.le _, fun w => by simp [h.away w]⟩

namespace Kite
variable (s : Kite r)
omit [Nontrivial V]

lemma hb : X.High s.b := s.ha.mono s.ab.le
lemma hc : X.High s.c := s.ha.mono s.ac.le
lemma hd : X.High s.d := s.hc.mono s.cd

/-- Starting square, zero increases. -/
abbrev start (r : Residual X) {a} (ha : X.High a) : Kite r :=
  ⟨_, ha, _, _, _, .refl .., .refl .., .refl .., le_rfl⟩

/-- Step by one fee in each direction. -/
abbrev next : Kite r where
  a := s.a
  ha := s.ha
  b := s.b + r.pole false
  c := s.c + r.pole true
  d := s.d + r.pole false + r.pole true
  ab := s.ab.trans (r.bump ..)
  ac := s.ac.trans (r.bump ..)
  bd := (bump_add s.bd _).trans (r.bump ..)
  cd := add_le_add_left (s.cd.trans (r.bump _ _).le) _

lemma pb : r.Pays false s.b s.next.b := r.pays _ _
lemma pc : r.Pays true s.c s.next.c := r.pays _ _
lemma pd : r.Pays false s.d s.next.d := (r.bump _ _).le

end Kite

namespace Row

/-- Triple giving a map from row at a to the total. -/
structure Jet (R : Row r) (s : Kite r) where
  b : R.Y.E s.a ⟶ R.Y.E s.b
  c : R.Y.E s.a ⟶ R.Y.E s.c
  z : R.Y.E s.a ⟶ R.Y.E s.d

/-- Rightward and upward maps into the far corner. -/
abbrev f (R : Row r) (s : Kite r) :=
  R.Y.inc (R.high s.hb) s.bd.le

abbrev g (R : Row r) (s : Kite r) :=
  R.Y.inc (R.high s.hc) s.cd

namespace Jet
variable {R : Row r} {s : Kite r} (j : Jet R s)

/-- Last component after applying total differential. -/
def down : R.Y.E s.a ⟶ R.Y.E s.d :=
  j.b ≫ R.f s - j.c ≫ R.g s - j.z ≫ (R.E s.hd).d

/-- Correct the diagonal by homotopy j. -/
def res : Jet R s where
  b := (R.E s.ha).cor (R.E s.hb) (R.Y.inc (R.high s.ha) s.ab.le) j.b
  c := (R.E s.ha).cor (R.E s.hc) (R.Y.inc (R.high s.ha) s.ac.le) j.c
  z := - ((R.E s.ha).d ≫ j.z + j.down)

lemma res_z :
    j.res.z = - ((R.E s.ha).d ≫ j.z + j.down) := rfl

/-- Chain condition on last component. -/
@[reassoc]
lemma chain :
    (R.E s.ha).d ≫ j.res.z = j.res.down := by
  simp only [res, down, Roll.cor, f, g, sub_comp, comp_sub, add_comp, comp_add,
    neg_comp, comp_neg, assoc, Roll.dd, Roll.dd_assoc, d_inc, Data.inc_inc,
    zero_comp, comp_zero]
  abel

/-- Step. Add removal homotopies to correct the transition;
the one on d has a sign reversal because of the total. -/
def step : Jet R s.next where
  b := j.b ≫ R.Y.inc (R.high s.hb) s.pb.le + j.res.b ≫ R.move s.hb s.pb
  c := j.c ≫ R.Y.inc (R.high s.hc) s.pc.le + j.res.c ≫ R.move s.hc s.pc
  z := j.z ≫ R.Y.inc (R.high s.hd) s.pd.le - j.res.z ≫ R.move s.hd s.pd

lemma step_b :
    j.step.res.b = j.res.b ≫ (R.E s.hb).y ≫ act s.hb s.pb ≫ (R.E s.next.hb).x := by
  dsimp only [step, res]
  rw [← R.cor_move, Roll.cor_cor (R.d_inc ..) (R.d_inc ..), Data.inc_inc]

lemma step_c :
    j.step.res.c = j.res.c ≫ (R.E s.hc).y ≫ act s.hc s.pc ≫ (R.E s.next.hc).x := by
  dsimp only [step, res]
  rw [← R.cor_move, Roll.cor_cor (R.d_inc ..) (R.d_inc ..), Data.inc_inc]

lemma step_down :
    j.step.down =
      j.down ≫ R.Y.inc (R.high s.hd) s.pd.le +
      j.res.b ≫ R.move s.hb s.pb ≫ R.f s.next -
      j.res.c ≫ R.move s.hc s.pc ≫ R.g s.next +
      j.res.z ≫ R.move s.hd s.pd ≫ (R.E s.next.hd).d := by
  simp only [step, down, f, g, add_comp, sub_comp, assoc, d_inc, Data.inc_inc]
  abel

/-- The discrepancy row. Together with step_b and step_c,
this is composition with a triangular matrix. -/
lemma step_z :
    j.step.res.z =
      j.res.z ≫ (R.E s.hd).y ≫ act s.hd s.pd ≫ (R.E s.next.hd).x +
      j.res.b ≫ (R.f s ≫ R.move s.hd s.pd - R.move s.hb s.pb ≫ R.f s.next) -
      j.res.c ≫ (R.g s ≫ R.move s.hd s.pd - R.move s.hc s.pc ≫ R.g s.next) := by
  rw [res_z, step_down, ← R.cor_move, Roll.cor]
  dsimp only [step]
  rw [comp_sub, chain_assoc]
  rw [down]
  simp only [assoc, sub_comp, comp_sub, comp_add]
  -- expand the j.res.z ≫ inc only
  rw [(reassoc_of% j.res_z) (R.Y.inc (R.high s.hd) s.pd.le),
    neg_comp, add_comp, assoc]
  abel

def blank (R : Row r) (s : Kite r) : Jet R s := ⟨0, 0, 0⟩

structure Null (m : R.Y.E s.a ⟶ R.Y.E s.a) : Prop where
  b : m ≫ j.res.b = 0
  c : m ≫ j.res.c = 0
  z : m ≫ j.res.z = 0

lemma null_step (m : R.Y.E s.a ⟶ R.Y.E s.a)
    (hb : m ≫ j.res.b = 0) (hc : m ≫ j.res.c = 0)
    (hz : j.res.z ≫ (R.E s.hd).y = 0) :
    j.step.Null m where
  b := by rw [step_b, reassoc_of% hb, zero_comp]
  c := by rw [step_c, reassoc_of% hc, zero_comp]
  z := by
    rw [step_z, reassoc_of% hz, comp_sub, comp_add, reassoc_of% hb, reassoc_of% hc]
    simp

/-- After one step the discrepancy does not see the marked summand in d. -/
lemma step_blank_z (R : Row r) (s : Kite r) :
    (blank R s).step.res.z ≫ (R.E s.next.hd).y = 0 := by
  have hz : (blank R s).res.z = 0 := by simp [res_z, down, blank]
  rw [step_z, hz, zero_comp, zero_add]
  simp [sub_comp, f, g, R.inc_y s.next.hb, R.inc_y s.next.hc, R.move_tail, R.move_tail_assoc]

/-- Two triangular corrections compose to kill positive degrees. -/
theorem null_two (R : Row r) (s : Kite r) (m : R.Y.E s.a ⟶ R.Y.E s.a)
    (hm : m ≫ (R.E s.ha).y = 0) :
    (blank R s).step.step.Null m := by
  refine null_step _ _ ?_ ?_ (step_blank_z R s)
  · rw [step_b]
    simp [blank, res, Roll.cor, R.inc_y_assoc s.ha, reassoc_of% hm]
  · rw [step_c]
    simp [blank, res, Roll.cor, R.inc_y_assoc s.ha, reassoc_of% hm]

end Jet
end Row

/-! Family estimates -/

variable (T : TameSys C) (l : V → ℝ) (u : I → ℝ)
  {X : I → Wide V C} {r : ∀ i, Residual (X i)} {R : ∀ i, Row (r i)}

structure Kite.Tame (s : ∀ i, Kite (r i)) : Prop where
  a : SmallPole l u (fun i => (s i).a)
  b : SmallPole l u (fun i => (s i).b)
  c : SmallPole l u (fun i => (s i).c)
  d : SmallPole l u (fun i => (s i).d)

variable {s : ∀ i, Kite (r i)}

structure Row.Jet.Tame (j : ∀ i, (R i).Jet (s i)) : Prop where
  kite : Kite.Tame l u s
  b : T.GoodMap u (fun i => (j i).b)
  c : T.GoodMap u (fun i => (j i).c)
  z : T.GoodMap u (fun i => (j i).z)

namespace Row.Jet.Tame

variable {T l u} [T.Law] {j : ∀ i, (R i).Jet (s i)} (hR : Row.Tame T l u R)
  (m : Jet.Tame T l u j)

include hR m

lemma down : T.GoodMap u (fun i => (j i).down) :=
  let k := m.kite
  let y := hR.frame.obj.here
  ((m.b.comp (y.inc k.b k.d _ _)).sub
    (m.c.comp (y.inc k.c k.d _ _))).sub
    (m.z.comp (hR.E k.d (fun i => (s i).hd)).d)

lemma res : Tame T l u (fun i => (j i).res) :=
  let k := m.kite
  let y := hR.frame.obj.here
  let a := hR.E k.a (fun i => (s i).ha)
  let b := hR.E k.b (fun i => (s i).hb)
  let c := hR.E k.c (fun i => (s i).hc)
  ⟨k,
    a.cor b (y.inc k.a k.b _ _) m.b,
    a.cor c (y.inc k.a k.c _ _) m.c,
    ((a.d.comp m.z).add (m.down hR)).neg⟩

lemma step : Tame T l u (fun i => (j i).step) :=
  let k := m.kite
  let y := hR.frame.obj.here
  let e := m.res hR
  let t : Kite.Tame l u (fun i => (s i).next) :=
    let p := hR.residual.pole
    ⟨k.a, k.b.add (p _), k.c.add (p _), (k.d.add (p _)).add (p _)⟩
  ⟨t,
    (m.b.comp (y.inc k.b t.b _ _)).add (e.b.comp (hR.move k.b t.b _ _)),
    (m.c.comp (y.inc k.c t.c _ _)).add (e.c.comp (hR.move k.c t.c _ _)),
    (m.z.comp (y.inc k.d t.d _ _)).sub (e.z.comp (hR.move k.d t.d _ _))⟩

end Row.Jet.Tame


variable {X : Wide V C} {r : Residual X}

namespace Row

variable (R : Row r) (s : Kite r)

abbrev reb := R.Y.read (r.p false) (-s.a (r.p false)) (R.high s.hb) le_rfl

abbrev red :=
  R.Y.read (r.p false) (-s.a (r.p false)) (R.high s.hd)
    (neg_le_neg (s.bd.away r.diff).symm.le)

lemma f_red : R.f s ≫ R.red s = R.reb s := R.Y.inc_read ..

lemma g_red : R.g s ≫ R.red s = 0 := by
  rw [g, red, Data.inc_read]
  exact R.Y.short_read _ _ _ (neg_le_neg (s.ac.away r.diff).symm.le)

abbrev split : Splitting (R.Y.inc (R.high s.ha) s.ab.le) (R.reb s) :=
  R.frame.bump (R.high s.ha) s.ab

def t : R.Y.E s.d ⟶ R.Y.E s.b :=
  R.red s ≫ (R.split s).s

@[reassoc] lemma t_reb : R.t s ≫ R.reb s = R.red s := by
  rw [t, assoc, Splitting.s_p, comp_id]

namespace Jet
variable {R s} (j : Jet R s)

/-- Postcompose with retraction (b-component). -/
def land : R.Y.E s.a ⟶ R.Y.E s.b :=
  j.b - (j.z ≫ R.t s ≫ (R.E s.hb).d + j.down ≫ R.t s)

lemma land_reb : j.land ≫ R.reb s = 0 := by
  rw [land, sub_comp, add_comp, assoc, assoc, R.d_read, t_reb_assoc, ← R.d_read s.hd,
    assoc, t_reb]
  simp only [down, sub_comp, assoc, f_red, g_red, comp_zero]
  abel

def back : R.Y.E s.a ⟶ R.Y.E s.a :=
  j.land ≫ (R.split s).r

@[reassoc]
lemma back_inc :
    j.back ≫ R.Y.inc (R.high s.ha) s.ab.le = j.land := by
  have e := j.land ≫= (R.split s).total
  rw [comp_add, reassoc_of% j.land_reb, zero_comp, add_zero, comp_id] at e
  rw [back, assoc, e]

/-- Chain condition and retraction of diagonal in one identity. -/
lemma res_land :
    j.res.land = (R.E s.ha).q j.back ≫ R.Y.inc (R.high s.ha) s.ab.le := by
  rw [Roll.q, Roll.cor, sub_comp, id_comp, add_comp, assoc, back_inc,
    assoc, R.d_inc, back_inc_assoc]
  rw [land, ← chain]
  simp only [land, res, Roll.cor, neg_comp, comp_neg, add_comp, comp_add,
    sub_comp, comp_sub, assoc, Roll.dd, Roll.dd_assoc, zero_comp, comp_zero]
  abel

lemma null_q {m} (h : j.Null m) : m ≫ (R.E s.ha).q j.back = 0 := by
  have := R.Y.mono_inc (R.high s.ha) s.ab.le
  rw [← cancel_mono (R.Y.inc (R.high s.ha) s.ab.le), zero_comp, assoc, ← res_land]
  simp [land, down, comp_sub, comp_add, sub_comp,
    h.b, reassoc_of% h.b, reassoc_of% h.c, reassoc_of% h.z]

end Jet

/-- The row contracts on sections to a summand in degree zero. -/
def tokenE {a} (ha : X.High a) : (R.E ha).Token :=
  let j := (Jet.blank R (.start r ha)).step.step
  (R.E ha).normalize j.back (by
    let m := 𝟙 _ - (R.E ha).y ≫ (R.E ha).x
    have h : m ≫ (R.E ha).q j.back = 0 :=
      j.null_q (Jet.null_two R (.start r ha) m (by
        change m ≫ (R.E ha).y = 0
        simp [m, sub_comp, Roll.xy]))
    dsimp only [m] at h
    rw [sub_comp, assoc, id_comp] at h
    exact (sub_eq_zero.mp h).symm)

/-! Family estimates -/

variable {T : TameSys C} [T.Law] {l : V → ℝ} {u : I → ℝ}
  {X : I → Wide V C} {r : ∀ i, Residual (X i)}
  {R : ∀ i, Row (r i)} (hR : Row.Tame T l u R)

include hR

lemma Jet.Tame.back {s : ∀ i, Kite (r i)} {j : ∀ i, (R i).Jet (s i)}
    (m : Jet.Tame T l u j) :
    T.GoodMap u (fun i => (j i).back) := by
  let v i := (r i).p false
  let mv := hR.residual.p false
  let k := m.kite
  have e : Splitting.Tame T u (fun i => (R i).split (s i)) :=
    hR.frame.here.bump mv k.a k.b _ _
  have t : T.GoodMap u (fun i => (R i).t (s i)) :=
    (hR.frame.obj.here.read mv k.d (k.b.eval v).neg (k.a.eval v).neg _ _).comp e.s
  have d := (hR.E k.b (fun i => (s i).hb)).d
  exact (m.b.sub ((m.z.comp (t.comp d)).add ((m.down hR).comp t))).comp e.r

theorem Tame.tokenE {a} (ma : SmallPole l u a) (ha : ∀ i, (X i).High (a i)) :
    Roll.Token.Tame T u (fun i => (R i).tokenE (ha i)) := by
  have m : Jet.Tame T l u (fun i => Jet.blank (R i) (.start _ (ha i))) :=
    ⟨⟨ma, ma, ma, ma⟩, .zero, .zero, .zero⟩
  have y := hR.frame.obj.here.E ma (fun i => (R i).high (ha i))
  unfold Row.tokenE
  exact (hR.E ma ha).normalize y (((m.step hR).step hR).back hR) _

end Row
end BSD.P4.Wide.Residual

end OAI.NumberTheory.BirchSwinnertonDyer
