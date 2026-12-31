module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.DisplayAPI
public import OAI.NumberTheory.Langlands.AFSq

/-! Lots: presenting a model at the Theater. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down.Show

open scoped Ac

/-! Framed transport of a subquotient relation. -/

section
variable {C D : Ac} [Abel C] [Abel D] {F : AF C D} (h : F.Exact)
  {X Y Z W : C} {X' Y' Z' W' : D}
  (x : Lens F X X') (y : Lens F Y Y')
  (z : Lens F Z Z') (w : Lens F W W')
  (q : Sq X Y)

theorem mem_rel (a b) :
    bip.pair a b ∈ (x.plus y).cut q.rel ↔ (h.sq q).has (x.i.inv a) (y.i.inv b) := by
  unfold Lens.cut
  change _ ∈ ((F.bipIso ..).hom ≫ₐ (bip.iso x.i y.i).hom).push _ ↔ _
  rw [Mor.seq_push, ← h.sq_rel, IsoA.push_eq_pull]
  simp [bip.iso]

def route : Sq X' Y' where
  rel := (x.plus y).cut q.rel
  single e e' := y.i.inv_monic ((h.sq q).uniq ((mem_rel h ..).mp e) ((mem_rel h ..).mp e'))
  onto b := by
    obtain ⟨a,e⟩ := (h.sq q).exists_has (y.i.inv b)
    exact ⟨x.i.hom a, (mem_rel h ..).mpr (by simpa)⟩

theorem route_pull (V) :
    (route h x y q).pull (y.cut V) = x.cut (q.pull V) := by
  rw [Sq.pull, Sq.pull, (x.plus y).cut_push x h, Lens.cut_inf _ h,
    (x.plus y).cut_pull y h, Lens.send_fst, Lens.send_snd]
  rfl

theorem route_lo : (route h x y q).lo = x.cut q.lo := by
  simpa using route_pull h x y q ⊥

theorem route_hi : (route h x y q).hi = x.cut q.hi := by
  simpa using route_pull h x y q ⊤

theorem route_refl : route h x x (.refl X) = .refl X' := by
  ext a b
  rw [Sq.has]
  change _ ∈ (x.plus x).cut _ ↔ _
  rw [mem_rel h, h.sq_refl, Sq.refl_has, Sq.refl_has, x.i.inv_monic.eq_iff]

open bip in
theorem route_prod (r : Sq Z W) :
    route h (x.plus z) (y.plus w) (q.prod r) = (route h x y q).prod (route h z w r) := by
  rw [← Sq.rel_inj]
  let i := (x.plus z).plus (y.plus w)
  change i.cut ((map fst fst).pull q.rel ⊓ (map snd snd).pull r.rel) = _
  rw [i.cut_inf h, i.cut_pull (x.plus y) h, i.cut_pull (z.plus w) h]
  simp only [i, Lens.send_map, Lens.send_fst, Lens.send_snd]
  rfl

end

open ArithmeticIntersections Arith Spindle Var

variable {I : Type} {U : UFrame I} {R T L : Arith} {m : Map T L}
variable [Serre.Available.{0}] [U.CI]
variable {l : ALim U (fun _ => R) m} [R.NeutralTensor]
variable {H : Type} [Group H] [TopologicalSpace H] {D : R.wires.SubRightAct (TimeGroup H)}
variable {v : Place R} {p : House l D v}
variable {M : ModeAlg} {w : Tree} {X : Clear U R}
variable {G : Ac.{0}} [Abel G] [Measured G]
variable {S : Atelier G (Ticket M w)} {g : AF G (Clear U R)}

variable (p X S g) in
structure Book where
  hp : p.Valid
  law : Law U D
  idle : Still U D
  k : Cabinet D M X
  ρ : TimeGroup H → M.Mat
  s : Studio M (amber U R X)
  hk : k.Valid s ρ
  tight : TightAF g
  Z : G
  z : S.M Z
  o : Lens g Z (w.eval X)
  ill : S.Illustration z s (o.seq (amberLens X w))

abbrev roll (t : Preset D X M w) := wordPort w t.a

abbrev printCol (t : Preset D X M w) (c : Col) := (roll t).col c

namespace Book

variable (b : Book p X S g)
variable {t : Preset D X M w}

def Active (t : Preset D X M w) : Prop := t.Offer b.k b.ρ

/-- Image into studio column. -/
abbrev seatCut (c : Col) :=
  ((b.o.seq (amberLens X w)).col c).cut

theorem seatCut_push (c U') :
    (Spindle.compare X w c).hom.push (b.seatCut c U') =
      (amber U R).sub ((b.o.col c).cut U') := by
  rw [seatCut, Lens.seq_col, Lens.cut_seq _ _ (amber_exact U R),
      cut_amberLens, ← Mor.seq_push, IsoA.inv_hom, Mor.aid_push]

theorem reg (c U') : b.s.reg w c (b.seatCut c U') :=
  (b.ill.shell.iff_range ..).mpr ⟨_,rfl⟩

theorem charge (t : Preset D X M w) (c U') :
    (b.s.d w c t.phase).deg (b.seatCut c U') (Entangle.probe 0 t.x) =
      S.d t.hit (S.col c b.z) U' := by
  rw [b.ill.charge, Ticket.degree]
  simp [Preset.hit, Ticket.hit, Ticket.test, seatCut]

variable {b}

theorem raw_price (ht : b.Active t) (c U') :
    (printCol t c).d ((amber U R).sub ((b.o.col c).cut U')) =
      S.d t.hit (S.col c b.z) U' := by
  rw [← seatCut_push, ← b.charge]
  exact (b.hk.realize _ _ _ _ _ ht).2 _ (b.reg ..)

/-- Every offered row, including a moved one, is valid. -/
private theorem offer_valid {r a} (h : b.k.Offer b.ρ r a) : a.Valid := by
  cases h with
  | idle => exact b.law.idle _
  | raw => exact b.hk.valid ..
  | moved _ _ _ _ t _ h =>
    exact b.law.move (b.hk.valid ..) ⟨t.scale_pos, TimeGroup.continuous_scale.continuousAt.tendsto.comp h⟩

theorem rows_valid (ht : b.Active t) (i) : (t.a i).Valid :=
  offer_valid (ht i)

omit [U.CI] [TopologicalSpace H] in
theorem word_valid (law : Law U D) (w : Tree)
    (a : w.pos → Port D X) (ha : ∀ i, (a i).Valid) : (wordPort w a).Valid := by
  induction w with
  | leaf => exact ha _
  | pair _ _ ih ig =>
    exact law.tensor (ih _ fun i => ha _) (ig _ fun i => ha _)

theorem valid (ht : b.Active t) : (roll t).Valid :=
  word_valid b.law _ _ (rows_valid ht)

theorem col_valid (ht : b.Active t) (c) : (printCol t c).Valid :=
  b.law.col (valid ht) c

variable (b)

/-- Port on a presented model, induced by a column presentation lifted
to Clear. -/
structure Lot (t : Preset D X M w) {Y B} (i : Lens g Y B)
    {c : Col} (q : Sq (c.eval b.Z) Y) (a : Port D B) : Prop where
  ha : a.Valid
  fee : a.c = t.fee
  sat : (printCol t c).Sat a (route b.tight.exact (b.o.col c) i q)

structure Owned (t : Preset D X M w) {Y B} (y : S.M Y) (i : Lens g Y B) (a : Port D B) : Prop where
  ha : a.Valid
  fee : a.c = t.fee
  present : ∃ (c : Col) (q : Sq (c.eval b.Z) Y), S.Presentation b.z y q ∧ b.Lot t i q a

def display (r : Track l) : Display r S D X g where
  reads t {_} {_} y i x := ∃ a, b.Owned t y i a ∧ r.Fit p a x

variable {b} {Y : G} {B : Clear U R}

theorem lot (ht : b.Active t) (i : Lens g Y B)
    {c : Col} (q : Sq (c.eval b.Z) Y) : ∃ a, b.Lot t i q a := by
  obtain ⟨a,ha,he,h⟩ := b.law.sat (col_valid ht c)
    (route b.tight.exact (b.o.col c) i q)
    (by rw [route_lo, raw_price ht]; exact EReal.coe_ne_bot _)
    (by rw [route_hi, raw_price ht]; exact EReal.coe_ne_bot _)
  exact ⟨a,ha,he.trans (Port.col_c ..),h⟩

theorem Lot.own {i : Lens g Y B} {c : Col} {q : Sq (c.eval b.Z) Y}
    {a : Port D B} (la : b.Lot t i q a) {y : S.M Y} (pres : S.Presentation b.z y q) :
    b.Owned t y i a :=
  ⟨la.ha,la.fee,_,_,pres,la⟩

end Book
end OAI.NumberTheory.Langlands.FundamentalCurve.Down.Show
