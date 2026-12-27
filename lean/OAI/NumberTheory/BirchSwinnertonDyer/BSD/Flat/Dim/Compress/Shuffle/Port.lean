module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle.Plane
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle

open Rows

/-- Parameters independent of grids and shapes. `m` consumed lane bits,
`2^m` input colors, `d` output colors. On ports there is a connected
graph with colors `C`; the desired metric inequality uses constant K.
-/
structure Port where
  m : ℕ
  K : ℝ
  pos : 0 < K
  d : ℕ
  C : Type
  [finite : Fintype C]
  edge : C → Equiv.Perm (Fin (2^m))
  derange : ∀ i u, edge i u ≠ u
  connected : ∀ f : Fin (2^m) → Bool, (∀ i u, f u = f (edge i u)) →
    ∀ u v, f u = f v
  pad : Padding (Option C) d

attribute [instance] Port.finite

namespace Port
variable (p : Port)

abbrev deg := 2^p.m
abbrev Point := Fin p.deg
abbrev Dem := Bool × p.Point × p.Point
abbrev Edge := p.C × p.Point

theorem d_pos : 0 < p.d := (p.pad.slot none).pos

/-- (side, home port, color port). -/
def motif : Motif where
  P := p.Point
  D := p.Dem
  E := p.Edge
  dem i b := if b then i.2.2 else i.2.1
  sup e b := if b then p.edge e.1 e.2 else e.2
  p _ := 1
  J := 2 * p.K * p.deg
  J' := (2*p.K+1) * p.deg
  p_pos _ := one_pos
  J_pos := by
    unfold deg
    have := p.pos
    positivity
  slack := mul_lt_mul_of_pos_right (lt_add_one _) (by unfold deg; positivity)
  connected f h := p.connected f (fun i u => h (i,u))

def price : Price where
  W := 2
  P := 1
  D := p.deg
  W_nn := zero_le_two
  P_nn := zero_le_one

lemma mult :
    p.price.mult p.motif = 2 * (4 * p.K + 3) * p.deg := by
  have h : p.price.D ≠ 0 := (show 0 < 2^p.m by positivity).ne'
  unfold Price.mult
  rw [_root_.ite_eq_right h]
  change 2 * (1 * ((2 * p.K + 1) * _) * 2 + p.deg) = _
  ring

variable {q : ℕ}

abbrev Tag := Binary p.m

def home : p.Tag ≃ p.Point := Fintype.equivOfCardEq (by simp [Point, Tag, deg])

/-- Installing parameters for one shape. -/
structure Build (S : Shape q) where
  col : Fin S.d ≃ p.Point
  plane : Plane S p.Tag (Binary 0)
  high : S.h = p.m + plane.t

theorem build_exists (S : Shape q) (hd : S.d = p.deg) (hh : p.m ≤ S.h) :
    Nonempty (p.Build S) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hh
  exact ⟨⟨finCongr hd, newPlane (.refl _) (.refl _) (t:=t) (by simpa), ht⟩⟩

namespace Build
variable {p} {S : Shape q} (f : p.Build S)

include f in
lemma degree : S.d = p.deg := by
  simpa [Point] using Fintype.card_congr f.col

def dst : Shape q where
  B := p.Point × (S.B × Binary 0)
  h := f.plane.t
  d := p.d
  dpos := p.d_pos

def frame : Frame p.motif S where
  dst := f.dst
  O := f.plane.SiteRow
  keep _ _ := true
  crowd := 1

abbrev Site := f.plane.Site
abbrev Cell := f.dst.Cell

/-- cell of given port at a site. -/
def port (u : p.Point) (x : f.Site) : f.Cell := ((u,x.1),x.2)

def pt (y : f.Cell) : p.Point := y.1.1
def site (y : f.Cell) : f.Site := (y.1.2,y.2)

@[simp] lemma port_eq (y : f.Cell) : f.port (f.pt y) (f.site y) = y := rfl
@[simp] lemma pt_port (u : p.Point) (x : f.Site) : f.pt (f.port u x) = u := rfl
@[simp] lemma site_port (u : p.Point) (x : f.Site) : f.site (f.port u x) = x := rfl

def occ : f.frame.Occ ≃ f.Site := f.plane.unrow

def loc (r : f.frame.Role) : f.Cell := f.port r.1 (f.occ r.2)

lemma crowd (u : p.Point) (y : f.Cell) :
    Nat.card {o // f.loc (u,o) = y} ≤ f.frame.crowd :=
  fiber_bound_one (fun o => f.loc (u,o)) (fun _ _ h => f.occ.injective (congrArg f.site h)) y

/-- The cell map is bijective in this construction. -/
def move : S.Cell ≃ f.Cell where
  toFun v := f.port (p.home (f.plane.tag v)) (f.plane.site v)
  invFun y := f.plane.cell (p.home.symm (f.pt y)) (f.site y)
  left_inv v := by simp
  right_inv y := by simp

lemma n_eq : f.dst.n = S.n := Fintype.card_congr f.move.symm

def colored (c : Fin S.d) (v : S.Cell) : f.Cell := f.port (f.col c) (f.plane.site v)

variable (g : Grid S)

/-! ## Which incidence -/

def decode : f.frame.Dem ≃ S.Slot × S.Cell where
  toFun y :=
    let i : p.Dem := y.1
    ((i.1,f.col.symm i.2.2), f.plane.cell (p.home.symm i.2.1) (f.occ y.2))
  invFun x :=
    (((x.1.1,p.home (f.plane.tag x.2),f.col x.1.2) : p.Dem),
      f.occ.symm (f.plane.site x.2))
  left_inv y := by simp
  right_inv x := by simp

def which : f.frame.Dem ≃ S.Inc := f.decode.trans g.slotEquiv.symm

lemma which_shift : ShiftEq (Binary q) (f.which g) :=
  g.shift_slotEquiv.symm.comp (show ShiftEq _ f.decode from fun _ _ => rfl)

lemma which_color (i : p.Dem) (o : f.frame.Occ) :
    (f.which g (i,o)).2.1 = f.col.symm i.2.2 := rfl

lemma which_place (i : p.Dem) (o : f.frame.Occ) :
    g.place (f.which g (i,o)) = f.plane.cell (p.home.symm i.2.1) (f.occ o) :=
  g.place_inc (f.decode (i,o)).1 _

lemma near (i : p.Dem) (o : f.frame.Occ) :
    f.move (g.place (f.which g (i,o))) = f.loc (p.motif.dem i false,o) := by
  rw [which_place]
  simp [move]
  rfl

lemma far (i : p.Dem) (o : f.frame.Occ) :
    f.colored (f.which g (i,o)).2.1 (g.place (f.which g (i,o))) =
      f.loc (p.motif.dem i true,o) := by
  simp [colored, which_place, which_color]
  rfl

/-! ## Grid -/

/-- Supply strand at a fixed site. -/
def exp (j : p.C) : Strand f.dst where
  step := {
    toFun := fun y => f.port (p.edge j (f.pt y)) (f.site y)
    invFun := fun y => f.port ((p.edge j).symm (f.pt y)) (f.site y)
    left_inv := by intro y; simp
    right_inv := by intro y; simp
  }
  respects _ _ := rfl
  diff y h := p.derange j (f.pt y) (congrArg Prod.fst h)

def outgoing (u : p.Point) : S.Slot := (false, f.col.symm u)

/-- Bypass strand traveling from site to site. -/
def travel : Strand f.dst where
  step := {
    toFun := fun y => f.port (f.pt y) (f.plane.hop g (f.outgoing (f.pt y)) (f.site y))
    invFun := fun y => f.port (f.pt y) ((f.plane.hop g (f.outgoing (f.pt y))).symm (f.site y))
    left_inv := by intro y; simp
    right_inv := by intro y; simp
  }
  respects y u := congrArg (f.port (f.pt y))
    (f.plane.hop_respects g (f.outgoing (f.pt y)) (f.site y) u)
  diff y h := f.plane.diff g (f.outgoing (f.pt y)) (f.site y) (congrArg Prod.snd h)

lemma travel_colored (c : Fin S.d) (v : S.Cell) :
    (f.travel g).step (f.colored c v) = f.colored c (g.step c v) := by
  change f.port (f.col c) (f.plane.hop g (f.outgoing (f.col c)) (f.plane.site v)) = _
  unfold colored outgoing
  rw [f.col.symm_apply_apply, f.plane.site_step]

def strand (k : Option p.C) : Strand f.dst := k.elim (f.travel g) f.exp

-- type restatement for elaboration convenience
def pad : Padding (Option p.C) f.dst.d := p.pad

def grid : Grid f.dst := f.pad.grid (f.strand g)

/-! ## Routing -/

def bankArc (e : p.Edge) (o : f.frame.Occ) : f.dst.Arc :=
  (f.pad.slot (some e.1), f.loc (e.2,o))

def bank (x : f.frame.Sup) : f.dst.Bank := Sum.inr (f.bankArc x.1 x.2)

lemma bank_inj : Function.Injective f.bank := by
  rintro ⟨e,o⟩ ⟨e',o'⟩ h
  change p.Edge at e e'
  have hb : f.bankArc e o = f.bankArc e' o' := Sum.inr.inj h
  have hv : f.loc (e.2,o) = f.loc (e'.2,o') := congrArg Prod.snd hb
  have hj : f.pad.slot (some e.1) = f.pad.slot (some e'.1) := congrArg Prod.fst hb
  have he : e = e' :=
    Prod.ext (Option.some.inj (f.pad.slot.injective hj)) (congrArg f.pt hv)
  exact Prod.ext he (f.occ.injective (congrArg f.site hv))

lemma supply (e : p.Edge) (o : f.frame.Occ) (i : Bool) :
    (f.grid g).endAt i (f.bank (e,o)) = f.loc (p.motif.sup e i,o) := by
  cases i
  · rfl
  · change (f.grid g).step (f.pad.slot (some e.1)) (f.loc (e.2,o)) = _
    rw [grid,Padding.step_slot]
    rfl

def bypass (a : S.Arc) : f.dst.Bank :=
  Sum.inr (f.pad.slot none, f.colored a.1 a.2)

lemma bypass_end (i : S.Inc) :
    (f.grid g).endAt i.1 (f.bypass i.2) = f.colored i.2.1 (g.place i) := by
  rcases i with ⟨_|_,c,v⟩
  · rfl
  · change (f.grid g).step (f.pad.slot none) (f.colored c v) = _
    rw [grid,Padding.step_slot]
    exact f.travel_colored g c v

lemma multiplicity (k : f.dst.Bank) : Nat.card {a // f.bypass a = k} ≤ p.deg := by
  rw [show p.deg = Fintype.card p.Tag from (Binary.card _).symm]
  refine fiber_bound f.bypass (fun a => f.plane.tag a.2) ?_ k
  rintro ⟨c,x⟩ ⟨c',x'⟩ h ht
  have hv : f.colored c x = f.colored c' x' := congrArg Prod.snd (Sum.inr.inj h)
  have hc : f.col c = f.col c' := congrArg f.pt hv
  have hs : f.plane.site x = f.plane.site x' := congrArg f.site hv
  exact Prod.ext (f.col.injective hc) (f.plane.cut.injective (Prod.ext ht hs))

def routing : Routing f.frame where
  grid := f.grid g
  move := f.move
  loc := f.loc
  bypass := f.bypass
  bank := f.bank
  move_shift _ _ := rfl
  loc_shift _ _ := rfl
  bypass_shift _ _ := rfl
  bank_shift _ _ := rfl
  supply := f.supply g
  crowd := f.crowd

def layout : Layout f.frame g where
  which := f.which g
  which_shift := f.which_shift g
  rt _ := f.routing g
  near _ := f.near g
  far _ d o := (f.bypass_end g _).trans (f.far g d o)
  exposed _ _ _ := rfl

lemma pays : (f.layout g).Pays p.price where
  allowed _ := by
    change 1 / 1 + 1 / 1 ≤ (2:ℝ)
    norm_num
  fraction _ := by
    change ↑(1:ℕ) + (↑(1:ℕ) : ℝ) ≤ 2*1
    norm_num
  bank_inj _ _ _ _ h h' := f.bank_inj (h.trans h'.symm)
  multiplicity _ a := f.multiplicity (.inr a)

lemma a_eq : f.frame.dst.a = p.d * S.n :=
  f.dst.a_eq.trans (congrArg (p.d * ·) f.n_eq)

lemma arcs : f.frame.dst.a ≤ p.d * S.a := by
  rw [f.a_eq, S.a_eq]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ S.dpos)

/-- Energy cost with the number-of-arcs ratio. Uniform in input degree. -/
lemma factor :
    (f.frame.dst.a:ℝ) * p.price.mult p.motif =
      (2 * (4*p.K+3) * p.d) * S.a := by
  rw [f.a_eq, S.a_eq, f.degree, p.mult]
  rw [Nat.cast_mul, Nat.cast_mul]
  ring

end Build
end Port
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Shuffle
