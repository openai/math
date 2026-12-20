module

public import OAI.NumberTheory.BSD.C14.Compare.Spec
public import OAI.NumberTheory.BSD.C14.Many.Played

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C14.Many
open ShaFiniteness Stage Obj HeckeWeil.AR HeckeWeil.JM Signed Loom
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] {w : Word A} {F : Frames w}
  {pr : Set Nat.Primes} {V : PlaceEnv A pr} {p q : pr} {u : Param}
  {a : Stand F.B u} {c : Counter a} {N : ℕ+} {k : Curtain V p q c N}
  {r : Round a} {o : Offer r}

namespace Counter

def block (c : Counter a) (j) := c.frame.back (a.blocks.block j)

structure Staged (c : Counter a) (v : A.Place) : Prop where
  good (j) : c.H.DGood (c.block j)
  span (t : ℝ) (ht : 0 < t) : Finset.univ.sup (fun j => v.dspec t c.H (c.block j)) = ⊤

namespace Staged
variable {v : A.Place} (h : c.Staged v) (o : Offer r)

def scene (h : c.Staged v) (o : Offer r) : Scene F r.sites v (Key u) where
  Z := c.H
  N := w.page r.w
  I := w.page a.s.I
  z := a.Z
  n := bits r.w
  i := bits a.s.I
  ni := r.wI
  zni := r.clean
  sub := le_rfl
  fz := c.frame
  fn := F.page _
  fi := F.page _
  D := (F.page _).back a.s.X
  good := (c.probe (F.page _) le_rfl).1
  block := c.block
  block_good := h.good
  span ht := h.span _ ht
  b := a.blocks
  part j := (c.frame.send_back (a.here j)).symm
  g := o.move.g
  s := r.word
  on := o.on_word
  support := le_of_eq r.word_eq

lemma marker : (h.scene o).marker = a.s.X :=
  (F.page _).send_back a.s.here

lemma turned_marker (paint) :
    turned F (h.scene o).b (h.scene o).g paint o.b.penalty (h.scene o).marker = o.J paint := by
  rw [marker]; rfl

end Staged
end Counter

namespace Reel

variable (d : Reel k o)

abbrev line (_d : Reel k o) := k.loom.tensor (c.table r)

def lineFrame : F.Generic (d.line.slot o.b.box 0).fiber (d.S ∪ r.sites) :=
  d.frame.tens (c.tableFrame r).toGeneric d.fresh

structure Strung (d : Reel k o) : Prop where
  ok : d.line.OK
  splits : d.Splits
  price :
    ∃ W : d.line.Core o.b.box, d.line.Split W ∧ d.lineFrame.send W = d.cut ∧
      d.line.fee _ o.b.box.m W ≤ d.line.rho * o.b.box.m * u.X ^ 2

lemma trio (P : Loom.Panel F k.sector r.sites d.frame) :
    o.Trio N d.S d.slot d.cell (P.Λ o.C) (P.Λ o.f) (P.paint o.C) := by
  have hw j := (o.step j).mono (o.region.trans r.sub)
  have hy j := (o.inputs.step j).mono o.spare
  have cap (i : (bins u N).Ticket) :
      InCap (-(o.b.cap r.D N)) (o.b.cap r.D N)
        (shift (o.C (k.sector.key i)) (k.sector.score i)) := by
    change InCap _ _ (shift _ ((bins u N).z u.P i))
    apply ((o.C_cap _).shift _).mono <;> unfold Bid.cap
    · linear_combination (abs_le.mp (z_bound u N i)).1
    · linear_combination (abs_le.mp (z_bound u N i)).2
  refine {
    disj := d.fresh
    supp := P.on (o.region.trans r.sub) o.step
    supp_base := P.on o.spare (o.inputs.step)
    invariant := fun j => ?_
    to_base := ?_
    of_base := ?_
    cap := (P.cap hw cap).2
    cap_paint := P.paint_cap hw cap
    rect := ?_
    edge := ?_ }
  · rw [← P.act hw (o.on_word j) r.word_sub, funext (o.invariant j)]
  · rw [← P.cash hy]
    exact P.mono hw (fun j => (hy j).shift _) o.to_base
  · rw [← P.cash hw]
    exact P.mono hy (fun j => (hw j).shift _) o.of_base
  · intro i t
    have eq : o.C (k.sector.key i) = o.C i.1 := o.valid.eq_of (twins_zone _)
    rw [← eq]
    exact P.rect hw i t
  · intro D h
    rw [← d.part h, P.edge hw h]
    simp [o.C_center]

end Reel

def delta (N : ℕ+) := tol N / 2

lemma delta_pos (N) : 0 < delta N := half_pos (tol_pos N)

lemma depth (b : Bid u) {p : Nat.Primes} (small : logp p ≤ 2 * u.P) :
    u.T ≤ b.box.depthLo p b.penalty :=
  (div_le_iff₀ b.box.band.lower_pos).mp (le_sub_iff_add_le.mpr (b.penalty_large small))

lemma budget (b : Bid u) {D paid a b' : ℝ} (h : b.Ready D N)
    (cheap : paid ≤ u.X ^ 2) (enough : a ≤ b') :
    2 / u.T * (paid + (b.bias + 2 * delta N) * b.box.band.upper) +
      a - b' + delta N / b.box.m ≤ u.X ^ (-1/16 : ℝ) := by
  rw [show 2 * delta N = tol N by unfold delta; ring]
  have slack : delta N ≤ tol N := half_le_self (tol_pos N).le
  apply le_trans _ h.final_budget
  rw [div_mul_eq_mul_div, add_sub_assoc]
  refine add_le_add ?_ (div_le_div_of_nonneg_right slack b.box.m_pos.le)
  apply le_trans (add_le_of_nonpos_right (sub_nonpos_of_le enough))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add cheap le_rfl) (by norm_num)) u.T_pos.le

variable {aux : Sites A} {purse : Purse F.B}

/-- A strung reel proves the comparison cost estimate, via tally
and price in its line loom. -/
theorem Reel.cheap [SlotAPI] (d : Reel k o) (hs : d.Strung)
    (st : c.Staged (V.place p)) (paid : F.Lifted (V.place p) u.T purse)
    (small : logp p ≤ 2 * u.P) (P : Comparison F k.sector r.sites (delta N) aux) :
    purse.turn a.blocks o.move.g
      (cadd (dil o.b.box.m⁻¹ (P.lam o.C)) (indic a.s.X)) ≤ u.X ^ (-1/16 : ℝ) := by
  obtain ⟨W, split, send, fee⟩ := hs.price
  let Z := P.slot d.frame d.fresh
  have tally := d.tally_of_splits hs.splits (d.trio Z)
  have fair {D} (h : Divide.Sub D o.b.box) :
      Fair F (d.lineFrame.send W) (Z.Λ o.C)
        (turned F (st.scene o).b (st.scene o).g (Z.paint o.C) o.b.penalty (st.scene o).marker)
        o.b.bias (d.frame.send (k.loom.part h.le)) := by
    rw [send, st.turned_marker, d.part]
    exact tally.charge D h.le h.height
  have step j : F.B.Step (st.scene o).n (o.C j) := (o.step j).mono o.region
  rw [← st.marker o]
  apply (P.turn paid o.b.penalty_pos (depth o.b small) (st.scene o)
    step o.invariant d.frame d.fresh split o.b.bias_pos.le fair).trans
  apply budget o.b d.ready
  · exact (div_le_iff₀ (mul_pos hs.ok.pos o.b.box.m_pos)).mpr
      (fee.trans_eq (mul_comm ..))
  · change len (st.scene o).marker ≤ len (d.lineFrame.send W)
    rw [send, st.marker]
    exact tally.len_lb

namespace Round

variable (r)

lemma extend {f} (h : Collision.Inputs F.B (Twins (u := u)) r.word f) (j) :
    F.B.Step r.sites (f j) :=
  (h.step j).mono r.word_sub

end Round

namespace Curtain

open scoped BigOperators

def extra (k : Curtain V p q c N) : Register A := reg k.ok (delta_pos N)

def auxSite (k : Curtain V p q c N) (r : Round a) : Sites A := {Addr.slot k.extra r.n}

abbrev Service (k : Curtain V p q c N) (r : Round a) :=
  Comparison F k.sector r.sites (delta N) (k.auxSite r)

def comparison (P : Service k r) :
    Collision.Comparison F.B (Twins (u := u)) r.word r.n where
  aux := k.extra
  lam := P.lam
  on sub h := by
    rw [← Finset.singleton_union]
    exact P.on ((bits_mono sub).trans r.word_sub) h.step
  trace {f} h := by
    rw [P.trace (r.extend h)]
    change (𝔼 i : (bins u N).Ticket, len (f (zone u i.1))) = _
    simp_rw [h.eq_of (twins_zone _)]
    rw [← Finset.univ_product_univ, Finset.expect_product]
    simp only [Fintype.expect_const]
  mono h g := P.mono (r.extend h) (r.extend g)
  cash h := P.cash (r.extend h)
  act h g := P.act (r.extend h) g r.word_sub
  add su sv dis h := P.add ((bits_mono su).trans r.word_sub)
    ((bits_mono sv).trans r.word_sub) (disjoint_bits.mpr dis) h.step

variable [SlotAPI] [A.Ambient] [CompareThm]
  (k : Curtain V p q c N) (r : Round a)

lemma service : Nonempty (Service k r) :=
  CompareThm.compare_slots k.ok k.sector_ok (delta_pos N) (F.slot k.extra r.n) (r.disj_aux _)

theorem served
    (string : ∀ {o : Offer r} (d : Reel k o), d.Strung)
    (st : c.Staged (V.place p)) (paid : F.Lifted (V.place p) u.T purse)
    (small : logp p ≤ 2 * u.P) :
    Responds r purse N := by
  obtain ⟨P⟩ := k.service r
  refine ⟨comparison P, fun _ h => P.neutral (r.extend h), ?_⟩
  intro o ready
  obtain ⟨d, _⟩ := reel k ready ∅
  exact d.cheap (string d) st paid small P

end Curtain

end OAI.NumberTheory.BSD.C14.Many
