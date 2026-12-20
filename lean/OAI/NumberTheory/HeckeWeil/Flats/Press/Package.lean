module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Ribbon

/-! Packing cable payload into scratch addresses.

Allocate a fresh chunk interval per arc by prefix sums, publicly (`addr_gates`). Prove fit
and injectivity at valid leaves (`Point`), using `W` reduced to `target`; realize cable
assignment as independent tape `payload`.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit

namespace Index

variable (c : Scale)

/-- Exclusive bound on chunks per arc. -/
@[oom_hint] def limit := c.p ^ 64

/-- Chunk index or count on arc. -/
@[oom_inline] abbrev Part := Fin (limit c)

/-- Chunk by arc bit offset (wrapping). -/
def part (i : ℕ) : Part c := ⟨(i / c.q) % limit c, Nat.mod_lt _ (by oom)⟩

/-- Bit within chunk. -/
def pin (i : ℕ) : Fin c.q := ⟨i % c.q, Nat.mod_lt _ (by oom)⟩

/-- Scratch depth budget after reservation for tapes. -/
@[oom_hint] def room := c.innerFill - floorAt c c.p

/-- Placement in reserved depths, separate from all run tapes. -/
@[wire_rule] def slot (i : ℕ) : c.Inner :=
  (⟨i % c.pageCount, Nat.mod_lt _ (by oom)⟩,
   ⟨floorAt c c.p + ((i / c.pageCount) % room c), by
     have := Nat.mod_lt (i / c.pageCount) (by oom : 0 < room c)
     unfold room at *
     omega⟩)

lemma depth_slot (i : ℕ) : floorAt c c.p ≤ depth (slot c i) :=
  Nat.le_add_right ..

lemma slot_inj {i j} (hi : i < room c * c.pageCount) (hj : j < room c * c.pageCount)
    (e : slot c i = slot c j) : i = j := by
  have d : 0 < c.pageCount := by oom
  simp only [slot, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul d).mpr hi),
    Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul d).mpr hj),
    Prod.mk.injEq, Fin.mk.injEq, add_right_inj] at e
  rw [← Nat.mod_add_div i c.pageCount, e.1, e.2, Nat.mod_add_div]

variable {c : Scale} {f : Format c}

/-- Allocate floor(arc total/q)+1 chunks. -/
def chunks (a : f.Front) (e : f.Arc) : Part c :=
  ⟨(claim a e / c.q + 1) % limit c, Nat.mod_lt _ (by oom)⟩

/-- Cable chunk location by public allocation. -/
def addr (a : f.Front) (e : f.Arc) (i : Part c) : c.Inner :=
  slot c ((spool (chunks a) e).val + i.val)

@[wire_rule] lemma chunks_gates : Gates (chunks (f := f)) (toll c ⌜100000⌝) := by
  unfold chunks claim; wire; oom

@[wire_rule] lemma addr_gates : Gates (addr (f := f)) (toll c ⌜10000000⌝) := by
  change Gates (fun a : f.Front =>
    let sizes := chunks a
    let h := spool sizes
    fun e (i : Part c) => slot c ((h e).val + i.val)) _
  wire; oom

namespace Point

variable {k : Index f} (x : k.Point)

lemma chunks_eq (e : f.Arc) :
    (chunks x.front e).val = claim x.front e / c.q + 1 :=
  Nat.mod_eq_of_lt (by rw [← x.bits_sum]; oom)

lemma chunks_sum : (∑ e, (chunks x.front e).val) ≤ room c * c.pageCount := by
  calc
    _ ≤ total x.front / c.q + Fintype.card f.Arc := by
      simp only [x.chunks_eq, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one, total,
        add_le_add_iff_right]
      rw [Nat.le_div_iff_mul_le (by oom), sum_mul]
      exact sum_le_sum fun _ _ => Nat.div_mul_le_self ..
    _ ≤ _ := by rw [x.total_eq]; oom [x.W]

lemma addr_inj {e e'} {i j : Part c}
    (hi : i < chunks x.front e) (hj : j < chunks x.front e')
    (h : addr x.front e i = addr x.front e' j) : e = e' ∧ i = j := by
  have small (e) (i : Part c) (hi : i < chunks x.front e) :
      (spool (chunks x.front) e).val + i.val < room c * c.pageCount :=
    ((Nat.add_lt_add_left hi _).trans_le (spool.fits _ e)).trans_le x.chunks_sum
  obtain ⟨he, eq⟩ := spool.inj (chunks x.front) hi hj
    (slot_inj c (small _ _ hi) (small _ _ hj) h)
  exact ⟨he, Fin.ext eq⟩

/-- Bit index within the arc. -/
def off (e : f.Arc) (i : f.X) (j : ℕ) :=
  (spool (x.bits e) i).val + j

lemma part_valid (e : f.Arc) (i : f.X) (j : ℕ)
    (h : j < x.row.width ((e.1, i), e.2)) :
    part c (x.off e i j) < chunks x.front e ∧
    (part c (x.off e i j)).val = x.off e i j / c.q := by
  have small : x.off e i j / c.q < (chunks x.front e).val := by
    rw [x.chunks_eq, Nat.lt_succ_iff, ← x.bits_sum]
    apply Nat.div_le_div_right
    rw [← x.bits_eq e] at h
    exact (Nat.add_le_add_left h.le _).trans (spool.fits _ _)
  have he := Nat.mod_eq_of_lt (small.trans (chunks x.front e).isLt)
  exact ⟨he.trans_lt small, he⟩

/-- Location of one payload bit. -/
def loc (z : Cable f.D f.B f.X) (j : ℕ) : SiteBit c :=
  let e := (z.1.1, z.2)
  let n := x.off e z.1.2 j
  (addr x.front e (part c n), pin c n)

lemma inj : Ribbon.Injective x.row.width x.loc := by
  rintro ⟨⟨v, i⟩, d⟩ ⟨⟨v', i'⟩, d'⟩ j hj j' hj' h
  simp only [loc, pin, Prod.mk.injEq, Fin.mk.injEq] at h
  have a := x.part_valid (v, d) i j hj
  have b := x.part_valid (v', d') i' j' hj'
  obtain ⟨he, p⟩ := x.addr_inj a.1 b.1 h.1
  cases he
  have n : x.off (v, d) i j = x.off (v, d) i' j' := by
    rw [← Nat.mod_add_div (x.off (v, d) i j) c.q, h.2, ← a.2, p, b.2, Nat.mod_add_div]
  rw [← x.bits_eq (v, d)] at hj hj'
  obtain ⟨rfl, rfl⟩ := spool.inj _ hj hj' n
  exact ⟨rfl, rfl⟩

/-- Cable tape for leaf. -/
def payload : Tape c ↥(x.row.input) := Ribbon.tape _ _ x.inj

lemma fee : x.payload.fee = x.row.web.W :=
  (Ribbon.tape_fee _ _ x.inj).trans (Fintype.sum_prod_type _)

lemma after {n} (h : n ≤ c.p) : x.payload.After (floorAt c n) :=
  fun _ => (Nat.mul_le_mul_right _ h).trans (depth_slot ..)

lemma get (u z) : (x.payload.get u).val z =
    Ribbon.parse (x.row.width z) (fun j => u (x.loc z j).1 (x.loc z j).2) := rfl

end OAI.NumberTheory.HeckeWeil.Flats.Press.Index.Point
