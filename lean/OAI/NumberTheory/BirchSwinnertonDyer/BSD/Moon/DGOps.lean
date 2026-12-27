module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.DGCot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Ops

/-!
# Structural maps on dgCot

Associativity, Koszul symmetry, left unit.
We first strengthen triple-symbol induction to homogeneous inputs.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open Plate Modular.Auto

variable {p : Nat.Primes} {n : ℕ} {A B C : DG} {i j k : ℤ}

namespace Cot

@[elab_as_elim]
theorem induction3_deg {motive : Cot p (Cot p A B) C → Prop} (z : Cot p (Cot p A B) C)
    (sym : ∀ n i j k x y t, Killed p n x → Killed p n y → Killed p n t →
      A.Deg i x → B.Deg j y → C.Deg k t → motive (Cot.sym p n (Cot.sym p n x y) t))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive z := by
  refine induction3 z ?_ add
  intro n x y t hx hy ht
  let P (s : Cot p A B) := Killed p n s ∧ motive (Cot.sym p n s t)
  exact (on_symbols P hx hy
    (by
      rintro a b ⟨ha,h⟩ ⟨hb,k⟩
      exact ⟨ha.add hb, by rw [sym_add_left ha hb]; exact add _ _ h k⟩)
    (by
      intro i j a b ha hb da db
      refine ⟨killed_sym, (DG.of_parts (x := t) (fun u => Killed p n u ∧
        motive (Cot.sym p n (Cot.sym p n a b) u)) ?_ ?_ ?_).2⟩
      · exact ⟨killed_zero, sym _ _ _ _ _ _ _ ha hb killed_zero da db (DG.deg_zero _ 0)⟩
      · rintro u v ⟨hu,h⟩ ⟨hv,k⟩
        exact ⟨hu.add hv, by rw [sym_add_right hu hv]; exact add _ _ h k⟩
      · exact fun _ => ⟨ht.map _, sym _ _ _ _ _ _ _ ha hb (ht.map _) da db (DG.deg_part ..)⟩)).2

/-- Useful criterion to check degree. -/
theorem ofDeg (f : dgCot p A B →+ C)
    (h : ∀ n i j x y, Killed p n x → Killed p n y → A.Deg i x → B.Deg j y →
      C.Deg (i+j+k) (f (sym p n x y))) :
    (dgCot p A B).OfDeg C k f := by
  refine DG.OfDeg.of_part (fun l z => ?_)
  induction z using induction_deg with
  | sym n i j x y hx hy dx dy =>
    rw [(h _ _ _ _ _ hx hy dx dy).part, (dgCot.deg_sym dx dy).part]
    simp only [sub_eq_iff_eq_add]
    split <;> simp
  | add _ _ ih ih' => rw [map_add, map_add, map_add, map_add, ih, ih']

theorem graded (f : dgCot p A B →+ C)
    (h : ∀ n i j x y, Killed p n x → Killed p n y → A.Deg i x → B.Deg j y →
      C.Deg (i+j) (f (sym p n x y))) :
    (dgCot p A B).Graded C f :=
  DG.ofDeg_zero.mp (ofDeg f (by simpa))

end Cot

namespace dgCot

section Flip
variable {x : A} {y : B}

variable (p A B) in
private def twistFlip : dgCot p A B →+ dgCot p B A :=
  Cot.sumLeft (fun i => (Cot.flip p A B).comp (Cot.map p (.id _) (B.par i)))

private theorem twistFlip_sym (dx : A.Deg i x) (dy : B.Deg j y) :
    twistFlip p A B (Cot.sym p n x y) = tw (i*j) (Cot.sym p n y x) := by
  by_cases h : Killed p n x ∧ Killed p n y
  · erw [twistFlip, Cot.sumLeft_sym _ dx, AddMonoidHom.comp_apply,
      Cot.map_sym _ _ h.1 h.2, dy.par]
    simp
  rw [Cot.sym_junk h, Cot.sym_junk (fun h' => h h'.symm), tw_zero, map_zero]

variable (p A B) in
/-- Koszul symmetry. -/
def flip : (dgCot p A B).Hom (dgCot p B A) := by
  refine .mkZero (twistFlip p A B) (Cot.graded _ ?_) ?_
  · intro n i j x y hx hy dx dy
    rw [twistFlip_sym dx dy, DG.deg_tw, add_comm]
    exact deg_sym dy dx
  · intro z
    induction z using Cot.induction_deg with
    | sym n i j x y hx hy dx dy =>
      rw [twistFlip_sym dx dy, map_tw, d_sym hy hx, d_sym hx hy, map_add,
        twistFlip_sym dx.d dy, twistFlip_sym (DG.deg_odd.mpr dx) dy.d,
        dx.odd, dy.odd, mul_add, add_mul, tw_add, add_comm]
      simp [tw_add_apply]
    | add _ _ ih ih' => simp [ih, ih']

theorem flip_sym (dx : A.Deg i x) (dy : B.Deg j y) :
    flip p A B (Cot.sym p n x y) = tw (i*j) (Cot.sym p n y x) :=
  twistFlip_sym dx dy

@[simp] theorem flip_flip (z : dgCot p A B) : flip p B A (flip p A B z) = z := by
  induction z using Cot.induction_deg with
  | sym _ _ _ _ _ _ _ dx dy =>
    rw [flip_sym dx dy, map_tw, flip_sym dy dx, mul_comm, tw_tw]
  | add _ _ ih ih' => simp [ih, ih']

end Flip

section Assoc

theorem odd_sym {x : A} {y : B} (dx : A.Deg i x) (dy : B.Deg j y) :
    (dgCot p A B).odd (Cot.sym p n x y) = Cot.sym p n (A.odd x) (B.odd y) := by
  rw [(deg_sym dx dy).odd, dx.odd, dy.odd, Cot.sym_tw_left, Cot.sym_tw_right, tw_add_apply]

variable (p A B C) in
private theorem assoc_graded :
    (dgCot p (dgCot p A B) C).Graded (dgCot p A (dgCot p B C)) (Cot.assoc p A B C) := by
  refine DG.Graded.of_part (fun l z => ?_)
  induction z using Cot.induction3_deg with
  | sym _ i j k _ _ _ _ _ _ dx dy dt =>
    rw [(deg_sym (deg_sym dx dy) dt).part, Cot.assoc_sym,
      (deg_sym dx (deg_sym dy dt)).part, add_assoc]
    split
    · rw [Cot.assoc_sym]
    · rw [map_zero]
  | add _ _ ih ih' => simp [ih, ih']

variable (p A B C) in
/-- Associativity. -/
def assoc : (dgCot p (dgCot p A B) C).Hom (dgCot p A (dgCot p B C)) := by
  refine .mkZero (Cot.assoc p A B C) (assoc_graded ..) ?_
  intro z
  induction z using Cot.induction3_deg with
  | sym n i j k x y t hx hy ht dx dy dt =>
    erw [Cot.assoc_sym, d_sym Cot.killed_sym ht, d_sym hx Cot.killed_sym,
      d_sym hx hy, d_sym hy ht, odd_sym dx dy,
      Cot.sym_add_left Cot.killed_sym Cot.killed_sym,
      Cot.sym_add_right Cot.killed_sym Cot.killed_sym,
      map_add, map_add, Cot.assoc_sym, Cot.assoc_sym, Cot.assoc_sym, add_assoc]
  | add _ _ ih ih' => simp [ih, ih']

theorem assoc_apply (z : dgCot p (dgCot p A B) C) :
    assoc p A B C z = Cot.assoc p A B C z := by rfl

@[simp] theorem assoc_sym (x : A) (y : B) (t : C) :
    assoc p A B C (Cot.sym p n (Cot.sym p n x y) t) = Cot.sym p n x (Cot.sym p n y t) :=
  Cot.assoc_sym

theorem assoc_bijective : Function.Bijective (assoc p A B C) := Cot.assoc_bijective

end Assoc

section Unit

abbrev _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Udg (p : Nat.Primes) : DG :=
  DG.single (PMod p)

/-- On unit times A, it suffices to check on symbols gen⊙y. -/
@[elab_as_elim]
theorem induction_unit {motive : dgCot p (Udg p) A → Prop} (z : dgCot p (Udg p) A)
    (sym : ∀ n i y, Killed p n y → A.Deg i y →
      motive (Cot.sym p n (PMod.gen n) y))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive z := by
  refine Cot.induction_deg z ?_ add
  intro n i j x y hx hy dx dy
  obtain ⟨k, rfl⟩ := hx.multiple
  rw [Cot.sym_nsmul_left killed_gen, ← Cot.sym_nsmul_right hy]
  exact sym _ j _ (hy.nsmul _) (by rw [DG.deg_iff, map_nsmul, dy.eq])

variable (p A) in
private theorem unit_graded : (dgCot p (Udg p) A).Graded A (Cot.unit p A) := by
  refine DG.Graded.of_part (fun j z => ?_)
  induction z using induction_unit with
  | sym n i y hy dy =>
    rw [Cot.unit_gen hy, dy.part, (deg_sym (DG.single_deg _) dy).part, zero_add]
    split
    · rw [Cot.unit_gen hy]
    · rw [map_zero]
  | add _ _ ih ih' => simp [ih, ih']

variable (p A) in
/-- Left unit. -/
def unit : (dgCot p (Udg p) A).Hom A := by
  refine .mkZero (Cot.unit p A) (unit_graded ..) ?_
  intro z
  induction z using induction_unit with
  | sym n i y hy dy =>
    erw [Cot.unit_gen hy, d_sym killed_gen hy, DG.single_d, DG.single_odd, tw_zero_apply,
      Cot.sym_zero_left, zero_add, Cot.unit_gen (hy.map _)]
  | add _ _ ih ih' => simp [ih, ih']

theorem unit_apply (z : dgCot p (Udg p) A) : unit p A z = Cot.unit p A z := by rfl

theorem unit_gen {x : A} (hx : Killed p n x) :
    unit p A (Cot.sym p n (PMod.gen n) x) = x :=
  Cot.unit_gen hx

theorem unit_injective : Function.Injective (unit p A) := Cot.unit_injective

theorem mem_range_unit {x : A} : x ∈ Set.range (unit p A) ↔ Tors p x :=
  Cot.mem_range_unit

end Unit

end dgCot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
