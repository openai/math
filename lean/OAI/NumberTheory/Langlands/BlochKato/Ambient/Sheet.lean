module

public import OAI.NumberTheory.Langlands.BlochKato.Ambient.Stabilize
import OAI.NumberTheory.Langlands.BlochKato.Ambient.StableLocus
import OAI.NumberTheory.Langlands.CAT0IsometricInheritance

/-!
# Stabilized geometry

Construct states on a label as sections of the supported parallel locus
over all placements, respecting sends by circuits. This avoids making
arbitrary choices in definitions of most operations.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Ambient

open ArithmeticIntersections.Packet Mark EN Lab

variable {X : Type} [MetricSpace X] [Zero X] [MulAction Sym X] [MulAction Circuit X]
variable {M : Ambient X} {A B C : Lab finiteKit}

structure Sheet (h : M.Law) (A : Lab finiteKit) where
  get : Place A → X
  mem (p) : get p ∈ M.locus p.wires
  eq {p q : Place A} {c : Circuit} : p.Sends q c → c • get p = get q

namespace Sheet

open Langlands

variable {h : M.Law}

def base (A : Lab finiteKit) : Place A := Classical.ofNonempty

theorem extAt (p : Place A) {x y : Sheet h A} (hp : x.get p = y.get p) : x = y := by
  have e : x.get = y.get := by
    ext q
    obtain ⟨c, hc⟩ := p.exists_sends q
    rw [← x.eq hc, ← y.eq hc, hp]
  cases x; cases y; congr

instance : MetricSpace (Sheet h A) :=
  .induced (fun x => x.get (base A)) (fun _ _ => extAt _) inferInstance

theorem dist_eq (p : Place A) (x y : Sheet h A) :
    dist x y = dist (x.get p) (y.get p) := by
  obtain ⟨c, hc⟩ := (base A).exists_sends p
  rw [← x.eq hc, ← y.eq hc, h.dist_circuit]
  rfl

def gate (e : Gate A B) (x : Sheet h A) : Sheet h B where
  get p := x.get (p.trans e.toEquiv.symm)
  mem p := x.mem (p.trans e.toEquiv.symm)
  eq hc := x.eq (hc.transEquiv _)

theorem iso (h : M.Law) (p : Place A) : Isometry (fun x : Sheet h A => x.get p) :=
  .of_dist_eq (fun x y => (dist_eq p x y).symm)

variable [Compatible X]

theorem surj (h : M.Law) (p : Place A) (x : X) (hx : x ∈ M.locus p.wires) :
    ∃ y : Sheet h A, y.get p = x := by
  choose b hb using p.exists_sends
  refine ⟨{
    get := fun q => b q • x
    mem := fun q => ⟨hx.1.sends (hb q), h.parallel_sends (hb q) hx.2⟩
    eq := ?_
  }, ?_⟩
  · intro q r c hc
    rw [← mul_smul]
    exact hx.1.2.eq_of_sends ((hb q).trans hc) (hb r)
  · exact hx.1.2.2 _ ((p.sends_self_iff).mp (hb p))

theorem range_get (h : M.Law) (p : Place A) :
    Set.range (fun x : Sheet h A => x.get p) = M.locus p.wires := by
  ext x
  refine ⟨?_, surj h p x⟩
  rintro ⟨y, rfl⟩
  exact y.mem _

theorem two (A B : Lab finiteKit) :
    ∃ p : Place A, ∃ q : Place B, Disjoint p.wires q.wires :=
  let ⟨p, hp⟩ := Place.exists_disjoint A (base B).isReg.local'
  ⟨p, _, hp⟩

theorem exists_tensor (x : Sheet h A) (y : Sheet h B) :
    ∃ z : Sheet h (prod A B), ∀ p q d,
      z.get (Place.prod p q d) = M.tensor (x.get p) (y.get q) := by
  obtain ⟨p, q, d⟩ := two A B
  obtain ⟨z, hz⟩ := surj (A := prod A B) h (p.prod q d) _
    (h.tensor_mem d (x.mem p) (y.mem q))
  refine ⟨z, fun p' q' d' => ?_⟩
  obtain ⟨c, hc⟩ := (p.prod q d).exists_sends (p'.prod q' d')
  have hp := Place.sends_prod_left hc
  have hq := Place.sends_prod_right hc
  rw [← z.eq hc, hz, h.tensor_pair_sends hp hq (x.mem p).1 (y.mem q).1 d d',
    x.eq hp, y.eq hq]

def tensor (x : Sheet h A) (y : Sheet h B) := (exists_tensor x y).choose

theorem tensor_get (x : Sheet h A) (y : Sheet h B) (p q d) :
    (x.tensor y).get (Place.prod p q d) = M.tensor (x.get p) (y.get q) :=
  (exists_tensor x y).choose_spec p q d

variable [CAT0 X] [CompleteSpace X]

def temp (x : Sheet h A) (a : ℝ) : Sheet h A where
  get p := slide (M.line p.wires) (x.get p) a
  mem p := h.slide_mem (x.mem p) a
  eq := by
    intro p q c hc
    rw [← x.eq hc]
    exact h.slide_map p.isReg q.isReg (h.isometry_circuit c)
      (h.line_sends hc) (x.mem p).2 _

omit [Compatible X] in
instance : Zero (Sheet h A) := ⟨{
  get := fun _ => 0
  mem := fun p => h.zero_mem p.isReg
  eq := fun _ => h.zero_circuit _
}⟩

theorem temp_zero (h : M.Law) (p : Place A) (a) :
    (temp (0 : Sheet h A) a).get p = M.line p.wires a := by
  change slide _ 0 _ = _
  rw [← h.line_zero p.isReg, (h.isGeoLine p.isReg).slide_line, zero_add]

omit [Compatible X] [CAT0 X] [CompleteSpace X] in
theorem gate_get (p : Place A) (e : Gate A A) (x : Sheet h A) :
    (gate e x).get p = p.gate e.toEquiv • x.get p := by
  have k := (p.sends_gate (e.toEquiv : Equiv.Perm A)⁻¹).symm
  rw [map_inv, inv_inv] at k
  exact (x.eq k).symm

omit [CAT0 X] [CompleteSpace X] in
theorem assoc (x : Sheet h A) (y : Sheet h B) (z : Sheet h C) :
    gate (Gate.assoc A B C) ((x.tensor y).tensor z) = x.tensor (y.tensor z) := by
  obtain ⟨q, r, d⟩ := two B C
  obtain ⟨p, hp⟩ := Place.exists_disjoint A (q.isReg.union r.isReg).local'
  obtain ⟨hq, hr⟩ := Set.disjoint_union_right.mp hp
  apply extAt (p.prod (q.prod r d) hp)
  have e : (p.prod (q.prod r d) hp).trans (Gate.assoc A B C).toEquiv.symm =
      (p.prod q hq).prod r (Set.disjoint_union_left.mpr ⟨hr, d⟩) :=
    Place.ext (Set.union_assoc ..).symm rfl
  simp only [gate, e]
  erw [tensor_get, tensor_get, tensor_get, tensor_get]
  exact h.tensor_assoc (x.mem p).1 (y.mem q).1 (z.mem r).1 hq hr d

theorem control (h : M.Law) (e : Gate (prod A B) (prod A B))
    (he : ∀ x y, (e (x, y)).1 = x) (a b : ℝ) (hab : b ≤ a) :
    gate e (tensor (h := h) (temp 0 a) (temp 0 b)) =
      tensor (temp 0 a) (temp 0 b) := by
  obtain ⟨p, q, d⟩ := two A B
  apply extAt (p.prod q d)
  rw [gate_get, tensor_get, temp_zero, temp_zero]
  refine h.control _ p.isReg q.isReg d ((p.prod q d).moves_gate _) (fun x => ?_) hab
  have k := congrArg Prod.fst ((p.prod q d).read_gate e.toEquiv x)
  exact p.eq_iff.mp (k.trans (he _ _))

def geo (h : M.Law) : Geo finiteKit where
  carrier := Sheet h
  complete A := by
    refine (iso h (base A)).isUniformInducing.completeSpace ?_
    rw [range_get]
    exact (h.isClosed_locus (base A).isReg).isComplete
  cat A := by
    apply (iso h (base A)).cat_of_convex_range
    rw [range_get]
    exact h.convex_locus (base A).isReg
  unit := ⟨fun x y => extAt Place.unit ((h.zero_of_empty (x.mem Place.unit).1).trans
    (h.zero_of_empty (y.mem Place.unit).1).symm)⟩
  act := gate
  prod := tensor
  rate A := dist (M.line (base A).wires 1) 0 ^ 2
  translate := temp
  longitude {A} x := pairing (x.get (base A)) (M.line (base A).wires 1)
  act_refl {A} x := extAt (base A) rfl
  act_trans {A B C} e f x := extAt (base C) rfl
  act_zero _ := rfl
  dist_act {A B} e x y := (dist_eq _ x y).symm
  act_prod {A B C D} e f x y := by
    obtain ⟨p, q, d⟩ := two C D
    apply extAt (p.prod q d)
    rw [tensor_get]
    exact tensor_get x y (p.trans e.toEquiv.symm) (q.trans f.toEquiv.symm) d
  act_assoc := assoc
  act_swap {A B} x y := by
    obtain ⟨p, q, d⟩ := two A B
    apply extAt (q.prod p d.symm)
    change (x.tensor y).get ((q.prod p d.symm).trans (Equiv.prodComm ..)) = _
    rw [Place.trans_prodComm, tensor_get, tensor_get]
    exact h.tensor_comm (x.mem p).1 (y.mem q).1 d
  act_unit {A} x := by
    apply extAt (base A)
    have e : (base A).trans (Gate.prodUnit A).toEquiv.symm =
        (base A).prod Place.unit (Set.disjoint_empty _) :=
      Place.ext (Set.union_empty _).symm rfl
    simp only [gate, e]
    erw [tensor_get]
    exact h.tensor_zero (x.mem _).1
  prod_zero A B := by
    obtain ⟨p, q, d⟩ := two A B
    apply extAt (p.prod q d)
    rw [tensor_get]
    exact h.tensor_zero (h.zero_on p.isReg)
  dist_prod {A B} x x' y y' := by
    obtain ⟨p, q, d⟩ := two A B
    rw [dist_eq (p.prod q d), dist_eq p x, dist_eq q y, tensor_get, tensor_get]
    exact h.dist_tensor (x.mem p).1 (x'.mem p).1 (y.mem q).1 (y'.mem q).1 d
  longitude_zero A := by
    change pairing 0 _ = _
    simp [pairing, dist_comm]
  translate_add {A} x a b := extAt (base A) <|
    (h.isGeoLine (base A).isReg).slide_slide
      ((h.parallel_iff (base A).isReg).mp (x.mem _).2) a b
  dist_translate {A} x y a :=
    h.dist_slide (base A).isReg (x.mem _).2 (y.mem _).2 a
  act_translate {A B} _ _ _ := extAt (base B) rfl
  translate_prod {A B} x y a := by
    obtain ⟨p, q, d⟩ := two A B
    apply extAt (p.prod q d)
    rw [tensor_get]
    simp only [temp]
    rw [tensor_get]
    exact h.slide_tensor d (x.mem p) (y.mem q) a
  anchor_control := control h

def system (h : M.Law) : System X where
  G := geo h
  realize p x := get x p

theorem spec (h : M.Law) :
    M.IsStabilization (system h).G (system h).realize where
  dist_eval p x y := (dist_eq p x y).symm
  on p x := (mem x p).1
  parallel p x := (mem x p).2
  surj _ p x hx hp := surj h p x ⟨⟨p.isReg, hx⟩, hp⟩
  zero _ _ := rfl
  anchor _ p a := temp_zero h p a
  sends hc x := eq x hc
  push _ _ _ := rfl
  tens p q d x y := tensor_get x y p q d

end Sheet

public theorem stabilize_spec [Compatible X] [CAT0 X] [CompleteSpace X] (h : M.Law) :
    M.StabSpec :=
  Classical.epsilon_spec (p := fun s : System X => M.IsStabilization s.G s.realize)
    ⟨Sheet.system h, Sheet.spec h⟩

end OAI.NumberTheory.Langlands.BlochKato.Ambient
