module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickCross
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickDefs

/-!
# Contraction patterns as wires (V.D5 and Rf)

Wires and acyclic orientations for the contraction patterns in `Cross`.
These are used with estimates for binary vertices, e.g. for product of
bandlimited fields. Within a contraction sum, the wires are indexed by an
auxiliary finite type; the orientations of the noise ports can be taken to
depend only on this finite index and the orientation wanted in the estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

variable {I J K E : Type}

/-! ## Uncontracted joins -/

namespace Wire

/-- No contraction. -/
def along (e : I × J ≃ K) : Wire I J K Unit :=
  ⟨I, J, .prodPUnit _, .prodPUnit _, e⟩

/-- No contraction; concatenate the labels. -/
def zip : Wire I J (I × J) Unit :=
  along (.refl _)

/-- No contraction; concatenate and reassociate. -/
def assoc : Wire (I × J) K (I × J × K) Unit :=
  along (.prodAssoc ..)

/-- No labels in the left operand. -/
def leftUnit : Wire Unit I I Unit :=
  along (.punitProd _)

/-- No labels in the right operand. -/
def rightUnit : Wire I Unit I Unit :=
  along (.prodPUnit _)

theorem along_oriented (e : I × J ≃ K) (a : Mask I) (b : Mask J) (r : Mask K)
    (hr : r.pull e = a.prod b) (x y : Bool) :
    (along e).Oriented a b r x y :=
  ⟨a, b, x, Mask.ext fun _ _ => rfl, Mask.ext fun _ _ => rfl, hr, fun _ => rfl⟩

theorem zip_oriented (a : Mask I) (b : Mask J) (x y : Bool) :
    zip.Oriented a b (a.prod b) x y :=
  along_oriented _ _ _ _ rfl x y

theorem assoc_oriented (a : Mask I) (b : Mask J) (c : Mask K) (x y : Bool) :
    assoc.Oriented (a.prod b) c (a.prod (b.prod c)) x y :=
  along_oriented _ _ _ _ rfl x y

theorem leftUnit_oriented (a : Mask Unit) (b : Mask I) (x y : Bool) :
    leftUnit.Oriented a b b x y :=
  along_oriented _ _ _ _ rfl x y

theorem rightUnit_oriented (a : Mask I) (b : Mask Unit) (x y : Bool) :
    rightUnit.Oriented a b a x y :=
  along_oriented _ _ _ _ rfl x y

variable [AddCommMonoid E]

theorem along_run (e : I × J ≃ K) (h : I → J → E) :
    (along e).run h = fun k => h (e.symm k).1 (e.symm k).2 := by
  funext k
  rw [run, Fintype.sum_unique]
  rfl

theorem zip_run (h : I → J → E) :
    zip.run h = fun k => h k.1 k.2 :=
  along_run (.refl _) h

theorem assoc_run (h : I × J → K → E) :
    assoc.run h = fun k => h (k.1, k.2.1) k.2.2 :=
  along_run (.prodAssoc ..) h

theorem leftUnit_run (h : Unit → I → E) :
    leftUnit.run h = h () :=
  along_run (.punitProd _) h

theorem rightUnit_run (h : I → Unit → E) :
    rightUnit.run h = fun i => h i () :=
  along_run (.prodPUnit _) h

end Wire

section

variable [AddCommMonoid E]

theorem cross11₂_eq (h : K → K → E) :
    cross11₂ h = Wire.zip.run h :=
  (Wire.zip_run h).symm

theorem cross12₃_eq (h : K → K × K → E) :
    cross12₃ h = Wire.zip.run h :=
  (Wire.zip_run h).symm

theorem cross13₄_eq (h : K → K × K × K → E) :
    cross13₄ h = Wire.zip.run h :=
  (Wire.zip_run h).symm

theorem cross23₅_eq (h : K × K → K × K × K → E) :
    cross23₅ h = Wire.assoc.run h :=
  (Wire.assoc_run h).symm

end

/-! ## Contracting away all left labels -/

namespace Wire

/-- Contract whole left bundle of labels onto a sub-bundle at right. -/
def attach (e : K × I ≃ J) : Wire I J K I :=
  ⟨Unit, K, .punitProd _, e, .punitProd _⟩

theorem attach_oriented (e : K × I ≃ J) (send : Bool) (b : Mask J) (r : Mask K)
    (hb : b.pull e = r.prod (mask (!send))) (x y : Bool)
    (h : x ≠ y → send = x) :
    (attach e).Oriented (mask send) b r x y :=
  ⟨mask false, r, send, rfl, hb, rfl, h⟩

/-- Full contraction across. -/
def pair : Wire I I Unit I :=
  attach (.punitProd _)

theorem pair_oriented (send : Bool) (r : Mask Unit) (x y : Bool)
    (h : x ≠ y → send = x) :
    (pair (I := I)).Oriented (mask send) (mask (!send)) r x y :=
  attach_oriented (.punitProd _) _ _ _ rfl x y h

end Wire

theorem cross11₀_eq [Fintype K] [AddCommMonoid E] (h : K → K → E) :
    cross11₀ h = Wire.pair.run h () :=
  rfl

/-! ## Wires for degrees 1–2 and 1–3 -/

namespace Wire

/-- Insert the contracted label in the first (`true`) or second (`false`) position. -/
def pairPos : Bool → (K × K ≃ K × K)
  | true => .prodComm ..
  | false => .refl _

def tripleHead : (K × K) × K ≃ K × K × K :=
  .prodComm ..

def tripleRest (t : Bool) : (K × K) × K ≃ K × K × K :=
  (Equiv.prodAssoc ..).trans ((Equiv.refl _).prodCongr (pairPos t))

end Wire

def wire12₁ (t : Bool) : Wire K (K × K) K K :=
  .attach (Wire.pairPos t)

def wire13₂head : Wire K (K × K × K) (K × K) K :=
  .attach Wire.tripleHead

def wire13₂rest (t : Bool) : Wire K (K × K × K) (K × K) K :=
  .attach (Wire.tripleRest t)

def wire12₁bit (t x : Bool) : Bool :=
  if t then x else !x

theorem wire12₁_oriented (t x : Bool) :
    (wire12₁ (K := K) t).Oriented (mask (!x))
      (mask2 (wire12₁bit t x) (!(wire12₁bit t x))) (mask (!x)) x x := by
  refine Wire.attach_oriented _ _ _ _ ?_ _ _ (fun h => (h rfl).elim)
  cases t <;> cases x <;> rfl

theorem wire13₂head_oriented :
    (wire13₂head (K := K)).Oriented (mask false)
      (mask3 true false false) (mask false) true true :=
  Wire.attach_oriented _ _ _ _ rfl _ _ (fun h => (h rfl).elim)

theorem wire13₂rest_oriented (t : Bool) :
    (wire13₂rest (K := K) t).Oriented (mask false)
      (mask3 false t (!t)) (mask false) true true := by
  refine Wire.attach_oriented _ _ _ _ ?_ _ _ (fun h => (h rfl).elim)
  cases t <;> rfl

section

variable [Fintype K] [AddCommMonoid E]

theorem cross12₁_eq (h : K → K × K → E) :
    cross12₁ h = ∑ t, (wire12₁ t).run h := by
  rw [Fintype.sum_bool]
  rfl

theorem cross13₂head_eq (h : K → K × K × K → E) :
    cross13₂head h = wire13₂head.run h :=
  rfl

theorem cross13₂rest_eq (h : K → K × K × K → E) :
    cross13₂rest h = ∑ t, (wire13₂rest t).run h := by
  rw [Fintype.sum_bool]
  rfl

end

/-! ## Wires for degrees 2–3 -/

open Wire

def wire23₃bit : Fin 6 → Bool :=
  ![true, true, true, false, false, false]

def wire23₃ (t : Fin 6) : Wire (K × K) (K × K × K) (K × K × K) K where
  L := K
  R := K × K
  left := pairPos (wire23₃bit t)
  right := ![tripleHead, tripleRest true, tripleRest false,
    tripleHead, tripleRest true, tripleRest false] t
  both := .refl _

theorem wire23₃_oriented (t : Fin 6) :
    (wire23₃ (K := K) t).Oriented (mask2 (wire23₃bit t) (!(wire23₃bit t)))
      (mask false) (mask false) true true := by
  refine ⟨mask false, mask false, true, ?_, ?_, rfl, fun _ => rfl⟩
  · change Mask.pull _ (pairPos (wire23₃bit t)) = _
    cases wire23₃bit t <;> rfl
  · fin_cases t <;> rfl

theorem cross23₃_eq [Fintype K] [AddCommMonoid E] (h : K × K → K × K × K → E) :
    cross23₃ h = ∑ t, (wire23₃ t).run h := by
  rw [Fin.sum_univ_six]
  rfl

def wire23₁bits : Fin 6 → Bool × Bool × Bool :=
  ![(true, true, false), (true, false, true), (true, true, false),
    (false, true, true), (true, false, true), (false, true, true)]

theorem wire23₁bits_ok (t : Fin 6) :
    (wire23₁bits t).1 ≠ true ∨ (wire23₁bits t).2.1 ≠ (wire23₁bits t).2.2 := by
  fin_cases t <;> decide

def wire23₁ (t : Fin 6) : Wire (K × K) (K × K × K) K (K × K) :=
  -- `last` puts the free label last, preserving order of the two contracted
  -- labels. `middle` puts the free label between them.
  let swap : Equiv.Perm (K × K × K) := (Equiv.refl _).prodCongr (.prodComm ..)
  let last : Equiv.Perm (K × K × K) := (Equiv.prodComm ..).trans (.prodAssoc ..)
  let middle := last.trans swap
  .attach (![last, middle, swap.trans last, .refl _, swap.trans middle, swap] t)

theorem wire23₁_oriented (t : Fin 6) :
    (wire23₁ (K := K) t).Oriented (mask false)
      (mask3 (wire23₁bits t).1 (wire23₁bits t).2.1 (wire23₁bits t).2.2)
      (mask false) true true := by
  refine Wire.attach_oriented _ _ _ _ ?_ _ _ (fun h => (h rfl).elim)
  fin_cases t <;> rfl

theorem cross23₁_eq [Fintype K] [AddCommMonoid E] (h : K × K → K × K × K → E) :
    cross23₁ h = ∑ t, (wire23₁ t).run h := by
  rw [Fin.sum_univ_six]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
