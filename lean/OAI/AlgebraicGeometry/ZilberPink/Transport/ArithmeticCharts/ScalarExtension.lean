module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.ArithmeticCharts.FieldData

/-!
Unified route for shuttles and bridges through scalar-extension-friendly
coordinate formulas.

The `roof` polynomial will eventually be used on the (s,w) plane of
the proposed PlaneChart, with h=w. It is also useful to decouple the line
parameter h from w on a cusp route; see bridge room condition.

This uses the chart conditions for transport.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps

variable {O : VariationTuple} {E : IntermediateField ℚ ℂ} {Φ : Set Move} {d : ℕ}

structure Trace (s : ArityBounds O E Φ d) where
  cusp : Bool
  u : Zones O ℂ
  t : Zones O ℂ
  v : Zones O ℂ
  key_u (j i) : u j i ∈ inventory O d
  key_t (j i) : t j i ∈ inventory O d
  key_v (j i) : v j i ∈ inventory O d
  last (j) : cusp → u j none = 0 ∧ v j none = 1
  rear (j) : u j ∈ (O.B j).good ∧ (cusp = false → u j none ≠ 0)
  fore (j) : v j ∈ (O.B j).open.good

namespace Trace
variable {s : ArityBounds O E Φ d} (l : Trace s)

def a : Zones O E := fun j i => ⟨_,s.home (l.key_u j i)⟩
def b : Zones O E := fun j i => ⟨_,s.home (l.key_t j i)⟩
def c : Zones O E := fun j i => ⟨_,s.home (l.key_v j i)⟩

section
variable {R S : Type} [CommRing R] [CommRing S]
  (σ : E →+* R) (z h w : R)

def loc : Zones O R := fun j i =>
  if l.cusp ∧ i.isNone then w
  else (1-h)*(σ (l.a j i) + z * σ (l.b j i)) + h * σ (l.c j i)

def test (x : Zones O R) (j) :=
  MvPolynomial.eval₂Hom (σ.comp (s.inc j)) (x j) (O.B j).poly *
    (if l.cusp then 1 else x j none)

def roof :=
  (∏ j, l.test σ (l.loc σ z h w) j) * ((w-20)*(w-21))

theorem last_coord (hc : l.cusp) (j) : l.loc σ z h w j none = w := by simp [loc,hc]

theorem loc_rear (j i) : l.loc σ 0 0 0 j i = σ (l.a j i) := by
  unfold loc
  split
  · rename_i hc
    obtain ⟨hc,hi⟩ := hc
    cases i
    · rw [show l.a j none = 0 from Subtype.ext (l.last j hc).1,map_zero]
    · simp at hi
  · simp

theorem loc_fore (j i) : l.loc σ z 1 1 j i = σ (l.c j i) := by
  unfold loc
  split
  · rename_i hc
    obtain ⟨hc,hi⟩ := hc
    cases i
    · rw [show l.c j none = 1 from Subtype.ext (l.last j hc).2,map_one]
    · simp at hi
  · simp

theorem map_loc (g : R →+* S) (j i) :
    g (l.loc σ z h w j i) = l.loc (g.comp σ) (g z) (g h) (g w) j i := by
  unfold loc; split
  · rfl
  · simp

theorem map_roof (g : R →+* S) :
    g (l.roof σ z h w) = l.roof (g.comp σ) (g z) (g h) (g w) := by
  unfold roof test
  rw [map_mul,map_mul,map_sub,map_sub,map_ofNat,map_ofNat,map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_mul,MvPolynomial.map_eval₂Hom,show (fun i => g (l.loc σ z h w j i)) = _
    from funext (l.map_loc σ z h w g j)]
  split <;> simp [map_loc,RingHom.comp_assoc]

end

theorem roof_test {φ} (m : valid Φ φ) (z h w : ℂ) :
    l.roof (field φ) z h w ≠ 0 ↔
    (∀ j, l.loc (field φ) z h w j ∈ (O.B j).good ∧
      (l.cusp = false → l.loc (field φ) z h w j none ≠ 0)) ∧
      w ≠ 20 ∧ w ≠ 21 := by
  unfold roof test
  simp_rw [mul_ne_zero_iff,sub_ne_zero,Finset.prod_ne_zero_iff,Finset.mem_univ,
    forall_true_left,s.inc_fixed m]
  refine and_congr (forall_congr' fun j => ?_) Iff.rfl
  refine (mul_ne_zero_iff.trans (and_congr Iff.rfl ?_))
  cases l.cusp <;> simp

theorem roof_rear : l.roof (.id E) 0 0 0 ≠ 0 := by
  rw [← map_ne_zero (field (.id ℂ)),map_roof,RingHom.comp_id,map_zero,l.roof_test (.inl rfl)]
  rw [show l.loc _ 0 0 0 = l.u from funext fun j => funext fun i => l.loc_rear _ j i]
  exact ⟨l.rear,by norm_num,by norm_num⟩

theorem roof_fore : l.roof (.id E) 0 1 1 ≠ 0 := by
  rw [← map_ne_zero (field (.id ℂ)),map_roof,RingHom.comp_id,map_zero,map_one,l.roof_test (.inl rfl)]
  rw [show l.loc _ 0 1 1 = l.v from funext fun j => funext fun i => l.loc_fore _ _ j i]
  refine ⟨fun j => ?_, by norm_num, by norm_num⟩
  have h := ((O.B j).good_open _).mp (l.fore j)
  exact ⟨h.1, fun _ => h.2⟩

theorem roof_anchor (σ : E →+* ℂ) (z) : l.roof σ z 1 1 ≠ 0 := by
  have h := (map_ne_zero σ).mpr l.roof_fore
  rw [map_roof,RingHom.comp_id,map_zero,map_one] at h
  unfold roof at *
  rw [show l.loc σ z 1 1 = l.loc σ 0 1 1 from funext fun j => funext fun i => by rw [loc_fore,loc_fore]]
  exact h

section

open MvPolynomial
variable {I : Type} (i k m : I)

theorem at_roof {R : Type} [CommRing R] (σ : E →+* R) (z : I → R) :
    eval₂Hom σ z (l.roof C (X i) (X k) (X m)) =
      l.roof σ (z i) (z k) (z m) := by
  rw [map_roof]
  rw [show (eval₂Hom σ z).comp C = σ by ext; simp]; simp

theorem cost_roof :
    ExpressionDepth (fabric (pegs O E d) I) (reach d - 1)
      (l.roof C (X i) (X k) (X m)) := by
  let P := fabric (pegs O E d) I
  have g : ContainsGenerators P := primed.fabric
  have kX {n} (j) : ExpressionDepth P n (X j) := g.peg (.inr ⟨_,rfl⟩)
  have q j i' : ExpressionDepth P 4 (l.loc C (X i) (X k) (X m) j i') := by
    unfold loc
    split
    · exact kX m

    · exact g.add
        (g.mul (g.sub (g.peg g.one) (kX k))
          (g.add (g.peg (.inl ⟨l.a j i',l.key_u _ _,rfl⟩))
            (g.mul (kX i) (g.peg (.inl ⟨l.b j i',l.key_t _ _,rfl⟩)))))
        (g.mul (kX k) (g.peg (.inl ⟨l.c j i',l.key_v _ _,rfl⟩)))
  let n := 4+d+(d+1)+1 + terms d
  have item j : ExpressionDepth P (n+1) (l.test C (l.loc C (X i) (X k) (X m)) j) := by
    apply g.mul
    · exact g.eval (by simpa using s.arity j) (s.degree j) _
        (fun e => .inl ⟨_,s.inc_coeff j e,rfl⟩) _ (q j)
    · split
      · exact g.peg g.one
      · exact g.up (q j none) (by unfold n; omega)
  change ExpressionDepth P (n+1+d+2+1) _
  apply g.mul
  · refine g.up (g.prod (fun j _ => item j)) ?_
    rw [Finset.card_univ]; have := s.factors; omega
  · exact g.mul
      (g.sub (kX m) (g.peg (.inl ⟨_,twenty,map_ofNat ..⟩)))
      (g.sub (kX m) (g.peg (.inl ⟨_,twentyOne,map_ofNat ..⟩)))

end

end Trace

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps
