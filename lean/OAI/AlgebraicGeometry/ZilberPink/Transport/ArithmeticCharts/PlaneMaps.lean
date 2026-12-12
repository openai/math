module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.ArithmeticCharts.ScalarExtension

/-!
Trace gives plane, ports and maps.

This uses the chart conditions for transport.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps.Trace

variable {O : VariationTuple} {E : IntermediateField ℚ ℂ} {Φ : Set Move} {d : ℕ}
variable {s : ArityBounds O E Φ d} (l : Trace s)

section
open Polynomial
variable (σ : E →+* ℂ) (z : ℂ)

private theorem deg {U : Set E} {n : ℕ} {q} (h : ExpressionDepth (fabric U (Option Unit)) n q) :
    (Plane.atP (C.comp σ) (C z) X q).natDegree ≤ 2^n := by
  induction n generalizing q with
  | zero =>
    change q ∈ fabric _ _ at h
    rcases h with ⟨_,_,rfl⟩|⟨(_|_),rfl⟩ <;> simp [Plane.atP,Plane.xy,splice]
  | succ n ih =>
    rcases h with ⟨x,y,w,a,b,c,rfl⟩
    rw [map_add,map_mul,pow_succ,mul_two]
    exact (natDegree_add_le ..).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add (ih a) (ih b)))
      ((ih c).trans (Nat.le_add_right ..)))

private theorem hole {U : Set E} {P : Plane E} {n : ℕ}
    (h : ExpressionDepth (fabric U _) n P.poly) (e : P.value σ z 1 ≠ 0) :
    (holes P σ z).Finite ∧ (holes P σ z).ncard ≤ 2^n := by
  let q := P.value (C.comp σ) (C z) X
  have test w : aeval w q = P.value σ z w := by
    change (aeval w).toRingHom (P.value _ _ _) = _
    rw [Plane.map_value,
      show (aeval w).toRingHom.comp (C.comp σ) = σ by ext; simp]
    simp

  have ne : q ≠ 0 := by
    intro f
    apply e
    rw [←test,f,map_zero]
  rw [show holes P σ z = q.rootSet ℂ by
    ext w
    rw [mem_rootSet_of_ne ne,test]
    rfl]
  exact ⟨rootSet_finite .., (ncard_rootSet_le ..).trans (deg _ _ h)⟩

end

open MvPolynomial

variable {R : Type} [CommRing R]

def top : Plane E where
  poly := l.roof C (X (some ())) (X none) (X none)
  ne := by
    intro e
    apply l.roof_rear
    rw [← l.at_roof (some ()) none none (.id E) (fun _ => 0),e,map_zero]

theorem val_top (σ : E →+* R) (z w) :
    l.top.value σ z w = l.roof σ z w w :=
  l.at_roof (some ()) none none σ (Plane.xy z w)

def base : Plane E where
  poly := l.top.poly * (if l.cusp then X none else 1)
  ne := mul_ne_zero l.top.ne (by split; exact X_ne_zero _; exact one_ne_zero)

abbrev inlet : Port l.base where
  A := l.top
  endpt := false
  cusp := l.cusp
  cusp_eq _ := rfl
  factor := rfl
  ne := by rw [val_top]; exact l.roof_rear

theorem val_base (σ : E →+* R) (z w) :
    l.base.value σ z w = l.roof σ z w w * (if l.cusp then w else 1) := by
  rw [←val_top]; exact l.inlet.factor_value ..

abbrev outlet : Port l.base where
  A := l.base
  endpt := true
  cusp := false
  cusp_eq := by simp
  factor := by simp
  ne := by
    change l.base.value _ _ 1 ≠ 0
    rw [val_base,ite_self,mul_one]
    exact l.roof_fore

theorem cost_top : ExpressionDepth (fabric (pegs O E d) _) (reach d) l.top.poly :=
  primed.fabric.up (l.cost_roof ..) (Nat.sub_le ..)

theorem cost_base : ExpressionDepth (fabric (pegs O E d) _) (reach d) l.base.poly := by
  refine primed.fabric.mul (l.cost_roof ..) ?_
  apply primed.fabric.peg
  split
  · exact .inr ⟨_,rfl⟩
  · exact primed.fabric.one

theorem anchor : LocalStep.Anchor l.base := by
  intro σ z
  rw [val_base,ite_self,mul_one]
  exact l.roof_anchor σ z

abbrev here (P : Plane E) := l.loc P.k P.s P.w P.w

theorem ok {P : Plane E} (hu : IsUnit (l.roof P.k P.s P.w P.w))
    (j) : IsUnit (l.test P.k (l.here P) j) := by
  have : IsUnit (∏ j, l.test P.k (l.here P) j) := isUnit_of_mul_isUnit_left hu
  exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) this

def upMap (j) : (O.B j).A →+* l.top.A :=
  (O.B j).lift (l.top.k.comp (s.inc j)) (l.here l.top j)
    (isUnit_of_mul_isUnit_left
      (l.ok (P := l.top) (by rw [←val_top]; exact l.top.value_self) j))

abbrev weft : PlaneChart O E where
  P := l.base
  rear := l.inlet
  fore := l.outlet
  map j := (O.B j).open.lift (l.base.k.comp (s.inc j)) (l.here l.base j) (by
    have hu := l.base.value_self
    rw [val_base] at hu
    have h := l.ok (P := l.base) (isUnit_of_mul_isUnit_left hu) j
    unfold test at h
    change IsUnit (eval₂Hom _ _ ((O.B j).poly * X none))
    rw [map_mul,eval₂Hom_X']
    by_cases c : l.cusp
    · rw [ite_eq_left c] at hu
      exact (isUnit_of_mul_isUnit_left h).mul
        (by unfold here; rw [last_coord _ _ _ _ _ c]; exact isUnit_of_mul_isUnit_right hu)
    · rw [ite_eq_right c] at h
      exact h)

variable (j : O.J)

theorem map_X (i) : l.weft.map j ((O.B j).open.X i) = l.here l.weft.P j i := by
  dsimp only [weft]
  rw [Plain.lift_X]

theorem map_k (a : (O.t j).E) :
    l.weft.map j (algebraMap _ _ a) = l.weft.P.k (s.inc j a) := by
  dsimp only [weft]
  rw [Plain.lift_base,RingHom.comp_apply]

theorem up_X (i) : l.upMap j ((O.B j).X i) = l.here l.top j i := by simp only [upMap,Plain.lift_X]

theorem up_k (a : (O.t j).E) :
    l.upMap j (algebraMap _ _ a) = l.top.k (s.inc j a) := by simp only [upMap,Plain.lift_base,RingHom.comp_apply]

theorem match_up (t) :
    l.inlet.i (l.upMap j t) = l.weft.map j ((O.B j).loc.ψ t) := by
  refine DFunLike.congr_fun (show l.inlet.i.comp (l.upMap j) =
    (l.weft.map j).comp (O.B j).loc.ψ from (O.B j).ext_ring ?_ ?_) t
  · intro k
    rw [RingHom.comp_apply,RingHom.comp_apply,up_k,
      show (O.B j).loc.ψ (algebraMap _ _ k) = algebraMap _ _ k from (O.B j).loc.comm k,
      map_k]
    exact l.inlet.i_k _
  · intro k
    rw [RingHom.comp_apply,RingHom.comp_apply,up_X,(O.B j).loc_X,map_X]
    change l.inlet.i (l.loc l.inlet.A.k l.inlet.A.s l.inlet.A.w l.inlet.A.w j k) = _
    rw [map_loc,Port.i_s,Port.i_w,show l.inlet.i.comp l.inlet.A.k = l.base.k
      from RingHom.ext l.inlet.i_k]

theorem here_at {P : Plane E} {φ z w x} (a : At φ z w (P := P) x) (i) :
    x (l.here P j i) = l.loc (field φ) z w w j i := by
  rw [here,map_loc,a.s_value,a.w_value,
    show x.comp P.k = field φ from RingHom.ext a.field]

variable {L : TensorBand} {p : Adapter.Pool} {r : ℝ}

theorem licensed [FiniteDimensional ℚ E] (f : FieldBounds O E Φ d L p r) :
    CostBounded L p (limitHoles d) l.weft where
  rear := rfl
  fore := rfl
  rear_paid := f.pay _ l.cost_top
  fore_paid := f.pay _ l.cost_base
  anchor := l.anchor
  size σ z := by
    obtain ⟨h,b⟩ := hole σ z l.cost_base (l.anchor σ z)
    refine ⟨h,?_,b⟩
    have sub : {20,21} ⊆ holes l.base σ z := by
      intro w hw
      change l.base.value σ z w = 0
      rw [val_base,roof]
      rcases hw with e|e
      · have : w = 20 := e; simp [this]
      · have : w = 21 := e; simp [this]
    have := Set.ncard_le_ncard sub h
    rw [Set.ncard_pair (by norm_num)] at this
    exact this

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps.Trace
