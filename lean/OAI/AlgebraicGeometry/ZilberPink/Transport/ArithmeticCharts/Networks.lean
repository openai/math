module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.ArithmeticCharts.PlaneMaps

/-!
Instantiate traces; construct networks from scene and fort.

This uses the chart conditions for transport.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps

variable {O : VariationTuple} {E : IntermediateField ℚ ℂ} {Φ : Set Move} {d : ℕ}
variable {s : ArityBounds O E Φ d} (l : Trace s)

namespace ArityBounds
variable (s)

section

variable {x y : O.Mark} (a : O.Cheap x d) (b : O.Cheap y d)

/-- Trace for a shuttle. -/
def swift (a : O.Cheap x d) (b : O.Cheap y d) : Trace s where
  cusp := false
  u := addr x
  t _ _ := 0
  v := addr y
  key_u := addr_inv a
  key_t _ _ := .inl (.inl (.inl rfl))
  key_v := addr_inv b
  last := by simp
  rear j := by
    have h := ((O.B j).good_open _).mp ((O.B j).open.good_coord ((O.U j).loc (x j)))
    exact ⟨h.1,fun _ => h.2⟩
  fore j := (O.B j).open.good_coord _

private theorem loc_swift {φ} (m : valid Φ φ) (z w : ℂ) (j i) :
    (s.swift a b).loc (field φ) z w w j i =
      addr x j i + w * (addr y j i - addr x j i) := by
  rw [Trace.loc,ite_eq_right (by simp [swift])]
  change (1-w)*(φ (addr x j i) + z * φ 0) + w * φ (addr y j i) = _
  rw [s.addr_fixed m a,s.addr_fixed m b,map_zero]
  ring

theorem shuttle (e : O.Step x y) : DiscCover Φ (s.swift a b).weft x y where
  rear := rfl
  route m u j := by
    constructor
    · intro k
      rw [Trace.map_k,u.field]
      exact s.still m j k
    · intro i
      rw [Trace.map_X,Trace.here_at _ _ u,s.loc_swift a b m]

  disk {φ} m z w hw := by
    change (s.swift a b).base.value _ _ _ ≠ 0
    rw [Trace.val_base,ite_eq_right (by simp [swift]),mul_one,Trace.roof_test _ m]
    refine ⟨fun j => ?_, ?_, ?_⟩
    · obtain ⟨f,-,-,-,t⟩ := e j
      have eq : (s.swift a b).loc (field φ) z w w j = (O.B j).z (f w) := by
        rw [t w (by rwa [Metric.mem_ball,dist_zero_right])]
        exact funext fun i => s.loc_swift a b m z w j i
      rw [eq]
      have h := ((O.B j).good_open _).mp ((O.B j).open.good_coord ((O.U j).loc (f w)))
      exact ⟨h.1,fun _ => h.2⟩
    · rintro rfl; norm_num at hw
    · rintro rfl; norm_num at hw

end

/-- Trace for a bridge. -/
def fly : Trace s where
  cusp := true
  u := bAt O
  t := slopeAt O
  v := cpAt O
  key_u := b_inv O
  key_t := slope_inv O
  key_v := cp_inv O
  last j _ := ⟨rfl, by unfold cpAt; rw [s.center]; simp⟩
  rear j :=
    ⟨((O.B j).good_face _).mp ((O.B j).face.good_coord (O.a j).base),by simp⟩
  fore j := by rw [←coord]; exact (O.B j).open.good_coord _

private theorem loc_fly {φ} (m : valid Φ φ) (z h w : ℂ) (j) :
    s.fly.loc (field φ) z h w j = splice (sweep O φ z h j) w := by
  funext i
  cases i with
  | none => exact s.fly.last_coord _ _ _ _ rfl _
  | some i =>
    rw [Trace.loc,ite_eq_right (by simp)]
    exact congrArg (fun x =>
      (1-h) * ((field φ) (s.fly.a j (some i)) + z * (field φ) (s.fly.b j (some i))) + h * x)
      (s.still m j ((O.G j).center (some i)))

end ArityBounds

variable [FiniteDimensional ℚ E]
  {L : TensorBand} {p : Adapter.Pool} {r : ℝ}

open MvPolynomial

private theorem safe_zero (f : FieldBounds O E Φ d L p r) {φ} (m : φ ∈ Φ)
    {z h w : ℂ} (hz : ‖z‖ ≤ r) (hh : ‖h‖ ≤ r) (hw : ‖w‖ ≤ r) :
    l.roof (field φ) z h w ≠ 0 := by
  let x : Option Bool → ℂ
    | none => w
    | some false => h
    | some true => z
  change l.roof _ (x (some true)) (x (some false)) (x none) ≠ 0
  rw [←l.at_roof (some true) (some false) none (field φ) x]
  refine f.ledge m _ (primed.fabric.up (l.cost_roof ..) (Nat.sub_le ..))
    (fun _ => 0) (fun _ => primed.zero) ?_ _ ?_
  · change eval₂Hom (.id _) _ _ ≠ 0
    rw [l.at_roof]
    exact l.roof_rear
  · intro i
    rw [map_zero,sub_zero]
    exact match i with
      | none => hw
      | some false => hh
      | some true => hz

private theorem safe_one (f : FieldBounds O E Φ d L p r) {φ} (m : φ ∈ Φ)
    {z w : ℂ} (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) :
    l.base.value (field φ) z (1+w) ≠ 0 := by
  refine f.ledge m _ l.cost_base (Plane.xy 0 1) ?_ l.outlet.ne (Plane.xy z (1+w)) ?_
  · rintro (_|_)
    · exact primed.one
    · exact primed.zero
  · rintro (_|_)
    · simpa [Plane.xy,splice] using hw
    · simpa [Plane.xy,splice] using hz

variable (s) {rs rw : ℝ}

theorem ArityBounds.bridge (f : FieldBounds O E Φ d L p r) (hs : rs ≤ r) (hr : rw ≤ r) :
    Bridge Φ s.fly.weft rs rw where
  rear := rfl
  room m _ _ _ hz hh hw j := by
    rw [←s.loc_fly (.inr m)]
    have good := safe_zero s.fly f m (hz.trans hs) (hh.trans hr) (hw.trans hr)
    rw [Trace.roof_test _ (.inr m)] at good
    exact (good.1 j).1
  inside m _ _ hz hw := by
    refine ⟨?_, safe_one s.fly f m (hz.trans hs) (hw.trans hr)⟩
    change s.fly.top.value _ _ _ ≠ 0
    rw [Trace.val_top]
    exact safe_zero s.fly f m (hz.trans hs) (hw.trans hr) (hw.trans hr)

  roof j := by
    refine ⟨s.fly.upMap j,?_, s.fly.match_up j, ?_⟩
    · rw [Trace.up_X]
      exact s.fly.last_coord _ _ _ _ rfl j
    · intro φ m z w t a
      constructor
      · intro k
        rw [Trace.up_k,a.field]
        exact s.still m j k
      · intro i
        rw [Trace.up_X,Trace.here_at _ _ a,s.loc_fly m]
        rfl

include s in
theorem ArityBounds.networks (f : FieldBounds O E Φ d L p r) (hs : rs ≤ r) (hr : rw ≤ r) :
    Networks O E L p Φ d (limitHoles d) rs rw where
  fixed m _ := s.along (.inr m)
  bridge := ⟨_,s.fly.licensed f,s.bridge f hs hr⟩
  shuttle a b e := ⟨_,(s.swift a b).licensed f,s.shuttle a b e⟩

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps
