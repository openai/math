module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.Bracket

/-!
# From the lab to inner units

Interface for zoom conversion, including work (so bulk loads are dual,
contravariant density components). Around a point of the lab where
the fields are independent of phase, convert both the Einstein density
and a density-divergence operator exactly. This local statement suffices
in larger domains than the cabin, as needed in neck matching and in the
propagation of packets.

* `transfer hs`, for `hs : Seating m Q`: coordinate algebra and
  compact-to-inner Einstein identities, notably `.div_eq`.
* `cabin_ops hs hm`, also assuming `hm : 2*m < 1`: transfer of whole
  fields and compatibility.
* `burden_ops hm₀ hm` (`hm₀ : 0 < m`): work, and
  regularity algebra at this scale.

Uses `[BridgeTheory]`. Does not assume prices. For the full work theory,
including the controls, see `CollarTheory`.

ADS qscreen.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open ZoomCalc Wave Wave.Lab Ext Filter
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

structure PathB (m : K) (f : K → Burden) : Prop where
  bulk (θ x) (hx : x ∈ fieldShell m) : Arc (fun z => (f z).1 θ x)
  screen : PathK (fun z => (f z).2)

/-- Seating the inner body. -/
structure Seating (m : K) (Q : KMat 3 3) : Prop where
  pos : 0 < m
  axes : Qᵀ * Q = 1 ∧ Q.det = 1

/-- Locally neutral germ. Such germs can be treated as ordinary
spacetime fields near any point of neutrality. -/
structure Calm (ν : Phase) (x : KV 4) (h : LabTen) : Prop where
  hol : HolAt (h 0) x
  symm : ∀ᶠ y in nhdsZ x, (h 0 y).IsSymm
  neutral (θ) : stamp ν h θ =ᶠ[nhdsZ x] h 0

/-! ## Local transfer -/

structure Transfer (m : K) (Q : KMat 3 3) : Prop where
  cabin_det : (cabinMat Q).det = 1/8
  cabin_inv : (cabinMat Q)⁻¹ =
    Matrix.of (Fin.cons AxK.dt fun i => ktx 0 ((2 : K) • Qᵀ i))
  cabin_price : Price 0 (cabinMat Q) ∧ Price 0 (cabinMat Q)⁻¹
  axes_price : Price 0 Q
  lab_cabin (x) : toLab m Q (toCabin m Q x) = x
  cabin_lab (y) : toCabin m Q (toLab m Q y) = y
  toLab_eq (y) : toLab m Q y = ktx (m * y 0) ((m/2) • (Q *ᵥ ksp y))
  toCabin_eq (x) : toCabin m Q x = ktx (x 0 / m) ((2/m) • (Qᵀ *ᵥ ksp x))
  lab_srad (y) : AxK.srad (toLab m Q y) = m / 2 * AxK.srad y
  cabin_srad (x) : AxK.srad (toCabin m Q x) = 2 / m * AxK.srad x
  lab_mem (y) : toLab m Q y ∈ cabinShell m ↔ y ∈ cabin
  cabin_mem (x) : toCabin m Q x ∈ cabin ↔ x ∈ cabinShell m
  det_inner (g y) : (inner m Q g y).det =
    (kZ (toLab m Q y) ^ 8)⁻¹ * (g 0 (toLab m Q y)).det / 64
  res_eq {ν y g} : Calm ν (toLab m Q y) g →
    kZ (toLab m Q y) ≠ 0 → (g 0 (toLab m Q y)).det ≠ 0 →
    innerF m Q (res ν g) y =
      EE.Spot.density (-3*m^2) (EE.Spot.vol (inner m Q g)) (inner m Q g) y
  linRes_eq {ν y g h} : Calm ν (toLab m Q y) g → Calm ν (toLab m Q y) h →
    kZ (toLab m Q y) ≠ 0 → (g 0 (toLab m Q y)).det ≠ 0 →
    innerF m Q (linRes ν g h) y =
      EE.Spot.linDensity (-3*m^2) (EE.Spot.vol (inner m Q g)) (inner m Q g) (inner m Q h) y
  div_eq {ν y g h} : Calm ν (toLab m Q y) g → Calm ν (toLab m Q y) h →
    kZ (toLab m Q y) ≠ 0 → (g 0 (toLab m Q y)).det ≠ 0 →
    ∀ θ, EE.Spot.divDen (inner m Q g) (innerF m Q h) y =
      (m^3/8 * kZ (toLab m Q y)) • ((cabinMat Q)⁻¹ *ᵥ divB ν g h θ (toLab m Q y))

/-! ## Full cabin -/

structure CabinOps (m : K) (Q : KMat 3 3) : Prop where
  dome {g a} : NeatB m (g,a) →
    Neat (K.pi/m) (Kin.dome m Q g a) ∧ EvenPair (Kin.dome m Q g a)
  inward {F} : NeatB m F →
    Neat (K.pi/m) (innerB m Q F) ∧ EvenPair (innerB m Q F)
  outward {F : Pair} {r} : Neat (K.pi/m) F → EvenPair F →
    ShortF r F.1 → r < 4 → NeatB m (outerB m Q F)
  inner_outer (F) : Same (innerB m Q (outerB m Q F)) F
  outer_short {F : Pair} {r} : ShortF r F.1 →
    ∀ x ∈ fieldShell m, r*m/2 ≤ AxK.srad x → ∀ θ, (outerB m Q F).1 θ x = 0
  inner_congr {F G} : SameB m F G → Same (innerB m Q F) (innerB m Q G)
  outer_congr {F G} : Same F G → SameB m (outerB m Q F) (outerB m Q G)
  dome_congr {g a h b} : SameB m (g,a) (h,b) →
    Same (Kin.dome m Q g a) (Kin.dome m Q h b)
  aligned {F : Pair} {r g a} : NeatB m (g,a) →
    (∀ x ∈ cabinShell m, (g 0 x).det ≠ 0) →
    Neat (K.pi/m) F → EvenPair F → ShortF r F.1 → r < 4 →
    Compat (Kin.dome m Q g a) F → ∀ ν, Aligned ν m Q g a (outerB m Q F)
  aligned_zero {g a} : NeatB m (g,a) → ∀ ν, Aligned ν m Q g a 0
  aligned_add {g a ν F G} : NeatB m (g,a) → NeatB m F → NeatB m G →
    Aligned ν m Q g a F → Aligned ν m Q g a G → Aligned ν m Q g a (F+G)
  aligned_sub {g a ν F G} : NeatB m (g,a) → NeatB m F → NeatB m G →
    Aligned ν m Q g a F → Aligned ν m Q g a G → Aligned ν m Q g a (F-G)
  aligned_smul {g a ν F} : NeatB m (g,a) → NeatB m F →
    Aligned ν m Q g a F → ∀ k : K, Aligned ν m Q g a (k • F)
  aligned_congr {ν g a F G} : NeatB m (g,a) → NeatB m F → NeatB m G →
    Aligned ν m Q g a F → SameB m F G → Aligned ν m Q g a G
  weigh_outer {F : Pair} {r h b} : Neat (K.pi/m) F → EvenPair F → ShortF r F.1 → r < 4 →
    NeatB m (h,b) →
      weigh m (outerB m Q F) (h,b) = 2*m^2 * work (K.pi/m) F (Kin.dome m Q h b)

/-! ## Algebra -/

structure BurdenOps (m : K) : Prop where
  neat_zero : NeatB m 0
  neat_add {F G} : NeatB m F → NeatB m G → NeatB m (F + G)
  neat_neg {F} : NeatB m F → NeatB m (-F)
  neat_sub {F G} : NeatB m F → NeatB m G → NeatB m (F - G)
  neat_smul {F} : NeatB m F → ∀ a : K, NeatB m (a • F)
  weigh_congr {F F' G G'} : SameB m F F' → SameB m G G' → weigh m F G = weigh m F' G'
  weigh_comm (F G) : weigh m F G = weigh m G F
  weigh_zero (F) : weigh m 0 F = 0
  weigh_add (F G H) : weigh m (F+G) H = weigh m F H + weigh m G H
  weigh_sub (F G H) : weigh m (F-G) H = weigh m F H - weigh m G H
  weigh_neg (F G) : weigh m (-F) G = -weigh m F G
  weigh_smul (F G) (a : K) : weigh m (a • F) G = a * weigh m F G
  weigh_translate {F F' G G'} (φ : Phase) : NeatB m F → NeatB m G →
    (∀ θ x, x ∈ fieldShell m → F'.1 θ x = F.1 (θ+φ) x) → F'.2 = F.2 →
    (∀ θ x, x ∈ fieldShell m → G'.1 θ x = G.1 (θ+φ) x) → G'.2 = G.2 →
      weigh m F' G' = weigh m F G
  arc_weigh {f g} : PathB m f → PathB m g →
    (∀ z ∈ delta, NeatB m (f z)) → (∀ z ∈ delta, NeatB m (g z)) →
      Arc (fun z => weigh m (f z) (g z))

/-! ## Interface -/

class BridgeTheory : Prop where
  calm {R r : K} {g : LabTen} :
    0 ≤ R → R < r →
    SmoothZ (Function.uncurry g) (Set.univ ×ˢ shell R r) →
    (∀ θ x, x ∈ shell R r → g θ x = g 0 x) →
    (∀ x ∈ shell R r, (g 0 x).IsSymm) →
    ∀ ν x, x ∈ shell R r → Calm ν x g
  neutral_res {ν x g} : Calm ν x g → kZ x ≠ 0 → (g 0 x).det ≠ 0 →
    ∀ θ, res ν g θ x = res ν g 0 x
  neutral_linRes {ν x g h} : Calm ν x g → Calm ν x h → kZ x ≠ 0 → (g 0 x).det ≠ 0 →
    ∀ θ, linRes ν g h θ x = linRes ν g h 0 x
  transfer {m Q} : Seating m Q → Transfer m Q
  cabin_ops {m Q} : Seating m Q → 2*m < 1 → CabinOps m Q
  burden_ops {m : K} : 0 < m → 2*m < 1 → BurdenOps m

export BridgeTheory (calm neutral_res neutral_linRes transfer cabin_ops burden_ops)

/-! ## Agreement on the working shell -/

namespace SameB

variable {m : K} {F F' G G' : Burden}

theorem refl (m : K) (F) : SameB m F F :=
  ⟨fun _ _ _ => rfl, rfl⟩

theorem symm (hf : SameB m F G) : SameB m G F :=
  ⟨fun _ _ hx => (hf.1 _ _ hx).symm, hf.2.symm⟩

theorem trans (hf : SameB m F F') (hg : SameB m F' G) : SameB m F G :=
  ⟨fun _ _ hx => (hf.1 _ _ hx).trans (hg.1 _ _ hx), hf.2.trans hg.2⟩

theorem add (hf : SameB m F F') (hg : SameB m G G') : SameB m (F+G) (F'+G') :=
  ⟨fun _ _ hx => congrArg₂ (·+·) (hf.1 _ _ hx) (hg.1 _ _ hx), congrArg₂ (·+·) hf.2 hg.2⟩

theorem neg (hf : SameB m F G) : SameB m (-F) (-G) :=
  ⟨fun _ _ hx => congrArg (-·) (hf.1 _ _ hx), congrArg (-·) hf.2⟩

theorem sub (hf : SameB m F F') (hg : SameB m G G') : SameB m (F-G) (F'-G') :=
  ⟨fun _ _ hx => congrArg₂ (·-·) (hf.1 _ _ hx) (hg.1 _ _ hx), congrArg₂ (·-·) hf.2 hg.2⟩

theorem smul (hf : SameB m F G) (a : K) : SameB m (a • F) (a • G) :=
  ⟨fun _ _ hx => congrArg (a • ·) (hf.1 _ _ hx), congrArg (a • ·) hf.2⟩

end SameB

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin
