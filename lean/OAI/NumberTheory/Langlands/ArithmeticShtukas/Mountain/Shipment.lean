module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.CargoLot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Motion
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Cargo.Scan
import OAI.NumberTheory.Langlands.UltraCut
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Shipment of cargo lots
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open CategoryTheory DG LatticeModifications.Sweep Filter Topology

variable {M V : Type} [SeminormedAddCommGroup V] [NormedSpace ℂ V]

def Pliant {C D : DGCat.{0}} (W : Set V) (e : C ⟶ D) (x : V → C.Obj → ℂ) : Prop :=
  ∀ ⦃w⦄, w ∈ W → ∀ ⦃a b⦄, (e.obj a ≅ e.obj b) → x w a = x w b

section Step

variable {X X' Y Y' Z : Dial}
  {u : Parcel M X Y} {u' : Parcel M X' Y'} {t : Terms M V} {c : ℝ}
  {x : V → X'.C.Obj → ℂ} {y : V → Y'.C.Obj → ℂ}
  {fx : X.C ⟶ X'.C} {fy : Y.C ⟶ Y'.C} {e : X'.C ⟶ Z.C}

lemma CargoLot.step
    (h : CargoLot u' t c x y)
    (pli : Pliant t.ok e x)
    (dx : X.Shows X' fx 1) (dy : Y.Shows Y' fy 1)
    (leg : ∀ τ ∈ t.domain, (u τ).Step (u' τ) fx fy e) :
    CargoLot u t c (fun w => x w ∘ fx.obj) (fun w => y w ∘ fy.obj) where
  left := h.left.pull (Cargo.displays (dx _))
  right := h.right.pull (Cargo.displays (dy _))
  cargo := h.cargo.step
    (fun _ hw _ _ i => congrArg Complex.re (pli hw i))
    (fun _ hw _ _ i => (h.right.real hw).iso i) leg

end Step

variable {I : Type} {U : UFrame I}

section

variable {A : I → DGCat.{0}} [∀ i, Stable (A i)]

/-- A complex wage family on a bulk category consists of charges
and is recognized by the given annual ones. -/
structure Recounts (K : BUP U A) (W : Set V) (x : V → K.cat.Obj → ℂ)
    (p : ∀ i, V → (A i).Obj → ℂ) : Prop where
  charge {w} : w ∈ W → IsCharge (C := K.cat.triCat) (x w)
  wage {w} : w ∈ W → ∀ z : K.pre.Obj, Tendsto (fun i => p i w (z.val i)) U.f (𝓝 (x w (K.ob z)))

namespace Recounts

variable {K : BUP U A} {W : Set V} {x : V → K.cat.Obj → ℂ}
  {p : ∀ i, V → (A i).Obj → ℂ} (h : Recounts K W x p)

include h

omit [SeminormedAddCommGroup V] [NormedSpace ℂ V] in
lemma wage' {w} (hw : w ∈ W) {v} {z} (rep : K.ob z ≅ v) :
    Tendsto (fun i => p i w (z.val i)) U.f (𝓝 (x w v)) :=
  (h.charge hw).iso rep ▸ h.wage hw z

variable [BUP.Law] [U.CI]

lemma stipend {P : ∀ i, Price (A i).triCat} {c}
    (m : K.MatchesNow P) (r : ∀ᶠ i in U.f, Stipend (P i) W c (p i)) :
    Stipend (K.nowPrice P m.priced) W c x where
  charge := h.charge
  bound {w} hw v := by
    obtain ⟨z, ⟨e⟩⟩ := m.valid.exists_rep v
    rw [← Price.mass_iso _ e]
    exact le_of_tendsto_of_tendsto (h.wage' hw e).norm
      (tendsto_const_nhds.mul (m.mass_limit (m.aligned_now z)))
      (r.mono fun i s => s.bound hw _)
  plus hu hw both v := by
    obtain ⟨z, ⟨e⟩⟩ := m.valid.exists_rep v
    exact tendsto_nhds_unique
      ((h.wage' both e).congr' (r.mono fun i s => s.plus hu hw both _))
      ((h.wage' hu e).add (h.wage' hw e))
  scalar c hw both v := by
    obtain ⟨z, ⟨e⟩⟩ := m.valid.exists_rep v
    exact tendsto_nhds_unique
      ((h.wage' both e).congr' (r.mono fun i s => s.scalar c hw both _))
      (tendsto_const_nhds.mul (h.wage' hw e))

end Recounts

end

namespace CargoLot

variable {xs ys : I → Dial}
    {K : BUP U (fun i => (xs i).C)} {L : BUP U (fun i => (ys i).C)}
    {C : DGCat.{0}} {e : K.cat ⟶ C}
    {v : ∀ i, Parcel M (xs i) (ys i)} {t : Terms M V} {c : ℝ}
    {x : V → K.cat.Obj → ℂ} {y : V → L.cat.Obj → ℂ}
    {p : ∀ i, V → (xs i).C.Obj → ℂ} {q : ∀ i, V → (ys i).C.Obj → ℂ}
    {X Y : Dial} {fx : X.C ⟶ K.cat} {fy : Y.C ⟶ L.cat} {u : Parcel M X Y}
    [BUP.Law] [U.CI]

lemma returns {m : Meter}
    (row : ∀ᶠ i in U.f, CargoLot (v i) t c (p i) (q i))
    (sun : ∀ᶠ i in U.f, Solar (v i) t.grid t.domain m)
    (rx : Recounts K t.ok x p) (ry : Recounts L t.ok y q)
    (pli : Pliant t.ok e x)
    (dx : Gift.ScanDial X xs K fx)
    (dy : Gift.ScanDial Y ys L fy)
    (r : Returns t.domain v K L e u fx fy) :
    CargoLot u t c (fun w => x w ∘ fx.obj) (fun w => y w ∘ fy.obj) := by
  have sx := rx.stipend (dx.fare UpperHalfPlane.I) (row.mono fun i c => c.left)
  have sy := ry.stipend (dy.fare UpperHalfPlane.I) (row.mono fun i c => c.right)
  refine ⟨sx.pull (Cargo.displays (dx.shows _)), sy.pull (Cargo.displays (dy.shows _)), ?_⟩
  have stock : Cargo.Stocked U v t (fun _ => t.domain)
      (fun i w a => (p i w a).re) (fun i w a => (q i w a).re) := by
    refine ⟨row.mono (fun i c => c.cargo), fun {_} h => .of_forall fun _ => h, ?_,
      sun.mono (fun i s => s.ready), ?_⟩
    · intro τ ht
      exact ⟨_, sun.mono fun i s => ⟨m, s.exponent, le_rfl, s.power ht⟩⟩
    · intro w hw _
      refine ⟨max 1 (c * ‖w‖), by positivity, row.mono fun i c => ⟨c.left.real hw, fun a => ?_⟩⟩
      exact (c.left.bound_real hw a).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (Price.mass_nonneg ..))
  have pay : Cargo.Stipple K L e v t (fun w a => (x w a).re) (fun w a => (y w a).re) :=
    ⟨fun hw _ _ i => congrArg Complex.re (pli hw i),
      fun hw _ _ i => (sy.real hw).iso i,
      _, _, _, stock, fun w hw =>
        ⟨⟨row.mono (fun _ c _ _ i => (c.left.real hw).iso i),
          fun z => (Complex.continuous_re.tendsto _).comp (rx.wage hw z)⟩,
         ⟨row.mono (fun _ c _ _ i => (c.right.real hw).iso i),
          fun z => (Complex.continuous_re.tendsto _).comp (ry.wage hw z)⟩⟩⟩
  exact pay.returns r

end CargoLot

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
