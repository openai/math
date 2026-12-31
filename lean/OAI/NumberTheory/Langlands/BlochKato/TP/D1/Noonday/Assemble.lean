module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Noon
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Noonday.Laws
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Aglow
import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Noonday.Cake
import OAI.NumberTheory.Langlands.BlochKato.TP.Leg
import OAI.NumberTheory.Langlands.BlochKato.TP.Speed
import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Noonday.Cost

/-!
# Putting the diagrams together

Positive-cutoff Noon from ascent/return cap laws.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1.Noonday

open Local Studio Function
open scoped DC
open ENV

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

local notation:max "Γ" v:arg => DC.Hom.cycles v 0
local notation "time" x:arg => timer p (tack K x)

/-! ## The pp diagram -/

section

local notation:max "im" v:arg => LinearMap.range (Γ v)

variable {R : Type} [Ring R] {C : DC R}

private lemma switch {X Y : DC.End C} (h : Commute X Y) (v) :
    Γ X (Γ Y v) = Γ Y (Γ X v) :=
  congrArg (fun f => Γ f v) h.eq

/-- Bring a decomposition modulo X back to global sections. -/
private lemma return_trip {B P A D : DC R}
    (η : B ⟶d C) (f : P ⟶d B) (r : A ⟶d B) (F : D ⟶d C)
    (j : P ⟶d D) (X : DC.End C) (T : DC.End D)
    (sound : ∀ v z, Γ X z = Γ η v → ∃ u, Γ r u = v)
    (slot : ∀ v, Γ F (Γ j v) = Γ η (Γ f v))
    (interp : ∀ v, ∃ u w, Γ j u + Γ T w = v)
    (comm : ∀ v, Γ F (Γ T v) = Γ X (Γ F v))
    (v) (dec : ∃ w z, Γ η v = Γ X z + Γ F w) :
    ∃ w z, v = Γ f w + Γ r z := by
  obtain ⟨w, z, h⟩ := dec
  obtain ⟨u, t, rfl⟩ := interp w
  rw [map_add, slot, comm] at h
  have split : Γ X (z + Γ F t) = Γ η (v - Γ f u) := by
    rw [map_sub, h, map_add]
    abel
  obtain ⟨z, hz⟩ := sound _ _ split
  exact ⟨u, z, (sub_eq_iff_eq_add'.mp hz.symm)⟩

variable
    {a b c : ℝ} (φ : Light p →+* DC.End C) (Y : DC.End C)

local notation:max "X" => φ (leg p a c)
local notation:max "X₀" => φ (leg p a b)
local notation:max "S" => φ (leg p b c)

/-- The cap diagram, at one level.

* `f`: ignite PP on slots, `F` on cap.
* `r`: ascent from a; X on cap.
* `v`: input pushed to E and raised to c.
* `Y`: leg of the reverse route on caps.

First pay the plateau bound n, then the width bound k.
-/
private lemma bridge {B P A D L : DC R} (ab : a ≤ b) (bc : b ≤ c)
    (η : B ⟶d C) (f : P ⟶d B) (r : A ⟶d B) (F : D ⟶d C)
    (j : P ⟶d D) (T : DC.End D)
    (up : L ⟶d C) {k n : ℕ}
    (xy : ∀ t, Commute (φ t) Y)
    (sound : ∀ v z, Γ X z = Γ η v → ∃ u, Γ r u = v)
    (slot : ∀ v, Γ F (Γ j v) = Γ η (Γ f v))
    (interp : ∀ v, ∃ u w, Γ j u + Γ T w = v)
    (comm : ∀ v, Γ F (Γ T v) = Γ X (Γ F v))
    (pay : ∀ v, ∃ u w, p^k • v = Γ X u + Γ up w)
    (round : ∀ v, ∃ u, Γ F u = Γ Y (Γ up v))
    (v z) (hz : Γ η v = Γ S z)
    (plateau : p^n • z ∈ im X₀ ⊔ im Y) :
    ∃ w u, p^(k+n) • v = Γ f w + Γ r u := by
  apply return_trip η f r F j X T sound slot interp comm
  obtain ⟨_, ⟨v₁, rfl⟩, _, ⟨v₂, rfl⟩, split⟩ := Submodule.mem_sup.mp plateau
  have left : Γ S (Γ X₀ v₁) = Γ X v₁ := by
    have eq : S * X₀ = X := by
      rw [← map_mul, mul_comm, leg_mul_leg p ab bc]
    exact congrArg (fun f => Γ f v₁) eq
  obtain ⟨u, w, paid⟩ := pay (Γ S v₂)
  obtain ⟨w', hw⟩ := round w
  refine ⟨w', p^k • v₁ + Γ Y u, ?_⟩
  rw [map_nsmul, hz, pow_add, mul_smul, ← map_nsmul, ← split,
    map_add, left, switch (xy _), smul_add, ← map_nsmul, ← map_nsmul, paid,
    map_add, hw, map_add, switch (xy _), add_assoc]

end

/-! ## Residue from PP to the target -/

section

variable {E : Point} {D : Day K E} {m x y : ℕ}

/-- Target for PP push, on raw degree-zero cycles. -/
private def PP (D : Day K E) (m x y : ℕ) (a b c : ℝ)
    (J₀ J : Set (Paint K)) (e : Seam K)
    (d₀ d : Paint K) {r d' : Paint K} (pay : d' + r ≤ d) (k : ℕ) : Prop :=
  ∀ (sub : {seam x y e} ⊆ J)
    (j : ((D.bulb x b).F m).To J₀ d₀ J d)
    v, ∃ w z,
      D.p^k • Γ ((rise D m x b c J).diag d) (Γ j.map v) =
        Γ ((glow D m x y e c r sub).map pay) w + Γ ((rise D m x a c J).diag d) z

variable {a b c : ℝ} {d : Paint K} (f : Flint K)
local notation:max "A" t:arg => Warp.F (D.bulb x t) m
local notation:max "δ" t:arg => Pierce.δ (f.pierce x y (A t) d)
local notation:max "J" => f.cuts x y
local notation:max "e" => f.mark x y

private lemma rise_δ (v) :
    δ c ((((rise D m x b c J).diag _).H 0) v) =
    (D.climb x b c ∅ d 1).f m (δ b v) := by
  have h := (f.pierce x y (A b) d).op (f.pierce x y (A c) d)
    (rise D m x b c ∅) (add_zero _).le (add_zero _).le v
  unfold rise at h
  rw [Fabric.Op.cut_cut] at h
  exact h

private lemma lift_push {P : Paint K} (p : 0 ≤ P) (le : P ≤ e)
    (van : ((A b).slot ∅ (d + P)).Van 1)
    (v) :
    ∃ j : (A b).To (insert P ∅) (d + P) J (d + e), ∃ w,
      δ b ((j.map.H 0) (((A b).slot _ _).mkH 0 w)) = v := by
  have π : Pierce (A b) ∅ P (d + P) d := ⟨(A b).monic_empty p, rfl⟩
  obtain ⟨v, rfl⟩ := π.epi van v
  obtain ⟨w, rfl⟩ := DC.mkH_surjective _ _ v
  have inc : d + P ≤ d + e := add_le_add_right le _
  have j := (A b).insertTo ∅ p (p.trans le) inc (by simp)
  have u := Fabric.To.refl (A b) ∅ d
  refine ⟨j, w, (π.move _ u ((A b).to_up _ inc) j _).trans ?_⟩
  suffices ∀ z, (u.map.H 1) z = z from this _
  intro z
  obtain ⟨z, rfl⟩ := DC.mkH_surjective _ _ z
  rw [DC.Hom.H_mkH]
  exact congrArg _ (Subtype.ext (u.map_self _))

private lemma residue {S : Finset (Place ℚ)} {k : ℝ} {P : Paint K} {n : ℕ}
    (p : 0 ≤ P) (le : P ≤ e)
    (van : ((A b).slot ∅ (d + P)).Van 1)
    (h : PP D m x y a b c {P} {e} f.e (d + P) (d + e) (f.pay S k x y d) n)
    (v) :
    ∃ w z, D.p^n • (D.climb x b c ∅ d 1).f m v =
      (f.cast S k x y D c d).f m w + (D.climb x a c ∅ d 1).f m z := by
  replace h : PP D m x y a b c (insert P ∅) J f.e (d + P) (d + e)
      (f.pay S k x y d) n := by simpa [Flint.cuts] using h
  obtain ⟨j, v, rfl⟩ := lift_push f p le van v
  obtain ⟨w, z, eq⟩ := h (f.sub x y) j v
  replace eq := congrArg (((A c).slot J (d + e)).mkH 0) eq
  rw [map_nsmul, map_add] at eq
  simp only [← DC.Hom.H_mkH] at eq
  replace eq := congrArg (δ c) eq
  rw [map_nsmul, map_add, rise_δ, rise_δ] at eq
  exact ⟨DC.mkH _ _ w, δ a (DC.mkH _ _ z), eq⟩

end

/-! ## Assembling -/

section
variable {E : Point} {X : Warp E.R (Paint K)}
  {S : Shader p Unit} {T : ENV.Staff X Unit}
  (g : Gleam p X (tack K)) (O : Coat S T)

variable (m x y : ℕ)

private lemma push_arrow (F : Fabric E.R (Paint K)) {P Q : Paint K}
    (nn : 0 ≤ P) (le : P ≤ Q) (d) (e : ℝ →+o Paint K) :
    F.CapTo [e] {P} (d+P) [e] {Q} (d+Q) := by
  have inc := add_le_add_right le d
  refine ⟨inc, fun t ht => ⟨t, ht, ?_⟩⟩
  change F.To {e t, P} _ {e t, Q} _
  rw [Set.pair_comm (e t) P, Set.pair_comm (e t) Q]
  exact F.insertTo _ nn (nn.trans le) inc (by simp)

private lemma read_push (b) {P Q : Paint K}
    (nn : 0 ≤ P) (le : P ≤ Q) {d}
    (j : ((T.patch x b 0).F m).To {P} (d+P) {Q} (d+Q)) (v) :
    Γ (reader O m x b {Q} _) (Γ j.map v) =
      Γ (push_arrow (X.F m) nn le d (time x)).map
        (Γ (reader O m x b {P} _) v) := by
  have i := push_arrow ((T.patch x b 0).F m) nn le d (time x)
  exact Subtype.ext ((congrArg (O.dec x b 0 m {Q} (d+Q) ()).f
    (i.map_slot j v).symm).trans (O.decode_to x b 0 m
      ((X.F m).capGuard_one (time x) {P}) ((X.F m).capGuard_one (time x) {Q})
      i (push_arrow (X.F m) nn le d (time x)) () _))

private lemma beam_slot (e c)
    {d₁ r d} (pay : d₁ + r ≤ d) (v) :
    Γ (beam O m x y e c pay) (Γ ((X.F m).slotCap _ _ _) v) =
      Γ (reader O m x c _ d)
        (Γ ((glow (today p T) m x y e c r (Set.Subset.refl _)).map pay) v) :=
  Subtype.ext (congrArg (O.dec x c 0 m {seam x y e} d ()).f
    ((glow (today p T) m x y e c r (Set.Subset.refl _)).capMap_slot [time x] pay v))

end

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]
variable {Z : Stage K}
  {S : Shader p Unit} {T : ENV.Staff (Z.spools.warp p) Unit}
  {g : Gleam p (Z.spools.warp p) (tack K)} {O : Coat S T}
  {s : Finset (Place ℚ)} {k : ℝ}

local notation "q" => Floor.mk Z.P Z.b
local notation "X" => (Z.spools.warp p)

public theorem assemble (day : Dawn (today p T) q k) (cost : 2 * Real.log p ≤ k)
    (plateau : Aglow.Plateau Z g) (laws : Laws g O s k) :
    Noon (today p T) q s k := by
  intro x y d a b c f ne a0 ab bc fc lit litFee bakeFee patch
  have b0 := a0.trans ab
  have c0 := b0.trans bc
  have ac := ab.trans bc

  -- Reverse width and y cutoff
  let E := f.mark x y
  let J := ({E} : Set (Paint K))
  have ok : f.inputD s k x y d + f.fee s k x = d + E := by
    unfold Flint.inputD
    rw [add_right_comm, sub_add_cancel]
  obtain ⟨fee, t, t0, d₂, h, he, ret⟩ := laws.ticket f ne fc ok

  -- Two p-powers
  obtain ⟨N, pay⟩ := pay_pin (R := Z.E.R) (K := J) (tack K x) (leg_apart_z p a0 ac.le) fee
  obtain ⟨P, F, p0, f0, eqn, bake, l, r, u, v, fl, lr, rf, supp, ul, rv, flat⟩ := patch
  have k0 := mul_nonneg day.pos.le c0.le
  obtain ⟨n, kill⟩ := plateau ne a0 ab.le t0 p0 f0 eqn f.sash fl lr rf supp ul rv flat lit.rect
    (fun i _ hi => (hem_nonneg x k0 i).trans (lit.hot i hi)) rfl rfl
  refine ⟨N+n, ?_⟩
  intro m

  -- Residue reduces to PP
  have nn : (0 : Paint K) ≤ seam x y P := seam_nonneg p0
  have le : seam x y P ≤ E := (seam_le_seam ne).mpr
    (eqn.symm ▸ le_add_of_nonneg_right f0)
  have smaller := hem_mono x (mul_le_mul_of_nonneg_left bc.le day.pos.le)
  apply residue f nn le
    ((bake.mono smaller).pure ((day.bulb x b0.le).woven m) 1 (by decide))

  -- Diagram on cycles
  intro _ j w
  have ascent := laws.ascent f ne a0 ac m (d+E)
  have ascent' := laws.ascent f ne b0 bc m (d+E)
  have woven := day.base.woven m
  have tr := tree ne f.sash.nonneg f.sash.compact
  have route := ret m
  refine bridge ((g.lit m x).capOne J (d+E)) _ ab.le bc.le
    (reader O m x c J (d+E)) _ _ (beam O m x y f.e c ok.le)
    (((X).F m).slotCap [time x] J _)
    ((g.lit m x).capOne J _ (leg p a c))
    (((X).F m).capUp _ _ h)
    ?_ ascent.sound (beam_slot O m x y f.e c ok.le) ?_ (route.comm _) ?_ route.round
    _ _ (ascent'.reads (Γ j.map w)) ?_
  · intro z
    exact Local.Lit.Comm.cap ((g.clock m).comm x y)
      (Fabric.capSeen_of_mem _ (List.mem_cons_self ..)) route.seen z _
  · have bd : 2 * max c 0 * Real.log p ≤ k*c := by
      rw [max_eq_left c0.le, mul_right_comm]
      exact mul_le_mul_of_nonneg_right cost c0.le
    exact interpolate_pp g day.base.flat day.base.woven ne f.sash.nonneg
      f.sash.compact k0 litFee bakeFee (fast_leg p ac.le) bd m
  · refine pay ((g.clock m).speed x) (radial p woven tr x) ?_ he h 0
    intro P Q disj
    rw [tack_eq, tack_eq]
    exact woven.covered x (by rw [← Pole.pin_inf, disj, map_zero])
  · rw [read_push O m x b nn le]
    exact kill m route.seen _ _

end OAI.NumberTheory.Langlands.BlochKato.TP.D1.Noonday
