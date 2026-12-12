module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.PacketPair
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.WeightStep

/-! # Many-packet test -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

section

variable {I : Type} [DecidableEq I] [Fintype I]
local notation "O" => ℤ_[2]

variable {G : Type*} [Group G] {ρ : G →* GL I O}
    {v : I → ℤ} {S : Summand I} {d : ℕ}

def back (S : Summand I) (v : I → ℤ) (g : GL I O) : S.s → O :=
  read S O *ᵥ g⁻¹.val *ᵥ (Int.cast ∘ v)

lemma Wake.back_post (w : Wake ρ v S d) (g : ρ.range) :
    post S O *ᵥ back S v g.val = g.val⁻¹.val *ᵥ (Int.cast ∘ v) := by
  rw [back,post_read]
  obtain ⟨_,t,rfl⟩ := g
  change (ρ t)⁻¹.val *ᵥ _ ∈ _
  rw [←map_inv]; exact w.mem _

lemma Wake.frame_move (w : Wake ρ v S d) (g : ρ.range) :
    ∃ a : GL S.s O, post S O * a.val = g.val.val * post S O := by
  let f := fun g : ρ.range => read S O * (g.val.val * post S O)
  have eq k : post S O * f k = k.val.val * post S O := by
    obtain ⟨_,t,rfl⟩ := k
    ext i j
    exact congrFun ((post_read S _).mpr (w.still t (S.col_mem_over j))) i
  have inv k : f k * f k⁻¹ = 1 := by
    change (read S O * _) * f k⁻¹ = _
    rw [Matrix.mul_assoc, Matrix.mul_assoc, eq, ← Matrix.mul_assoc k.val.val]
    simpa using read_post S O
  exact ⟨⟨f g, f g⁻¹, inv _, by simpa using inv g⁻¹⟩,eq _⟩

def wheel (r : ℕ) (g : ρ.range) : Matrix I I (ZMod (2^r)) :=
  g.val⁻¹.val.map (PadicInt.toZModPow r)

lemma wheel_lc (r) : IsLocallyConstant (wheel (ρ := ρ) r) := by
  have c : Continuous (wheel (ρ := ρ) r) :=
    (Units.continuous_val.comp continuous_subtype_val.inv).matrix_map
      (PadicInt.continuous_toZModPow _)
  exact fun _ => (isOpen_discrete _).preimage c

lemma wheel_stable (r) (a b c : ρ.range) (h : wheel r a = wheel r b) :
    wheel r (c*a) = wheel r (c*b) := by
  simpa only [wheel, Subgroup.coe_mul, _root_.mul_inv_rev, Units.val_mul,
    Matrix.map_mul] using congrArg (· * wheel r c) h

lemma wheel_back {r} {a b : ρ.range} (h : wheel r a = wheel r b) (S : Summand I) (v)
    (i : S.s) :
    PadicInt.toZModPow r (back S v a.val i) = PadicInt.toZModPow r (back S v b.val i) := by
  have e := congrArg ((read S O).map (PadicInt.toZModPow r) * ·) h
  unfold wheel at e
  rw [← Matrix.map_mul, ← Matrix.map_mul] at e
  rw [back, back, mulVec_mulVec, mulVec_mulVec, RingHom.map_mulVec,
    RingHom.map_mulVec _ (_ * b.val⁻¹.val), e]

lemma wheel_card (I : Type) [Fintype I] (r : ℕ) :
    Nat.card (Matrix I I (ZMod (2^r))) = 2^(r * Fintype.card (I × I)) := by
  change Nat.card (I → I → ZMod (2^r)) = _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, ← pow_mul, ← pow_mul,
    Nat.card_eq_fintype_card, Fintype.card_prod]

def swirl (r d : ℕ) (x : Bool ⊕ I → I → O) : Prop :=
  ‖x (.inl true) - x (.inl false)‖ = ((2:ℝ)^r)⁻¹ ∧
    ∃ C, (Matrix.of fun i j => x (.inr j) i) * C = (d : O) • (1 : Matrix I I O)

lemma back_inv (t : G) : back S v (ρ t)⁻¹ = read S O *ᵥ (ρ t).val *ᵥ (Int.cast ∘ v) := by
  rw [back, inv_inv]

lemma norm_read (x : I → O) (m : x ∈ S.over O) : ‖read S O *ᵥ x‖ = ‖x‖ :=
  le_antisymm (shrink ..) (le_trans (congrArg norm ((post_read S _).mpr m)).ge (shrink ..))

lemma Wake.translateWeighted (w : Wake ρ v S d) {r} (h : WeightStep ρ v r)
    (f : ∀ t, ‖(ρ t).val - 1‖ ≤ 1/4) :
    ∃ g : Bool ⊕ S.s → ρ.range, (∃ j, g j = 1) ∧
      swirl r d (fun j => back S v (g j).val) := by
  obtain ⟨a,q⟩ := h.exactly f
  obtain ⟨B,c,full,-⟩ := w.bundle
  choose b k using c
  let t := Sum.elim (fun i : Bool => if i then a else 1) b
  refine ⟨fun j => (ρ.rangeRestrict (t j))⁻¹,⟨.inl false,by simp [t]⟩,?_⟩
  change swirl _ _ (fun j => back S v (ρ (t j))⁻¹)
  simp only [back_inv]
  constructor
  · rw [←mulVec_sub, norm_read _ (sub_mem (w.mem _) (w.mem _))]
    simpa [t] using q
  · let z := fun j => read S O *ᵥ (ρ (b j)).val *ᵥ (Int.cast ∘ v)
    have u : Matrix.of (fun i j => z j i) = B := Matrix.ext fun i j => congrFun (k j) i
    change ∃ C, Matrix.of (fun i j => z j i) * C = _
    rw [u]
    apply mat_range_lift
    rw [mat_range_le]
    have le : Submodule.span O (Set.range (fun t => read S O *ᵥ (ρ t).val *ᵥ (Int.cast ∘ v))) ≤
        B.mulVecLin.range :=
      Submodule.span_le.mpr (by rintro _ ⟨t,rfl⟩; exact full t)
    exact fun _ => le (w.frame _)

end

open ArithmeticOrbits HodgeBounds SchwarzBounds

variable {i : FI} {X : AffineSystem i} {Z : Hall} {f : Pass Z X.H}
    {e : TensorExpr} {m : Z.Mark} {C : ℝ} {J : Type}

local notation "ρ" => gammaOn X f e

lemma gammaOn_small (h : X.Good) (t) :
    ‖(ρ t).val - 1‖ ≤ 1/4 := by
  let up := algebraMap ℤ_[2] ℚ_[2]
  have g : ‖((ρ t).val - 1).map up‖ ≤ 1/4 := by
    rw [Matrix.map_sub, Matrix.map_one up (map_zero _) (map_one _)]
    exact gammaOn_four h f e t
    exact _root_.map_sub up
  rw [Matrix.norm_le_iff (by norm_num)] at *
  exact g

variable {v : e.idx X.n → ℤ} {S : Summand (e.idx X.n)}

lemma ReturnContext.orbitTranslations (h : ReturnContext X f m C) (g : X.Good)
    {d r} (w : Wake ρ v S d) (s : WeightStep ρ v r) :
    ∃ b : MarkedOrbitBranch Z (Bool ⊕ S.s), Mail X f m C (2 ^ (2*r * squares X e)) b ∧
      ∃ x, swirl (I:=S.s) r d x ∧ ∀ j (p : Pick b.leaf j) k,
        PadicInt.toZModPow (2*r) (back S v (journey X f e b p).val k) =
          PadicInt.toZModPow (2*r) (x j k) := by
  obtain ⟨a,o,z⟩ := w.translateWeighted s (gammaOn_small g)
  obtain ⟨b,c,t⟩ := h.mail g (wheel (2*r)) (wheel_lc _) (wheel_stable _) a o
  rw [wheel_card] at c
  exact ⟨b,c,_,z,fun _ p => wheel_back (t _ p) S v⟩

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
