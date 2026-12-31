module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Blind
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Zap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Color.Bounded

/-!
# A one-round shrink test

TP Y7. To quiet bins for one marker, it suffices to have a projective-line cap,
after shifting along that marker in either direction, whose high slice earns
a large width credit (possibly with other costs).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Bins ED Cap

variable {R U ι : Type} [CommRing R] [Fintype ι]

open Label in
omit [Fintype ι] in
private theorem combine (A : Subring R) {T : ℝ} (hT : 0 ≤ T)
    {x : ι → Label R ℤ} (hx : ∀ i, Meas A (x i)) (b : ∀ i p, |(x i p : ℝ)| ≤ T)
    (s : Finset ι) :
    ∃ (α : Type) (_ : Fintype α) (y : Label R α) (t : ι → α → ℤ), Meas A y ∧
      (∀ i a, |(t i a : ℝ)| ≤ T) ∧ ∀ i ∈ s, y.map (t i) = x i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Unit, inferInstance, _, fun _ _ => 0, meas_const _ (), by simp [hT], by simp⟩
  | @insert i s _ ih =>
    obtain ⟨α,_,y,t,m,u,h⟩ := ih
    let S := Set.range (x i) ∪ {0}
    have hS := ((x i).range_finite.union (Set.finite_singleton 0)).fintype
    let k (n : ℤ) : S := if h : n ∈ S then ⟨n,h⟩ else ⟨0, Or.inr rfl⟩
    refine ⟨α × S, inferInstance, _, (fun j a => if j = i then a.2.1 else t j a.1),
      m.pair ((hx i).map k), fun j a => ?_, fun j hj => ?_⟩
    · dsimp only
      split
      · rcases a.2.2 with h|h
        · obtain ⟨p,h⟩ := h; rw [← h]; exact b i p
        · simp [Set.mem_singleton_iff.mp h, hT]
      · exact u ..
    · by_cases e : j = i
      · subst j
        ext p
        simp only [map_apply, map₂_apply, ↓reduceIte, k,
          dite_eq_left (show x i p ∈ S from Or.inl ⟨_, rfl⟩)]
      · simp only [ite_eq_right e]
        exact h _ ((Finset.mem_insert.mp hj).resolve_left e)

variable [Algebra K0 R] [Quartic] [Package] [AddCommGroup U] [Lattice U] [Module ℝ U]
  {B : Budget R U}

structure Lamp (B : Budget R U) (ι : Type) [Fintype ι] where
  fee : U
  width : U →ₗ[ℝ] ℝ
  beam : ι → ℚ →+ Line B.Trunc
  fee_nonneg : 0 ≤ fee
  width_fee : width fee = 1
  neg (a) : 1 + width a < 0 → B.inside.box a = ⊥
  focus (q : ι → ℚ) (y) :
    Focus B.inside ((∑ i, beam i (q i)) + tor _ y) ((4 * ∑ i, (q i : ℝ)^2) • fee)

namespace Lamp
variable {M g : ℕ} (L : Lamp B ι) (s : Shift ι g 1)

def Bright (δ : ℝ) (r : ℚ) (x : ι → Label B.Trunc ℤ) (y : Label B.Trunc (J M)) : Prop :=
  ∀ i u, ∃ (p : Mat B.Trunc) (v : U),
    Caps p ((∑ j, zap (x j) (L.beam j r)) + J.tor M _ y + L.beam i (s.step u)) ∧
    L.width (v ⊓ 0) < -(1 + 2 * s.ceiling) ∧
    ∀ a b, p a b - B.onTrunc.cut δ (p a b) ∈ B.inside.box v

variable {L s} {α : Type} {δ : ℝ} {r : ℚ}
variable {t : ι → α → ℤ} {c : α → J M} {z : Label B.Trunc α}
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]

private theorem glare [Fintype α]
    (h : L.Bright s δ r (fun j => z.map (t j)) (z.map c))
    (b : ∀ a j, |(r : ℝ) * t j a| ≤ 1)
    (i : ι) (u : Bool) (k : ℤ) :
    let f a := bin g ((r : ℝ) * t i a)
    Glare B Vec z δ (s.ceiling • L.fee) {a | f a = k} (fun a => farther u k (f a)) := by
  classical
  intro f
  obtain ⟨p,v,hp,hv,hc⟩ := h i u
  let q (a : α) j := (t j a) • r + if j = i then (s.step u : ℚ) else 0
  let H a := s.height u i (fun j => (r : ℝ) * t j a)
  let X a := (∑ j, L.beam j (q a j)) + tor _ (J.into M (c a))
  have hx (a) : Focus B.inside (X a) (H a • L.fee) := by
    have eq : 4 * ∑ j, (q a j : ℝ) ^ 2 = H a := by
      simp [H, q, Shift.height, mul_comm (r : ℝ),
        apply_ite (Rat.cast : ℚ → ℝ)]
    rw [← eq]
    exact L.focus ..
  have hx' : Caps p (Cap.lookup _ (z.map X)) := by
    convert hp using 1
    apply germ_ext
    intro l
    simp only [X, q, germ_lookup, Label.map_apply, map_add, map_sum, germ_zap, J.germ_tor,
      map_zsmul, apply_ite (L.beam _), map_tor]
    rw [add_right_comm _ (tor _ _) _]
    simp [apply_ite (map _), Finset.sum_add_distrib]
  obtain ⟨cols, lens⟩ := activate hx hx'
  refine ⟨s.cap u k • L.fee, v, smul_le_smul_of_nonneg_right (s.cap_le ..) L.fee_nonneg,
    p,cols,_, lens,hc, fun a ha => ?_,fun a ha => ?_,fun a _ => ?_⟩
  · exact smul_le_smul_of_nonneg_right
      (s.height_le_cap (b a) (Finset.mem_filter.mp ha).2) L.fee_nonneg
  · apply L.neg
    simp only [map_sub, map_smul, L.width_fee, smul_eq_mul, mul_one]
    linarith [show 1 + s.cap u k < H a from s.cap_lt_height (b a) ha]
  · apply L.neg
    simp only [map_add, map_smul, L.width_fee, smul_eq_mul, mul_one]
    linarith [show H a ≤ s.ceiling from s.height_le (b a) .., s.cap_le u k]

variable (E : Point) [Module E.R R]

/-- Geometry-dependent price requirement. -/
def Cheap (B : Budget R U) (top : U) (g : ℕ) (δ : ℝ) : Prop :=
  ∃ hδ : 0 ≤ δ, 3 * E.dime (B.wire mid 0) +
    (thresholds g).card * (2 * (Fintype.card Vec * E.dime (B.wire (slit δ hδ) top))) ≤ 5

variable [IsReduced R] [NeZero M] [B.toSpectrum.Resonates E] [B.FiniteLength E]
  [Label.Stage E B.Trunc]
variable {T : ℝ} {x : ι → Label B.Trunc ℤ} {y : Label B.Trunc (J M)}

theorem Bright.quiet (h : L.Bright s δ r x y)
    (hB : Vision B) (cheap : Cheap E B (s.ceiling • L.fee) g δ)
    (hx : ∀ i, Label.Meas (dark B) (x i)) (hy : Label.Meas (dark B) y)
    (hT : 0 ≤ T) (b : ∀ i p, |(x i p : ℝ)| ≤ T)
    (hr : 0 ≤ (r : ℝ)) (hrT : (r : ℝ) * T ≤ 1)
    (i : ι) :
    E.Force 5 (fun m => B.Quiet (Label.act E m ((x i).map fun n : ℤ => bin g ((r : ℝ) * n)))) := by
  obtain ⟨hδ,c⟩ := cheap
  obtain ⟨α,_,z,t,m,u,v⟩ := combine (dark B) hT hx b Finset.univ
  let t' j (a : α × J M) := t j a.1
  have b' a j : |(r : ℝ) * t' j a| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left (u _ _) hr).trans hrT
  let z' := Label.map₂ Prod.mk z y
  have k : x = fun j => z'.map (t' j) := funext fun j => (v j (Finset.mem_univ _)).symm
  rw [k] at h ⊢
  change L.Bright s δ r (fun j => z'.map (t' j)) (z'.map Prod.snd) at h
  exact (blind E hB (m.pair hy) hδ (fun a => bin g ((r : ℝ) * t' i a)) (thresholds g)
    (fun a => bin_mem s.positive (b' a i)) (fun k _ u => glare h b' i u k)).mono c

theorem Bright.shrink [Color.Safe E B.quiet]
    (h : L.Bright s δ r x y)
    (hB : Vision B) (cheap : Cheap E B (s.ceiling • L.fee) g δ)
    (hx : ∀ i, Label.Meas (dark B) (x i)) (hy : Label.Meas (dark B) y)
    (hT : 0 ≤ T) (b : ∀ i p, |(x i p : ℝ)| ≤ T)
    (hr : 0 < (r : ℝ)) (hrT : (r : ℝ) * T ≤ 1) (hrT' : 1 / 2 ≤ (r : ℝ) * T) :
    E.Force (Fintype.card ι * 5) (fun m => ∀ i, Color.Bounded (dark B) (T / g)
      (m • Color.intOf B.quiet M (x i))) := by
  have p := Point.Force.pi (h.quiet E hB cheap hx hy hT b hr.le hrT)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at p
  refine p.imp fun m hm i => ?_
  specialize hm i
  rw [Label.act_map] at hm
  have v := (hx i).act E (inside_stable B E 0) m
  let f (n : ℤ) := bin g ((r : ℝ) * n)
  refine ⟨_, v.sub ((v.map f).map (center g r)), fun _ =>
    (recenter s.positive hr hrT' _).le, ?_⟩
  rw [map_sub, Color.intOf_apply, ← Label.act_map, Color.of_act]
  refine sub_eq_self.mpr (Color.of_eq_zero.mpr ?_)
  exact (Label.Meas.map hm _).map _

end Lamp

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
