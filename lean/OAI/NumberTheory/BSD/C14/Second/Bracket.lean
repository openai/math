module

public import OAI.NumberTheory.BSD.C04.Packet.Relabel
public import OAI.NumberTheory.BSD.C15.Pencil.Points
import OAI.NumberTheory.BSD.C04.Packet.Frob
import OAI.NumberTheory.BSD.AG.Metric.DyadFrob
import OAI.NumberTheory.ShaFiniteness.Green.Defined

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C14.Second

open ShaFiniteness RankCircuits RankCircuits.EC C15.PK

section

/-- A dyadic site. -/
@[expose] public def site (E : Geo) (g : Dyad) : Algebraic E :=
  ⟨g, by
    obtain ⟨n, hn⟩ := g.exists_mem_grid
    exact grid_algebraic E (2 ^ n) hn⟩

/-- Would vanish on-sector in residue characteristic. -/
@[expose] public def error (E : Geo) (c : Weier) (q : Nat.Primes) (g h : Dyad) : Kalg :=
  c.value (site E g) - c.value (site E h) ^ q.val

variable {E : Geo} {q : Nat.Primes} (c : Weier)

public lemma value_int (hq : E.Good q) (g : Dyad) (w : World) (hw : w.base = some q) :
    w.v (c.value (site E g)) ≤ 1 := by
  cases w with
  | inf => cases hw
  | fin e =>
    cases hw
    cases c
    · exact dyad_x_le_one hq e g
    · exact dyad_y_le_one hq e g

public lemma error_int (hq : E.Good q) (g h : Dyad) (w : World) (hw : w.base = some q) :
    w.v (error E c q g h) ≤ 1 := by
  change w.v (_ - _ ^ q.val) ≤ 1
  refine le_trans ?_ (max_le (value_int c hq g w hw)
    (show w.v ((c.value (site E h) : ℂ) ^ q.val) ≤ 1 by
      rw [map_pow]; exact pow_le_one₀ (w.v.nonneg _) (value_int c hq h w hw)))
  cases w with
  | inf => cases hw
  | fin e =>
    change ‖e (_ - _)‖ ≤ max ‖e _‖ ‖e _‖
    rw [map_sub, ← dist_eq_norm]
    rw [← dist_zero_left (e (_ ^ _)), ← dist_zero_right]
    exact IsUltrametricDist.dist_triangle_max ..

variable {F : Amb} {i : Spot F (some q)} {g h : Dyad}

lemma relabel (hs : i.Frob E 1 h g) (e : Pad q) (he : ∀ x : F, ‖e x‖ = i.abs x) :
    dyadFrob E e h = g := by
  simpa using hs e he

public lemma error_small (hq : E.Good q) (hs : i.Frob E 1 h g)
    (e : Pad q) (he : ∀ x : F, ‖e x‖ = i.abs x) :
    ‖e (error E c q g h)‖ ≤ (q.val : ℝ)⁻¹ := by
  rw [← relabel hs e he]
  cases c
  · exact dyadFrob_x hq e h
  · exact dyadFrob_y hq e h

lemma pole_iff [NumberField F] (hs : i.Frob E 1 h g) :
    site E g = 0 ↔ site E h = 0 := by
  have z (x : Dyad) : site E x = 0 ↔ x = 0 := by
    rw [Subtype.ext_iff, Subtype.ext_iff]; rfl
  obtain ⟨e, he⟩ := i.exists_inducing_pad
  rw [z,z, ← relabel hs e he]
  exact map_eq_zero_iff _ (dyadFrob E e).injective

end

/-! ## Bracket arithmetic -/

-- Avoid trying to synthesize complex scalar actions.
attribute [-instance] IntermediateField.instSMulSubtypeMem
  IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem

variable {W A : Type*} [AddCommMonoid W] [CommRing A] {S : Sections W A}
  {t : Test S} {a b : W} {X Y : Fin 2 → A} {u v : ℚ} [Algebra Kalg A]

/-- Labels matching (coordinate values agree). -/
public theorem bracket_same (hx : S.Pair a X) (hy : S.Pair b Y) {o : Option Kalg}
    (x : t.Kill a (evalPencil o X) u) (y : t.Kill b (evalPencil o Y) v) :
    t.Kill (a+b) (bracket X Y) (u+v) := by
  cases o with
  | none => exact (x.mul (hy 1)).sub (y.mul_left (hx 1))
  | some α =>
    exact (((x.mul (hy 0)).neg).add (y.mul_left (hx 0))).congr rfl (by
      simp only [bracket, evalPencil_some, Algebra.smul_def]; ring)

/-- Moving a finite coordinate across Frobenius, with two error terms. -/
lemma across (hy : S.Pair b Y) (q : Nat.Primes) (α β : Kalg) {ρ : ℚ}
    (hq : t.Kill 0 q.val ρ) (hb : S.Sec 0 (algebraMap Kalg A β))
    (he : t.Kill 0 (algebraMap Kalg A (α - β ^ q.val)) ρ)
    (y : t.Kill b (evalPencil (some β) Y) (q.val * v)) :
    t.Kill (q.val • b) (evalPencil (some α) (Y ^ q.val)) (v + ρ + ρ) := by
  obtain ⟨z,hz,eq⟩ := (hy 1).sub_pow_prime ((hy 0).const_mul hb) q.prop
  refine ((y.pow.add ((hq.mul hz).congr (zero_add _) rfl)).sub
    ((he.mul ((hy 0).pow _)).congr (zero_add _) rfl)).congr rfl ?_
  simp only [evalPencil_some, Algebra.smul_def, Pi.pow_apply, ← eq, map_sub, map_pow, mul_pow]
  ring

/-- Labels matching after Frobenius: this is the bracket calculation
for the high grid. -/
public theorem bracket_frob (hx : S.Pair a X) (hy : S.Pair b Y)
    {E : Geo} {q : Nat.Primes} {F : Amb} [NumberField F] {i : Spot F (some q)}
    (c : Weier) {g h : Dyad} (hs : i.Frob E 1 h g) {ρ : ℚ}
    (hq : t.Kill 0 q.val ρ)
    (hint : S.Sec 0 (algebraMap Kalg A (c.value (site E h))))
    (he : t.Kill 0 (algebraMap Kalg A (error E c q g h)) ρ)
    (x : t.Kill a (evalPencil (c.coord (site E g)) X) u)
    (y : t.Kill b (evalPencil (c.coord (site E h)) Y) (q.val * v)) :
    t.Kill (a + q.val • b) (bracket X (Y ^ q.val)) (u + (v + ρ + ρ)) := by
  apply bracket_same hx (hy.pow _) x
  by_cases hz : site E g = 0
  · rw [hz, Weier.coord_zero]
    rw [(pole_iff hs).mp hz, Weier.coord_zero] at y
    exact y.pow.mono ((le_add_of_nonneg_right hq.pos.le).trans
      (le_add_of_nonneg_right hq.pos.le))
  rw [Weier.coord_some _ hz]
  rw [Weier.coord_some _ ((pole_iff hs).not.mp hz)] at y
  exact across hy q _ _ hq hint he y

end OAI.NumberTheory.BSD.C14.Second
