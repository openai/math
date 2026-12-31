module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Tells
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Worn
import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Stir

/-!
Wearing through a fleet.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

open Studio Pixel Studio.Fabric Filter Scale

variable {I : Batch} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {Λ : Type} [Ring Λ] {F : Fabric Λ (HD I K)}

def style (m : Mask F) : Style F where
  plaid P := P.plaid m

variable {m : Mask F}
  {l : LieQuotient K} {S : Finset (Place ℚ)} {f : Fleet F}

section

variable {x y : ℕ} {E : HS I K} {r : HD I K}

lemma tells_move (H : Hall F) (g : m.Guides l S f) {α} (a : Letter l α)
    (e : Envoy S x y E r) :
    Tells m x y (fun _ _ => α) (f.move α x y E r) :=
  H.tells e.ne e.nonneg e.short (g a e)

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma Tells.report {α} {D} {o : F.Op F D r}
    (b : Tells m x y (fun _ _ => α) o) {V} (h : F.Covers D V) :
    ∀ᶠ P in patches F V, ∀ (t : Tile P x y) {u},
      ((P.plaid m).atPair t).rel (fun g => α (g.1/g.2)) u →
      o.restrict (h.trans P.down) = u.pay b.fee := by
  apply (b.test V).mono
  rintro P eq t u ⟨z, rfl, hz⟩
  apply eq
  intro n j
  rw [hz]
  dsimp only
  rw [div_eq_mul_inv]
  rfl

end

variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]

def outfit (H : Hall F) (ok : m.OK) (g : m.Guides l S f)
    {r : Rotor K p J} (s : r.Sound) (letters : ∀ i j, Letter l (fun z => r.X z i j)) :
    Worn (style m) S r.X (f.roll r) where
  wear P := P.wearing ok s.X_one s.X_mul letters
  cost {x y _ _} e {_} h := by
    filter_upwards [tile_eventually e.ne, eventually_all.mpr fun i =>
      eventually_all.mpr fun j => (tells_move H g (letters i j) e).report h] with P t b
    apply Matrix.ext
    intro i j
    have left := (P.wearing ok s.X_one s.X_mul letters).left t i j
    exact (Op.restrict_restrict _ h P.down).trans (b i j t left)

variable {x y : ℕ} {E : HS I K} {r : HD I K}

lemma stir_move (H : Hall F) (g : m.Guides l S f) {spin} (st : m.Stirs spin)
    {α} (a : Letter l α) (e : Envoy S x y E r) (w : I.Mix) :
    (f.move α x y E r).Stirs spin spin w := by
  apply H.stir (.one e.ne e.nonneg e.short)
  filter_upwards [tile_eventually e.ne, (tells_move H g a e).test _] with P t b
  let z := (P.duo t).cashArray (f := fun _ _ => α) a.cash (P.floats _) (P.floats _)
  rw [b _ t (z := z) (fun _ _ => rfl)]
  exact ((st α (P.duo t) (P.s _).flat (P.s _).flat z
    (.of_forall fun _ _ => rfl) w).restrict (P.buoys _ _ _) (P.deck t)).pay _

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma coef_inter {coef} (pay : m.Pays coef) (z) : m.Inter (coef z) := by
  intro p w
  rw [← pay]
  have h := congrArg (m.map p) (mul_comm (p.ofRow z) w)
  rw [map_mul, map_mul, Op.mul_eq, Op.mul_eq] at h
  have k := congrArg (Op.pay · (add_zero _).ge) h
  rw [Op.pay_pay, Op.pay_refl, Op.pay_pay] at k
  exact k

lemma calm_move (H : Hall F) (g : m.Guides l S f)
    {s} {op : F.Op F ∅ s} (inter : m.Inter op)
    {α} (a : Letter l α) (e : Envoy S x y E r) :
    (op.cut (Set.empty_subset _)).comp (f.move α x y E r) =
    ((f.move α x y E r).comp (op.cut (Set.empty_subset _))).pay (add_comm ..).le := by
  apply H.check (.one e.ne e.nonneg e.short)
  filter_upwards [tile_eventually e.ne, (tells_move H g a e).test _] with P t b
  let z := (P.duo t).cashArray (f := fun _ _ => α) a.cash (P.floats _) (P.floats _)
  have h := congrArg (Op.restrict · (P.deck t)) (inter (P.duo t) z)
  simp only [Op.restrict_pay, Op.restrict_comp _ _ (P.deck t) (P.deck t), Op.cut,
    Op.restrict_restrict] at h
  simp only [Op.restrict_pay, Op.restrict_comp _ _ P.down P.down, Op.cut, Op.restrict_restrict,
    b P.down t (z := z) (fun _ _ => rfl), Op.comp_pay, Op.pay_comp, Op.pay_pay]
  exact ((congrArg (Op.pay · _) h).trans (Op.pay_pay ..))

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
