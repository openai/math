module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.FiberJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.BoxPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxPrimary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Invariant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Fiber

/-!
# Splitting the unit along a prime-to-p cover
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
open Plate CategoryTheory

section Sum

variable {X Y : Land} {f : Y ⟶ X} {A B : Box X}
  {u : (pull f A).raw (pull f B)}
  (c : u.Closed 0)

private noncomputable def member {x} (y : {y // f y = x}) : (A.stalk x).Hom (B.stalk x) :=
  y.property ▸ (c.hom y.val : (A.stalk (f y.val)).Hom _)

private theorem fly_member {x x'} (t : Jet x x') (y : {y // f y = x}) (z : {y // f y = x'})
    (s : Jet y.val z.val) (e : (s.map f).Same t) (α) :
    B.fly t (member c y α) = member c z (A.fly t α) := by
  obtain ⟨y, rfl⟩ := y
  obtain ⟨z, rfl⟩ := z
  rw [← e.to_eq, B.fly_map, A.fly_map]
  exact u.fly _ _

private theorem fly_sum (hf : Et f) (fin : FinMap f)
    {x x'} [Fintype {y // f y = x}] [Fintype {y // f y = x'}] (t : Jet x x') (α) :
    B.fly t ((∑ y, member c y) α) = (∑ y, member c y) (A.fly t α) := by
  obtain ⟨e, lift⟩ := hf.jet_equiv fin.proper _ _ t
  rw [DG.Hom.sum_apply, DG.Hom.sum_apply, map_sum]
  exact Fintype.sum_equiv e _ _ fun y => fly_member c t y (e y) _ (lift y).choose_spec _

end Sum

variable {X Y : Land} {A : Box X} {p : Nat.Primes}

/-- Trace against a living object. -/
theorem trace_lives (a : A.Lives) {f : Y ⟶ X} (hf : Et f) (fin : FinMap f) :
    ∃ r : (push f (pull f A)).raw A, r.Closed 0 ∧
      ∀ x α, r x (pushUnit f A x α) = Nat.card {y // f y = x} • α := by
  let fiber (x) : Fintype {y // f y = x} := (fin.fiber_finite x).fintype
  have c := closed_revPush f (pull f A)
  let m x := ∑ y : {y // f y = x}, member (B := A) c y
  have g := a.glMap (z := fun x => DG.iHom.ofHom (m x))
    (fun _ _ t => fly_sum c hf fin t)
  refine ⟨raw.ofHom m g, raw.closed_ofHom .., fun x α => ?_⟩
  change (∑ y, member (B := A) c y) _ = _
  rw [DG.Hom.sum_apply, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  rintro ⟨y, rfl⟩ -
  exact congrArg (fun w => w y α) (rev_pushUnit f A)

theorem primary_unit {M : Type} [AddCommGroup M] (h : primary p M)
    {n : ℕ} (hn : ¬ p.val ∣ n) :
    Function.Bijective (fun x : M => n • x) := by
  have scalar (x : M) : ∃ a : ℤ, a • (n • x) = x := by
    obtain ⟨m, hm⟩ := h x
    obtain ⟨a, b, e⟩ := ((p.prop.coprime_iff_not_dvd.mpr hn).symm.pow_right m).isCoprime
    have : _ = x := (congrArg (· • x) e).trans (one_smul ..)
    rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, hm.eq, smul_zero, add_zero] at this
    exact ⟨_, this⟩
  refine ⟨fun x y e => sub_eq_zero.mp ?_, fun x => ?_⟩
  · obtain ⟨a, ha⟩ := scalar (x-y)
    dsimp only at e
    rw [← ha, smul_sub, e, sub_self, smul_zero]
  · obtain ⟨a, ha⟩ := scalar x
    exact ⟨_, (smul_comm n a x).trans ha⟩

/-- Splitting the unit for a living object with primary terms. -/
theorem split_pushUnit (a : A.Lives) (h : RawPrimary p A)
    {f : Y ⟶ X} (hf : Et f) (fin : FinMap f)
    (k : ∀ x, ¬ p.val ∣ Nat.card {y // f y = x}) :
    ∃ r : (push f (pull f A)).raw A, r.Closed 0 ∧ r.comp (pushUnit f A) = rid A := by
  obtain ⟨r, c, e⟩ := trace_lives a hf fin
  have b : (r.comp (pushUnit f A)).Bij := by
    intro x
    change Function.Bijective (fun α => r x (pushUnit f A x α))
    rw [funext (e x)]
    exact primary_unit (h x) (k x)
  obtain ⟨v, d, -, eq⟩ := b.exists_inv_closed (c.comp_left (closed_pushUnit ..))
  exact ⟨v.comp r, d.comp_left c, by rw [raw.comp_assoc, eq]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
