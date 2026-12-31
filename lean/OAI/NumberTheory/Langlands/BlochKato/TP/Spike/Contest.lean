module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Query
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spike.Champ

/-!
# Championships

Transferring prescription triggers; making prescriptions from PP queries.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spike

open ED Script

variable {P V X Y : Type} [AddCommGroup X] [Module K0 X] [AddCommGroup Y] [Module K0 Y]

namespace Champ
variable (c : Champ P V) (S : (b : Block P V) → Set (b.Index → X))

def prize : Set (Unit → X) :=
  {z | ∃ x, c.Solves S x ∧ x c.sel = z ()}

lemma nz :
    (∃ x, c.Solves S x ∧ x c.sel ≠ 0) ↔ ¬c.prize S ⊆ {0} := by
  constructor
  · rintro ⟨x, hx, ne⟩ h
    exact ne (congrFun (Set.mem_singleton_iff.mp (h (a := fun _ => x c.sel) ⟨x, hx, rfl⟩)) ())
  · intro h
    obtain ⟨z, ⟨x, hx, e⟩, ne⟩ := Set.not_subset.mp h
    exact ⟨_, hx, fun he => ne (show z = 0 from funext fun | () => e.symm.trans he)⟩

lemma prize_eq :
    c.prize S = (Pen.select K0 (fun _ => c.sel)).write ''
      (Pen.matrix c.eqn).kernel (bundleSet (fun i => S (c.block i))) := by
  ext z
  constructor
  · rintro ⟨x, h, e⟩
    exact ⟨x, ⟨h.mem, funext h.eqn⟩, funext fun | () => e⟩
  · rintro ⟨x, ⟨h, e⟩, rfl⟩
    exact ⟨x, ⟨h, congrFun e⟩, rfl⟩

variable {a : Carpet K0 X} {d : Carpet K0 Y} {f : ℝ} {r : Bridge a d f}
variable {S} {T : (b : Block P V) → Set (b.Index → Y)}

lemma rel (h : ∀ i, r.Rel (S (c.block i)) (T (c.block i))) :
    r.Rel (c.prize S) (c.prize T) := by
  rw [prize_eq, prize_eq]
  exact ((r.bund h).kernel _).image _

lemma transfer (h : ∀ i, r.Rel (S (c.block i)) (T (c.block i))) (hf : f ≠ 0)
    (hn : ∃ x, c.Solves S x ∧ x c.sel ≠ 0) :
    ∃ x, c.Solves T x ∧ x c.sel ≠ 0 := by
  rw [nz] at *
  have hp : (r.flip hf).Rel (c.prize T) (c.prize S) := c.rel h
  exact fun he => hn (hp.mono (r.flip hf).zero he)

end Champ

section Race

/-- Uncompressed champ shape. -/
structure Race (P V : Type) where
  Var : Type
  [finite_var : Finite Var]
  block : Var → Block P V
  Row : Type
  [finite_row : Finite Row]
  equations : Pen K0 (Σ i, (block i).Index) Row
  sel : Σ i, (block i).Index

attribute [instance] Race.finite_var Race.finite_row

namespace Race
variable (r : Race P V)

abbrev Index := Σ i, (r.block i).Index

def prize (S : (b : Block P V) → Set (b.Index → X)) : Set (Unit → X) :=
  {z | ∃ x ∈ r.equations.kernel (bundleSet (fun i => S (r.block i))), x r.sel = z ()}

lemma compile (t : Bool → ℝ) :
    ∃ c : Champ P V, c.t = t ∧ (∀ i, ∃ j, c.block i = r.block j) ∧
      c.block c.sel.1 = r.block r.sel.1 ∧
      ∀ {Y : Type} [AddCommGroup Y] [Module K0 Y] (S : (b : Block P V) → Set (b.Index → Y)),
        c.prize S = r.prize S := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin r.Var
  obtain ⟨m, ⟨k⟩⟩ := Finite.exists_equiv_fin r.Row
  let g : (Σ i, (r.block (e.symm i)).Index) ≃ r.Index :=
    Equiv.sigmaCongrLeft (β := fun i => (r.block i).Index) e.symm
  let p := (Pen.select K0 g.symm).seq r.equations
  let c : Champ P V :=
    ⟨n, fun i => r.block (e.symm i), m, fun i => p.coeff (k.symm i), t, g.symm r.sel⟩
  refine ⟨c, rfl, fun i => ⟨_, rfl⟩, ?_, ?_⟩
  · exact congrArg (fun x => r.block x.1) (g.apply_symm_apply r.sel)
  intro Y _ _ S
  have ep (x : r.Index → Y) : p.write (x ∘ g) = r.equations.write x := by
    change r.equations.write ((x ∘ g) ∘ g.symm) = _
    simp [Function.comp_def]
  have sel (x : r.Index → Y) : (x ∘ g) c.sel = x r.sel :=
    congrArg x (g.apply_symm_apply r.sel)
  ext z
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨x, rfl⟩ : ∃ x, y = x ∘ g :=
      ⟨y ∘ g.symm, by ext; simp⟩
    refine ⟨x, ⟨?_, ?_⟩, (sel _).symm.trans he⟩
    · intro i
      obtain ⟨j, rfl⟩ := e.symm.surjective i
      exact hy.mem j
    · funext i
      obtain ⟨j, rfl⟩ := k.symm.surjective i
      rw [← ep, Pen.write_sum]
      exact hy.eqn j
  · rintro ⟨x, ⟨hx, h⟩, he⟩
    refine ⟨x ∘ g, ⟨fun i => hx (e.symm i), fun i => ?_⟩, (sel _).trans he⟩
    exact (Pen.write_sum p _ (k.symm i)).symm.trans (congrFun ((ep x).trans h) _)

end Race
end Race

variable [Division] [TorsionData]

abbrev Challenge (P V : Type) :=
  Query K0 (fun b : {b : Block P V // b.Valid} => b.1.Index) Unit

lemma contest (q : Challenge P V) (i : Bool) (p : P) (w : ℝ × ℝ) (t : Bool → ℝ) :
    ∃ c : Champ P V, c.t = t ∧ (∀ j, (c.block j).Valid) ∧
      c.block c.sel.1 = ⟨i, p, w, none⟩ ∧
      ∀ {Y : Type} [AddCommGroup Y] [Module K0 Y] (S : (b : Block P V) → Set (b.Index → Y)),
        c.prize S = q.run (fun b => S b.1) ∩ S ⟨i, p, w, none⟩ := by
  let b : Option q.Var → Block P V
    | none => ⟨i, p, w, none⟩
    | some j => (q.block j).1
  let J := Σ j, (b j).Index
  let sel : J := ⟨none, ()⟩
  let inj : q.Coord → J := fun c => ⟨some c.1, c.2⟩
  let test : Pen K0 J (Option q.Row) := {
    write := fun x j =>
      Option.elim j (q.output.write (x ∘ inj) () - x sel)
        (q.condition.write (x ∘ inj))
    natural := by
      intro A B _ _ _ _ f x j
      cases j with
      | none =>
        rw [Option.elim_none, Option.elim_none, map_sub]
        exact congrArg (· - _) (q.output.natural f (x ∘ inj) ())
      | some j => exact q.condition.natural f (x ∘ inj) j }
  let r : Race P V := {
    Var := Option q.Var
    block := b
    Row := Option q.Row
    equations := test
    sel := sel }
  obtain ⟨c, ht, hb, hs, hpr⟩ := r.compile t
  refine ⟨c, ht, ?_, hs, ?_⟩
  · intro j
    obtain ⟨k, hk⟩ := hb j
    rw [hk]
    cases k with
    | none => rintro _ ⟨⟩
    | some k => exact (q.block k).2
  intro Y _ _ S
  rw [hpr]
  ext z
  constructor
  · rintro ⟨x, ⟨hx, h⟩, he⟩
    refine ⟨⟨x ∘ inj, ⟨fun j => hx (some j), funext fun j => congrFun h (some j)⟩,
      funext fun | () => (sub_eq_zero.mp (congrFun h none)).trans he⟩, ?_⟩
    rw [show z = fun j => x ⟨none, j⟩ from funext fun | () => he.symm]
    exact hx none
  · rintro ⟨⟨x, ⟨hx, h⟩, he⟩, hz⟩
    let y : J → Y
      | ⟨none, j⟩ => z j
      | ⟨some k, j⟩ => x ⟨k, j⟩
    refine ⟨y, ⟨?_, ?_⟩, rfl⟩
    · rintro (_|j)
      · exact hz
      · exact hx j
    · funext j
      cases j with
      | none => exact sub_eq_zero.mpr (congrFun he ())
      | some j => exact congrFun h j

end OAI.NumberTheory.Langlands.BlochKato.TP.Spike
