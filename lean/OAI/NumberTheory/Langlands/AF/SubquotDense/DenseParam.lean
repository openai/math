module

public import OAI.NumberTheory.Langlands.AF.SubquotDense.DensityAT
public import OAI.NumberTheory.Langlands.DensityExtension
public import OAI.NumberTheory.Langlands.BiAF
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Dense extension with a parameter
-/

public section

namespace OAI.NumberTheory.Langlands.AF.SubquotDense

open scoped Ac

universe u
variable {C D E B : Ac.{u}} [Abel D] [Abel E] {F : AF C D}

/-- Lift an AT through comparisons. -/
theorem transport_at (d : F.SubquotDense) {A A' : AF C E} {H H' : AF D E}
    (e : H.Exact) (e' : H'.Exact) (a : AI (F.seq H) A) (a' : AI (F.seq H') A')
    (g : AT A A')
    (h : ∀ {X} (p : Sb (F X)), (g.app X).push ((a.app X).hom.push (H.sub p)) ≤
      (a'.app X).hom.push (H'.sub p)) :
    ∃ b : AT H H', ∀ X, b.app (F X) ≫ₐ (a'.app X).hom = (a.app X).hom ≫ₐ g.app X := by
  have s (X) (p : Sb (F X)) :
      ((a.hom.seq (g.seq a'.inv)).app X).Sends (H.sub p) (H'.sub p) := by
    rw [Mor.sends_iff_push, AT.seq_app, AT.seq_app, Mor.seq_push, Mor.seq_push,
      AI.hom_app, AI.inv_app]
    refine ((a'.app X).inv.push_mono (h p)).trans ?_
    rw [← Mor.seq_push]; simp
  obtain ⟨b, hb⟩ := d.exists_at e e' _ (fun p => s _ p)
  exact ⟨b, fun X => by simp [hb]⟩

/-- Extend a bi-additive functor exactly in one variable, given
compatible predicate action in that variable. -/
theorem exists_bi_extension [HasDenseExtensions.{u}] (d : F.SubquotDense)
    (G : BiAF C B E) (m : ∀ Y, F.pp.Hom (G.right Y).pp)
    (nat : ∀ {Y Y'} (g : Mor Y Y') {X} (p : Sb (F X)),
      (G.map (aid X) g).push (m Y p) ≤ m Y' p) :
    ∃ H : BiAF D B E, (∀ Y, (H.right Y).Exact) ∧
      ∃ i : BiAI (H.pre F (.id B)) G, ∀ Y {X} (p : Sb (F X)),
        (i.app X Y).hom.push ((H.right Y).sub p) = m Y p := by
  choose A ex a ha using fun Y => d.exists_extension (m Y)
  have step {Y Y' : B} (g : Mor Y Y') :
      ∃ b : AT (A Y) (A Y'), ∀ X, b.app (F X) ≫ₐ ((a Y').app X).hom =
        ((a Y).app X).hom ≫ₐ G.map (aid X) g :=
    d.transport_at (ex Y) (ex Y') (a Y) (a Y') (G.rightAT g)
      (by intro X p; rw [ha, ha]; exact nat g p)
  choose T hT using @step
  have test {Y Y'} (s t : AT (A Y) (A Y'))
      (h : ∀ X, s.app (F X) ≫ₐ ((a Y').app X).hom =
        t.app (F X) ≫ₐ ((a Y').app X).hom) (U) :
      s.app U = t.app U := by
    have : s = t := d.at_ext (ex Y) (ex Y')
      (fun X => ((a Y').app X).hom_monic.cancel.mp (h X))
    rw [this]
  have Tid (Y U) : (T (aid Y)).app U = aid _ :=
    test (T _) (AT.id _) (by intro X; simp [hT]; exact Mor.seq_aid _) U
  have Tseq {Y Y' Y'' : B} (f : Mor Y Y') (g : Mor Y' Y'') (U) :
      (T (f ≫ₐ g)).app U = (T f).app U ≫ₐ (T g).app U := by
    refine test _ ((T f).seq (T g)) (fun X => ?_) U
    rw [hT, AT.seq_app, Mor.seq_assoc, hT, ← Mor.seq_assoc, hT, Mor.seq_assoc,
      ← G.map_seq, Mor.aid_seq]
  have Tadd {Y Y' : B} (f g : Mor Y Y') (U) :
      (T (f + g)).app U = (T f).app U + (T g).app U := by
    refine test _ (T f + T g) (fun X => ?_) U
    rw [hT, AT.add_app, Mor.add_seq, hT, hT, ← Mor.seq_add, G.map_add]
  let H := (BiAF.ofAT A T Tid Tseq Tadd).flip
  let j (Y) : AI (A Y) (H.right Y) := ⟨fun _ => .refl _, by
    intro U V f
    change (A Y).map f ≫ₐ aid _ = aid _ ≫ₐ (T (aid Y)).app U ≫ₐ (A Y).map f
    simp [Tid]⟩
  let i : BiAI (H.pre F (.id B)) G := ⟨fun X Y => (a Y).app X, by
    intro X X' Y Y' f g
    change ((T g).app (F X) ≫ₐ (F.seq (A Y')).map f) ≫ₐ ((a Y').app X').hom =
      ((a Y).app X).hom ≫ₐ G.map f g
    rw [Mor.seq_assoc, (a Y').natural, ← Mor.seq_assoc, hT, Mor.seq_assoc]
    change _ ≫ₐ _ ≫ₐ G.map f (aid _) = _
    rw [← G.map_seq, Mor.aid_seq, Mor.seq_aid]⟩
  refine ⟨H, fun Y => (ex Y).of_iso (j Y), i, ?_⟩
  intro Y X p
  rw [← (j Y).push_sub p]
  change ((a Y).app X).hom.push ((aid _).push _) = _
  simp [ha]

end OAI.NumberTheory.Langlands.AF.SubquotDense
