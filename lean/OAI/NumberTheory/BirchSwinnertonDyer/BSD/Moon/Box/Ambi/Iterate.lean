module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Ambi.Diagonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Criteria

/-!
# Extending ambidexterity along a chart presentation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open CategoryTheory

namespace Box

variable {p : Nat.Primes} {X Y : Land}

namespace Ambi

/-- Existence of an adjunction unit relating compact pushforward
to twisted pullback, for a given map and dimension. -/
def Witness (v : Y.Inv p) (d : ℤ) (f : X ⟶ Y) : Prop :=
  ∃ η : (A : Box X) → Primary p A → (A ⟶ pull f (twist v d (K! f A))),
    (∀ A a, Cocart f (η A a) (2 * d)) ∧
    (∀ A B a b (g : A ⟶ B),
      η A a ≫ pb f (Tate v d ◁[p] km f g) = g ≫ η B b)

namespace Witness

variable {f : X ⟶ Y}

private theorem et (v : Y.Inv p) (hf : Et f) (s : SepMap f) : Witness v 0 f := by
  let u := K_et v hf s
  let z {A} (a : Primary p A) := untwist v 0 (K! f A) rfl ≫ u.go a
  have {A} (a : Primary p A) : IsIso (z a) :=
    have := isIso_untwist v 0 rfl (a.K f)
    by unfold z; infer_instance
  refine ⟨fun A a => lunit hf A ≫ pb f (inv (z a)), fun A a =>
    (cocartLeft hf A).base₀ ((deg_untwist ..).compR (u.deg a)).inv₀,
    fun A B a b g => ?_⟩
  rw [← cancel_mono (pb f (z b)), Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, ← pb_comp, ← pb_comp, ← pb_comp, IsIso.inv_hom_id, pb_id,
    Category.comp_id, ← lunit_nat]
  unfold z
  rw [untwist_natural_assoc, u.natural a, ← Category.assoc _ (u.go a),
    IsIso.inv_hom_id_assoc]

private theorem projective (v : Y.Inv p) (hf : IsP f) : Witness v 1 f := by
  let u := K_proper v hf.proper
  obtain ⟨x,hx⟩ := hf
  choose η h using fun A a => span v hx a ((cartR f A).base₀ (u.deg a))
  refine ⟨η, fun A a => (h A a).cocart, fun A B a b g =>
    (h A a).natural (h B b) ?_⟩
  rw [← Category.assoc, ← pb_comp, u.natural a, pb_comp, Category.assoc,
    Category.assoc, rev_nat]

variable {Z : Land} {g : Y ⟶ Z}

private theorem comp {v : Z.Inv p} {d e : ℤ}
    (h : Witness (v.pull g) d f) (h' : Witness v e g)
    (kg : Compact g) (kfg : Compact (f ≫ g)) :
    Witness v (d+e) (f ≫ g) := by
  obtain ⟨η,c,n⟩ := h
  obtain ⟨ε,c',n'⟩ := h'
  let u := K_comp v kg kfg
  let T := Tate (v.pull g) d
  let R := Tate v (d+e)
  let z {A} (a : Primary p A) := twistAdd v d e _ ≫ (R ◁[p] inv (u.go a))
  let t {A} (a : Primary p A) :
      twist (v.pull g) d (K! f A) ⟶ pull g (twist v (d+e) (K! (f ≫ g) A)) :=
    (T ◁[p] ε _ (a.K f)) ≫ pb g (z a)
  refine ⟨fun A a => η A a ≫ pb f (t a), fun A a => ?_, fun A B a b w => ?_⟩
  · rw [mul_add]
    apply Cocart.comp _ (c A a)
    exact ((c' _ (a.K f)).twist v d (a.K f)).base₀ ((deg_twistAdd ..).compR
      ((u.deg a).inv₀.whiskerLeft p _))
  · have zn :
        (Tate v d ◁[p] Tate v e ◁[p] km g (km f w)) ≫ z b =
          z a ≫ (R ◁[p] km (f ≫ g) w) := by
      unfold z
      rw [twistAdd_natural_assoc, Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp,
        u.inv_natural a b]
    have tn :
        (T ◁[p] km f w) ≫ t b =
          t a ≫ pb g (R ◁[p] km (f ≫ g) w) := by
      unfold t
      erw [← Category.assoc, ← whiskerLeft_comp, ← n' _ _ (a.K f), whiskerLeft_comp,
        ← pb_whiskerLeft (A := Tate v d) g _,
        Category.assoc, Category.assoc, ← pb_comp, ← pb_comp, zn]
    erw [Category.assoc, comp_pb f g, ← pb_comp, ← tn, pb_comp,
      ← Category.assoc, n A B a b, Category.assoc]

theorem chart {m : ℕ} (v : Y.Inv p) (h : Chart m f) :
    Witness v m f := by
  induction m generalizing Y with
  | zero => simpa using et v h.et h.sepMap
  | succ m ih =>
    obtain ⟨P,g,f₁,hg,hf,rfl⟩ := h.stepP
    rw [Nat.cast_succ]
    exact (ih (v.pull g) hf).comp (projective v hg) hg.proper.compact h.compact

end Witness
end Ambi
end Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
