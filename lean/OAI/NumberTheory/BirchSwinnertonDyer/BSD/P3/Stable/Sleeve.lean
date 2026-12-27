module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Depth.Net
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.RailTest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.ReadThread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Epic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Regular

/-!
# The roof: if given by a system with subdivision, propagates automatically
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars

attribute [local instance] Abelian.hasFiniteBiproducts

open BirchSwinnertonDyer.CategoryTheory.Subobject (MapsTo)

variable {C : Type*} [Category* C] [Abelian C]
variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
variable {A B : Sample p}

namespace Depth

variable (T : Depth p C) {K : Subtype p ⥤ C} (α : K ⟶ T.L)
  [m : ∀ a, Mono (α.app a)] (roof : ∀ a, T.J a ⊤ = Subobject.mk (α.app a))

include roof
variable {t : Thread p}

/-- Roof values on the legs suffice for roof value on any receiver. -/
private lemma roof_receiver (k : Reading K t) (r : Reading T.L t)
    (a : Subtype p) (s : t.Sends a.val) : MapsTo (r.proj a s) (T.net r ⊤) (T.J a ⊤) := by
  have factor (i) : ∃ g, g ≫ α.app (t.piece i) = (T.net r ⊤).arrow ≫ r.π i := by
    have h := T.maps_π r ⊤ i
    rw [roof, Subobject.mapsTo_iff_factors, Subobject.mk_factors_iff] at h
    exact h
  choose u eq using factor
  let legs : (t.eval K).Legs (T.net r ⊤) :=
    ⟨u, fun i => by
      change u _ ≫ K.map _ = u _ ≫ K.map _
      apply (cancel_mono (α.app (t.overlap i))).mp
      rw [Category.assoc, Category.assoc, α.naturality, α.naturality,
        ← Category.assoc, ← Category.assoc (u i.succ), eq, eq,
        Category.assoc, Category.assoc, Reading.π_map, Reading.π_map]⟩
  obtain ⟨f,lift⟩ := k.core.lift_exists legs
  have lift' i : f ≫ k.π i = u i := lift i
  have through : f ≫ k.send r le_rfl α = (T.net r ⊤).arrow := by
    refine r.hom_ext fun i => ?_
    rw [Category.assoc]
    erw [Reading.send_proj, ← Category.assoc]
    exact (congrArg (· ≫ _) (lift' i)).trans (eq i)
  rw [roof, Subobject.mapsTo_iff_factors, Subobject.mk_factors_iff]
  refine ⟨f ≫ k.proj a s, ?_⟩
  rw [← through, Category.assoc, Category.assoc, Reading.send_proj]
  rfl

lemma roof_guarded {b} (hp : Habitat b p) (hk : Subdivision K) [LinearOrder ι]
    (j : Join A B) : T.Guarded ⊤ ⊤ j := by
  intro R x y f
  change MapsTo ((R.read x).res (R.read y) (j.mono f.le))
    (T.net (R.read x) (T.weight ⊤ ⊤ x)) (T.net (R.read y) (T.weight ⊤ ⊤ y))
  rw [weight_top, weight_top, mapsTo_net]
  obtain ⟨k⟩ := Reading.nonempty hp hk (j.art x)
  intro i
  rw [Reading.res_π]
  exact T.roof_receiver α roof k _ _ _

end Depth

section Root

variable [LinearOrder ι] {b : Base ι G} {ℓ : ℝ} {bw : ι → ℝ}

lemma DraftInsert.transport {X Y : Subtype p ⥤ C}
    (h : DraftInsert X ℓ bw) (e : X ≅ Y) : DraftInsert Y ℓ bw :=
  fun J i _ _ _ r n hn => (h i r n hn).of_iso
    ((cubeFr J).cochainFunctor.mapIso (Functor.isoWhiskerLeft i.stars e))

/-- Test a depth-cap by the system presenting it. -/
lemma Mark.examine {X Y : Subtype p ⥤ C} (m : Mark X) (hp : Habitat b p)
    (hx : Subdivision X)
    (hy : AcyclicShrink Y) (d : DraftInsert Y ℓ bw)
    (i : ∀ a, Y.obj a ⟶ X.obj a)
    [mu : ∀ a, Mono (i a)]
    (at_mark : ∀ a, m.spot a = Subobject.mk (i a))
    (nat : ∀ {a b} (f : a ⟶ b), Y.map f ≫ i b = i a ≫ X.map f) :
    EpicShrink m.diagram ∧ DraftInsert m.diagram ℓ bw := by
  have app (a) : ∃ t : Y.obj a ≅ m.spot a, t.hom ≫ (m.spot a).arrow = i a := by
    rw [at_mark]
    exact ⟨(Subobject.underlyingIso _).symm, Subobject.underlyingIso_arrow (i a)⟩
  choose u eq using app
  let e : Y ≅ m.diagram := NatIso.ofComponents u fun {a b} f => by
    apply (cancel_mono (m.spot b).arrow).mp
    erw [Category.assoc, eq, nat, Category.assoc, m.arrow.naturality f, ← Category.assoc, eq]
  refine ⟨(hy.transport e).epic hp ?_, d.transport e⟩
  intro a h
  change IsZero (Subobject.underlying.obj (m.spot a))
  exact IsZero.of_mono (m.spot a).arrow (hx.empty a h)

end Root

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
