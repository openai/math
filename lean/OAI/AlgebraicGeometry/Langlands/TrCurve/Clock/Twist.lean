module

public import OAI.AlgebraicGeometry.Langlands.TrCurve.Clock
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.KStep

/-!
Twisting the Frobenius action via monodromy.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.TrCurve.Clock
open EtaleTheory CategoryTheory NumberTheory.Langlands.AG.Space
variable {S : Site} {Y X : Spc} (c : Clock S Y)

def along (g : X ⟶ Y) (j : X ⟶ S.space c.p.probe) (e : g = j ≫ c.p.x)
    (z : S.Pt X) : c.p.Step (z.map g) :=
  ⟨z.x ≫ j, by erw [Category.assoc, ← e]; rfl⟩

private theorem along_natural (g : X ⟶ Y) (j : X ⟶ S.space c.p.probe)
    (e : g = j ≫ c.p.x) {z w : S.Pt X} (r : Journey z w) :
    (along c g j e z).journey.trans (r.push g) =
      (along c g j e w).journey := by
  subst g
  let t (z : S.Pt X) : Site.Pt.Step (.origin c.p.probe) (z.map j) := ⟨(z.map j).x,rfl⟩
  have e (z) : along c _ j rfl z = (t z).map c.p.x := rfl
  erw [e z, e w, Site.Pt.Step.map_journey, Site.Pt.Step.map_journey]
  have := ((Site.Radial.probe c.p.probe).journeys (.origin _) (w.map j)).2
  exact congrArg (Journey.push · c.p.x) (Subsingleton.elim
    ((t z).journey.trans (r.push j)) (t w).journey)

variable {f : X ⟶ Y}

abbrev entry (z : S.Pt (pb f c.p.x)) := along c _ _ (pb.condition f c.p.x) z

/-- Image of a loop on X at the clock point, using z for a canonical
choice of transport. -/
def back (z : S.Pt (pb f c.p.x)) :
    Loop (z.map (pb.fst f c.p.x)) →* Loop c.p where
  toFun a := ((entry c z).journey.trans (a.push f)).trans (entry c z).journey.symm
  map_one' := by
    apply Journey.ext
    intro A h x
    exact ((entry c z).journey.map h).symm_apply_apply x
  map_mul' a b := by
    apply Journey.ext
    intro A h x
    let E := (entry c z).journey.map h
    let g := (a.push f).map h
    let y := (b.push f).map h (E x)
    change E.symm (g y) = E.symm (g (E (E.symm y)))
    erw [E.apply_symm_apply]

theorem continuous_back (z : S.Pt (pb f c.p.x)) : Continuous (c.back z) := by
  exact Journey.continuous_trans (Journey.continuous_trans continuous_const
    (Journey.continuous_push _)) continuous_const

theorem back_vertical {z : S.Pt (pb f c.p.x)} (r : Loop z) :
    c.back z (r.push (pb.fst f c.p.x)) = 1 := by
  apply Eq.trans (congrArg (Journey.trans · (entry c z).journey.symm)
    (along_natural c _ _ (pb.condition ..) r))
  apply Journey.ext
  intro A h x
  exact ((entry c z).journey.map h).symm_apply_apply x

theorem back_spin {z : S.Pt (pb f c.p.x)} (r : Journey z (z.map (c.spin f))) :
    c.back z (r.push (pb.fst f c.p.x)) = c.turn.journey := by
  apply Eq.trans (congrArg (fun r' : Journey c.p (z.map (pb.fst f c.p.x ≫ f)) =>
      r'.trans (entry c z).journey.symm)
    (along_natural c _ _ (pb.condition ..) r))
  change ((c.turn.trans (entry c z)).journey.trans _) = _
  erw [Site.Pt.Step.journey_trans]
  apply Journey.ext
  intro A h x
  exact ((entry c z).journey.map h).symm_apply_apply (c.turn.journey.map h x)

variable {c} {z : S.Pt (pb f c.p.x)}

theorem twist_one (hp : S.PathBase (pb f c.p.x)) {A B : Sh S X}
    (hA : A.FinLisse) (hB : B.FinLisse) (a : A.Hom A)
    (i : A.pt (z.map (pb.fst f c.p.x)) →+ B.pt (z.map (pb.fst f c.p.x)))
    (hi : Function.Bijective i)
    (h0 : ∀ γ, c.back z γ = 1 → ∀ u, γ.map hB (i u) = i (γ.map hA u))
    (h1 : ∀ γ, c.back z γ = c.turn.journey →
      ∀ u, γ.map hB (i u) = i (a.pt _ (γ.map hA u))) :
    ∃ t : (A.pull (pb.fst f c.p.x)).Hom (B.pull (pb.fst f c.p.x)),
      t.pt z = i ∧ t.Bijective ∧ t.comp (a.pull _) = t.pull (c.spin f) := by
  have ha := hA.pull (pb.fst f c.p.x)
  have hb := hB.pull (pb.fst f c.p.x)
  obtain ⟨t,e⟩ := hp.full ha hb (p := z) i fun r => h0 _ (back_vertical c r)
  subst i
  refine ⟨t, rfl, hp.bijective ha hb hi, hp.faithful ha hb z ?_⟩
  let r := hp.route z (z.map (c.spin f))
  apply AddMonoidHom.ext
  rintro x
  obtain ⟨u, rfl⟩ := (r.map ha).surjective x
  exact (h1 _ (back_spin c r) u).symm.trans (r.natural ha hb t u)

theorem twist {ℓ : ℕ} (hp : S.PathBase (pb f c.p.x)) {A B : Adic ℓ S X}
    (hA : ∀ n, (A.obj n).FinLisse) (hB : ∀ n, (B.obj n).FinLisse) (a : A.Hom A)
    (i : (A.pt (z.map (pb.fst f c.p.x))).Hom (B.pt (z.map (pb.fst f c.p.x))))
    (hi : i.Bijective)
    (h0 : ∀ γ, c.back z γ = 1 → ∀ n u,
      γ.map (hB n) (i.app n u) = i.app n (γ.map (hA n) u))
    (h1 : ∀ γ, c.back z γ = c.turn.journey → ∀ n u,
      γ.map (hB n) (i.app n u) = i.app n ((a.app n).pt _ (γ.map (hA n) u))) :
    Nonempty (c.Twist f A a B) := by
  choose t he hb h using fun n => twist_one hp (hA n) (hB n) (a.app n) (z := z) (i.app n)
    (hi n) (fun γ e => h0 γ e n) (fun γ e => h1 γ e n)
  have comm (n) : ((B.step n).pull _).comp (t (n+1)) =
      (t n).comp ((A.step n).pull _) := by
    apply hp.faithful ((hA _).pull _) ((hB _).pull _) z
    apply AddMonoidHom.ext
    intro x
    change (B.step n).pt (z.map _) ((t _).pt _ x) = (t _).pt _ _
    erw [he, he]
    exact i.comm n x
  exact ⟨⟨⟨t, comm⟩, hb, Adic.Hom.ext (funext h)⟩⟩

end OAI.AlgebraicGeometry.Langlands.TrCurve.Clock
