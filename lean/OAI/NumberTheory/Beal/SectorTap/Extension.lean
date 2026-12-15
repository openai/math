module

public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws

public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.SectorTap

open Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {A : Env X} {B : Env Y}

/-- Extend an environment, with auxiliary readings `e` in the extension.
A comparison of original readings may be carried out upstairs given `e`,
paying error `δ`. -/
structure Extension (A : Env X) (f : Y → X)
    (e : Read L (fun _ => B)) (δ : ℝ) : Prop where
  loc : B.Local A f
  ub {r s : Read L (fun _ => A)} {d : Asymptotic u} :
    (r.comap (fun _ => f)).UB (s.comap (fun _ => f) ⊔ e) d →
    r.UB s (d + Asymptotic.const u δ)
  bound {r s : Read L (fun _ => A)} {d : Asymptotic u} :
    (r.comap (fun _ => f)).Bound (s.comap (fun _ => f) ⊔ e) d →
    r.Bound s (d + Asymptotic.const u δ)

namespace Extension

variable {f : Y → X} {e : Read L (fun _ => B)} {δ : ℝ}
variable {W : World L} {y : W.Val (fun _ => Y)}

theorem loc_ev (h : Extension A f e δ) : ∀ᶠ _ in (u : Filter ι), B.Local A f :=
  .of_forall fun _ => h.loc

theorem sees (h : Extension A f e δ)
    {r : Read L (fun _ => A)} :
    W.Sees (r.comap (B := fun _ => B) (fun _ => f)) y ↔
      W.Assigns (fun _ => B) y ∧ W.Sees r (fun i w => f (y i w)) :=
  World.sees_comap (.of_forall fun _ => h.loc)

theorem sees_sup (h : Extension A f e δ)
    {r : Read L (fun _ => A)} :
    W.Sees (r.comap (fun _ => f) ⊔ e) y ↔
      W.Sees r (fun i w => f (y i w)) ∧ W.Sees e y := by
  rw [World.sees_sup, h.sees]
  exact ⟨fun ⟨⟨_,a⟩,b⟩ => ⟨a,b⟩, fun ⟨a,b⟩ => ⟨⟨b.assigns,a⟩,b⟩⟩

theorem ub_of_le (h : Extension A f e δ)
    {r s : Read L (fun _ => A)}
    (hle : ∀ (W : World L) (y : W.Val (fun _ => Y)), W.Sees e y →
      W.Sees s (fun i w => f (y i w)) → W.Sees r (fun i w => f (y i w))) :
    r.UB s (Asymptotic.const u δ) := by
  rw [← zero_add (Asymptotic.const _ _)]
  refine h.ub <| Read.ub_zero <| Read.le_iff.mpr fun W y => ?_
  rw [h.sees_sup, h.sees]
  exact fun ⟨hs,he⟩ => ⟨he.assigns, hle W y he hs⟩

theorem comp [Finite Z] [Nonempty Z] {C : Env Z} {g : Z → Y}
    {e' : Read L (fun _ => C)} {δ' : ℝ}
    (h : Extension A f e δ) (k : Extension B g e' δ') :
    Extension A (fun z => f (g z)) (e.comap (fun _ => g) ⊔ e') (δ' + δ) where
  loc := h.loc.comp k.loc
  ub {r s d} hyp := by
    rw [map_add, ← add_assoc]
    refine h.ub <| k.ub ?_
    rwa [Read.comap_sup k.loc_ev, Read.comap_comap h.loc_ev k.loc_ev,
      Read.comap_comap h.loc_ev k.loc_ev, sup_assoc]
  bound {r s d} hyp := by
    rw [map_add, ← add_assoc]
    refine h.bound <| k.bound ?_
    rwa [Read.comap_sup k.loc_ev, Read.comap_comap h.loc_ev k.loc_ev,
      Read.comap_comap h.loc_ev k.loc_ev, sup_assoc]

/-- Fresh-variable trick for the shadow lemma. Attach a tap of a difference
(or any function allowing recovery of the fresh variable given old ones). -/
theorem fresh_tap (L : Series u) (J : Sector) (p : Plane) {I : Sector}
    (g : X × Y → Z) (hg : (A.prod (Env.atom J Y)).Typed I g)
    (hr : ∀ x, Function.Injective (fun y => g (x,y)))
    (hδ : I.width (fun r => max (temp r p) 0) * Real.log (Set.range g).ncard
          - J.width (fun r => max (temp r p) 0) * Real.log (Nat.card Y) ≤ δ) :
    Extension A Prod.fst (Read.tap p (fun _ => g) :
      Read L (fun _ => A.prod (Env.atom J Y))) δ := by
  let E := Read.tap p (fun _ => g) (L := L) (A := fun _ => A.prod (Env.atom J Y))
  let D := Read.tap p (fun _ => id) (L := L) (A := fun _ => A)
  let T := Read.tap p (fun _ => id) (L := L) (A := fun _ => Env.atom J Y)
  let price := I.width (fun r => max (temp r p) 0) * Real.log (Set.range g).ncard
  have he : E.UB ⊥ (Asymptotic.const u price) := by
    simpa [Asymptotic.mk_const] using Read.tap_ub (L := L) p 0 (.of_forall fun _ => hg)
  have hc : Asymptotic.const u price - T.cost ≤ Asymptotic.const u δ := by
    unfold T
    rw [Read.cost_tap_atom, Asymptotic.mk_const, ← map_sub]
    exact Asymptotic.const_le.mpr hδ
  have ht : T.right (fun _ => A) ≤ E ⊔ D.left _ := by
    unfold Read.right Read.left T D
    unfold E
    rw [Read.comap_tap (.of_forall fun _ => Env.local_snd),
      Read.comap_tap (.of_forall fun _ => Env.local_fst)]
    refine Read.le_iff.mpr fun W z => ?_
    simp only [World.sees_sup, World.sees_tap, id_eq]
    rintro ⟨⟨ha, he⟩, -, hd⟩
    refine ⟨ha, (he.pair hd).of_factors <| .of_forall fun i w v h => hr (z i w).1 ?_⟩
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact h₁.trans (by rw [h₂])
  exact ⟨Env.local_fst,
    fun h => (Read.ub_fresh he ht h).weaken (add_le_add le_rfl hc),
    fun h => (Read.bound_fresh he.bound ht h).weaken (add_le_add le_rfl hc)⟩

end Extension
end OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
