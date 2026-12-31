module

public import OAI.GroupTheory.Langlands.GC.Restriction
public import OAI.GroupTheory.Langlands.GC.Criterion

/-!
# Across a cover
-/

public section

namespace OAI.GroupTheory.Langlands.GC

variable {G J : Type} [Group G] [TopologicalSpace G] [Group J] [TopologicalSpace J]

/-- Compatibility of localization data up to conjugacy, with coverage of all
double cosets. No disjointness or isomorphism to stabilizers required. -/
structure Routes (L : Loc G) (W : Loc J) (j : Incl J G) where
  v : W.I → L.I
  g : W.I → G
  compat (w) : ∃ u : W.J w →ₜ* L.J (v w),
    ∀ x, g w * L.r (v w) (u x) = j.r (W.r w x) * g w
  cover (i a) : ∃ w b t, v w = i ∧ j.r b * g w * L.r i t = a

variable [IsTopologicalGroup G]
  {L : Loc G} {W : Loc J} {j : Incl J G} {M : GMod J}

namespace Routes

variable (R : Routes L W j)
include R

theorem detect {A : GMod G} (f : GMod.Hom (A.res j.r) M) {i}
    (h : Function.Injective (W.locH M i)) {x} (hx : L.locH A i x = 0) :
    f.H i (A.resH j.r i x) = 0 := by
  apply h
  rw [map_zero]
  funext w
  obtain ⟨u,hu⟩ := R.compat w
  have hz : A.resH ((L.r (R.v w)).comp u) i x = 0 := by
    rw [← GMod.resH_comp,← L.locH_val,hx]
    exact map_zero _
  have he : A.resH (j.r.comp (W.r w)) i x = 0 :=
    A.resH_zero_conj _ _ (R.g w) i x hu hz
  have h' : (A.res j.r).resH (W.r w) i (A.resH j.r i x) = 0 :=
    (GMod.resH_comp ..).trans he
  rw [W.locH_val,GMod.resH_map,h',map_zero]
  rfl

theorem loc_co (i) (h : Function.Injective (W.locH M i)) :
    Function.Injective (L.locH (j.co M) i) :=
  (injective_iff_map_eq_zero _).mpr fun _ hx ↦
    (j.shapiro M i).injective ((R.detect (j.eval M) h hx).trans (map_zero _).symm)

theorem detected (h : Detected W M) : Detected L (j.co M) :=
  ⟨R.loc_co 1 h.one,R.loc_co 2 h.two⟩

theorem loc_retract {p : ℕ} {D : GMod G} (X : DM p D) (k : Kills p X.A)
    (tb : (X.B.res j.r).Triv) (tm : ((D.tor p).res j.r).Triv)
    (h : Function.Injective (W.locH ((D.tor p).res j.r) 1))
    (r : j.Retract X.B) :
    Function.Injective (L.locH X.B 1) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ r.injective 1 (tb.ext fun u ↦ ?_)
  rw [map_zero,map_zero]
  apply X.dual.right
  intro a
  let f : GMod.Hom (X.B.res j.r) ((D.tor p).res j.r) :=
    ⟨(X.e.mul a).codRestrict _ (X.kills_mul k a),continuous_of_discreteTopology,
      fun _ _ ↦ by rw [tb,tm]⟩
  have e := tb.ev_map tm f u (X.B.resH j.r 1 z)
  rw [R.detect f h hz,map_zero] at e
  exact congrArg Subtype.val e.symm

theorem card_zero [Finite W.I] [Finite M] :
    Nat.card (L.P (j.co M) 0) ≤ Nat.card M ^ Nat.card W.I := by
  let B i := (j.co M).res (L.r i)
  let b i := ((B i).h0Equiv.toAddMonoidHom)
  let f : L.P (j.co M) 0 →+ (W.I → M) := by
    exact AddMonoidHom.pi fun w ↦
      (j.val M (R.g w)).comp <| (B (R.v w)).invariants.subtype.comp <|
        (b (R.v w)).comp (Pi.evalAddMonoidHom _ (R.v w))
  rw [← Nat.card_fun]
  refine Nat.card_le_card_of_injective f ((injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_)
  funext i
  change x i = 0
  apply (B i).h0Equiv.injective
  rw [map_zero]
  refine Subtype.ext (funext fun c ↦ ?_)
  obtain ⟨w,u,t,rfl,e⟩ := R.cover i (j.rep c)
  let y := b (R.v w) (x _)
  change y.val c = 0
  have hy : (j.co M).ρ (L.r (R.v w) t) y.val = y.val := y.2 t
  have hz : j.val M (R.g w) y.val = 0 := congrFun hx w
  rw [← j.val_rep M c y.val,← e,← j.val_act,hy,j.val_left,hz,map_zero]

end Routes

end OAI.GroupTheory.Langlands.GC
