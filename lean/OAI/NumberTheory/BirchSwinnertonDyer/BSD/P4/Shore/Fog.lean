module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Object
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AtlanticObj

/-!
# Observing through fog
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}

abbrev Fog (R : Realization) := RCat R.W.tameΛ .H

abbrev fogAux (R : Realization) {r} (h : r ≤ Regime.H) : RCat R.W.tameA r ⥤ Fog R :=
  RCat.up R.W.tameA h ⋙
  R.W.extendRCat .H ⋙ ICat.strong R.W.tameΛ .H ⋙ SCat.forget R.W.tameΛ .H

@[instance_reducible]
def fogAt (R : Realization) {r} (h : r ≤ Regime.H) : RCat R.W.tameA r ⥤ Fog R where
  obj X := RCat.of (X.seq.map R.W.extend.obj) ((fogAux R h).obj X).rseq
  map f := ⟨f.mat.map R.W.extend, ((fogAux R h).map f).good⟩
  map_id X := (fogAux R h).map_id X
  map_comp f g := (fogAux R h).map_comp f g

instance (R : Realization) {r} (h : r ≤ Regime.H) : (fogAt R h).Additive :=
  inferInstanceAs ((fogAux R h).Additive)
instance (R : Realization) {r} (h : r ≤ Regime.H) : (fogAt R h).Faithful :=
  inferInstanceAs ((fogAux R h).Faithful)

abbrev fog (R : Realization) := fogAt R (Regime.L_le _)
abbrev fogBase (R : Realization) := fogAt R le_rfl

@[instance_reducible] def cabin (R : Realization) : Raw R.W.Λ ⥤ Fog R := RCat.core _ _


instance (R : Realization) : (cabin R).Additive := by unfold cabin; infer_instance
instance (R : Realization) : (cabin R).Faithful := by unfold cabin; infer_instance
instance (R : Realization) : (cabin R).Full := by unfold cabin; infer_instance

variable {X : RCat R.W.tameA .L}

theorem fog_ιCore (X : RCat R.W.tameA .L) (x : X.ι) :
    (fog R).map (X.ιCore x) = ((fog R).obj X).ιCore x :=
  byLiteral (DSeq.Hom.map_ιCore ..)

theorem fog_core {U V : Raw R.A} (f : U ⟶ V) :
    (fog R).map ((RCat.core R.W.tameA .L).map f) = (cabin R).map (R.W.extend.map f) :=
  rfl

theorem fog_ιCore_ext {D : Fog R} {f g : (fog R).obj X ⟶ D}
    (e : ∀ x, (fog R).map (X.ιCore x) ≫ f = (fog R).map (X.ιCore x) ≫ g) :
    f = g :=
  RCat.ιCore_ext fun x => by rw [← fog_ιCore]; exact e x

variable {V : Type} {o : V} {h : V → ℝ}
variable {A : Atlantic o h R.W.tameA (Raw.pack _)}
variable {s : Finset V} {a : Pole V} {hs : o ∈ s}

theorem fog_embed_ext {D : Fog R} {f g : (fog R).obj (A.Γ s a hs) ⟶ D}
    (e : ∀ {b} hb (p : Covers s a b),
      (fog R).map (A.embed s a hs hb p) ≫ f = (fog R).map (A.embed s a hs hb p) ≫ g) : f = g :=
  fog_ιCore_ext fun x => by
    rw [← A.gen_embed, Functor.map_comp, Category.assoc,Category.assoc,e]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore
