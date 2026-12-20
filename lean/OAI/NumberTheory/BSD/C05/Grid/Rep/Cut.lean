module

public import OAI.NumberTheory.BSD.C05.Grid.Rep.Basic

/-!
# Cut lattice and maps for diagrams

These definitions are pointwise those of `OAI.NumberTheory.ShaFiniteness.Stage`. No hypotheses on
the stage required except `C.Full` for infinite meets/joins.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C05.Rep
open ShaFiniteness Stage

variable {Q : Shape} {C : Stage} {D E F : Rep Q C}

namespace Cut

lemma ext_app {U V : D.Cut} (h : ∀ i, U.app i = V.app i) : U = V := Cut.ext <| funext h

lemma map_mem (U : D.Cut) {i j} (a) (h : Q.Has i a j) {x} (hx : x ∈ U.app i) :
    D.map a h x ∈ U.app j :=
  U.closed a h ((D.map a h).map_mem hx)

instance : PartialOrder D.Cut where
  le U V := ∀ i, U.app i ≤ V.app i
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k i := le_trans (h i) (k i)
  le_antisymm _ _ h k := ext_app fun i => (h i).antisymm (k i)

lemma le_def {U V : D.Cut} : U ≤ V ↔ ∀ i, U.app i ≤ V.app i := Iff.rfl

instance : BoundedOrder D.Cut where
  top := ⟨fun _ => ⊤, fun _ _ => le_top⟩
  bot := ⟨fun _ => ⊥, fun _ _ => by rw [Obj.Hom.map_bot]⟩
  le_top _ _ := le_top
  bot_le _ _ := bot_le

instance : Lattice D.Cut where
  sup U V := ⟨fun i => U.app i ⊔ V.app i, fun a h => by
    rw [Obj.Hom.map_sup]
    exact sup_le_sup (U.closed a h) (V.closed a h)⟩
  inf U V := ⟨fun i => U.app i ⊓ V.app i, fun a h => le_inf
    (le_trans ((D.map a h).map_mono inf_le_left) (U.closed a h))
    (le_trans ((D.map a h).map_mono inf_le_right) (V.closed a h))⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h k i := sup_le (h i) (k i)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h k i := le_inf (h i) (k i)

@[simp] lemma bot_app (i) : (⊥ : D.Cut).app i = ⊥ := rfl
@[simp] lemma top_app (i) : (⊤ : D.Cut).app i = ⊤ := rfl

@[simp] lemma sup_app (U V : D.Cut) (i) : (U ⊔ V).app i = U.app i ⊔ V.app i := rfl
@[simp] lemma inf_app (U V : D.Cut) (i) : (U ⊓ V).app i = U.app i ⊓ V.app i := rfl

variable [C.Full]

instance : InfSet D.Cut where
  sInf s := ⟨fun i => sInf ((·.app i) '' s), fun a h => by
    apply le_sInf
    rintro _ ⟨U, hU, rfl⟩
    exact le_trans ((D.map a h).map_mono (sInf_le ⟨U, hU, rfl⟩)) (U.closed a h)⟩

instance : SupSet D.Cut where
  sSup s := ⟨fun i => sSup ((·.app i) '' s), fun a h => by
    apply ((D.map a h).gc _ _).mpr
    apply sSup_le
    rintro _ ⟨U, hU, rfl⟩
    exact Obj.Hom.map_le.mp <| le_trans (U.closed a h) (le_sSup ⟨U, hU, rfl⟩)⟩

lemma sInf_app (s : Set D.Cut) (i) : (sInf s).app i = sInf ((·.app i) '' s) := rfl
lemma sSup_app (s : Set D.Cut) (i) : (sSup s).app i = sSup ((·.app i) '' s) := rfl

instance : CompleteLattice D.Cut where
  isLUB_sSup s := by
    refine ⟨?_, ?_⟩
    · intro U hU i; rw [sSup_app]; exact le_sSup ⟨U, hU, rfl⟩
    · intro U hU i
      rw [sSup_app]
      apply sSup_le
      rintro _ ⟨V, hV, rfl⟩
      exact hU hV i
  isGLB_sInf s := by
    refine ⟨?_, ?_⟩
    · intro U hU i; rw [sInf_app]; exact sInf_le ⟨U, hU, rfl⟩
    · intro U hU i
      rw [sInf_app]
      apply le_sInf
      rintro _ ⟨V, hV, rfl⟩
      exact hU hV i

lemma iInf_app {ι : Sort*} (U : ι → D.Cut) (i) :
    (⨅ j, U j).app i = ⨅ j, (U j).app i := by
  rw [iInf, iInf, sInf_app, ← Set.range_comp]
  rfl

lemma iSup_app {ι : Sort*} (U : ι → D.Cut) (i) :
    (⨆ j, U j).app i = ⨆ j, (U j).app i := by
  rw [iSup, iSup, sSup_app, ← Set.range_comp]
  rfl

end Cut

namespace Hom

variable (φ : D ⟶ᵣ E)

@[implicit_reducible] def map (U : D.Cut) : E.Cut where
  app i := (φ.app i).map (U.app i)
  closed a h := by
    rw [← Obj.Hom.comp_map, ← φ.naturality a h, Obj.Hom.comp_map]
    exact (φ.app _).map_mono (U.closed a h)

@[implicit_reducible] def comap (V : E.Cut) : D.Cut where
  app i := (φ.app i).comap (V.app i)
  closed a h := by
    apply Obj.Hom.map_le.mpr
    simp only [Obj.Hom.mem_comap, φ.naturality_apply]
    intro x hx
    exact V.map_mem a h hx

-- Do not mark [simp]: reverse rewriting might also be useful
-- e.g. for avoiding defeq costs.
lemma map_app (U : D.Cut) (i) : (φ.map U).app i = (φ.app i).map (U.app i) := rfl
lemma comap_app (V : E.Cut) (i) : (φ.comap V).app i = (φ.app i).comap (V.app i) := rfl

@[implicit_reducible] def ker : D.Cut := φ.comap ⊥
@[implicit_reducible] def range : E.Cut := φ.map ⊤

lemma ker_app (i) : φ.ker.app i = (φ.app i).ker := rfl
lemma range_app (i) : φ.range.app i = (φ.app i).range := rfl

lemma map_le {φ : D ⟶ᵣ E} {U : D.Cut} {V : E.Cut} :
    φ.map U ≤ V ↔ U ≤ φ.comap V :=
  forall_congr' fun i => (φ.app i).gc _ _

lemma gc : GaloisConnection φ.map φ.comap := fun _ _ => map_le

lemma map_mono : Monotone φ.map := φ.gc.monotone_l
lemma comap_mono : Monotone φ.comap := φ.gc.monotone_u

@[simp] lemma map_bot : φ.map ⊥ = ⊥ := φ.gc.l_bot
@[simp] lemma comap_top : φ.comap ⊤ = ⊤ := φ.gc.u_top
@[simp] lemma comap_bot : φ.comap ⊥ = φ.ker := rfl
@[simp] lemma map_top : φ.map ⊤ = φ.range := rfl

lemma map_sup (U W : D.Cut) : φ.map (U ⊔ W) = φ.map U ⊔ φ.map W := φ.gc.l_sup
lemma comap_inf (V Z : E.Cut) : φ.comap (V ⊓ Z) = φ.comap V ⊓ φ.comap Z := φ.gc.u_inf

lemma ker_eq_bot {φ : D ⟶ᵣ E} : φ.ker = ⊥ ↔ φ.Injective := by
  constructor
  · intro h i
    rw [← Obj.Hom.ker_eq_bot, ← ker_app, h]
    rfl
  · intro h
    exact Cut.ext_app fun i => Obj.Hom.ker_eq_bot.mpr (h i)

lemma range_eq_top {φ : D ⟶ᵣ E} : φ.range = ⊤ ↔ φ.Surjective := by
  constructor
  · intro h i
    rw [← Obj.Hom.range_eq_top, ← range_app, h]
    rfl
  · intro h
    exact Cut.ext_app fun i => Obj.Hom.range_eq_top.mpr (h i)

lemma map_inf_comap (U : D.Cut) (V : E.Cut) :
    φ.map (U ⊓ φ.comap V) = φ.map U ⊓ V :=
  Cut.ext_app fun i => (φ.app i).map_inf_comap _ _

lemma comap_sup_map (V : E.Cut) (U : D.Cut) :
    φ.comap (V ⊔ φ.map U) = φ.comap V ⊔ U :=
  Cut.ext_app fun i => (φ.app i).comap_sup_map _ _

lemma map_comap (V : E.Cut) : φ.map (φ.comap V) = φ.range ⊓ V :=
  Cut.ext_app fun i => (φ.app i).map_comap _
lemma comap_map (U : D.Cut) : φ.comap (φ.map U) = φ.ker ⊔ U :=
  Cut.ext_app fun i => (φ.app i).comap_map _

@[simp] lemma id_map (U : D.Cut) : D.id.map U = U :=
  Cut.ext_app fun i => Obj.Hom.id_map (U.app i)
@[simp] lemma id_comap (U : D.Cut) : D.id.comap U = U := rfl

lemma comp_map (ψ : E ⟶ᵣ F) (φ : D ⟶ᵣ E) (U : D.Cut) :
    (ψ.comp φ).map U = ψ.map (φ.map U) :=
  Cut.ext_app fun i => Obj.Hom.comp_map (ψ.app i) (φ.app i) _
lemma comp_comap (ψ : E ⟶ᵣ F) (φ : D ⟶ᵣ E) (W : F.Cut) :
    (ψ.comp φ).comap W = φ.comap (ψ.comap W) := rfl

lemma exact_iff {φ : D ⟶ᵣ E} {ψ : E ⟶ᵣ F} : φ.Exact ψ ↔ φ.range = ψ.ker :=
  ⟨fun h => Cut.ext_app h, fun h i => congrArg (fun U : E.Cut => U.app i) h⟩

end Hom
end OAI.NumberTheory.BSD.C05.Rep
