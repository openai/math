module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Square
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Trans
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total

/-!
# Building squares from natural isomorphisms

`viaModel` given a functor modeling the horizontal maps S
at the ultrapower level (e.g. `UP.map`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP.Square
open Filter Arr

variable {ι : Type*} {κ : Type*} [Small.{1} ι] [Small.{1} κ] [UPTheory]
variable {U : Ultrafilter ι} {V : Ultrafilter κ}
variable {C : ι → Sheet} {C' : κ → Sheet}
variable [∀ i, (C i).Length] [∀ i, (C' i).Length]
variable {D D' : Sheet}

variable {φ : κ → ι}
variable {F : (UP U C).Map D} {G : (UP V C').Map D'}
variable {S : ∀ i, (C (φ i)).Map (C' i)} {T : D.Map D'}


structure Model (φ : κ → ι) (S : ∀ i, (C (φ i)).Map (C' i))
    (R : (UP U C).Map (UP V C')) : Prop where
  tendsto : Tendsto φ V U
  fits {X} : Fits U X → Fits V (fun i => (S i).ob (X (φ i)))
  ob {X} : Fits U X →
    R.ob (UP.ob U X) = UP.ob V (fun i => (S i).ob (X (φ i)))
  arr {f} : FitsArr U f →
    R.arr (UP.arr U f) = UP.arr V (fun i => (S i).arr (f (φ i)))

theorem model_map {C' : ι → Sheet} [∀ i, (C' i).Length] [∀ i, (C i).Reg]
    (U : Ultrafilter ι)
    (S : ∀ i, (C i).Map (C' i)) [∀ i, (S i).Total] [∀ i, (S i).PP] [Uniform U S] :
    Model id S (UP.map U S) where
  tendsto := tendsto_id
  fits := Fits.ob S
  ob := map_ob S
  arr := map_arr S

variable [T.Total] [G.Total]
variable {R : (UP U C).Map (UP V C')} [R.Total]

def viaModel (M : Model φ S R)
    (θ : (G.comp R).Trans (T.comp F)) (h : θ.IsIso) :
    Square φ F G S T where
  tendsto := M.tendsto
  bind l := {
    fits := M.fits l.fits
    dom := by wt
    iso := T.arr l.iso ⊚ θ.app (UP.ob U l.src)
    iso_on := by
      rw [← M.ob l.fits]
      have := l.iso_on
      wt
    isIso := by
      have := l.isIso
      have := l.iso_on
      have := h (UP.ob U l.src) (by wt)
      wt
  }
  natural {l m f g} a := by
    refine Map.UPLink.arr_of_square ?_ ?_ ?_
    · change ∀ᶠ i in V, (S i).arr _ :ₒ (S i).ob _ ⟶ (S i).ob _
      exact (M.tendsto.eventually a.host).mono fun i hi => by wt
    · change _ = T.ob l.tgt
      have := a.on
      wt
    · change T.arr g ⊚ (T.arr l.iso ⊚ θ.app _) =
          (T.arr m.iso ⊚ θ.app _) ⊚ _
      have t := a.on
      have s : UP.arr U f :ₒ UP.ob U l.src ⟶ UP.ob U m.src := a.up_on
      have := l.iso_on
      have := m.iso_on
      have e := θ.natural_on s (by wt) (by wt)
      simp only [Map.comp_arr] at e
      rwₒ [← M.arr a.fits, ← comp_assoc, ← T.arr_compT, a.square, T.arr_compT,
        comp_assoc, e, ← comp_assoc]

theorem iso_viaModel (M : Model φ S R)
    (θ : (G.comp R).Trans (T.comp F)) (h : θ.IsIso) (l : F.UPLink) :
    ((viaModel M θ h).send l).iso = T.arr l.iso ⊚ θ.app (UP.ob U l.src) := rfl

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP.Square
