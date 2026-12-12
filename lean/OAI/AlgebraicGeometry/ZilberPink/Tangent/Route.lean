module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PathAction

/-!
Ring interface for étale paths. Wrapping OAI.NumberTheory.Transcendence.Curves.Paths and EtalePathAction; some proofs
directly adapted from PeriodBounds.MarkedSystems.ArithmeticSystem. The notices for the reused proofs apply here as well.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Tangent
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open scoped unitInterval
open _root_.AlgebraicGeometry

variable {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
  {x y z : A →+* ℂ} {u v w : B →+* ℂ} {s t : D →+* ℂ}

abbrev Route (x y : A →+* ℂ) := EtalePathAction.Line x y

scoped instance pointTopology : TopologicalSpace (A →+* ℂ) :=
  .induced DFunLike.coe inferInstance

theorem continuous_points {T : Type*} [TopologicalSpace T] {g : T → (A →+* ℂ)} :
    Continuous g ↔ ∀ a, Continuous (fun t => g t a) :=
  continuous_induced_rng.trans continuous_pi_iff

def pointSeat : C(A →+* ℂ, (Sp A).pt ℂ) :=
  ⟨Sp.pt, Sp.continuous_pt (continuous_points.mp continuous_id)⟩

attribute [local instance] etaleAnFacts

def sail (p : Path x y) : Route x y := Arch.path pointSeat ⟦p⟧

theorem sail_trans (p : Path x y) (q : Path y z) :
    sail (p.trans q) = (sail p).trans (sail q) :=
  Arch.path_trans pointSeat ⟦p⟧ ⟦q⟧

theorem sail_refl (x : A →+* ℂ) :
    sail (.refl x) = .refl _ :=
  Arch.path_refl pointSeat

open CategoryTheory in
def carrier (τ : ℂ →+* ℂ) (h : τ.comp x = y) :
    EtEmbedding (EtalePathAction.seat x) (EtalePathAction.seat y) where
  hom := τ
  comm := by
    change Sp.map τ ≫ Sp.map x = Sp.map y
    rw [← Sp.map_comp, h]

def via (τ : ℂ →+* ℂ) (h : τ.comp x = y) : Route x y := (carrier τ h).path

theorem via_id (x : A →+* ℂ) :
    via (x := x) (.id ℂ) rfl = .refl _ :=
  EtEmbedding.id_path

theorem via_comp (ρ τ : ℂ →+* ℂ) (h : τ.comp x = y) (k : ρ.comp y = z) :
    via (ρ.comp τ) (x := x) (y := z) (by rw [RingHom.comp_assoc,h,k]) =
      (via τ h).trans (via ρ k) :=
  EtEmbedding.comp_path (carrier τ h) (carrier ρ k)

open Site.FPath
theorem trans_symm_cancel (p : Route x y) (q : Route x z) :
    p.trans (p.symm.trans q) = q := by rw [← trans_assoc, trans_symm, refl_trans]
theorem symm_trans_cancel (p : Route x y) (q : Route y z) :
    p.symm.trans (p.trans q) = q :=
  trans_symm_cancel p.symm q

theorem trans_injective (p : Route x y) :
    Function.Injective (p.trans : Route y z → _) :=
  Function.LeftInverse.injective (symm_trans_cancel p)

section
variable (f : B →+* A)
  (i : x.comp f = u) (j : y.comp f = v) (k : z.comp f = w)

def compC : C(A →+* ℂ, B →+* ℂ) :=
  ⟨(·.comp f), continuous_points.mpr fun b => continuous_points.mp continuous_id (f b)⟩

include i
theorem seat : (Sp.map f).pt (Sp.pt x) = Sp.pt u := by
  cases i
  ext
  exact (Sp.map_comp x f).symm

include j

def send : Route x y → Route u v :=
  OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath _ (seat f i) (seat f j)

theorem continuous_send : Continuous (send f i j) :=
  OAI.NumberTheory.Transcendence.Curves.Paths.continuous_mapEtalePath ..

include k in
theorem send_trans (p : Route x y) (q : Route y z) :
    send f i k (p.trans q) = (send f i j p).trans (send f j k q) :=
  OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath_trans ..

theorem send_via (τ : ℂ →+* ℂ) (h : τ.comp x = y) :
    send f i j (via τ h) =
      via τ (by rw [← i, ← RingHom.comp_assoc,h,j]) :=
  OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath_embedding _ _ _ _ _ rfl

omit j in theorem send_refl : send f i i (.refl _) = .refl _ := by
  rw [← via_id, send_via, via_id]

theorem send_symm (p : Route x y) :
    send f j i p.symm = (send f i j p).symm := by
  apply trans_injective (send f i j p)
  rw [← send_trans, trans_symm, send_refl, trans_symm]

theorem send_send (g : D →+* B) (a : u.comp g = s) (b : v.comp g = t)
    (p : Route x y) :
    send g a b (send f i j p) =
      send (f.comp g)
        (by rw [← RingHom.comp_assoc,i,a])
        (by rw [← RingHom.comp_assoc,j,b]) p :=
  mapEtalePath_comp_of_eq _ _ _ (Sp.map_comp ..) _ _ _ _ _ _ _

theorem send_sail (p : Path x y) (r : Path u v) (hr : ∀ l, (p l).comp f = r l) :
    send f i j (sail p) = sail r := by
  cases i; cases j
  have : p.map (compC f).continuous = r := Path.ext <| funext hr
  subst r
  exact (OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath_arch (i := pointSeat.comp (compC f)) _ (fun _ => seat f rfl)
    (⟦p⟧ : Path.Homotopic.Quotient x y)).trans (Arch.path_map ..).symm
end

theorem send_congr {f g : B →+* A} (h : f = g) (i j i' j') (p : Route x y) :
    (send f i j p : Route u v) = send g i' j' p := by cases h; rfl

theorem send_id (p : Route x y) :
    send (.id A) rfl rfl p = p :=
  mapEtalePath_id_of_eq _ (Sp.map_id ..) _ _ _

def forget (H : Hall) : C(H.Pt, H.A →+* ℂ) :=
  ⟨(·.toRingHom), continuous_points.mpr fun _ => Sol.continuous_apply _⟩

theorem sail_forget (H : Hall) {a b : H.Pt} (p : Path a b) :
    sail (p.map (forget H).continuous) = H.sail ⟦p⟧ :=
  Arch.path_map (forget H) pointSeat ⟦p⟧

end OAI.AlgebraicGeometry.ZilberPink.Tangent
