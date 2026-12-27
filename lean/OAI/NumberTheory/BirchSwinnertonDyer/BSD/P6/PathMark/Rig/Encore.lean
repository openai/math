module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig.Show
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rect

/-!
# The equations on restriction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig

open Plate Cord Function
open scoped TensorProduct

open Common TruncPath Mesh Dia
open scoped Common.Analytic

section
variable {R S : Type} [CommRing R] [CommRing S]
variable {k₁ k₂ : Type} [CommRing k₁] [CommRing k₂]
variable {a : k₁ →+* R} {a' : k₂ →+* S} {σ : k₁ →+* k₂}
variable (r : BaseRect a a' σ) (x : S →+* Qbar)
variable {e : meshAlg.V → k₁ →+* ℂ} {e' : meshAlg.V → k₂ →+* ℂ}
    {h : ∀ v, (place (x.comp r.ρ) v).comp a = e v}
    (h' : ∀ v, (place x v).comp a' = e' v)
    (patch : ∀ v, (e' v).comp σ = e v)

variable {m t j : ℤ} {b : Beat m}
    {D F A : Dia (QP R)} {f : F ⟶ᵈ D} {c : ConeView f A}
    {U : Cord meshAlg} {π : FMap U (unit meshAlg)}

lemma motionBC {Y : Type} [TopologicalSpace Y] {y : Y}
    (ρ : R →+* S) (σ : Param S Y) (p : Path y y) :
    (D.bc ρ).motion σ ℚ p = D.motion (σ.pre ρ) ℚ p := by rfl

lemma shiftBC (D : Dia (QP R)) (h : ∀ v, (place (x.comp r.ρ) v).comp a = e v)
    (v p n) :
    shift a' e' x h' (D.bc r.ρ) v p n =
    shift a e (x.comp r.ρ) h D v (p.map (r.continuous_go (patch v))) n := by
  unfold shift
  rewrite [motionBC]
  exact congrArg (fun f => f.sliceQ n) (D.motion_pull (.spec a (e v)) ℚ _ (r.continuous_go (patch v)) p)

lemma restBC (F : Dia (QP R)) (h : ∀ v, (place (x.comp r.ρ) v).comp a = e v)
    (v n y) :
    rest a' e' x h' (F.bc r.ρ) v n ((r.pullTotal (patch v) F).sliceQ n y) =
      rest a e (x.comp r.ρ) h F v n y :=
  r.toFiber_pullTotal_slice (D := F) (patch v) n (lead a' e' x h' v) y

-- Package the fibers, including arrows, to do the transfer
-- as much as possible via a single definitional equality.
structure Cargo where
  B : Cord meshAlg
  B' : Cord meshAlg
  F : Cord meshAlg
  F' : Cord meshAlg
  A : Cord meshAlg
  f : FMap B F
  cap : FMap A B
  bd : FMap F' A

abbrev dock (x : R →+* Qbar) (t j : ℤ) {D F A : Dia (QP R)} {f : F ⟶ᵈ D} (c : ConeView f A) :
    Cargo :=
  ⟨band D x t (j+1), band D x t j, band F x t (j+1), band F x t j,
    band A x t (j+1),
    fun v => row x f v _, fun v => row x c.ι v _,
    fun v => ((c.π.pt (place x v)).B ℚ).sliceMapQ j (j+1) rfl⟩

lemma dock_bc (ρ : R →+* S) (t j) (c : ConeView f A) :
    dock x t j (c.map (QP.baseChange ρ)) = dock (x.comp ρ) t j c := by rfl

lemma Piece.congr
    {B B₀ F F₀ A B' B₀' F' F₀' A' : Cord meshAlg}
    {f cap bd d u L g h}
    (k : Piece b U π B B₀ F F₀ A f cap bd d u L g h)
    {L' : meshAlg.V → Type}
    (φ : ∀ v, L' v → L v)
    {f' : FMap B' F'} {cap' : FMap A' B'} {bd' : FMap F₀' A'}
    {d' : FMap (unit meshAlg) F₀'} {u' : FMap U F'}
    {g' : ∀ v, L' v → Module.End ℚ (A' v)}
    {h' : ∀ v, L' v → Module.End ℚ (B' v)}
    (E : Cargo.mk B' B₀' F' F₀' A' f' cap' bd' =
      Cargo.mk B B₀ F F₀ A f cap bd)
    (hd : ∀ v z, d' v z ≍ d v z)
    (hu : ∀ v z, u' v z ≍ u v z)
    (hg : ∀ v z, g' v z ≍ g v (φ v z))
    (hh : ∀ v z, h' v z ≍ h v (φ v z)) :
    Nonempty (Piece b U π B' B₀' F' F₀' A' f' cap' bd' d' u' L' g' h') := by
  cases E
  simp only [heq_eq_eq] at hd hu hg hh
  have : d' = d := funext fun v => LinearMap.ext (hd v)
  have : u' = u := funext fun v => LinearMap.ext (hu v)
  subst d' u'
  exact ⟨⟨k.S,fun v z => by rw [hg,hh]; exact k.steps v _,k.van,k.gen,k.star,k.lift⟩⟩

lemma transfer {d u} (k : SetPiece a e (x.comp r.ρ) h b t j (j+1) rfl D c U π d u) :
    Nonempty (SetPiece a' e' x h' b t j (j+1) rfl
      (D.bc r.ρ) (c.map (QP.baseChange r.ρ)) U π
      (fun v => (r.pullTotal (patch v) F).sliceQ j ∘ₗ d v)
      (fun v => (r.pullTotal (patch v) F).sliceQ (j+1) ∘ₗ u v)) := by
  unfold SetPiece at k ⊢
  refine Piece.congr k (fun v p => p.map (r.continuous_go (patch v))) ?_ ?_ ?_ ?_ ?_
  · exact dock_bc x r.ρ t j c
  · exact fun v z => heq_of_eq (restBC r x h' patch F h v j (d v z))
  · exact fun v z => heq_of_eq (restBC r x h' patch F h v (j+1) (u v z))
  · exact fun v p => heq_of_eq (shiftBC r x h' patch A h v p (j+1))
  · exact fun v p => heq_of_eq (shiftBC r x h' patch D h v p (j+1))

end

variable {R S : Type} [CommRing R] [CommRing S] {m : ℤ}
variable {a : ℚ →+* R} {ha : a.Smooth}
variable {a' : Qbar →+* S} (ha' : a'.Smooth) [(QP.spec a' ha').AffCurve]

/-- Performance upon restriction to any pointed affine curve over Qbar. -/
theorem playAux {b : Beat m} {k : ℚ} {W U : Cord meshQ} {ι π test}
    (h : ReadyQ a ha b k W U ι π test)
    (r : BaseRect a a' (placeQ ())) (x : (Sch.spec a').pt (.id Qbar))
    (hm : 1 ≤ m.toNat)
    (d : Split (H := W.algRes) (U := U.algRes) (fun _ => ι) (fun _ => π)) :
    Audible (P := specPath a' ha' placeAlg m.toNat x x)
      b (fun _ => centered)
      (d.hue (fun v =>
        (Sing.head _ hm).flip ∘ₗ r.pullBase (show (arch (placeAlg v)).comp (placeQ ()) =
          archQ from Subsingleton.elim _ _) ∘ₗ test) k) := by
  obtain ⟨t,j,_,rfl,D,F,A,f,c,line,u,tf,td,ta,hu,cup,sets⟩ := h
  have patch (v) : (moon v).comp (placeQ ()) = archQ := Subsingleton.elim _ _
  obtain ⟨s⟩ := transfer r x.1 (ok _ x) patch (sets _).some
  refine perform (test := fun v => r.pullBase (patch v) ∘ₗ test)
    (scale := k) (x := x) ha' d s
    (fun v => r.threaded (patch v) tf)
    (fun v => r.threaded (patch v) td)
    (fun v => r.threaded (patch v) ta) ?_ ?_ hm
  · intro v y
    have p := r.pullTotal_baseCup (patch v) F (k • (test y).val) (line 1).val
    rw [map_rat_smul (Sing.bPull ..)] at p
    exact (congrArg (r.pullTotal (patch v) F) (cup y)).trans p
  · exact (r.cord_pullTotal_slice ha ha' placeQ placeAlg (fun _ => ())
      (fun _ => Subsingleton.elim _ _) F _ _).comp (Cord.Hom.restrict hu (toQ placeAlg))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig
