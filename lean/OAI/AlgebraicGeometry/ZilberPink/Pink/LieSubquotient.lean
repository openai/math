module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.UnipotentRadical

/-!
# Rational plates on the Lie algebra

Coordinate models of a quotient. Use pivot minor lemma of `OAI.NumberTheory.Transcendence.Groups.RSys.Rational`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
variable {G : QGrp}

structure LieCoordinates (A : Submodule ℂ G.lie) where
  n : FI
  π : G.lie →ₗ[ℂ] n → ℂ
  lift : (n → ℂ) →ₗ[ℂ] G.lie
  mem (v) : lift v ∈ A
  π_lift (v) : π (lift v) = v
  lift_π {X} : X ∈ A → lift (π X) = X
  π_gal (σ X) : π (G.lieGal σ X) = twist σ (π X)
  lift_gal (σ v) : lift (twist σ v) = G.lieGal σ (lift v)

lemma exists_panel (A : Submodule ℂ G.lie)
    (h : ∀ σ, ∀ X ∈ A, G.lieGal σ X ∈ A) :
    Nonempty (LieCoordinates A) := by
  let f : G.lie →ₗ[ℂ] G.n × G.n → ℂ :=
    ⟨⟨fun X i => X.val i.1 i.2,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have inj : Function.Injective f :=
    fun _ _ e => Subtype.ext (Matrix.ext fun i j => congrFun e (i,j))
  have rat : DefinedOver ℚ (A.map f : Set (G.n × G.n → ℂ)) := by
    rintro σ - _ ⟨X,hX,rfl⟩
    exact ⟨_,h σ X hX,rfl⟩
  obtain ⟨M,I,mr,-,range,pivot⟩ := rat.exists_mat_pivot (Fintype.card_fin _).symm
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let L := g.comp M.mulVecLin
  have e (v) : L v ∈ A ∧ f (L v) = M *ᵥ v := by
    obtain ⟨X,hX,hf⟩ := range.le (LinearMap.mem_range_self M.mulVecLin v)
    have el : L v = X := (congrArg g hf).symm.trans (DFunLike.congr_fun hg X)
    exact ⟨el.symm ▸ hX,(congrArg f el).trans hf⟩
  let n := Fin (Module.finrank ℂ (A.map f))
  let π : G.lie →ₗ[ℂ] n → ℂ :=
    ⟨⟨fun X i => f X (I i),fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have pl (v) : π (L v) = v := by
    change (fun i => f (L v) (I i)) = _
    rw [(e v).2]
    change (M.submatrix I _root_.id) *ᵥ v = v
    rw [pivot,one_mulVec]
  refine ⟨⟨FI.of n,π,L,fun v => (e v).1, pl, ?_, fun _ _ => rfl, ?_⟩⟩
  · intro X hX
    obtain ⟨v,hv⟩ := range.ge ⟨X,hX,rfl⟩
    rw [← inj ((e v).2.trans hv), pl]
  · intro σ v
    apply inj
    change f _ = twist σ (f (L v))
    rw [(e _).2,(e v).2,twist_matrix_mulVec,mr σ (.rat _)]

/-- Coordinates on Lie T modulo Lie S, both normal in G. -/
structure LieSubquotient (T S : G.QSub) where
  le : S ≤ T
  normal : T.Normal
  lower : S.Normal
  n : FI
  π : G.lie →ₗ[ℂ] n → ℂ
  lift : (n → ℂ) →ₗ[ℂ] G.lie
  mem (v) : lift v ∈ T.skin
  π_lift (v) : π (lift v) = v
  ker {X} : X ∈ T.skin → (π X = 0 ↔ X ∈ S.skin)
  π_gal (σ X) : π (G.lieGal σ X) = twist σ (π X)
  lift_gal (σ v) : lift (twist σ v) = G.lieGal σ (lift v)

lemma plate_exists {T S : G.QSub} (ht : T.Normal) (hs : S.Normal) (hle : S ≤ T) :
    Nonempty (LieSubquotient T S) := by
  obtain ⟨p⟩ := exists_panel S.skin fun σ X => (S.gal_skin σ X).mpr
  obtain ⟨q⟩ := exists_panel (T.skin ⊓ p.π.ker) fun σ X h => ⟨(T.gal_skin σ X).mpr h.1, by
    change _ ∈ p.π.ker; rw [LinearMap.mem_ker,p.π_gal,LinearMap.mem_ker.mp h.2,twist_zero]⟩
  refine ⟨⟨hle,ht,hs,q.n,q.π.comp (LinearMap.id - p.lift.comp p.π),
    q.lift, fun v => (q.mem v).1,?_,?_,?_,q.lift_gal⟩⟩
  · intro v
    simp [LinearMap.mem_ker.mp (q.mem v).2,q.π_lift]
  · intro X hX
    have e := q.lift_π (X := X - p.lift (p.π X)) ⟨sub_mem hX (QSub.skin_mono hle (p.mem _)), by
      change _ ∈ p.π.ker; rw [LinearMap.mem_ker,map_sub,p.π_lift,sub_self]⟩
    change q.π (X - p.lift (p.π X)) = 0 ↔ _
    exact ⟨fun h => by rw [h,map_zero,eq_comm,sub_eq_zero] at e; exact e.symm ▸ p.mem _,
      fun h => by rw [p.lift_π h,sub_self,map_zero]⟩
  · simp [p.π_gal,p.lift_gal,← map_sub,q.π_gal]
