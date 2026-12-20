module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.DualPad
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Arrow
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Tiny
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.Interpolation
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Point
/-!
# Dual numbers, testers and vector lemmas
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer DualNumber

variable {p : ℕ} {T D S : Type} [CommRing T] [CommRing D] [CommRing S]

lemma zero_map (z : (p : T) = 0) (φ : T →+* S) : (p : S) = 0 := by
  rw [← map_natCast φ,z,map_zero]

lemma zero_dual (z : (p : T) = 0) : (p : T[ε]) = 0 := zero_map z (algebraMap T _)

lemma Reduction.test {ρ : T →+* S} (h : Reduction p ρ) : WTest p S :=
  .of_char h.kill

lemma exists_reduction (p : ℕ) (T : Type) [CommRing T] :
    ∃ (S : Type) (_ : CommRing S) (ρ : T →+* S), Reduction p ρ :=
  ⟨_,_,_,.mk_modPower p T⟩

lemma reg_dual (h : IsRegular (p : T)) : IsRegular (p : T[ε]) := by
  let : Module.Free T T[ε] := inferInstanceAs (Module.Free T (T × T))
  exact regular_flat h T[ε]

lemma GoodTest.dual (h : GoodTest p T) : GoodTest p T[ε] :=
  ⟨h.wc.dualNumber,reg_dual h.regular⟩

variable {ρ : T →+* S}

variable {I : Type}

lemma Reduction.vSurj (h : Reduction p ρ) (x : I → S) : ∃ y : I → T, ρ ∘ y = x := by
  choose y hy using fun i => h.surjective (x i)
  exact ⟨y,funext hy⟩

lemma Reduction.vDiv (h : Reduction p ρ) {x : I → T} (e : ρ ∘ x = 0) :
    ∃ y : I → T, x = p • y := by
  choose y hy using fun i => h.eq_zero.mp (show ρ (x i) = 0 from congrFun e i)
  exact ⟨y,by funext i; simp [hy]⟩

lemma reg_vec (h : IsRegular (p : T)) {x y : I → T} (e : p • x = p • y) : x = y := by
  funext i
  apply h.left
  simpa using congrFun e i

/-- ε times a vector. -/
def ep : (I → T) →+ (I → T[ε]) where
  toFun v i := .inr (v i)
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

@[simp] lemma ep_apply (v : I → T) (i : I) : ep v i = .inr (v i) := rfl

lemma ep_inj : Injective (ep (I := I) (T := T)) :=
  fun _ _ e => funext fun i => congrArg TrivSqZeroExt.snd (congrFun e i)

lemma map_ep (φ : T →+* S) (x : I → T) : mapCoeff φ ∘ ep x = ep (φ ∘ x) := by
  ext <;> simp

lemma ep_eq (x : I → T) : ep x = (ε : T[ε]) • (algebraMap T T[ε] ∘ x) := by
  ext <;> simp

lemma exists_ep {x : I → T[ε]} (e : red T ∘ x = 0) : ∃ y, x = ep y :=
  ⟨fun i => (x i).snd,funext fun i => TrivSqZeroExt.ext (congrFun e i) rfl⟩

def rightV : (I → T) →ₗ[T] (I ⊕ I → T) where
  toFun := Sum.elim 0
  map_add' _ _ := by funext i; cases i <;> simp
  map_smul' _ _ := by funext i; cases i <;> simp

@[simp] lemma rightV_inl (v : I → T) (i : I) : rightV v (.inl i) = 0 := rfl
@[simp] lemma rightV_inr (v : I → T) (i : I) : rightV v (.inr i) = v i := rfl

lemma rightV_inj : Injective (rightV (I := I) (T := T)) :=
  fun _ _ e => funext fun i => congrFun e (.inr i)

lemma map_rightV (φ : T →+* S) (v : I → T) :
    φ ∘ rightV v = rightV (φ ∘ v) := by funext i; cases i <;> simp

lemma ep_rightV (v : I → T) : ep (rightV v) = rightV (ep v) := by funext i; cases i <;> simp

lemma Base.thick (X : Base p) {s : X.R →+* T} {a : X.K →+* T} (e : s = a.comp X.π) :
    thickOver s = (thickOver a).comp X.π := by subst s; rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
