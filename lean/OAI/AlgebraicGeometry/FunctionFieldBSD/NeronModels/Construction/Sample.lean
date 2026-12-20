module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Vertical
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Interp
public import OAI.NumberTheory.Transcendence.Geo.Point.Power

/-! Evaluating stalk functions at samples. -/

@[expose] public section
noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

open SFT

variable {B : Base} {X : SFT B.X} {z : X.X} {n : ℕ}
scoped instance [Smooth X.π] : Smooth (X.power n).π := by
  induction n with
  | zero => exact inferInstanceAs (Smooth (𝟙 B.X))
  | succ n ih => exact inferInstanceAs (Smooth (X.prod (X.power n)).π)

scoped instance [Smooth X.π] (i : Fin n) : Smooth (X.powerProj i).hom := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact inferInstanceAs (Smooth (fst X (X.power n)).hom)
    · have := ih j
      exact inferInstanceAs (Smooth ((snd X (X.power n)).hom ≫ (X.powerProj j).hom))

variable {R T : Type} [CommRing R] [CommRing T] {s : B.X.pt R} {t : B.X.pt T}
variable {x : (X.power n).pt s} {φ : Fin n → X.X.Os z →+* R}

/-- A sample reads the given point. -/
def Reads (x : (X.power n).pt s) (φ : Fin n → X.X.Os z →+* R) : Prop :=
  ∀ i, (X.X.ptOs z).map (φ i) = ((X.powerProj i).pt x).val

lemma Reads.map (r : Reads x φ) (c : R →+* T) (h : s.map c = t) :
    Reads (mv c h x) (fun i => c.comp (φ i)) := by
  intro i
  rw [pt_mv, mv_val, ← Scheme.pt.map_map, r]

lemma Reads.unique (r : Reads x φ) {φ' : Fin n → X.X.Os z →+* R}
    (r' : Reads x φ') : φ = φ' :=
  funext fun i => Scheme.ptOs_map_injective _ ((r i).trans (r' i).symm)

lemma Reads.base (r : Reads x φ) (i) : (osBase z).map (φ i) = s := by
  rw [osBase, ← Scheme.pt.pt_map, r]
  exact ((X.powerProj i).pt x).property

lemma reads_make (h : ∀ i, (osBase z).map (φ i) = s) :
    ∃ x : (X.power n).pt s, Reads x φ :=
  ⟨powerPt (fun i => mv _ (h i) (osPt z)),fun i => by rw [powerPt_proj]; rfl⟩

variable [IsLocalRing R]

lemma Reads.center (r : Reads x φ) (tz : FibTop X.π z)
    (h : s.support = X.π z) (i : Fin n) :
    loc ((X.powerProj i).pt x) = z :=
  tz ((Scheme.pt.support_ptOs z).ge.trans (by
    rw [loc, ← r i]
    exact Scheme.pt.specializes_support_map ..)) (by rw [base_loc,h])

lemma exists_reads (h : ∀ i, loc ((X.powerProj i).pt x) = z) :
    ∃ φ : Fin n → X.X.Os z →+* R, Reads x φ :=
  ⟨_,fun i => Scheme.pt.ptOs_map_evalOs' _ z (h i)⟩

lemma Reads.stalk (r : Reads x φ) (tz : FibTop X.π z)
    (h : s.support = X.π z) {a : (X.power n).X} (e : loc x = a) :
    ∃ ψ : Fin n → X.X.Os z →+* (X.power n).X.Os a,
      Reads (osPt a) ψ ∧
      ∀ w, x.val.evalOs' a e (delta ψ w) = delta φ w := by
  obtain ⟨ψ,u⟩ := exists_reads (x := osPt a) (z := z)
    (fun i => by rw [loc_pt, loc_osPt, ← e, ← loc_pt, r.center tz h])
  obtain ⟨c,f⟩ := mv_osPt x e
  have k := u.map _ c
  rw [f] at k
  exact ⟨ψ,u,fun w => by rw [map_delta,k.unique r]⟩

/-- One sample attaining a unit determinant. -/
def Sample (z : X.X) (w : Fin n → X.X.Os z) : Prop :=
  ∃ a : (X.power n).X, (X.power n).π a = X.π z ∧
    ∃ ψ, Reads (osPt a) ψ ∧ IsUnit (delta ψ w)

lemma Reads.sample (r : Reads x φ) (tz : FibTop X.π z)
    (h : s.support = X.π z) {w : Fin n → X.X.Os z} (d : IsUnit (delta φ w)) :
    Sample z w := by
  obtain ⟨ψ,u,e⟩ := r.stalk tz h rfl
  have hs : x.val.support = loc x := rfl
  have : IsLocalHom (x.val.evalOs' (loc x) hs) := inferInstance
  rw [← e, isUnit_map_iff] at d
  exact ⟨_,(base_loc x).trans h,ψ,u,d⟩

omit [IsLocalRing R] in
lemma top_sample (tz : FibTop X.π z) (n : ℕ) :
    ∃ a : (X.power n).X, (X.power n).π a = X.π z ∧ FibTop (X.power n).π a ∧
      ∃ ψ : Fin n → X.X.Os z →+* (X.power n).X.Os a, Reads (osPt a) ψ := by
  let x := powerPt (fun _ : Fin n => osPt z)
  obtain ⟨a,e,h,ta⟩ := exists_fibTop (X.power n).π (loc x)
  rw [base_loc,support_osBase] at h
  refine ⟨a,h,ta, exists_reads fun i => ?_⟩
  rw [loc_pt, loc_osPt]
  apply tz _ (by rw [over_apply,h])
  have := fmap_le (X.powerProj i).hom e
  simpa only [← loc_pt,x,powerPt_proj,loc_osPt] using this

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
