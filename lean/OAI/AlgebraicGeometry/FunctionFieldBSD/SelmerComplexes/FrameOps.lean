module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.FrameAPI

/-!
# Operations on frames
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Frame

open OAI.NumberTheory.Transcendence Cx

variable {F : Frame} {G : Frame}

abbrev fib (f : F.Hom G) : Frame where
  ar := fiber f.ar
  geo := fiber f.geo
  Φ := fiber.map _ _ f.phi.symm
  res := fiber.map _ _ f.res.symm
  comm := by rw [fiber.map_comp]; congr 1; exact F.comm; exact G.comm

abbrev shift (F : Frame) (i : ℤ) : Frame where
  ar := F.ar.shift i
  geo := F.geo.shift i
  Φ := F.Φ.shift i
  res := F.res.shift i
  comm := congrArg (·.shift i) F.comm

def fibInc (f : F.Hom G) : (G.shift (-1)).Hom (fib f) where
  ar := fiber.ι _
  geo := fiber.ι _
  res := fiber.map_ι _ _ f.res.symm
  phi := fiber.map_ι _ _ f.phi.symm

def fibProj (f : F.Hom G) : (fib f).Hom F where
  ar := fiber.π _
  geo := fiber.π _
  res := rfl
  phi := rfl

lemma fib_exact (f : F.Hom G) : ShortExact (fibInc f) (fibProj f) :=
  ⟨fiber.shortExact _, fiber.shortExact _⟩

private lemma qiso_of_zero {X : Cx} {Y : Cx} {f : X ⟶ₖ Y} (hx : X.Acyclic) (hy : Y.Acyclic) :
    f.Qiso := by
  intro i
  have := hx i
  have := hy i
  exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩

lemma good_of_acyclic (ha : F.ar.Acyclic) (hg : F.geo.Acyclic) : F.Good := by
  have e : F.hs.Qiso := qiso_of_zero ha (fiber.acyclic_iff.mpr (qiso_of_zero hg hg))
  intro n _
  unfold Cx.Hom.mf
  exact fiber.qiso_map _ e e

lemma Good.shift_neg_one (hf : F.Good) : (F.shift (-1)).Good :=
  (fib_exact (F := F) (G := F) ⟨.id _, .id _, rfl, rfl⟩).left
    (good_of_acyclic
      (fiber.acyclic_iff.mpr Cx.Hom.qiso_id)
      (fiber.acyclic_iff.mpr Cx.Hom.qiso_id)) hf

lemma good_fib (f : F.Hom G) (hf : F.Good) (hg : G.Good) : (fib f).Good :=
  (fib_exact f).mid hg.shift_neg_one hf

abbrev both (X : Bool → Frame) : Frame where
  ar := pi fun v => (X v).ar
  geo := pi fun v => (X v).geo
  Φ := pi.map fun v => (X v).Φ
  res := pi.map fun v => (X v).res
  comm := by
    ext i x v
    exact congrArg (fun f => f.f i (pi.eval v x)) (X v).comm

private def inFalse (X : Bool → Cx) : X false ⟶ₖ pi X :=
  pi.lift (Bool.rec (.id _) 0)

private lemma both_ses (X : Bool → Cx) : Cx.ShortExact (inFalse X) (pi.π X true) where
  inj _ _ _ h := congrArg (pi.eval false) h
  exact _ x := by
    constructor
    · intro h
      refine ⟨pi.eval false x, pi.ext ?_⟩
      rintro (_|_)
      · rfl
      · exact h.symm
    · rintro ⟨y,rfl⟩
      rfl
  surj _ y := ⟨pi.mk (Bool.rec 0 y), rfl⟩

lemma good_both (X : Bool → Frame) (h : ∀ v, (X v).Good) : (both X).Good := by
  let f : (X false).Hom (both X) :=
    { ar := inFalse (fun v => (X v).ar)
      geo := inFalse (fun v => (X v).geo)
      res := by
        ext i x (_|_)
        · rfl
        · exact map_zero ((X true).res.f i)
      phi := by
        ext i x (_|_)
        · rfl
        · exact map_zero ((X true).Φ.f i) }
  let g : (both X).Hom (X true) := ⟨pi.π _ _, pi.π _ _, rfl, rfl⟩
  exact (show ShortExact f g from
    ⟨both_ses (fun v => (X v).ar), both_ses (fun v => (X v).geo)⟩).mid (h _) (h _)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Frame
