module

public import OAI.NumberTheory.BSD.C09.Vol.Arena
public import OAI.NumberTheory.BSD.C09.Chart.IsoCut

/-! # Isomorphisms of arenas, cylinder operations

Any two arenas with the same widths are isomorphic, preserving unary
cylinders. Thus any quantity obtained from these cylinders by lattice
operations is intrinsic (e.g. section lengths; see `SectionOps`).
The arenas are not required to use the same order/bracketing of their
tensor products.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C09

variable {A : AC} [A.Tensor] {G : PhaseGroup} {T : Kernel A G}
  {ι : Type} [Finite ι]

namespace Arena

/-- An isomorphism respecting unary cylinders.

`map_cyl` states compatibility for a width-indexed family of cuts, to
avoid casts. This is no restriction (use a family with prescribed value
at a single width and arbitrary elsewhere). -/
structure Iso (a b : Arena T ι) where
  width : a.w = b.w
  e : a.X ≅ᵦ b.X
  map_cyl (i : ι) (U : (x : ℝ) → (T.tape x).Cut) :
    e.fiber.cut (a.cyl i (U (a.w i))) = b.cyl i (U (b.w i))

variable {a b c : Arena T ι}

def Iso.refl (a : Arena T ι) : a.Iso a where
  width := rfl
  e := .refl _
  map_cyl _ _ := by simp

def Iso.trans (g : a.Iso b) (h : b.Iso c) : a.Iso c where
  width := g.width.trans h.width
  e := g.e.trans h.e
  map_cyl i U := by
    rw [AC.Bundle.Iso.trans_fiber, ShaFiniteness.Stage.Obj.Iso.trans_cut, g.map_cyl i U, h.map_cyl i U]

def Iso.symm (g : a.Iso b) : b.Iso a where
  width := g.width.symm
  e := g.e.symm
  map_cyl i U := by rw [← g.map_cyl i U]; simp

def Iso.pull (g : a.Iso b) {κ : Type} [Finite κ] (σ : κ ≃ ι) :
    (a.pull σ).Iso (b.pull σ) where
  width := by simp [g.width]
  e := g.e
  map_cyl _ := g.map_cyl _

/-- Pointwise form with a cast, often useful when widths coincide defeq. -/
theorem Iso.map_cyl_cast (g : a.Iso b) (i : ι) (h : a.w i = b.w i) (U : (T.tape (a.w i)).Cut) :
    g.e.fiber.cut (a.cyl i U) = b.cyl i (h ▸ U) := by
  classical
  let f := Function.update (fun x => (⊤ : (T.tape x).Cut)) (a.w i) U
  have h₁ : f (a.w i) = U := Function.update_self ..
  have h₂ : f (b.w i) = h ▸ U := by revert h; rw [← congrFun g.width]; exact fun _ => h₁
  simpa only [h₁, h₂] using g.map_cyl i f

end Arena

/-- Arena laws. -/
class ArenaAPI : Prop where
  exists_iso {A : AC} [A.Tensor] {G : PhaseGroup} {T : Kernel A G}
      {ι : Type} [Finite ι] (a b : Arena T ι) (hw : a.w = b.w) :
      Nonempty (a.Iso b)
  rank_eq {A : AC} [A.Tensor] {G : PhaseGroup} {T : Kernel A G}
      {ι : Type} [Fintype ι] (a : Arena T ι) :
      a.X.rank = ∏ i, (T.tape (a.w i)).rank
  cyl_sInf {A : AC} [A.Tensor] {G : PhaseGroup} {T : Kernel A G}
      {ι : Type} [Finite ι] (a : Arena T ι) (i : ι) (s) :
      a.cyl i (sInf s) = sInf (a.cyl i '' s)
  cyl_sSup {A : AC} [A.Tensor] {G : PhaseGroup} {T : Kernel A G}
      {ι : Type} [Finite ι] (a : Arena T ι) (i : ι) (s) :
      a.cyl i (sSup s) = sSup (a.cyl i '' s)

namespace Arena

export ArenaAPI (exists_iso rank_eq cyl_sInf cyl_sSup)

variable [ArenaAPI] (a : Arena T ι) (i : ι)

def iso (b : Arena T ι) (hw : a.w = b.w) : a.Iso b :=
  Classical.choice (a.exists_iso b hw)

/-- Cylinder, as a complete lattice homomorphism. -/
def cylHom : CompleteLatticeHom (T.tape (a.w i)).Cut a.X.Cut where
  toFun := a.cyl i
  map_sInf' := a.cyl_sInf i
  map_sSup' := a.cyl_sSup i

@[simp] theorem cylHom_apply (U) : a.cylHom i U = a.cyl i U := rfl

theorem cyl_top : a.cyl i ⊤ = ⊤ := map_top (a.cylHom i)
theorem cyl_bot : a.cyl i ⊥ = ⊥ := map_bot (a.cylHom i)
theorem cyl_inf (U V) : a.cyl i (U ⊓ V) = a.cyl i U ⊓ a.cyl i V :=
  map_inf (a.cylHom i) U V
theorem cyl_sup (U V) : a.cyl i (U ⊔ V) = a.cyl i U ⊔ a.cyl i V :=
  map_sup (a.cylHom i) U V
theorem cyl_iInf {σ : Sort*} (U : σ → _) :
    a.cyl i (⨅ j, U j) = ⨅ j, a.cyl i (U j) :=
  map_iInf (a.cylHom i) U
theorem cyl_iSup {σ : Sort*} (U : σ → _) :
    a.cyl i (⨆ j, U j) = ⨆ j, a.cyl i (U j) :=
  map_iSup (a.cylHom i) U
theorem cyl_mono : Monotone (a.cyl i) :=
  OrderHomClass.monotone (a.cylHom i)

/-- Split off a vertex on the left to compute its cylinder operation.
The remaining arena realizes the expected widths. -/
theorem exists_split :
    ∃ (b : Arena T {j // j ≠ i}) (e : T.tape (a.w i) ⊗ᵦ b.X ≅ᵦ a.X),
      b.w = a.w ∘ Subtype.val ∧
      ∀ U, e.fiber.cut (U ⊗ₛ ⊤) = a.cyl i U := by
  classical
  let σ : Unit ⊕ {j // j ≠ i} ≃ ι := (Equiv.sumComm _ _).trans
    ((Equiv.optionEquivSumPUnit _).symm.trans (Equiv.optionSubtypeNe i))
  let b := std T (a.w ∘ (Subtype.val : {j // j ≠ i} → ι))
  obtain ⟨g⟩ := ((single T (a.w i)).pair b).exists_iso (a.pull σ)
    (funext (by rintro (_|_) <;> rfl))
  exact ⟨b, g.e, rfl, fun U => g.map_cyl_cast (.inl ()) rfl U⟩

end Arena
end OAI.NumberTheory.BSD.C09
