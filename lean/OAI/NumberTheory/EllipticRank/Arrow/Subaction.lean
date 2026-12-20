module
public import OAI.NumberTheory.EllipticRank.Housing.Action
public import OAI.NumberTheory.RankCircuits.HX.Factor

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing.Action
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
variable {e : ★(Env)} {S : ★(Stock e.d)} {U : C.Obj}

/-- Index all action operators, including invalids. -/
abbrev Key (e : ★(Env)) (S : ★(Stock e.d)) := (★(S.Scalar)) ⊕ (★(S.Table))

def atKey (a : Action e S V) : Key e S → (V ⟶ₕ V) := Sum.elim a.scalar a.gate

def Stable (a : Action e S V) (X : V.Sub) := ∀ k, (a.atKey k).image X ≤ X

variable (a : Action e S V) (i : U ⟶ₕ V) (hi : i.Injective) (ha : a.Stable i.range)

/-- Action restricted along an injection with stable image. -/
def pullback (hi : i.Injective) (ha : a.Stable i.range) : Action e S U where
  scalar t := i.monoLift ((a.scalar t).comp i) hi (by
    unfold Hom.range
    rw [Hom.image_comp]; exact ha (.inl t))
  gate t := i.monoLift ((a.gate t).comp i) hi (by
    unfold Hom.range
    rw [Hom.image_comp]; exact ha (.inr t))
  legal_scalar := by legal
  legal_gate := by legal
  identity := by ext; apply hi; simp [a.identity]
  mul h0 h1 := by
    ext x
    apply hi
    simpa using Hom.congr (a.mul h0 h1) (i x)
  add_scalar h0 h1 h2 := by
    ext x
    apply hi
    simpa using Hom.congr (a.add_scalar h0 h1 h2) (i x)
  add_gate h0 h1 h2 := by
    ext x
    apply hi
    simpa using Hom.congr (a.add_gate h0 h1 h2) (i x)
  post h0 h1 := by
    ext x
    apply hi
    simpa using Hom.congr (a.post h0 h1) (i x)
  pre h0 h1 := by
    ext x
    apply hi
    simpa using Hom.congr (a.pre h0 h1) (i x)
  missing h0 h1 := by
    ext x
    apply hi
    simpa using Hom.congr (a.missing h0 h1) (i x)
  square h0 h1 h2 h3 h4 := by
    ext x
    apply hi
    simpa using Hom.congr (a.square h0 h1 h2 h3 h4) (i x)

theorem apply_pullback {s : Obs G} (k) (x : U.El s) :
    i ((a.pullback i hi ha).atKey k x) = a.atKey k (i x) := by
  cases k <;> simp [pullback,atKey]

theorem ker_pullback_le (k) :
    ((a.pullback i hi ha).atKey k).ker.dim ≤ (a.atKey k).ker.dim := by
  rw [← hi.dim_image]
  apply Sub.dim_mono
  rw [Hom.image_le_iff]
  intro x hx
  rw [Hom.mem_ker,← a.apply_pullback i hi ha,Hom.mem_ker.mp hx,Hom.apply_zero]

end OAI.NumberTheory.EllipticRank.Housing.Action
