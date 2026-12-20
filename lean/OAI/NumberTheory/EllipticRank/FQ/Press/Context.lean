module
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore
public import OAI.NumberTheory.EllipticRank.FQ.Good

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
set_option synthInstance.maxSize 4096

@[internal] def sumObj (I J : Obj) : Obj := ★(I ⊕ J)

theorem small_sum {I J : Obj} {G : Scale} (hi : G.Small I) (hj : G.Small J) :
    G.Small (sumObj I J) := by
  have a := hi.finite
  have b := hj.finite
  constructor
  · standardize with a b; infer_instance
  · have : (hcard (sumObj I J) : ℝˢ) = (hcard I : ℝˢ) + hcard J := by
      standardize with a b; simp
    rw [this]
    exact hi.mod.add hj.mod

variable (z : Input)
@[internal] def toks : Obj.{0} := ★[F := z.f](F.C.Tok)
abbrev Tok : Type := toks z
@[internal] def slots : Obj.{0} := ★[F := z.f](F.C.tokens.Slot)
abbrev Slot : Type := slots z
@[internal] def modes : Obj.{0} := ★[F := z.f](Option F.K.V)
abbrev Mode : Type := modes z
@[internal] def cold : Mode z := ★(none)
@[internal] def hot (v : z.loc) : Mode z := ★(some v)
@[internal] def contexts : Obj.{1} := ★[F := z.f](Ctx F.C.tokens.Sym)

/-- Symbolic context after transfer. -/
abbrev Stage : Type 1 := contexts z

variable {z}
@[internal] def Tok.depth (t : Tok z) : ℝˢ := ★((t.depth : ℝ))
@[internal] def Tok.size (t : Tok z) : ℝˢ := ★(t.shape.vol)
@[internal] def Tok.Fits (t : Tok z) := ★[F := z.f](t.Fits F.s.M)
@[internal] def Tok.Good (t : Tok z) := ★[F := z.f](F.toPalette.Good t)
@[internal] def Tok.slot (t : Tok z) : Slot z := ★(.key t)

/-- Eligible at working scale (`size` means volume; `fits` checks tree). -/
structure Tok.Active (t : Tok z) : Prop where
  depth : t.depth ≼ z.A
  size : z.G.Mod t.size
  fits : t.Fits

theorem Tok.Active.good {t : Tok z} (h : t.Active) : t.Good := by
  have l : t.depth ≤ z.J := by trop [h.depth]
  std_named [s := h.fits] with l
  exact ⟨s, by exact_mod_cast l⟩

def Slot.Awake (s : Slot z) := ∃ t : Tok z, t.Active ∧ s = t.slot

namespace Stage

@[internal] def idx (c : Stage z) : Obj.{0} := ★(c.I)
instance (c : Stage z) : HFinite c.idx := by standardize; infer_instance

@[internal] def alphabet (c : Stage z) : Obj.{0} := ★(c.Ω)
@[internal] def atSlot (c : Stage z) (i : c.idx) : Slot z := ★(c.slot i)

/-- Working-size context of active tokens (no auxiliary slots). -/
structure Sound (c : Stage z) : Prop where
  small : z.G.Small c.idx
  awake : ∀ i, (c.atSlot i).Awake

variable {I : Obj.{0}}
@[internal] def single (s : Slot z) : Stage z := ★(.single _ s)
@[internal] def prod (c d : Stage z) : Stage z := ★(c.prod d)
@[internal] def pi [h : HFinite I] (c : I ⟶ᵢ contexts z) : Stage z :=
  ★(letI := @Fintype.ofFinite I h; Ctx.pi c)

theorem Sound.prod {c d : Stage z} (hc : c.Sound) (hd : d.Sound) :
    (c.prod d).Sound := by
  constructor
  · rw [show (c.prod d).idx = sumObj c.idx d.idx from by standardize; rfl]
    exact small_sum hc.small hd.small
  · intro i
    have : (∃ j, (c.prod d).atSlot i = c.atSlot j) ∨
        (∃ j, (c.prod d).atSlot i = d.atSlot j) := by
      standardize
      cases i
      · exact .inl ⟨_,rfl⟩
      · exact .inr ⟨_,rfl⟩
    rcases this with ⟨j,e⟩ | ⟨j,e⟩
    · rw [e]; exact hc.awake _
    · rw [e]; exact hd.awake _

theorem sound_single {s : Slot z} (h : s.Awake) : (single s).Sound := by
  constructor
  · rw [show (single s).idx = fixed Unit from by standardize; rfl]
    infer_instance
  · intro i
    rwa [show (single s).atSlot i = s from by standardize; rfl]

theorem Sound.pi [HFinite I] [z.G.Small I] {c : I ⟶ᵢ contexts z} (h : ∀ i, Sound (c i)) :
    (pi c).Sound := by
  let B : I ⟶ᵢ fixed (Type) := ★(fun i => (c i).I)
  have : ∀ i, z.G.Small (B i) := fun i => by
    rw [show B i = idx (c i) from by standardize; rfl]
    exact (h i).small
  constructor
  · rw [show (Stage.pi c).idx = ISigma B from by standardize; rfl]
    infer_instance
  · intro i
    obtain ⟨j,k,e⟩ : ∃ j k, (Stage.pi c).atSlot i = atSlot (c j) k := by
      standardize; exact ⟨i.1,i.2,rfl⟩
    rw [e]; exact (h j).awake k
