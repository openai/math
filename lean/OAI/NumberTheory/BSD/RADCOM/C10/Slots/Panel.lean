module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Pixel
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Shape

/-!
# Row arithmetic panel

At each word, decomposition of row realizations as a sum over pixels
with a prescribed coefficient link (uniform in quadrature refinement).
No row compatibility needed. The evaluation itself is provided
by purely algebraic procedures.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag Cfg

variable {κ : Type} [UPTheory] {U : Ultrafilter κ}
    {W V D : Coh} [W.Here] [V.Strict] {G : QGroup}
    {F : W.Strong V} {L : Joint U V D} {ρ : CoreAction W G}
    {s : Kit} {Φ : s.N.Map D.G} [Φ.PP] [Φ.Sym]
    {ext : Φ.Link → Pack F L} {N : Rig F L ρ}
    {Ω : Samples}

variable {g : Prog s Ω}

/-- Link for the amplified coefficient in a given word. -/
structure Magazine (g : Prog s Ω) (C : Type) [Fintype C] (y : Φ.Link) where
  tgt : D.G.Ob
  dom : Φ.Dom (g.Cf.letter C y.src)
  iso : D.G.Arr
  on : iso :ₒ Φ.ob (g.Cf.letter C y.src) ⟶ tgt
  isIso : iso.Iso

variable {C : Type} [Fintype C] {y : Φ.Link}

@[instance_reducible] def Magazine.link (z : Magazine g C y) : Φ.Link :=
  ⟨_, z.tgt, z.dom, z.iso, z.on, z.isIso⟩

structure Panel (lens : Lens ext N) (t : Telescope g.geo)
    (b : Row G F L Φ g) (z : Magazine g C y) where
  pix : (b.quad.pi C).I → Pixel G F L Φ t C
  lit (i) : (pix i).Lit lens
  sample (i) : (pix i).sample = (b.quad.pi C).pt i
  mass (i) : (pix i).mass (g.wt C) = (b.quad.pi C).wt i
  stack : D.G.Stack (b.quad.pi C).I
  stable (c) :
    D.Stable stack
      (fun i => (pix i).obj c * (ext z.link).tgt) (b.r.letterObj c (ext y))
  packed (c) :
    Pack.Stable stack
      (fun i => (pix i).pack c * ext z.link) (b.r.letterPack c (ext y))
  blank (i) : ((pix i).pack 0).Same (ext (pix i).e)
  eval (T : g.Tpl C y.src) :
    b.eval.atWord C y T = stack.box (fun i => (pix i).yield z.link T)

namespace Row

structure LetterLaw (b : Row G F L Φ g) (N : Rig F L ρ) : Prop where
  valid : b.r.Valid b.M
  rk : b.M.rk = 1
  H_zero : (b.r.H 0).Same b.r.blank
  V_zero (z) : b.r.V 0 z = b.r.blank.tgt
  ready : b.r.Ready N
  neutral (c : Cfg G κ) : D.Neutral (b.r.obj c)
  natural : b.eval.Natural b.M

end Row

structure Camera (lens : Lens ext N) (g : Prog s Ω) where
  row : ℕ → Row G F L Φ g
  mesh (k) : (row k).quad.Mesh (1 / (k + 1 : ℝ))
  law (k) : (row k).LetterLaw N
  scope : Telescope g.geo
  panel (C : Type) [Fintype C] [Nonempty C] (y : Φ.Link) :
    ∃ z : Magazine g C y, ∀ k, Nonempty (Panel lens scope (row k) z)

end OAI.NumberTheory.BSD.RADCOM.C10
