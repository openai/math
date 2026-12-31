module

public import OAI.NumberTheory.Langlands.ED.Section.Geo.Horizon.Solar

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Section.Geo

open scoped Ac
open AG Mor
open LineData Division Division.Laws

variable [Curve] [OriginData] [LineData] [Division] [Realize]
variable {d e : Type} [Fintype d] [Fintype e] [IsScheme (TE d)] [IsScheme (TE e)]
universe u
variable {R : Ac.{u}} {T : Target R}


namespace Horizon
variable [IsScheme (TE (d ⊕ e))]
variable {z : Horizon d e} (n : z.Noon) {P : BiAF R R R}
    {F : Assignment d R} {G : Assignment e R}


variable {H K : Assignment (d ⊕ e) R}


namespace Glow

def Mirrors (p : z.Glow P F G H) (q : z.Glow P F G K)
    (u : ∀ Z, Mor (H Z) (K Z)) : Prop :=
  ∀ X Y, vb X → vb Y → u (z.wide X Y) ≫ₐ q.hom X Y = p.hom X Y

variable [PencilExtension.{u}]
    (l : EllipticEquivalence d T) (r : EllipticEquivalence e T)
    (b : EllipticEquivalence (d ⊕ e) T)
    (t : T.Effective)

include n b t

lemma mirror_unique (h : Elliptic T H) (k : Elliptic T K)
    {p : z.Glow P F G H} {q : z.Glow P F G K} {u v}
    (a : H.Natural K u) (c : H.Natural K v)
    (m : p.Mirrors q u) (s : p.Mirrors q v) (Z) (z' : vb Z) : u Z = v Z := by
  refine n.sun_faithful b t h k a c ?_ Z z'
  intro X Y x y
  have i : (q.hom X Y).IsIso :=
    ⟨_,q.uniform.hom_inv x y,q.uniform.inv_hom x y⟩
  exact i.cancel_right.mp ((m X Y x y).trans (s X Y x y).symm)

lemma mirror_inverse (h : Elliptic T H)
    {p : z.Glow P F G H} {q : z.Glow P F G K} {u v}
    (a : H.Natural K u) (c : K.Natural H v)
    (m : p.Mirrors q u) (s : q.Mirrors p v) (Z) (z' : vb Z) :
    u Z ≫ₐ v Z = aid _ := by
  have j : H.Natural H (fun _ => aid _) := fun _ _ _ _ _ => by simp
  refine mirror_unique n b t h h (p := p) (q := p) (chain_natural a c) j ?_ ?_ Z z'
  · intro X Y x y
    erw [seq_assoc,s X Y x y]
    exact m X Y x y
  · intro X Y _ _
    exact aid_seq _

variable [Laws]
include l r

lemma mirror (h : Elliptic T H) (k : Elliptic T K)
    (p : z.Glow P F G H) (q : z.Glow P F G K) :
    ∃ u, H.Natural K u ∧ p.Mirrors q u := by
  obtain ⟨u,a,m⟩ := n.sun_full l r b t h k (p.uniform.hom.chain q.uniform.inv)
  refine ⟨u,a,?_⟩
  intro X Y x y
  rw [m X Y x y]
  change (p.hom X Y ≫ₐ q.inv X Y) ≫ₐ q.hom X Y = p.hom X Y
  rw [seq_assoc,q.uniform.inv_hom x y,seq_aid]

omit n l r b t in
def Unified (p : z.Glow P F G H) (q : z.Glow P F G K) : Prop :=
  ∃ u v, H.Natural K u ∧ K.Natural H v ∧
    p.Mirrors q u ∧ q.Mirrors p v ∧
    (∀ Z, vb Z → u Z ≫ₐ v Z = aid _ ∧ v Z ≫ₐ u Z = aid _) ∧
    ∀ w, H.Natural K w → p.Mirrors q w → ∀ Z, vb Z → u Z = w Z

lemma unified (h : Elliptic T H) (k : Elliptic T K)
    (p : z.Glow P F G H) (q : z.Glow P F G K) :
    p.Unified q := by
  obtain ⟨u,a,m⟩ := mirror n l r b t h k p q
  obtain ⟨v,c,s⟩ := mirror n l r b t k h q p
  exact ⟨u,v,a,c,m,s,
    fun Z z' => ⟨mirror_inverse n b t h a c m s Z z',mirror_inverse n b t k c a s m Z z'⟩,
    fun _ f x => mirror_unique n b t h k a f m x⟩

end Glow
end Horizon
end OAI.NumberTheory.Langlands.ED.Section.Geo
