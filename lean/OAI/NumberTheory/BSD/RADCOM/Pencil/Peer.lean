module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI

import OAI.NumberTheory.BSD.RADCOM.Pencil.Anchor
import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Constant
import OAI.NumberTheory.BSD.RADCOM.Pencil.Product
import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdMap
import OAI.NumberTheory.BSD.RADCOM.Pencil.Assoc

/-! A convenience relation of isomorphism on fine pens,
for reasoning modulo non-specified iso. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

variable {T : Tower} {C : Sheet} [C.Linear KB]

/-- Isomorphic with same support, not necessarily same domain. -/
structure Peer (F G : Pen T C) : Prop where
  left : F.Fine
  right : G.Fine
  supp : F.supp = G.supp
  iso : ∃ a, F.Iso G a

variable {F G H : Pen T C}

lemma Fine.peer (f : F.Fine) : F.Peer F := ⟨f,f,rfl,_,.refl _⟩

namespace Peer

lemma symm (p : F.Peer G) : G.Peer F :=
  ⟨p.right,p.left,p.supp.symm,p.iso.elim fun _ h => ⟨_,h.symm⟩⟩

lemma of_eq (f : F.Fine) (e : F = G) : F.Peer G := e ▸ f.peer

section
variable [T.Laws] [Laws] {D : Set (HMat ℕ)}

lemma of_isoOn (f : F.Fine) (g : G.Fine) (s : F.supp = G.supp) {a}
    (sub : D ⊆ F.dom ∩ G.dom) (co : Cofinal G.supp D) (e : F.IsoOn G a D) :
    F.Peer G :=
  ⟨f,g,s,_,(e.extend f.lex g.lex sub co).1⟩

lemma of_eqOn (f : F.Fine) (g : G.Fine) (s : F.supp = G.supp)
    (sub : D ⊆ F.dom ∩ G.dom) (co : Cofinal G.supp D) (e : F.EqOn G D) :
    F.Peer G :=
  of_isoOn f g s sub co e.isoOn

lemma trans (p : F.Peer G) (q : G.Peer H) : F.Peer H := by
  obtain ⟨_,a⟩ := p.iso
  obtain ⟨_,b⟩ := q.iso
  have co : Cofinal H.supp (F.dom ∩ (G.dom ∩ H.dom)) :=
    (p.supp.trans q.supp ▸ p.left.domain : Domain H.supp F.dom).inter_cofinal
      p.left.nonempty ((q.supp ▸ q.left.domain : Domain H.supp G.dom).inter_cofinal
        q.left.nonempty (q.right.domain.cofinal q.right.nonempty))
  exact of_isoOn p.left q.right (p.supp.trans q.supp) (fun _ h => ⟨h.1,h.2.2⟩) co
    ((b.mono Set.inter_subset_right).comp (a.mono fun _ h => ⟨h.1,h.2.1⟩))

instance : Trans (Peer (T:=T) (C:=C)) Peer Peer := ⟨trans⟩

end

section Pull
variable [T.BasicLaws] {s : Finset ℕ}

lemma pull (p : F.Peer G) {P} (hp : FitsPull s F.supp P) {b}
    (nf : (F.pull s P b).dom.Nonempty) (ng : (G.pull s P b).dom.Nonempty) :
    (F.pull s P b).Peer (G.pull s P b) :=
  ⟨p.left.pull hp nf, p.right.pull (p.supp ▸ hp) ng, rfl,
      p.iso.elim fun _ h => ⟨_,h.pull s hp.allowed b⟩⟩

lemma ren (p : F.Peer G) {f} (hf : ∀ i ∈ s, color (f i) = color i)
    (hm : Set.MapsTo f s F.supp)
    (nf : (F.ren s f).dom.Nonempty) (ng : (G.ren s f).dom.Nonempty) :
    (F.ren s f).Peer (G.ren s f) :=
  ⟨p.left.ren hf hm nf, p.right.ren hf (p.supp ▸ hm) ng, rfl,
      p.iso.elim fun _ h => ⟨_,h.ren hf⟩⟩

end Pull

variable [T.Laws] [Laws] [C.Tensor] {F' G' K : Pen T C}

lemma joint (p : F.Peer F') (q : G.Peer G')
    (j : H.Joint F G) (j' : K.Joint F' G') (h : H.Fine) (k : K.Fine) :
    H.Peer K := by
  obtain ⟨_,a⟩ := p.iso
  obtain ⟨_,b⟩ := q.iso
  exact ⟨h,k,by rw [j.supp,j'.supp,p.supp,q.supp],_,
    (j.prodIso j' h.lex k.lex (p.left.located p.right p.supp)
      (q.left.located q.right q.supp) a b).1⟩

lemma joint_swap (f : F.Fine) (g : G.Fine)
    (j : H.Joint F G) (j' : K.Joint G F) (h : H.Fine) (k : K.Fine) :
    H.Peer K :=
  ⟨h,k,by rw [j.supp,j'.supp,Finset.union_comm],_,
    (j.swap j' h.lex k.lex f.board g.board).1⟩

variable [C.Reg] [C.Compatible KB]

-- Also follows from Ready.fine (SoundProduct)
private lemma penProd (f : F.Fine) (g : G.Fine) (r : F.Ready G) :
    (F.prod G).Fine :=
  ⟨r.ex f.ex g.ex, r.linear, r.product.nonempty f.nonempty g.nonempty⟩

lemma prod_ready (p : F.Peer F') (q : G.Peer G') (r : F.Ready G) (r' : F'.Ready G') :
    (F.prod G).Peer (F'.prod G') :=
  p.joint q r.product.toJoint r'.product.toJoint (penProd p.left q.left r)
    (penProd p.right q.right r')

variable [C.Biexact]

private lemma jointProd (f : F.Fine) (g : G.Fine) (d : Disjoint F.supp G.supp) :
    (F.prod G).Joint F G ∧ (F.prod G).Fine :=
  let r := Ready.of_biexact d f.lex g.lex f.linear g.linear
  ⟨r.product.toJoint, penProd f g r⟩

lemma prod (p : F.Peer F') (q : G.Peer G') (d : Disjoint F.supp G.supp) :
    (F.prod G).Peer (F'.prod G') := by
  obtain ⟨j,h⟩ := jointProd p.left q.left d
  obtain ⟨j',k⟩ := jointProd p.right q.right (by rwa [← p.supp,← q.supp])
  exact p.joint q j j' h k

lemma joint_prod (f : F.Fine) (g : G.Fine) (j : H.Joint F G) (h : H.Fine) :
    H.Peer (F.prod G) := by
  obtain ⟨j',k⟩ := jointProd f g j.disjoint
  exact f.peer.joint g.peer j j' h k

lemma prod_swap (f : F.Fine) (g : G.Fine) (d : Disjoint F.supp G.supp) :
    (F.prod G).Peer (G.prod F) := by
  obtain ⟨j,h⟩ := jointProd f g d
  obtain ⟨j',k⟩ := jointProd g f d.symm
  exact joint_swap f g j j' h k

lemma prod_unit (f : F.Fine) (g : G.IsOne) : (F.prod G).Peer F :=
  let good : G.Fine := ⟨g.toEx,g.toLinear,by simp [g.dom]⟩
  (joint_prod f good (g.product_right f.lex f.linear).toJoint f).symm

lemma unit_prod (f : F.IsOne) (g : G.Fine) : (F.prod G).Peer G :=
  let good : F.Fine := ⟨f.toEx,f.toLinear,by simp [f.dom]⟩
  (joint_prod good g (f.product_left g.lex g.linear).toJoint g).symm

lemma prod_assoc (f : F.Fine) (g : G.Fine) (h : H.Fine)
    (fg : Disjoint F.supp G.supp) (fh : Disjoint F.supp H.supp)
    (gh : Disjoint G.supp H.supp) :
    ((F.prod G).prod H).Peer (F.prod (G.prod H)) := by
  obtain ⟨s,v⟩ := jointProd f g fg
  obtain ⟨t,w⟩ := jointProd g h gh
  obtain ⟨l,i⟩ := jointProd v h (by simp [fh,gh])
  obtain ⟨r,j⟩ := jointProd f w (by simp [fg,fh])
  obtain ⟨_,a,_⟩ := l.assoc s r t i.lex j.lex f.board g.board h.board
  exact ⟨i,j,by simp [Finset.union_assoc],_,a⟩

end Peer
end OAI.NumberTheory.BSD.RADCOM.Pen
