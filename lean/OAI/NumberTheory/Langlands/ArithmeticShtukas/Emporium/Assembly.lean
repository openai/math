module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Stores
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Album
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Photocopy
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Market

/-!
# Assembling invoices from the rows

Deliver a flat invoice that yields prescribed row invoices when clipped.
The recipe for combining sales does not itself need much algebra:

* pick row witnesses using a synchronized flat reserve request;
* combine them just by pasting word and raw year arrays along Σ, and verify
  that the flat vertices are grown (using the drawer bounds for spare stock)
  and edges legal;
* it remains to check clearance in the flat bridge, and this last step
  is left to the application.

Thus we take a general **checklist** `Ω`: a property of the row invoices,
to be provided by seller guarantees and in particular good enough that
good clearance of the flat invoice follows from observing this property for
almost all rows.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
open Filter LatticeModifications PIT Supply Cart

section

variable {I J : Type} {M : Machine I} {N : Machine J}
  {H : Hedge M} {K : Hedge N} {π : J → I} {x y : Aglet I}

abbrev Tape (M : Machine I) (x y : Aglet I) :=
  Shoot M (x.root M) (y.root M)

abbrev Crossing (N : Machine J) (π : J → I) (x y : Aglet I) :=
  Tape N (x.reweave π) (y.reweave π)

/-- Dependent-width bookkeeping for gluing along the Σ indices.
Words and arrows without licenses. Declared widths are definitionally
determined by those of the endpoints. -/
structure Stub (M : Machine I) (N : Machine J) (π : J → I) (x y : Aglet I) where
  left : I → Tokens
  via : I → Tokens
  right : I → Tokens
  f' : Tape M ⟨left,x.width⟩ ⟨right,y.width⟩
  i : Crossing N π x ⟨left,x.width⟩
  a : Crossing N π ⟨via,x.width⟩ ⟨left,x.width⟩
  b : Crossing N π ⟨via,x.width⟩ ⟨right,y.width⟩
  j : Crossing N π y ⟨right,y.width⟩

instance : Nonempty (Stub M N π x y) :=
  ⟨⟨x.w,x.w,y.w,0,0,0,0,0⟩⟩

namespace Stub
variable (r : Stub M N π x y)

abbrev x' : Aglet I := ⟨r.left,x.width⟩
abbrev z : Aglet I := ⟨r.via,x.width⟩
abbrev y' : Aglet I := ⟨r.right,y.width⟩

structure Ready (H : Hedge M) (K : Hedge N) (f : Tape M x y) : Prop where
  gx : Grown H x
  gy : Grown H y
  gx' : Grown H r.x'
  gz : Grown H r.z
  gy' : Grown H r.y'
  lf : H.Legal f
  lf' : H.Legal r.f'
  li : K.Legal r.i
  la : K.Legal r.a
  lb : K.Legal r.b
  lj : K.Legal r.j

namespace Ready
variable {r} {f} (h : r.Ready H K f)

abbrev edge : (sparse H).graph.edge ⟨_,h.gx⟩ ⟨_,h.gy⟩ := ⟨f,h.lf⟩

abbrev invoice : Invoice π K h.edge :=
  ⟨⟨_,h.gx'⟩, ⟨_,h.gz⟩, ⟨_,h.gy'⟩,
   ⟨_,h.lf'⟩, ⟨_,h.li⟩, ⟨_,h.la⟩, ⟨_,h.lb⟩, ⟨_,h.lj⟩⟩

end Ready
end Stub
theorem normal_form {x y : Sparse H} {f : (sparse H).graph.edge x y}
    {B} {c : Invoice π K f} (g : c.Good B) :
    ∃ r : Stub M N π x.val y.val, ∃ h : r.Ready H K f.shoot,
      h.invoice = c := by
  rcases c with ⟨⟨⟨x',p⟩,gx⟩, ⟨⟨z,q⟩,gz⟩, ⟨⟨y',r⟩,gy⟩, f', i, a, b, j⟩
  have : x.val.width = p := g.width_x
  subst p
  have : x.val.width = q := g.width_z
  subst q
  have : y.val.width = r := g.width_y
  subst r
  exact ⟨⟨x',z,y',f'.shoot,i.shoot,a.shoot,b.shoot,j.shoot⟩,
    ⟨x.property,y.property,gx,gz,gy,f.legal,f'.legal,i.legal,a.legal,b.legal,j.legal⟩, rfl⟩

end

variable {I S K : Type} {U : UFrame I}
  {M : Machine (Σ _ : I, S)} {N : Machine (Σ _ : (Σ _ : I, S), K)}

abbrev Cell (M : Machine (Σ _ : I, S)) (N : Machine (Σ _ : (Σ _ : I, S), K))
    (x y : Aglet (Σ _ : I, S)) (i : I) (r s : Col → ℚ) :=
  Stub (M.retake (Sigma.mk i)) (N.retake (stack i)) Sigma.fst
    (select x i r) (select y i s)

section
variable {x y : Aglet (Σ _ : I, S)} {α β : I → Col → ℚ}

abbrev combine (R : ∀ i, Cell M N x y i (α i) (β i)) :
    Stub M N Sigma.fst x y where
  left t := (R t.1).left t.2
  via t := (R t.1).via t.2
  right t := (R t.1).right t.2
  f' := fun t => (R t.1).f'.val t.2
  i := fun t => (R t.1.1).i.val ⟨t.1.2,t.2⟩
  a := fun t => (R t.1.1).a.val ⟨t.1.2,t.2⟩
  b := fun t => (R t.1.1).b.val ⟨t.1.2,t.2⟩
  j := fun t => (R t.1.1).j.val ⟨t.1.2,t.2⟩

end

variable {D : Clippings U M (fun i => Sigma.mk i)}
  {A : Clippings U N (stack (S := S) (K := K))}
  {Ω : Checklist D A}

/-- Can sell at this row with the requested guarantees. -/
public structure Posts (D : Clippings U M (fun i => Sigma.mk i))
    (A : Clippings U N (stack (S := S) (K := K)))
    (Ω : Checklist D A) (i : I) : Prop where
  gate : (D.row i).st.batch ≤ D.flat.st.batch
  supplied : Supplied (D.row i)
  witness : ∃ B p, Sells (D.row i) (A.row i) Sigma.fst B p ∧
    ∀ {x y} {f : (sparse (D.row i)).graph.edge x y}
      {c : Invoice Sigma.fst (A.row i) f}, c.Good B → c.Pivots p → Ω i c

variable {x y : Sparse D.flat} {α β : I → Col → ℚ} {f : (sparse D.flat).graph.edge x y}

/-- Secured cells. -/
def Signed (A : Clippings U N (stack (S := S) (K := K)))
    (Ω : Checklist D A) (f : (sparse D.flat).graph.edge x y) (C : (Σ _ : I, S) → Tokens)
    {i r s} (R : Cell M N x.val y.val i r s) : Prop :=
  ∃ h : Stub.Ready R (D.row i) (A.row i) (f.shoot.retake (Sigma.mk i) r s),
    h.invoice.Bounds (fun t => C ⟨i,t⟩) ∧ Ω i h.invoice

theorem cells (d : D.Valid) (s : Supplied D.flat) (rows : ∀ᶠ i in U.f, Posts D A Ω i)
    (ex : D.Eligible (x.val.root M) α) (ey : D.Eligible (y.val.root M) β)
    (f : (sparse D.flat).graph.edge x y) :
    ∃ C, Spare D.flat.st.U C ∧ ∃ R : ∀ i, Cell M N x.val y.val i (α i) (β i),
      ∀ᶠ i in U.f, Signed A Ω f C (R i) := by
  obtain ⟨l,b,j,h,h'⟩ := exists_photo d s (rows.mono fun _ i => i.supplied)
    (rows.mono fun _ i => i.gate) x.property y.property α β
  refine ⟨_,h.drawer.spare,chooseOften ?_⟩
  filter_upwards [ex,ey,d.legal f.legal,h',rows] with i xi yi fi r v
  let f₁ : (sparse (D.row i)).graph.edge ⟨select x.val i (α i),xi⟩ ⟨select y.val i (β i),yi⟩ :=
    ⟨_,fi (α i) (β i)⟩
  obtain ⟨_,_,p,q⟩ := v.witness
  obtain ⟨c,g,k,e⟩ := p.sell f₁ r
  obtain ⟨R,h,rfl⟩ := normal_form g
  exact ⟨R,h,k,q g e⟩

theorem glue (d : D.Valid) (a : A.Valid)
    (ex : D.Eligible (x.val.root M) α) (ey : D.Eligible (y.val.root M) β)
    {C} (sp : Spare D.flat.st.U C)
    {R : ∀ i, Cell M N x.val y.val i (α i) (β i)}
    (rows : ∀ᶠ i in U.f, Signed A Ω f C (R i)) :
    (combine (α := α) (β := β) R).Ready D.flat A.flat f.shoot := by
  let r := combine (α := α) (β := β) R
  have ready := rows.mono fun _ v => v.fst
  have bound : ∀ᶠ t in D.flat.st.U.f,
      r.via t ⊆ C t ∧ r.left t ⊆ x.val.w t ∪ C t ∧ r.right t ⊆ y.val.w t ∪ C t :=
    (d.ae _).mpr (rows.mono fun _ v => v.snd.1)
  refine ⟨x.property,y.property,?_,?_,?_,f.legal,?_,?_,?_,?_,?_⟩
  · exact grown d x.property ex (ready.mono fun _ v => v.gx') rfl
      ((x.property.usage.spare.union sp).mono (bound.mono fun _ v => v.2.1))
  · exact grown d x.property ex (ready.mono fun _ v => v.gz) rfl (sp.mono (bound.mono fun _ v => v.1))
  · exact grown d y.property ey (ready.mono fun _ v => v.gy') rfl
      ((y.property.usage.spare.union sp).mono (bound.mono fun _ v => v.2.2))
  · exact legal d α β (ready.mono fun _ v => v.lf')
  · exact legal a α α (ready.mono fun _ v => v.li)
  · exact legal a α α (ready.mono fun _ v => v.la)
  · exact legal a α β (ready.mono fun _ v => v.lb)
  · exact legal a β β (ready.mono fun _ v => v.lj)

/-- Assemble invoices with a row checklist and clear them using that checklist. -/
public theorem assembles (d : D.Valid) (a : A.Valid)
    (sup : Supplied D.flat) (rows : ∀ᶠ i in U.f, Posts D A Ω i)
    {B} (coherent : ∀ {x y} {f : (sparse D.flat).graph.edge x y}
      {c : Invoice Sigma.fst A.flat f} {α β},
      x.val.width = c.x'.val.width → x.val.width = c.z.val.width →
      y.val.width = c.y'.val.width → Adapted D A Ω c α β → c.Good B) :
    Assembles D A B Ω := by
  intro x y α β ex ey f
  obtain ⟨_,sp,R,v⟩ := cells d sup rows ex ey f
  have g := glue d a ex ey sp v
  let c : Invoice Sigma.fst A.flat f := g.invoice
  have ad : Adapted D A Ω c α β := by
    filter_upwards [v] with i e
    obtain ⟨h,_,q⟩ := e
    exact ⟨⟨h.gx,h.gy,h.gx',h.gz,h.gy',h.lf,h.lf',h.li,h.la,h.lb,h.lj⟩,q⟩
  exact ⟨c,coherent rfl rfl rfl ad,ad⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
