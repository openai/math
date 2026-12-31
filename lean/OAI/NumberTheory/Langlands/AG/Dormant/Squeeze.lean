module

public import OAI.NumberTheory.Langlands.AG.Dormant.Butterfly
public import OAI.NumberTheory.Langlands.AG.Dormant.Val

/-! # Comparing flags

An interval can be split up to refinement (`Scissors`). Threading through
kernels and images yields agreement for two flags.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Dormant
open Space _root_.CategoryTheory

variable {k : Type} [Field k]

class Scissors (C : Clock k) : Prop where
  cut (i : C.I) {K M N} (e : Thread K M N) (n : Clad i.room N)
    {x} (b : Band i.atAge M x) :
    Next i (fun j u => ∃ l r, Band j.atAge (u.pull.obj K) l ∧
      Band j.atAge (u.pull.obj N) r ∧ u.push x = l + r)
  agree (i : C.I) {M x y} (b : Band i.atAge M x) (d : Band i.atAge M y) :
    Next i (fun _ u => u.push x = u.push y)

variable {C : Clock k} {i j l : C.I}

def Division (i : C.I) (K N : i.sheaves) (x) :=
  Next i (fun j u => ∃ l r, Flag j.atAge (u.pull.obj K) l ∧
    Flag j.atAge (u.pull.obj N) r ∧ u.push x = l + r)

def Divides (i : C.I) (M : i.sheaves) (x) :=
  ∀ {K N}, Thread K M N → Clad i.room N → Division i K N x

lemma Division.after {K N x} (u : Tick i j)
    (d : Division j (u.pull.obj K) (u.pull.obj N) (u.push x)) :
    Division i K N x :=
  Next.after u d

lemma Thread.flag {A M B : i.sheaves} (e : Thread A M B)
    {x y} (f : Flag i.atAge A x) (g : Flag i.atAge B y) :
    Flag i.atAge M (x+y) :=
  let ⟨_,_,h⟩ := e; .pair h f g

variable [CladAPI k]

lemma Division.weave {K N D T P Q B : i.sheaves}
    (p : Thread P B Q) (e : Thread T K P) (g : Thread D N Q)
    (q : Clad i.room Q) (b : Clad i.room B)
    {x y} (l : Division i T D x)
    (r : ∀ j (u : Tick i j), Divides j (u.pull.obj B) (u.push y)) :
    Division i K N (x+y) := by
  obtain ⟨j,u,x₁,x₂,f₁,f₂,h⟩ := l
  obtain ⟨j',v,y₁,y₂,g₁,g₂,h'⟩ := r j u (p.pull u.toArrow q) (q.pull u.toArrow)
  refine ⟨j',u.follow v,_,_,
    (e.pull (u.follow v).toArrow (p.clad b q)).flag (f₁.pull v.toRise) g₁,
    (g.pull (u.follow v).toArrow q).flag (f₂.pull v.toRise) g₂,?_⟩
  change v.push (u.push (x+y)) = _
  rw [map_add,h,map_add,h',map_add,add_add_add_comm]

variable [Forge C]

lemma Divides.pair {A M B : i.sheaves} {a : A ⟶ M} {b : M ⟶ B} (e : Short a b)
    (ca : Clad i.room A) (cb : Clad i.room B)
    {x y : i.atAge.V}
    (l : ∀ j (u : Tick i j), Divides j (u.pull.obj A) (u.push x))
    (r : ∀ j (u : Tick i j), Divides j (u.pull.obj B) (u.push y)) :
    Divides i M (x+y) := by
  rintro K N ⟨k,n,h⟩ cn
  obtain ⟨Q,q,z⟩ := quotient (a ≫ n)
  obtain ⟨j,u,d⟩ := Forge.fly i (cn.toCoat.quotient (by intro _ x; have := ca.fp x; infer_instance) z)
  apply Division.after u
  rw [map_add]
  obtain ⟨D,T,P,g,t,p,f⟩ := butterfly (e.pull u.toArrow cb)
    (h.pull u.toArrow cn) (z.pull _)
  exact Division.weave p f g d.clad (cb.pull _)
    (l j u t (g.clad (cn.pull _) d.clad))
    (fun _ v => r _ (u.follow v))

variable [Scissors C]

lemma divides_later (i : C.I) {M x} (f : Flag i.atAge M x) :
    ∀ j (u : Tick i j), Divides j (u.pull.obj M) (u.push x) := by
  induction f with
  | band b =>
    intro j u _ _ e n
    exact (Scissors.cut j e n (b.pull u.toRise)).map fun _ _ ⟨_,_,l,r,h⟩ =>
      ⟨_,_,.band l,.band r,h⟩

  | pair e l r gl gr =>
    intro j u
    rw [map_add]
    exact Divides.pair (e.pull _ r.clad) (l.clad.pull u.toArrow) (r.clad.pull _)
      (fun _ v => gl _ (u.follow v)) (fun _ v => gr _ (u.follow v))

lemma divides {M x} (f : Flag i.atAge M x) : Divides i M x :=
  divides_later i f _ (.refl _)


omit [Forge C] [Scissors C] in
lemma compare
    (J : ∀ i : C.I, i.sheaves → i.atAge.V → Prop)
    (pull : ∀ {i j} (u : Tick i j) {M x}, J i M x → J j (u.pull.obj M) (u.push x))
    (cut : ∀ i {K M N}, Thread K M N → Clad i.room N → ∀ {x}, J i M x →
      Next i (fun j u => ∃ l r, J j (u.pull.obj K) l ∧ J j (u.pull.obj N) r ∧ u.push x = l+r))
    (agree : ∀ i {M x y}, Band i.atAge M x → J i M y →
      Next i (fun _ u => u.push x = u.push y))
    (i : C.I) {M x y} (f : Flag i.atAge M x) (g : J i M y) :
    Next i (fun _ u => u.push x = u.push y) := by
  suffices h : ∀ j (u : Tick i j) z, J j (u.pull.obj M) z →
      Next j (fun _ v => v.push (u.push x) = v.push z)
    from h _ (.refl _) y g
  clear g
  induction f with
  | band b => exact fun j u _ => agree j (b.pull u.toRise)
  | @pair _ _ _ _ _ e a b l r gl gr =>
    intro j u z d
    obtain ⟨k,v,z₁,z₂,l',r',h⟩ := cut j ⟨_,_,e.pull _ r.clad⟩ (r.clad.pull u.toArrow) d
    obtain ⟨k',w,h₁⟩ := gl k (u.follow v) _ l'
    obtain ⟨k'',s,h₂⟩ := gr k' ((u.follow v).follow w) _ (pull w r')
    refine ⟨_,v.follow (w.follow s), ?_⟩
    change ((u.follow v).follow w |>.follow s).push (a+b) = (w.follow s).push (v.push z)
    rw [h,map_add,map_add]
    exact congrArg₂ _ (congrArg s.push h₁) h₂

lemma confluent : Confluent C where
  join := by
    apply compare (fun i => Flag i.atAge)
    · exact fun u _ _ f => f.pull u.toRise
    · exact fun _ _ _ _ e n _ f => divides f e n
    · intro i M x y b f
      exact (compare (fun i => Band i.atAge)
        (fun u _ _ h => h.pull u.toRise) Scissors.cut Scissors.agree i f b).map
          fun _ _ e => e.symm

end OAI.NumberTheory.Langlands.AG.Dormant
