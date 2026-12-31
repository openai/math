module

public import OAI.NumberTheory.Langlands.DG.Cell.Flag.FibFlag
public import OAI.NumberTheory.Langlands.DG.Cell.FibSolve
public import OAI.NumberTheory.Langlands.DG.Cell.Lift
public import OAI.NumberTheory.Langlands.DG.Pointwise

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


open CategoryTheory Diag

variable {L : Shape} {C : DGCat} {D : DGCat} {F : Strict C D}
  {r : L.Hom K}

namespace Flag

variable {x : K.Obj → C.Obj} {g : Diag K C} {v : ∀ i, C.Z (g.ob i) (x i)}
  {p : K.Co C x x} {q : K.Co C g.ob x} {A B : Flag (K ⤇ C)}

/-- Matching raw cochains. -/
structure Raw (A : Flag (K ⤇ C)) (g : Diag K C) (p : K.Co C x x)
    (q : K.Co C g.ob x) : Prop where
  g_src : g = A.src
  x_tgt : x = A.tgt.ob
  tau : p ≍ A.tgt.tau
  cycle : q ≍ co A.u.1

theorem raw_self (A : Flag (K ⤇ C)) : A.Raw A.src A.tgt.tau (co A.u.1) :=
  ⟨rfl,rfl,.refl _,.refl _⟩

theorem eq_tgt {a b : Diag K C} (e : a.ob = b.ob) (t : a.tau ≍ b.tau) : a = b := by
  cases a; cases b; cases e; cases t; rfl

theorem eq_flag {A B : Flag (K ⤇ C)} (s : A.src = B.src) (t : A.tgt = B.tgt)
    (e : co A.u.1 ≍ co B.u.1) : A = B := by
  cases A; cases B; cases s; cases t
  exact ext rfl rfl (heq_of_eq (Subtype.ext (co.injective (eq_of_heq e))))

theorem Raw.unique (a : A.Raw g p q) (b : B.Raw g p q) : A = B :=
  eq_flag (a.g_src.symm.trans b.g_src)
    (eq_tgt (a.x_tgt.symm.trans b.x_tgt) (a.tau.symm.trans b.tau))
    (a.cycle.symm.trans b.cycle)

theorem Raw.pull (a : A.Raw g p q) (r : L.Hom K) :
    (go (r.pull C) A).Raw (x := over r x) ((r.pull C).obj g) (overMap r p) (overMap r q) := by
  obtain ⟨rfl,rfl,tp,tq⟩ := a
  cases tp; cases tq
  exact ⟨rfl,rfl,.refl _,heq_of_eq (r.co_move (.id C) A.u.1).symm⟩

theorem Raw.post (a : A.Raw g p q) (F : Strict C D) :
    (go (F.post K) A).Raw (x := push F x) ((F.post K).obj g) (pushMap F p) (pushMap F q) := by
  obtain ⟨rfl,rfl,tp,tq⟩ := a
  cases tp; cases tq
  exact ⟨rfl,rfl,.refl _,heq_of_eq ((Shape.Hom.id K).co_move F A.u.1).symm⟩

theorem to_raw (A : Flag (K ⤇ C)) (hg : g = A.src)
    (hv : ∀ i, IsIso (C.π (v i))) (eq : ∀ i, mk _ _ (v i) (hv i) = A.atPt i) :
    ∃ p q, (slide g v).Solution p q ∧ A.Raw g p q := by
  have ex : x = A.tgt.ob := funext (fun i => congrArg tgt (eq i))
  subst g x
  refine ⟨_,_,?_,A.raw_self⟩
  refine ⟨⟨A.tgt.deg,A.tgt.point,deg_co_iff.mpr A.u.2.1,?_⟩, A.tgt.eqn, ?_⟩
  · intro i
    have e : v i = (A.atPt i).u := eq_of_heq (u_heq (eq i))
    exact congrArg Subtype.val e.symm

  · have h := co_d A.u.2.1
    rw [A.u.2.2,map_zero] at h
    exact h.symm

theorem of_raw (s : (slide g v).Solution p q)
    (hv : ∀ i, IsIso (C.π (v i))) :
    ∃ A : Flag (K ⤇ C), A.Raw g p q := by
  have mt : ∃ b : MCData K C x, b.tau = p := by
    refine mk_data _ s.deg s.reduced s.eqn ?_
    intro i j a ha u eu
    obtain ⟨f,ef,hf⟩ := g.mark a ha
    have e := arrow_square (K.arrow ha) g.deg g.point s.reduced s.deg₂ s.closed
      v s.pt ef.symm eu
    have : IsIso (C.π (v i) ≫ C.π u) := by rw [← e]; infer_instance
    exact IsIso.of_isIso_comp_left (C.π (v i)) _
  obtain ⟨b,rfl⟩ := mt
  obtain ⟨f,rfl⟩ := exists_cycle g b.out q s.deg₂ s.closed
  have i : IsIso ((K ⤇ C).π f) := by
    refine isIso_of_atV _ fun i => ?_
    rw [cycle_vertex f i (v i) (s.pt i)]
    exact hv i
  let A := mk g b.out f i
  exact ⟨A,A.raw_self⟩

/-- Raw-to-strict version of the solution. -/
theorem diamond (m : r.Mono) (h : F.Fib) : Diamond r F := by
  intro g A B sa sb w
  obtain ⟨x,v,i,a,b⟩ := extend_at r.obj m.1 h g.ob A.atPt B.atPt
    (fun j => congrArg (fun u => u.ob j) sa)
    (fun j => congrArg (fun u => u.ob j) sb)
    (fun j => by rw [← at_post,w,at_pull])
  obtain ⟨p₁,q₁,h₁,r₁⟩ := to_raw (x := over r x)
    (v := fun j => v (r.obj j)) A sa (fun j => i (r.obj j)) a
  obtain ⟨p₂,q₂,h₂,r₂⟩ := to_raw (x := push F x)
    (g := (F.post K).obj g) (v := fun j => @Strict.zmap C D F (g.ob j) (x j) (v j)) B sb
    (fun j => (go F (mk _ _ (v j) (i j))).iso) b
  have wa := r₁.post F
  have wb := r₂.pull r
  rw [w] at wa
  obtain ⟨p,q,s,ap,aq,bp,bq⟩ := slide_solve m h i h₁ h₂
    (eq_of_heq (wa.tau.trans wb.tau.symm)) (eq_of_heq (wa.cycle.trans wb.cycle.symm))
  obtain ⟨T,t⟩ := of_raw s i
  subst p₁ q₁ p₂ q₂
  exact ⟨T,t.g_src,(t.pull r).unique r₁,(t.post F).unique r₂⟩

end Flag

end Cell
end OAI.NumberTheory.Langlands.DG
