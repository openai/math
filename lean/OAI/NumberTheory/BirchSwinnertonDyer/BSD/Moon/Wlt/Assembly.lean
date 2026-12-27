module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Wlt.Support
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Wlt.Low
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Product
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Adic.Fin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Criteria
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LisseDerived
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Projection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Prism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LisseTwist

/-!
# Universal slice cohomology and weak Lefschetz
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Wlt

open CategoryTheory Box AlgebraicGeometry

variable {ℓ : Nat.Primes} {X Y Z : Land}
variable {A B C A' B' C' : Box X} {n : ℤ}

/-- A long exact sequence of shape (2,0,-1). -/
def Loop (A B C : Box X) : Prop :=
  ∃ (u : A ⟶ B) (v : B ⟶ C) (w : C ⟶ A),
    Deg 2 u ∧ Deg 0 v ∧ Deg (-1) w ∧ LES u v w

lemma loop_triangle {u : A ⟶ B} {v : B ⟶ C} {w : C ⟶ A}
    (t : Triangle u v w)
    (a : StepBy A A' (-2)) (b : StepBy B B' 0) (c : StepBy C C' 0) :
    Loop A' B' C' := by
  obtain ⟨f,df,i⟩ := a
  obtain ⟨g,dg,j⟩ := b
  obtain ⟨h,dh,k⟩ := c
  exact ⟨_,_,_, df.inv.comp (t.df.comp dg), dg.inv.comp (t.dg.comp dh),
    dh.inv.comp (t.dh.comp df), t.les.equiv f g h (by simp) (by simp) (by simp)⟩

lemma Loop.sub_left (h : Loop A B C) (a : StepBy A A' 0) : Loop A' B C := by
  obtain ⟨f,df,i⟩ := a
  obtain ⟨u,v,w,du,dv,dw,t⟩ := h
  exact ⟨_,_,_, df.inv.comp du, dv, dw.comp df,
    t.equiv f (𝟙 _) (𝟙 _) (by simp) (by simp) (by simp)⟩

lemma Loop.base (h : Loop A B C) (f : Y ⟶ X) :
    Loop (pull f A) (pull f B) (pull f C) := by
  obtain ⟨_,_,_,a,b,c,t⟩ := h
  exact ⟨_,_,_, a.pb _, b.pb _, c.pb _, t.pb a b c f⟩

lemma Loop.ge (h : Loop A B C) (a : A.GE (n-1)) (b : B.GE n) : C.GE n := by
  obtain ⟨_,_,_,_,e,f,t⟩ := h
  exact t.right.ge e f (by simpa) a

lemma Loop.adic (h : Loop A B C) (a : Adic ℓ A) (b : Adic ℓ B) : Adic ℓ C := by
  obtain ⟨_,_,_,d,e,f,t⟩ := h
  exact t.rotate.adic e f d b a

lemma step_twist (v : Y.Inv ℓ) {f : X ⟶ Y} (hf : Compact f) (a : Primary ℓ A) :
    StepBy (K! f (twist (v.pull f) (-1) A)) (twist v (-1) (K! f A)) 0 :=
  step ((K_projection' v hf).deg (primary_Tate v (-1)) a)

lemma StepBy.toK (h : StepBy A B n) (f : X ⟶ Y) :
    StepBy (K! f A) (K! f B) n := by
  obtain ⟨u,d,i⟩ := h
  exact step (d.km _)

lemma step_pad {f : X ⟶ Y} {U H : Land} {o : U ⟶ X} {c : H ⟶ U}
    (v : Y.Inv ℓ) (hf : Compact f) (op : Op o) (cl : Cl c)
    {D : Box H} (a : Primary ℓ D) :
    StepBy (K! f (left op.et (R c D))) (K! (c ≫ o ≫ f) D) 0 := by
  have g := hf.pre_op op
  have s := (step ((K_proper (v.pull (o ≫ f)) cl.proper).deg a)).rev.toK o
  have t := (step ((K_et (v.pull f) op.et op.compact.sepMap).deg (a.R c))).rev
  have u := (step ((K_comp v hf g).deg (a.K c))).rev
  have z := (step ((K_comp v g (g.pre_imm cl.imm)).deg a)).rev
  exact (((t.thenStep s).toK f).thenStep u).thenStep z

namespace Rotor

variable {S D Q P V U H : Land}
  {q : Q ⟶ D} {e : X ⟶ Q} {p : P ⟶ Q} {π : P ⟶ S} {r : S ⟶ D}
  {b : V ⟶ P} {o : U ⟶ P} {c : H ⟶ U} {j : Y ⟶ X} {u : Y ⟶ H}
  (h : Rotor q e p π r b o c j u) (v : D.Inv ℓ) (a : Primary ℓ A)

include h v a

lemma supported :
    Supported (pull p (twist (v.pull q) (-1) (K! e A))) (Set.range o) := by
  intro x hx
  have s := (step_twist (v.pull q) (h.et.compact h.sep) a).rev.thenStep
    (step ((K_et (v.pull q) h.et h.sep).deg (primary_twist _ _ _)))
  exact s.acyclic _ (supported_left h.et _ _ (fun z => hx (h.cover x z)))

lemma first (g : Compact (u ≫ c ≫ o ≫ π))
    (eyes : HasEyes (v.pull q))
    {W : Box P} {k : W ⟶ pull p (K! e A)}
    (hk : Shadow (Set.range b)ᶜ k) (w : Primary ℓ W) :
    StepBy (K! π W) (twist (v.pull r) (-1) (K! (u ≫ c ≫ o ≫ π) (pull j A))) (-2) := by
  have hp := (h.proper.bc h.pb).compact
  have s := hk.pads eyes h.pads w (a.K _) h.pad (h.supported v a)
  have t := (s.toK π).thenStep (step_pad (v.pull r) hp h.pad.op h.pad.cl
    ((primary_twist _ _ _).pull _))
  have hc := (hp.pre_op h.pad.op).pre_imm h.pad.cl.imm
  have bx := (step ((K_bc (v.pull q) (h.et.compact h.sep) h.square).deg a)).toK
    (c ≫ o ≫ π)
  have co := step ((K_comp (v.pull r) hc g).deg (a.pull j))
  exact (t.thenStep (step_twist (v.pull r) hc ((a.K e).pull _))).thenStep
    ((bx.thenStep co.rev).toTwist _ _)

lemma second :
    StepBy (K! π (pull p (K! e A))) (pull r (K! (e ≫ q) A)) 0 := by
  have hf := (h.et.compact h.sep).post_proper h.proper
  exact ((step ((K_comp v h.proper.compact hf).deg a)).toPull r |>.thenStep
    (step ((K_bc v h.proper.compact h.pb).deg (a.K e)))).rev

lemma universal (g : Compact (u ≫ c ≫ o ≫ π))
    (eyes : HasEyes (v.pull q)) :
    Loop (twist (v.pull r) (-1) (K! (u ≫ c ≫ o ≫ π) (pull j A)))
      (pull r (K! (e ≫ q) A)) (R (b ≫ π) (pull (b ≫ p) (K! e A))) := by
  obtain ⟨W,_,_,t⟩ := (deg_runit b (pull p (K! e A))).triangle_middle
  have m := (a.K e).pull p
  have n := (m.pull b).R b
  apply loop_triangle (t.km π)
    (h.first v a g eyes (shadow_triangle h.op t) (t.primary_left m n))
    (h.second v a)
  exact (step ((K_proper (v.pull r) (h.proper.bc h.pb)).deg n)).thenStep
    (step (deg_rcomp ..))

lemma extension_le {i : ℤ} (l : A.LE i) : (K! e A).LE i := by
  apply (((K_et (v.pull q) h.et h.sep).deg a).le_iff₀ i).mpr
  exact l.left _

end Rotor

private lemma twist_adic (v : X.Inv ℓ) (a : Adic ℓ A) :
    Adic ℓ (twist v (-1) A) := by
  exact (adic_twist_iff _ _ a.primary).mpr a

variable {k : Type} [Field k] [Finite k]
  {I : Type} [Fintype I] (i : I) {s : I → X.Sec} {f : X ⟶ spec k}

lemma finite_slice (v : (spec k).Inv ℓ) (hf : Frame f s) (aff : IsAffine X.scm)
    (a : Adic ℓ A) (l : A.LE 0) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (r : spec L ⟶ spec k)
      (Y : Land) (g : Y ⟶ spec L) (j : Y ⟶ X) (α : _) (β : _),
      Slice f s i r g j α β ∧
      ∃ V, Adic ℓ V ∧ V.LE (Nat.card I) ∧
        Loop (twist (v.pull r) (-1) (K! g (pull j A))) (pull r (K! f A)) V := by
  obtain ⟨S,_,_,_,_,_,_,q,e,p,π,r,b,o,c,j,u,_,_,h,rfl,hg,intg,ft,ch,af⟩ :=
    pencil hf aff i
  have gc := hg.frame.chart.compact
  have loop := h.universal v a.primary gc (eyes _)
  have ad := loop.adic (twist_adic _ ((a.pull j).K (v.pull r) gc))
    ((a.K v hf.chart.compact).pull r)
  have gen := generic_artin (v.pull r) ch af ((a.primary.K e).pull (b ≫ p))
    ((h.extension_le v a.primary l).pull _)
  rw [zero_add] at gen
  obtain ⟨L,lf,lt,t,le⟩ := ff_spread ft ad gen
  obtain ⟨Y,h',g,sq⟩ := gc.ft.pb t
  exact ⟨L,lf,lt,t ≫ r,Y,g,h' ≫ j,_,_,hg.bc sq,_,ad.pull t,le,
    (loop.base t).sub_left
      ((step ((K_bc (v.pull r) gc sq).deg (a.primary.pull j))).toTwist _ _)⟩

lemma cardinal_gap :
    (Nat.card {k // k ≠ i} : ℤ) = Nat.card I - 1 := by
  classical
  unfold Ne
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]

public theorem wlt_main (v : (spec k).Inv ℓ) (hf : Frame f s) (aff : IsAffine X.scm)
    (ha : Adic ℓ A) (hl : Lisse A) (hs : A.Single 0) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (r : spec L ⟶ spec k)
      (Y : Land) (g : Y ⟶ spec L) (j : Y ⟶ X) (a : I → L) (b : L),
      a i = 1 ∧ j ≫ f = g ≫ r ∧ IsAffine Y.scm ∧
      Frame g (fun k : {k // k ≠ i} => j.res (s k)) ∧
      (∀ (S : Land) (t : S ⟶ spec L), Set.BijOn (· ≫ j)
        {y | y ≫ g = t}
        {x | x ≫ f = t ≫ r ∧ t.resSpec b + ∑ k, t.resSpec (a k) * x.res (s k) = 0}) ∧
      ∃ (V : Box (spec L))
        (u : twist (v.pull r) (-1) (K! g (pull j A)) ⟶ pull r (K! f A))
        (w : _ ⟶ V) (z : V ⟶ _),
        Adic ℓ V ∧ V.Single (Fintype.card I) ∧
        Deg 2 u ∧ Deg 0 w ∧ Deg (-1) z ∧ LES u w z := by
  obtain ⟨L,lf,lt,r,Y,g,j,a,b,h,V,ad,le,t⟩ := finite_slice i v hf aff ha hs.le
  have affY : IsAffine Y.scm := by
    have := h.aff
    have : IsAffine (spec L).scm := inferInstanceAs (IsAffine (Spec _))
    exact isAffine_of_isAffineHom g.scm
  have ge := low (v.pull r) h.frame.chart affY (ha.pull j) (hl.pull j) (hs.pull j)
  rw [cardinal_gap] at ge
  have gv := t.ge ((ge_twist _ _ (((ha.primary.pull j).K g))).mpr ge)
    ((low v hf.chart aff ha hl hs).pull r)
  rw [Nat.card_eq_fintype_card] at le gv
  obtain ⟨u,w,z,p⟩ := t
  refine ⟨L,lf,lt,r,Y,g,j,(fun k => specEquiv L (a k)),specEquiv L b,
    by simp [h.one],h.w,affY,h.frame, ?_, V,u,w,z,ad,single_iff.mpr ⟨gv,le⟩,p⟩
  intro S t
  simpa [Land.Arrow.resSpec] using h.bij S t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Wlt
