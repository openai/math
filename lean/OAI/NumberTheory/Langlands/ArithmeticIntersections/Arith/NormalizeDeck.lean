module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DealReturns
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimAPI
public import OAI.NumberTheory.Langlands.Reset
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Iso.IsoOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongIso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.EquivExact

/-!
# Strict lifting with a deck
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


variable {R S T L : Arith}

abbrev Playing (S : Arith) := Σ P : S.G, CardFrame P

namespace Map

def send (s : Map S T) (x : Playing S) : Playing T := ⟨_,s.card x.2⟩

theorem send_seq (m : Map R S) (s : Map S T) (x : Playing R) :
    (m.seq s).send x = s.send (m.send x) :=
  congrArg (Sigma.mk _) (seq_card m s x.2)

theorem eq_of_send_eq (s : Map S T) (inj : Function.Injective s.c.obj)
    {x y : Playing S} (p : x.1 = y.1) (h : s.send x = s.send y) : x = y := by
  obtain ⟨_,x⟩ := x
  obtain ⟨_,y⟩ := y
  cases p
  exact congrArg _ (s.card_injective inj (eq_of_heq (Sigma.mk.inj h).2))

private theorem cancel {P Q Y : L.G} (q : Sq Y P) (r : Sq Y Q)
    (X : L.C) [IsBundle X] (u : Sq (L.η X) Y)
    (h : (⟨_,X,inferInstance,u.seq q⟩ : Playing L) = ⟨_,X,inferInstance,u.seq r⟩) :
    q.lo = r.lo ∧ q.hi = r.hi ∧
      ∃ i : IsoA P Q, i.IsEq ∧ q.Square r (aid _) i.hom := by
  cases (Sigma.mk.inj h).1
  have k := (CardFrame.with_sq _).mp (eq_of_heq (Sigma.mk.inj h).2)
  refine ⟨u.pull_injective ?_,u.pull_injective ?_,.refl _,⟨rfl,rfl⟩,?_⟩
  · rw [← u.seq_lo, k, u.seq_lo]
  · rw [← u.seq_hi, k, u.seq_hi]
  · apply u.square_aid.cancel
    rw [k]
    exact Sq.square_aid _

theorem iso_of_send_eq (s : Map S T) (inj : Function.Injective s.c.obj)
    {x y : Playing S} (h : s.send x = s.send y) :
    ∃ i : IsoA x.1 y.1, (s.g.iso i).IsEq := by
  obtain ⟨P,X,_,q⟩ := x
  obtain ⟨Q,Y,_,r⟩ := y
  cases inj (a₁ := X) (a₂ := Y) (congrArg (fun x => x.2.X) h)
  obtain ⟨a,b,j,je,f⟩ := cancel (s.exactG.sq q) (s.exactG.sq r) (s.c X)
    (Sq.epi _ (s.fiber.app X).hom_epic) h
  rw [s.exactG.sq_lo,s.exactG.sq_lo,s.faithfulG.sub_injective.eq_iff] at a
  rw [s.exactG.sq_hi,s.exactG.sq_hi,s.faithfulG.sub_injective.eq_iff] at b
  obtain ⟨i,hi⟩ : ∃ i : IsoA P Q, q.Square r (aid _) i.hom :=
    ⟨_, q.square_iso r (.refl _) (by simp [a]) (by simp [b])⟩
  have k := s.exactG.square hi
  rw [s.g.map_aid] at k
  have : s.g.iso i = j := IsoA.ext (k.unique f)
  exact ⟨i,this.symm ▸ je⟩

theorem normalize (s : Map S T) (inj : Function.Injective s.c.obj)
    (a : Deck R) (m : Map R S) (d : R.G → Playing S)
    (h : ∀ P, s.send (d P) = (m.seq s).send ⟨_,a P⟩) :
    ∃ n : Map R S, n.seq s = m.seq s ∧ ∀ P, n.send ⟨_,a P⟩ = d P := by
  choose j hj using fun P => s.iso_of_send_eq inj ((h P).trans (m.send_seq s _))
  let n := m.reset m.c.obj (fun P => (d P).1) (fun _ => .refl _) j
  have e : n.seq s = m.seq s := by
    refine MapIso.strict ((m.resetIso ..).post s.toTMap) (fun X => ⟨rfl,IsoA.ext ?_⟩) hj
    -- Post of the reflexivity components
    exact s.c.map_aid _
  refine ⟨n,e, fun P => s.eq_of_send_eq inj rfl ?_⟩
  rw [← send_seq,e,h]

end Map

structure DeckLift {T L : Arith} (s : Map T L) where
  deck : Deck T
  inj : Function.Injective s.c.obj
  pick : Playing L → T.G
  lift {R : Arith} [Full R] [Trimmed R] (a : Deck R) (m : Map R L) (h : m.Strong) :
    ∃ n : Map R T, n.Strong ∧ n.Decked a deck ∧ n.seq s = m ∧
      ∀ P, n.g P = pick (m.send ⟨_,a P⟩)

theorem lift_of_isoLift [TrimFactorAPI] (s : Map S L) [Full S] [Trimmed S]
    (strong : s.Strong) (equiv : s.c.IsEquiv)
    (bij : Function.Bijective s.c.obj) (g : s.g.IsoLift) :
    ∃ T : Arith, Full T ∧ Trimmed T ∧ ∃ t : Map T L, Nonempty (DeckLift t) := by
  classical
  let b := Deck.ofTrim S
  have : Nonempty (Playing S) := ⟨⟨0,b _⟩⟩
  let pick := Function.invFun s.send
  let t := b.labels.down.seq s
  refine ⟨_,b.labels.full,b.labels.trimmed,t,⟨⟨b.deal,bij.1,pick,?_⟩⟩⟩
  intro R _ _ a m hm
  obtain ⟨n,⟨i⟩⟩ := TrimFactorAPI.factor m s equiv
  obtain ⟨n,rfl⟩ := Map.strict_lift (s.c.isoLift equiv bij.2) g i
  obtain ⟨r,e,h⟩ := s.normalize bij.1 a n (fun P => pick ((n.seq s).send ⟨_,a P⟩))
    (fun P => Function.invFun_eq ⟨_,(n.send_seq s _).symm⟩)
  have k : (b.dealt a r).seq t = n.seq s := by
    rw [← Map.seq_assoc,Deck.dealt_down,e]
  exact ⟨_, (Map.strong_seq_iff _ t (b.labels.strong.seq strong)).mp (k.symm ▸ hm),
    b.dealt_decked _ _,k,h⟩

namespace Map

variable (s : Map S L)

@[instance_reducible]
def isoLabels : Labels S.G :=
  ⟨fun P => Σ Y, IsoA Y (s.g P),fun _ => ⟨_,.refl _⟩⟩

@[instance_reducible]
def isoBase : Map s.isoLabels.dup S := s.isoLabels.down

theorem exists_lift [TrimFactorAPI] [Full S] [Trimmed S]
    (strong : s.Strong) (equiv : s.c.IsEquiv)
    (bij : Function.Bijective s.c.obj) :
    ∃ T : Arith, Full T ∧ Trimmed T ∧ ∃ t : Map T L, Nonempty (DeckLift t) := by
  let m := s.isoBase.seq s
  let i := TI.refl m.cT
  let j := m.gT.resetTI (fun P => P.2.1) (fun P => P.2.2)
  let t := m.byTI i j
  have := s.isoLabels.full
  have := s.isoLabels.trimmed
  refine lift_of_isoLift t ((MapIso.strong_iff (m.byIso i j)).mpr
    (s.isoLabels.strong.seq strong))
    (s.isoLabels.down_isEquiv.c.seq equiv) bij ?_
  intro X Y e
  let Z : s.isoLabels.dup.G := ⟨X.1,Y,e.symm.trans X.2.2⟩
  let p : IsoA Z X := s.isoLabels.liftIso (.refl _)
  refine ⟨Z,p,rfl,IsoA.ext ?_⟩
  change (((e.inv ≫ₐ X.2.2.hom) ≫ₐ s.g.map (aid X.1) ≫ₐ X.2.2.inv) ≫ₐ e.hom) = aid _
  erw [s.g.map_aid, Mor.aid_seq, Mor.seq_assoc _ _ X.2.2.inv, IsoA.hom_inv, Mor.seq_aid,
    IsoA.inv_hom]

end Map
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
