module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.ScanWrite
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Loom.MapPair
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Comparing flames by scanner shadows

Only a countable book of coherent parameters (including all
wires used by recipes) is needed to certify rank and degree
comparisons.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor]
  {N M : Ac.{0}} [Tensor N] [Tensor M]
  {m : TFun N M} {c : Corner R m} {U V : N} {g : Mor (m U) (m V)}
open Law Loom Filter

variable [Abel M] [Measured M]
    {k : Kit c g} {ψ ψ' : AF k.p.J R.N} (f : Flame k ψ) (f' : Flame k ψ')
    {s : Scanner R} {n : ℕ} {b : Book R.C}

namespace Kit

private abbrev col (k : Kit c g) : AF k.p.wires.ac R.N := k.p.wires.incl.seq c.wire.toAF

private abbrev colC (k : Kit c g) := k.col.seq R.nObj

end Kit

namespace Shade

variable {L : Loom s.D s.D}
  (t : PairThread L ((rack (s.q n)).pre b.incl ψ) ((rack (s.q n)).pre b.incl ψ'))
  {X X' Y Y' : R.C}

private def tag (h : b.Here (X ⊗ₒ Y)) :
    L.Tag ((s.q n) ((X ⊗ₒ f.comb.H) ⊗ₒ Y)) ((s.q n) ((X ⊗ₒ f'.comb.H) ⊗ₒ Y)) :=
  (t.tag ⟨_,h⟩ k.p.h).retag ((s.q n).iso (bend ..)) ((s.q n).iso (bend ..))


private theorem natural (a : Mor X X') (r : Mor Y Y') :
    (s.q n).map ((a ⊗ₐ r) ⊗ₐ R.nObj.map (ψ.map (aid k.p.h))) ≫ₐ
        ((s.q n).iso (bend ..)).hom =
      ((s.q n).iso (bend ..)).hom ≫ₐ (s.q n).map ((a ▷ₐ f.comb.H) ⊗ₐ r) := by
  rw [ψ.map_aid, R.nObj.map_aid]
  change (s.q n).map _ ≫ₐ (s.q n).map _ = (s.q n).map _ ≫ₐ (s.q n).map _
  rw [← AF.map_seq, ← AF.map_seq]
  congr 1
  unfold bend
  strings

private theorem pureEdge (a : Mor X X') (r : Mor Y Y') (h : b.Has (a ⊗ₐ r)) :
    Edge (tag f f' t (b.dom h)) (tag f f' t (b.cod h))
      ((s.q n).map ((a ▷ₐ f.comb.H) ⊗ₐ r)) ((s.q n).map ((a ▷ₐ f'.comb.H) ⊗ₐ r)) :=
  t.cross ⟨_,h⟩ (aid k.p.h)
    (natural (s := s) (n := n) f a r) (natural (s := s) (n := n) f' a r)


private theorem lastEdge (X : R.C) (r : Mor Y Y') (h : b.Has (X ◁ₐ r)) :
    Edge (tag f f' t (b.dom h)) (tag f f' t (b.cod h))
      ((s.q n).map ((X ⊗ₒ f.comb.H) ◁ₐ r)) ((s.q n).map ((X ⊗ₒ f'.comb.H) ◁ₐ r)) := by
  simpa only [tMap_aid] using pureEdge f f' t (aid X) r h

variable [ModelAPI]

private theorem eps (Y : R.C) (h : b.Records (k.colC.seq (tRight Y))) :
    ∃ (i : b.Here (f.comb.z ⊗ₒ Y)) (j : b.Here (f.comb.n ⊗ₒ Y)),
      Edge (tag f f' t i) (tag f f' t j)
        ((s.q n).map (f.comb.eps ▷ₐ Y)) ((s.q n).map (f'.comb.eps ▷ₐ Y)) :=
  ⟨b.dom (h (aid k.E.src)), b.dom (h (aid k.E.tgt)),
    t.edge k.E (b.record _ h) (.id _)
      (s.writeRight n f.e.decode Y) (s.writeRight n f'.e.decode Y)⟩


private theorem gamma (X : R.C) (h : b.Records (k.colC.seq (tLeft X))) :
    ∃ (i : b.Here (X ⊗ₒ f.comb.U)) (j : b.Here (X ⊗ₒ f.comb.V)),
      Edge (tag f f' t i) (tag f f' t j)
        ((s.q n).map (mount X f.comb.gamma)) ((s.q n).map (mount X f'.comb.gamma)) :=
  ⟨b.dom (h (aid k.G.src)), b.dom (h (aid k.G.tgt)),
    t.edge k.G (b.record _ h) (.id _)
      (s.writeLeft n f.gT.decode X) (s.writeLeft n f'.gT.decode X)⟩

private structure Need (k : Kit c g) (b : Book R.C) (T : R.C) : Prop where
  aV : b.Has (k.atom.a ▷ₐ c.coh V)
  aT : b.Has (k.atom.a ▷ₐ T)
  eU : b.Records (k.colC.seq (tRight (c.coh U)))
  eV : b.Records (k.colC.seq (tRight (c.coh V)))
  eT : b.Records (k.colC.seq (tRight T))
  gz : b.Records (k.colC.seq (tLeft (c.coh k.atom.z)))
  gn : b.Records (k.colC.seq (tLeft (c.coh k.atom.n)))
  den : b.Has (c.coh k.atom.n ◁ₐ k.roof.den)
  num : b.Has (c.coh k.atom.n ◁ₐ k.roof.num)

variable {T : R.C}
include t

private theorem size (h : Need k b T) :
    len s.D (co ((s.q n).map (f.comb.relAt T))) =
      len s.D (co ((s.q n).map (f'.comb.relAt T))) := by
  obtain ⟨_,_,e⟩ := eps f f' t _ h.eT
  exact ((pureEdge f f' t _ _ h.aT).map_desc e).len_co


private theorem joint (h : Need k b T) :
    len s.D (co ((s.q n).map f.comb.joint)) =
      len s.D (co ((s.q n).map f'.comb.joint)) := by
  obtain ⟨_,_,e⟩ := eps f f' t _ h.eV
  obtain ⟨_,_,u⟩ := gamma f f' t _ h.gn
  have r := (pureEdge f f' t _ _ h.aV).map_desc e
  have v : Edge (tag f f' t (b.dom h.den)) (tag f f' t (b.cod h.num))
      ((s.q n).map f.comb.extra) ((s.q n).map f'.comb.extra) := by
    rw [Comb.extra,Comb.extra,AF.map_sub,AF.map_sub,AF.map_seq,AF.map_seq]
    exact (lastEdge f f' t _ _ h.num).sub ((lastEdge f f' t _ _ h.den).seq u)
  exact (r.map_desc v).len_co

private theorem exchange (h : Need k b T) (he : f.comb.Exchange) :
    (s.q n).map (f'.comb.eps ▷ₐ f'.comb.U ≫ₐ mount f'.comb.n f'.comb.gamma) =
      (s.q n).map (mount f'.comb.z f'.comb.gamma ≫ₐ f'.comb.eps ▷ₐ f'.comb.V) := by
  obtain ⟨_,_,x⟩ := eps f f' t _ h.eU
  obtain ⟨_,_,y⟩ := eps f f' t _ h.eV
  obtain ⟨_,_,a⟩ := gamma f f' t _ h.gz
  obtain ⟨_,_,d⟩ := gamma f f' t _ h.gn
  rw [AF.map_seq,AF.map_seq]
  refine ((x.seq d).eq_iff (a.seq y)).mp ?_
  rw [← AF.map_seq,← AF.map_seq]
  exact congrArg _ he


omit t [ModelAPI] in
private theorem need (k : Kit c g) (T : R.C) :
    ∀ᶠ b in Book.filter R.C, Need k b T := by
  filter_upwards [
    Book.has (k.atom.a ▷ₐ c.coh V), Book.has (k.atom.a ▷ₐ T),
    Book.records (k.colC.seq (tRight (c.coh U))),
    Book.records (k.colC.seq (tRight (c.coh V))),
    Book.records (k.colC.seq (tRight T)),
    Book.records (k.colC.seq (tLeft (c.coh k.atom.z))),
    Book.records (k.colC.seq (tLeft (c.coh k.atom.n))),
    Book.has (c.coh k.atom.n ◁ₐ k.roof.den),
    Book.has (c.coh k.atom.n ◁ₐ k.roof.num)
  ] with b a d e i j l m p r
  exact ⟨a,d,e,i,j,l,m,p,r⟩

end Shade

structure Seen (T : R.C) : Prop where
  exchange : f.comb.Exchange → f'.comb.Exchange
  rank : R.rk (f.Z ⊗ₒ T) = R.rk (f'.Z ⊗ₒ T)
  degree : R.deg (f.Z ⊗ₒ T) = R.deg (f'.Z ⊗ₒ T)
  joint : R.deg f.comb.jointCo = R.deg f'.comb.jointCo

theorem Scanner.sees [CaptureAPI] [RankGenerationAPI] [ModelAPI]
    (s : Scanner R) (k : Kit c g) (T : R.C) :
    ∃ b : Book R.C, ∀ {ψ ψ' : AF k.p.J R.N} (f : Flame k ψ) (f' : Flame k ψ'),
      (∀ n, observeBi ((rack (s.q n)).pre b.incl ψ) =
        observeBi ((rack (s.q n)).pre b.incl ψ')) → Seen f f' T := by
  obtain ⟨b,h⟩ := (Shade.need k T).exists
  refine ⟨b, ?_⟩
  intro ψ ψ' f f' ho
  obtain ⟨x,y⟩ := s.compare (f.comb.relAt T) (f'.comb.relAt T) fun n => by
    obtain ⟨_,⟨t⟩⟩ := pairThread (ho n)
    exact Shade.size f f' (s := s) (n := n) t h
  let i := (f.comb.atPresentation T).iso
  let j := (f'.comb.atPresentation T).iso
  refine ⟨?_, (R.rk_iso i).symm.trans (x.trans (R.rk_iso j)),
    (R.deg_iso i).symm.trans (y.trans (R.deg_iso j)), ?_⟩
  · intro he
    apply s.joint
    intro n
    obtain ⟨_,⟨t⟩⟩ := pairThread (ho n)
    exact Shade.exchange f f' t h he
  · refine (s.compare f.comb.joint f'.comb.joint ?_).2
    intro n
    obtain ⟨_,⟨t⟩⟩ := pairThread (ho n)
    exact Shade.joint f f' t h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
