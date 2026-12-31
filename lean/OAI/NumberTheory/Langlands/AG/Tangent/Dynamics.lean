module

public import OAI.NumberTheory.Langlands.AG.Tangent.Compare
public import OAI.NumberTheory.Langlands.AG.Tangent.Relations

/-!
# Frobenius dynamics on vector classes
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Tangent

variable {k : Type} [CommRing k]
variable {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}

/-- Determinant and a Frobenius operation over k. -/
structure Dynamics (k : Type) [CommRing k] where
  det {X : Space k} {G : GD X} : Vec G → RealCoeff (EPic G)
  det_line {X : Space k} {G : GD X} (L : ELine G) : det (.ofLine L) = wt L
  det_seq {X : Space k} {G : GD X} {A B C : Vec G} {b} :
    Vec.Seq b A B C → det A + det B = det C
  det_pull {X Y : Space k} {G : GD X} {H : GD Y}
    {f : Y ⟶ X} (g : GD.Map H G f) (A : Vec G) :
    det (A.pull g) = RealCoeff.map (EPic.pull g) (det A)
  q : ℕ
  lt_q : 1 < q
  fr {X : Space k} {G : GD X} : Vec G → Vec G
  rank_fr {X : Space k} {G : GD X} (A : Vec G) : (fr A).rank = A.rank
  fr_dual {X : Space k} {G : GD X} (A : Vec G) : fr A.dual = (fr A).dual
  det_fr {X : Space k} {G : GD X} (A : Vec G) : det (fr A) = q • det A
  fr_seq {X : Space k} {G : GD X} {A B C : Vec G} {b} :
    Vec.Seq b A B C → Vec.Seq b (fr A) (fr B) (fr C)
  fr_pull {X Y : Space k} {G : GD X} {H : GD Y}
    {f : Y ⟶ X} (g : GD.Map H G f) (A : Vec G) :
    fr (A.pull g) = (fr A).pull g

namespace Dynamics

variable (d : Dynamics k) {M : Span G} {N : Span H} {b : Bool}

section

variable {A B C : Vec G}

lemma mem_right (h : Vec.Seq b A B C) (hA : d.det A ∈ M) (hC : d.det C ∈ M) :
    d.det B ∈ M := by
  rw [← d.det_seq h] at hC
  simpa using M.sub_mem hC hA

lemma mem_seq (h : Vec.Seq b A B C) (hA : d.det A ∈ M) (hB : d.det B ∈ M) :
    d.det C ∈ M := d.det_seq h ▸ M.add_mem hA hB

lemma mem_pull (i : Test M N) (h : d.det A ∈ M) : d.det (A.pull i.g) ∈ N := by
  rw [d.det_pull]
  exact i.mem _ h

lemma mem_fr (h : d.det A ∈ M) : d.det (d.fr A) ∈ M := by
  rw [d.det_fr]
  exact M.toAddSubmonoid.nsmul_mem h _

end

abbrev Measured (M : Span G) := {A : Vec G // d.det A ∈ M}

def charge (A : d.Measured M) : Charge M :=
  incl M ⟨d.det A.1, A.2⟩

lemma charge_line (L : ELine G) (hL : wt L ∈ M) (h : d.det (.ofLine L) ∈ M) :
    d.charge ⟨.ofLine L,h⟩ = line L hL :=
  congrArg (incl M) (Subtype.ext (d.det_line L))

lemma charge_seq (A B C : d.Measured M) (h : Vec.Seq b A.1 B.1 C.1) :
    d.charge A + d.charge B = d.charge C := by
  rw [charge, charge, charge, ← map_add]
  exact congrArg (incl M) (Subtype.ext (d.det_seq h))

def state (M : Span G) : State where
  R := Charge M
  Vec := d.Measured M
  rank A := A.1.rank
  charge := d.charge
  Seq b A B C := Vec.Seq b A.1 B.1 C.1
  swap h := h.swap
  assoc {b A B C _ _} h j := by
    obtain ⟨F,u,v⟩ := h.assoc j
    exact ⟨⟨F, d.mem_seq u B.2 C.2⟩, u, v⟩
  seq_zero b A := by
    obtain ⟨O,r,h⟩ := Vec.seq_zero b A.1
    exact ⟨⟨O,d.mem_right h A.2 A.2⟩, r, h⟩
  eq_of_zero h e := Subtype.ext (h.eq e)
  ranks h := h.ranks
  det {b _ _ E _ _} h j _ _ _ := (d.charge_seq _ _ E h).trans (d.charge_seq _ _ E j).symm
  q := d.q
  lt_q := d.lt_q
  fr A := ⟨d.fr A.1, d.mem_fr A.2⟩
  fr_rank A := d.rank_fr A.1
  fr_seq h := d.fr_seq h
  fr_charge A := by
    rw [charge, charge, ← nsmul_eq_mul, ← map_nsmul]
    exact congrArg (incl M) (Subtype.ext (d.det_fr A.1))

def map (i : Test M N) : (d.state M).Map (d.state N) where
  v A := ⟨A.1.pull i.g, d.mem_pull i A.2⟩
  r := i.change.toRingHom
  rank _ := Vec.rank_pull ..
  seq h := Vec.Seq.pull h i.g
  charge A := (i.change_incl _).trans (congrArg (incl N) (Subtype.ext (d.det_pull _ A.1).symm))
  fr A := Subtype.ext (d.fr_pull _ A.1).symm

lemma comparison {A T V L Q : d.Measured M}
    (h : Vec.Comparison M b A.1 T.1 V.1 L.1 Q.1) :
    (d.state M).Comparison b A T V L Q := by
  rcases h with ⟨B,h,j⟩|⟨S,U,F,B,hs,h,j,p,q,r⟩
  · exact .inl ⟨⟨B,d.mem_right h L.2 A.2⟩,h,j⟩
  · have hs : d.det (.ofLine S) ∈ M := by rwa [d.det_line]
    have hf := d.mem_seq p A.2 hs
    exact .inr ⟨⟨_,hs⟩,⟨U,d.mem_right h hs T.2⟩,⟨_,hf⟩,⟨B,d.mem_right q L.2 hf⟩,rfl,h,j,p,q,r⟩

def system (s : State) : Prop :=
  ∃ (X : Space k) (G : GD X) (M : Span G), s = d.state M

lemma here (M : Span G) : d.system (d.state M) := ⟨_,_,M,rfl⟩

lemma detects : Detects d.system where
  compare := by
    rintro _ ⟨X,G,M,rfl⟩ b A T V ⟨L,hL⟩ Q z h j r hz
    obtain ⟨L,rfl⟩ := Vec.exists_line L r
    obtain ⟨_,_,N,i,u,v⟩ := Vec.compare L (by rwa [← d.det_line]) h j hz
    exact ⟨_, d.here N, d.map i, u, d.comparison v⟩
  append := by
    rintro _ ⟨X,G,M,rfl⟩ b A ⟨S,hS⟩ V ⟨L,hL⟩ z h ⟨Q,j⟩ r s hz
    obtain ⟨L,rfl⟩ := Vec.exists_line L r
    obtain ⟨S,rfl⟩ := Vec.exists_line S s
    have ls : wt L ∈ M := by rwa [← d.det_line]
    have ss : wt S ∈ M := by rwa [← d.det_line]
    change Charge M at z
    change (d.charge ⟨.ofLine S,hS⟩ - d.charge ⟨.ofLine L,hL⟩) * (z : Charge M) = 0
    rw [d.charge_line S ss, d.charge_line L ls]
    apply Vec.append L S ls ss h j
    intro Y H N i B hb
    have m := d.mem_right hb (d.mem_pull i hL) (d.mem_pull i A.2)
    exact hz _ (d.here N) (d.map i) ⟨⟨B,m⟩,hb⟩

lemma relations (M : Span G) : (d.state M).Relations := d.detects.relations (d.here M)

end Dynamics

end OAI.NumberTheory.Langlands.AG.Tangent
