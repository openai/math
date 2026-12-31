module

public import OAI.NumberTheory.Langlands.AG.BShortDet
public import OAI.NumberTheory.Langlands.AG.Tangent.CyclicBlock
public import OAI.NumberTheory.Langlands.AG.FrobLine

/-!
# Absolute Frobenius dynamics
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k]
variable {X Y : Space k} {G : GD X} {H : GD Y}

section

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p]

lemma QC.IsBundle.frobPull {E : QC X} (h : E.IsBundle) :
    ((QC.frobPull p X).obj E).IsBundle :=
  fun _ x => h ((X.relFrob p).app x)

lemma QC.BShort.frobPull {E F P : QC X} {i : E ⟶ F} {j : F ⟶ P} (h : BShort i j) :
    BShort ((QC.frobPull p X).map i) ((QC.frobPull p X).map j) :=
  ⟨h.left.frobPull p, h.mid.frobPull p, h.right.frobPull p,
    fun x => h.ev ((X.relFrob p).app x)⟩

lemma EQC.BShort.frobPull {E F P : EQC G} {i : E ⟶ F} {j : F ⟶ P} (h : BShort i j) :
    BShort ((EQC.frobPull p G).map i) ((EQC.frobPull p G).map j) :=
  h.hom.frobPull p

namespace Tangent

def Bundle.fr (A : Bundle G) : Bundle G :=
  ⟨(EQC.frobPull p G).obj A.obj, _, A.has.underFrob p⟩

def Vec.fr : Vec G → Vec G := lift (fun A => (A.fr p).vec)
  (fun _ _ e i => vec_eq.mpr ⟨e, ⟨(EQC.frobPull p G).mapIso i⟩⟩)

namespace Vec

lemma rank_fr (A : Vec G) : (A.fr p).rank = A.rank := by induction A; rfl

lemma fr_dual (A : Vec G) : A.dual.fr p = (A.fr p).dual := by induction A; rfl

lemma fr_pull {f : Y ⟶ X} (g : GD.Map H G f) (A : Vec G) :
    (A.pull g).fr p = (A.fr p).pull g := by
  induction A with | vec A =>
    exact vec_eq.mpr ⟨rfl, ⟨eqToIso (congrArg (·.obj A.obj) (EQC.pull_frobPull p g))⟩⟩

lemma SES.fr {A B C : Vec G} (h : SES A B C) :
    SES (A.fr p) (B.fr p) (C.fr p) := by
  cases h with
  | vec e h => exact .vec e (h.frobPull p)

lemma Seq.fr {A B C : Vec G} {b} (h : Seq b A B C) :
    Seq b (A.fr p) (B.fr p) (C.fr p) := by
  cases b <;> exact SES.fr p h

end Vec

end Tangent

end

namespace Tangent.Dynamics

/-- Along a Frobenius cycle, bundles with matching paths are cyclic. -/
lemma cyclic_of_perm {I : Type*} [Finite I] (σ : Equiv.Perm I)
    (d : Dynamics k) (V : I → Vec G) (M : Span G)
    (h : ∀ i, Vec.Path M (V (σ i)) (d.fr (V i))) (i) :
    d.Cyclic M (V i) := by
  have h' (n : ℕ) : Vec.Path M (V ((σ^n) i)) (d.fr^[n] (V i)) := by
    induction n with
    | zero => rw [pow_zero]; exact .refl
    | succ n ih =>
      rw [pow_succ', Function.iterate_succ_apply']
      exact (h _).trans (ih.fr d)
  exact ⟨orderOf σ, orderOf_pos _, by simpa [pow_orderOf_eq_one] using h' (orderOf σ)⟩

end Tangent.Dynamics

namespace Tangent


lemma Bundle.vec_asLine (A : Bundle G) (h : A.rank = 1) :
    Vec.ofLine (A.asLine h) = A.vec := vec_eq.mpr ⟨h.symm, ⟨.refl _⟩⟩

/-- Hom(high, low) gives a block when one side of the panel has rank 1
and the ambient bundle is cyclic. -/
lemma Dynamics.Cyclic.tangential {d : Dynamics k} {M : Span G} {V : Vec G}
    (h : d.Cyclic M V) {b : Bool}
    (high low : Bundle G) (s : Vec.Seq b high.vec low.vec V)
    (rk : high.rank = 1 ∨ low.rank = 1)
    {x : M} (hx : d.det high.vec = x.1)
    {r} (hr : r = high.rank * low.rank) {E}
    (e : E ≅ high.dual.obj.tensor low.obj) :
    Tangential d r x E := by
  rcases rk with hh | hl
  · refine ⟨high.asLine hh, low, V, b, ?_, by simpa [hh] using hr.symm,
      h, by rwa [Bundle.vec_asLine], ⟨e ≪≫ EQC.tensorComm ..⟩⟩
    rw [← d.det_line, Bundle.vec_asLine]
    exact hx
  · refine ⟨(low.asLine hl).dual, high.dual, V.dual, !!b, ?_, ?_, h.dual, ?_,
      ⟨e ≪≫ EQC.tensorIso (.refl _) (EQC.bidualIso low.bund)⟩⟩
    · rw [wt_dual, ← d.det_line, Bundle.vec_asLine]
      rw [← hx, neg_eq_iff_add_eq_zero, add_comm, d.det_seq s, h.det]
    · change high.rank = r
      simp [hr, hl]
    · change Vec.Seq _ (Vec.ofLine (low.asLine hl)).dual _ _
      rw [Bundle.vec_asLine]
      exact s.swap.dual

namespace Vec.Path

lemma panel {M : Span G} (d : Dynamics k) {b c : Bool} {A B V W : Vec G}
    (s : Seq b A B V) (t : Seq c A B W)
    (rk : A.rank ≤ 1 ∨ B.rank ≤ 1)
    (ha : d.det A ∈ M) (hb : d.det B ∈ M) :
    Path M V W := by
  rcases rk with a | r
  · rcases (by omega : A.rank = 0 ∨ A.rank = 1) with r | r
    · rw [← s.swap.eq r, ← t.swap.eq r]
    · exact of_line d r ha s t
  · rcases (by omega : B.rank = 0 ∨ B.rank = 1) with r | r
    · rw [← s.eq r, ← t.eq r]
    · exact of_line d r hb s.swap t.swap

end Vec.Path

def Bundle.det (A : Bundle G) := wt (A.obj.det A.has)

def Vec.det : Vec G → RealCoeff (EPic G) :=
  lift Bundle.det (by
    rintro ⟨A,m,hA⟩ ⟨B,n,hB⟩ (e : m = n) i
    subst n
    exact congrArg RealCoeff.of (EQC.det_congr i hA hB))

namespace Vec

lemma det_line (L : ELine G) : (ofLine L).det = wt L :=
  congrArg RealCoeff.of (EQC.det_one L.isLine)

lemma SES.det {A B C : Vec G} (h : SES A B C) : A.det + B.det = C.det := by
  cases h with
  | @vec A B C i q e h =>
    rcases C with ⟨C,n,hC⟩
    change _ = n at e
    subst n
    change RealCoeff.of _ + RealCoeff.of _ = RealCoeff.of (C.det hC).cls
    rw [h.det_exact A.has B.has, map_add]

lemma Seq.det {A B C : Vec G} {b : Bool} (h : Seq b A B C) :
    A.det + B.det = C.det := by
  cases b
  · exact SES.det h
  · rw [add_comm]; exact SES.det h

lemma det_pull {f : Y ⟶ X} (g : GD.Map H G f) (A : Vec G) :
    (A.pull g).det = RealCoeff.map (EPic.pull g) A.det := by
  induction A with
  | vec A => exact (RealCoeff.map_of (EPic.pull g) (A.obj.det A.has).cls).symm

lemma det_fr (p : ℕ) [Fact p.Prime] [ZeroCast k p] (A : Vec G) :
    (A.fr p).det = p • A.det := by
  induction A with
  | vec A =>
    change RealCoeff.of ((A.obj.det A.has).frobPull p).cls = _
    rw [ELine.cls_frobPull, map_nsmul]
    rfl

end Vec

def frobeniusDynamics (k : Type) [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] :
    Dynamics k where
  det := Vec.det
  det_line := Vec.det_line
  det_seq := Vec.Seq.det
  det_pull := Vec.det_pull
  q := p
  lt_q := Fact.out (p:=p.Prime) |>.one_lt
  fr := Vec.fr p
  rank_fr := Vec.rank_fr p
  fr_dual := Vec.fr_dual p
  det_fr := Vec.det_fr p
  fr_seq := Vec.Seq.fr p
  fr_pull := Vec.fr_pull p

end Tangent

end OAI.NumberTheory.Langlands.AG
