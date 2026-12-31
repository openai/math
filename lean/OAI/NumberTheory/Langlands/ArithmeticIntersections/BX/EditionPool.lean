module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Assembly
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry.Enamel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry.RealizationProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.BXProofRetain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Unions
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Swatch.Valid.Schedulable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.PrivateEdition
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.InkAPI.Ink

/-! # A gathering pool publishing full editions -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Arith Carry Selection

section
variable [HaveSun] {B : Base} [B.Valid] {T : PlaceTower}
    {C : GField → ℝ} {u : Basis} {a : Reel.Archive B}
    {I : Type} {U : UFrame I} (r : Base.Home B U)

section
variable {K : LabelKit} {o : Loom K} {S : Meters.Script K}

private structure Agrees (P Q : Swatch B o S) : Prop where
  sample {p} (x : S.samples.Name p) d : sampleMix P x d → sampleMix Q x d
  shot x d : shotMix P x d → shotMix Q x d

private lemma carryOne [Enamel] [Selection.Theory]
    {P : Swatch B o S} {Q : I → Swatch B o S}
    (h : P.Valid Set.univ)
    (w : ∀ i, (Q i).Valid Set.univ) (g : ∀ i, Agrees P (Q i)) :
    ∃ Q' : Swatch B o S, Q'.Valid Set.univ ∧ Agrees P Q' ∧
      ∀ d : Meters.Stencil S.samples, d.Valid S →
        Marking.Lifts r (fun i => (Q i).mark d) (Q'.mark d) := by
  have al : Aligned Q (fun _ => Set.univ) :=
    ⟨fun p x => (h.tape.sampleCoh (Set.mem_univ p) x).mono fun d hd i _ => (g i).sample x d hd,
      fun x => (h.tape.shotCoh x).mono fun d hd i => (g i).shot x d hd⟩
  obtain ⟨Q',w',-,k,m⟩ := carry r (E := Set.univ)
    (fun _ _ => .of_forall fun _ => Set.mem_univ _) (fun _ => Set.univ_nonempty) Q w
    (.inl fun i => (w i).level Set.univ_nonempty) al
  exact ⟨Q',w',
    ⟨fun x d hd => k.sample _ (Set.mem_univ _) x d fun i _ => (g i).sample x d hd,
      fun x d hd => k.shot x d fun i => (g i).shot x d hd⟩,
    fun d h p => m d h p (Set.mem_univ _)⟩

end

variable [Enamel] [Selection.Theory] [Digit.API] [Marking.TransportAPI]

private def mark (a : Reel.Archive B) (P : Roll B T C u .narrow) : Marking B :=
  literal a ⊔ P.proto.marking ⊔ P.ordMarking

variable {P : Roll B T C u .narrow}

/-- Fixing an initial roll, continue to roll around inside the base.
    Need common coherence schedules (spare axes) retained by all the
    descendants in order to continue rolling over possibly uncountable indices. -/
private def pool (a : Reel.Archive B) (P : Roll B T C u .narrow) : Set (Marking B) :=
  {m | ∃ Q : Roll B T C u .narrow, m = mark a Q ∧ Q.Valid (literal a) Set.univ ∧
    ∀ o, Agrees (P.ordinary o) (Q.ordinary o)}

private theorem moves (mr : Marking.Lifts r (fun _ => literal a) (literal a))
    (w : P.Valid (literal a) Set.univ)
    {m : I → Marking B} (hm : ∀ i, m i ∈ pool a P) :
    ∃ n ∈ pool a P, Marking.Lifts r m n := by
  have := of_enamel
  have := retain
  choose Q me wQ g using hm
  obtain ⟨phy,hphy,lphy⟩ := Retain.carry r (fun i => (Q i).proto) (fun i =>
    let h := (wQ i).proto; ⟨h,h.swatch.level Set.univ_nonempty⟩)
  choose z hz gz lz using fun o =>
    carryOne r (w.ordinary o) (fun i => (wQ i).ordinary o) (fun i => g i o)
  let Q' : Roll B T C u .narrow := ⟨z,phy⟩
  have om : Marking.Lifts r (fun i => (Q i).ordMarking) Q'.ordMarking :=
    Marking.lifts_iSup (fun o => lz o _ (Meters.Ordinary.strong_valid o.val _ _))
  have mv : Marking.Lifts r m (mark a Q') := by
    rw [funext me]
    exact (mr.sup lphy).sup om
  have jm : (mark a Q').Joint := mv.joint (.of_forall fun i => by
    rw [me i]
    exact fun p => (wQ i).joint p (Set.mem_univ _))
  exact ⟨_,⟨Q',rfl,⟨hz,hphy.toReady, fun p _ => jm p⟩,gz⟩,mv⟩

omit [Marking.TransportAPI] in
private theorem publishable
    (ha : a.Valid) {m : Marking B} (hm : m ∈ pool a P) :
    ∃ D : Book B T C u, D.Valid ∧ (∀ o, (D.ordinary o).Plus) ∧
      D.archive = a ∧ literal D.archive ⊔ D.proto.marking ⊔ (⨆ o, (D.ordinary o).marking) = m := by
  have := of_enamel
  have := retain
  obtain ⟨Q,rfl,wQ,-⟩ := hm
  obtain ⟨Z,hZ,me,pe,d⟩ := Recipe.collect wQ
  have hz : Book.Valid ⟨Z,a⟩ := ⟨hZ,ha⟩
  refine ⟨_, hz, d, rfl, ?_⟩
  change literal a ⊔ Z.proto.marking ⊔ Z.ordMarking = _
  rw [me,pe]
  rfl
end

open Mixed Reel in
/-- Ink pool with the book itself available. -/
public theorem ink_book [Reel.ReturningAPI] [Reel.PaintAPI]
    [Selection.Theory] [Enamel] [Digit.API]
    [Marking.TransportAPI] [First.BX]
    [HaveSun] {C : GField → ℝ} {B : Base} [B.Valid] {κ T u}
    (ec : B.R.EC κ) {a : Archive B} (ha : a.Valid)
    (s : ∀ E, Initial E →
      ∃ (A : Base) (_ : A.Regular) (_ : Full A.R)
          (m : Map B.R A.R) (h : B.Preserves A m)
          (b : Archive A) (P : Roll A T C u (.wide E)),
        m.Strong ∧ Trimmed A.R ∧ A.R.SizeLE κ ∧
        b.Valid ∧ Archive.Across h a b ∧ P.Valid b.marking E) :
    ∃ P : Pool B, P.Gathers ∧ (∃ m ∈ P, Marking.Joint m) ∧
      ∀ m ∈ P, ∃ D : Book B T C u,
        D.Valid ∧ (∀ o, (D.ordinary o).Plus) ∧ D.archive = a ∧
        literal D.archive ⊔ D.proto.marking ⊔ (⨆ o, (D.ordinary o).marking) = m := by
  have := of_enamel
  -- Recipe as in recipes.
  have q : Recipe T C u (literal a) := by
    refine ⟨ha.exhausts ec,fun E hE => ?_⟩
    obtain ⟨A,hA,full,m,g,b,P,hm,ht,hs,hb,ac,hP⟩ := s E hE
    exact ⟨A,hA,full,literal b,P,ac.returns ha hb ec ht hs hm,hP⟩
  obtain ⟨P,w⟩ := q.roll
  refine ⟨pool a P,?_,⟨mark a P, ?_, ?_⟩,?_⟩
  · intro I U _ small
    obtain ⟨_,ec⟩ := B.exists_ec
    obtain ⟨r,hr,mr⟩ := ha.home ec U small
    exact ⟨r,hr,fun _ => moves r mr w⟩
  · exact ⟨P,rfl,w,fun _ => ⟨fun _ _ => id,fun _ _ => id⟩⟩
  · exact fun p => w.joint p (Set.mem_univ _)
  · exact fun m hm => publishable ha hm

public theorem ink [Reel.ReturningAPI] [Reel.PaintAPI]
    [Selection.Theory] [Enamel] [Digit.API]
    [Marking.TransportAPI] [First.BX] : InkAPI where
  pool := by
    intro _ C B _ κ T u ec a ha s
    have := of_enamel
    have := retain
    obtain ⟨P,g,j,w⟩ := ink_book ec ha s
    refine ⟨P,g,j,?_⟩
    intro m hm
    obtain ⟨Z,hz,d,e,t⟩ := w m hm
    obtain ⟨D,hD,oe,ae,we⟩ := hz.edition
    refine ⟨D,hD,by rw [oe]; exact d,ae.trans e,?_⟩
    rw [Mixed.editionMark,oe,ae,we]
    exact t

public theorem editionPool [Meters.HaveTheater] [InkAPI] : Mixed.EditionPoolAPI where
  pool := by
    intro _
    obtain ⟨C,hC,h⟩ := Meters.HaveTheater.theater
    refine ⟨C,hC,?_⟩
    intro B _ T u
    obtain ⟨κ,ec⟩ := B.exists_ec
    obtain ⟨a,ha,s⟩ := h B κ ec T u
    obtain ⟨P,g,j,w⟩ := InkAPI.pool ec ha s
    refine ⟨P,g,j,?_⟩
    intro m hm _
    obtain ⟨D,hD,d,-,e⟩ := w m hm
    exact ⟨D,hD,d,e.le⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
