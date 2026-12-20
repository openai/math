module
public import OAI.NumberTheory.EllipticRank.Engine.Core
public import OAI.NumberTheory.EllipticRank.HX.Plate

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.PlateBuild
open OAI.NumberTheory.RankCircuits NSA Growth Engine HX Little
set_option synthInstance.maxSize 4096

/-- Targets are indexing types; single tag, coefficients integer vectors. Sensors for
(serial, handle); we'll require serial standard. -/
def font : Alphabet where
  Tag := PUnit
  Target := Type
  Coef _ a := a → ℤ
  Sensor _ := ULift (ℕ × ℕ)

@[internal] def letters := std font

@[internal] def tgt (A : NSA.Obj.{0}) : Target letters := ★(A)

@[internal] def ix (a : Target letters) : NSA.Obj.{0} := ★(a)

@[simp] lemma ix_tgt (A) : ix (tgt A) = A := by standardize; rfl
@[simp] lemma tgt_ix (a) : tgt (ix a) = a := by standardize; rfl
lemma tgt_surj : Function.Surjective tgt := fun a => ⟨_,tgt_ix a⟩
lemma tgt_inj : Function.Injective tgt := fun _ _ e => by simpa using congrArg ix e

@[internal] def serial {a} (r : Sensor (s := letters) a) : ℕˢ := ★(r.down.1)
@[internal] def handle {a} (r : Sensor (s := letters) a) : ℕˢ := ★(r.down.2)

@[internal] def issue (a : Target letters) (n x : ℕˢ) : Sensor a := ★(⟨n,x⟩)

@[simp] lemma serial_issue (a n x) : serial (issue a n x) = n := by standardize; rfl
@[simp] lemma handle_issue (a n x) : handle (issue a n x) = x := by standardize; rfl

/-- Target for a Little wire. -/
@[implicit_reducible] def port {D} (A : Wire D) := tgt A.ix

@[legal] lemma legal_port {D} : Legal (@port D) := by unfold port; legal

variable {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : C.Obj}
variable (p : Plate h X)

/-- Decode a sensor: bottom at serial 0; otherwise browse. -/
def issueText : ℕ → ∀ A : Wire D, ℕˢ → (on h X A).Sub
| 0 => fun _ _ => ⊥
| n+1 => p.browse n

def text (A : Wire D) (n x : ℕˢ) := issueText p (Function.invFun std n) A x

lemma text_std (A : Wire D) (n : ℕ) (x) : text p A (std n) x = issueText p n A x := by
  rw [text,Function.leftInverse_invFun std_injective]

@[legal] lemma legal_issueText (n) : Legal (issueText p n) := by
  cases n <;> unfold issueText <;> legal

/-- Sensor interpretation. -/
def body (A : Wire D) (r : Sensor (port A)) :=
  text p A (serial r) (handle r)

lemma body_issue (A : Wire D) (n : ℕ) (x) :
    body p A (issue (port A) (std n) x) = issueText p n A x := by
  simp [body,text_std]

/-- Checking a serial/handle pair: serial standard, target small, decoded cut tight. -/
def Printed (I : NSA.Obj.{0}) (n x : ℕˢ) :=
  (∃ k, n = std k) ∧ ∃ _small : D.Small I, p.Tight (text p ⟨I⟩ n x)

/-- Admissible sensor. -/
def Valid {a : Target letters} (r : Sensor a) := Printed p (ix a) (serial r) (handle r)

lemma valid_small {I} {r : Sensor (tgt I)} (hr : Valid p r) : D.Small I :=
  (show Printed p I _ _ from by simpa only [Valid,ix_tgt] using hr).2.choose

lemma valid_iff {A : Wire D} {r : Sensor (port A)} :
    Valid p r ↔ (∃ k, serial r = std k) ∧ p.Tight (body p A r) := by
  rw [Valid,show ix (port A) = A.ix from ix_tgt _,Printed]
  exact and_congr_right fun _ =>
    ⟨fun ⟨_,h⟩ => h, fun h => ⟨A.small,h⟩⟩

/-- Legal truncated decoder. -/
def picker : ℕ → ∀ (A : Wire D), ℕˢ → ℕˢ → (on h X A).Sub
| 0 => fun A _ => issueText p 0 A
| k+1 => fun A n x =>
  if n = std (k+1 : ℕ) then issueText p (k+1) A x else picker k A n x

@[legal] lemma legal_picker (k) : Legal (picker p k) := by
  induction k with
  | zero => unfold picker; legal
  | succ k ih =>
    unfold picker
    generalize picker p k = f at *
    legal

private lemma pick (A : Wire D) (k l : ℕ) (hl : l ≤ k) (x) :
    picker p k A (std l) x = text p A (std l) x := by
  induction k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hl
    rw [picker,text_std]
  | succ k ih =>
    simp only [picker,std_inj]
    split
    · subst l; rw [text_std]
    · exact ih (by omega)

/-- Uniform standard bound for internal codes over sparse probes. -/
private lemma uniform (P : Probe) (n : P → ℕˢ) (hn : ∀ i, ∃ l, n i = std l)
    (pn : Plot n) :
    ∃ k : ℕ, ∀ i, ∃ l ≤ k, n i = std l := by
  cases isEmpty_or_nonempty P
  · exact ⟨0, fun i => isEmptyElim i⟩
  rename_i ne
  have : HFinite P := Testable.finite
  have q : Legal n := by legal
  obtain ⟨i,g⟩ : ∃ i, ∀ j, n j ≤ n i := by
    obtain ⟨f,hf⟩ := q.internal
    rw [hf]; standardize with this ne; exact Finite.exists_max _
  obtain ⟨k,e⟩ := hn i

  refine ⟨k,fun j => ?_⟩
  obtain ⟨l,t⟩ := hn j
  exact ⟨l,by simpa [e,t] using g j,t⟩

/-- Legal version of `body` on valid sensors. -/
def readValid (A : Wire D) (r : Sensor (port A)) (_ : Valid p r) :=
  body p A r

@[legal] lemma legal_readValid : Legal (readValid p) := by
  legal_intro T A hA r hr v hv
  obtain ⟨k,g⟩ := uniform T (fun i => serial (r i)) (fun i => (v i).1) (by legal)
  have e : (fun i => readValid p (A i) (r i) (v i)) =
      fun i => picker p k (A i) (serial (r i)) (handle (r i)) := by
    funext i
    obtain ⟨l,h,e⟩ := g i
    rw [readValid,body,e,pick _ _ _ _ h]
  rw [e]; legal

/-- Zero-test sensor. -/
abbrev eye (A : Wire D) := issue (port A) (std (0:ℕ)) 0

@[legal] lemma legal_eye : Legal (@eye D) := by unfold eye; legal

lemma body_eye (A : Wire D) : body p A (eye A) = ⊥ := body_issue p A 0 _

lemma valid_eye (A : Wire D) : Valid p (eye A) := by
  rw [valid_iff,body_eye]
  exact ⟨⟨_,serial_issue ..⟩,p.tight_bot A⟩

/-- Legal selection of valid sensors naming a family of tight cuts on a probe. -/
lemma encode {P : Probe} (A : P → Wire D)
    {U : ∀ i, (on h X (A i)).Sub} (t : ∀ i, p.Tight (U i))
    (ha : Legal A := by legal) (hu : Legal U := by legal) :
    ∃ r : ∀ i, Sensor (port (A i)), Legal r ∧
      (∀ i, Valid p (r i)) ∧ ∀ i, body p (A i) (r i) = U i := by
  obtain ⟨n,g⟩ := p.enum_all ha hu t
  obtain ⟨f,l⟩ := g n le_rfl
  have e (i) : body p (A i) (issue _ (std (n+1)) (f i)) = U i :=
    (body_issue ..).trans (l i)
  exact ⟨_,by legal, fun i => (valid_iff p).mpr ⟨⟨_,serial_issue ..⟩,by rw [e];exact t i⟩,e⟩

end OAI.NumberTheory.EllipticRank.PlateBuild
