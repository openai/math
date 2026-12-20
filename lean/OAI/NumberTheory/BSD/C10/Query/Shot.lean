module
public import OAI.NumberTheory.BSD.C09.Quaternion.Defs
public import OAI.NumberTheory.BSD.C10.DSL.ConfigOps
public import OAI.NumberTheory.BSD.C10.Sec.Exit
public import OAI.NumberTheory.BSD.C09.Quaternion.Push

set_option autoImplicit false
open scoped Quaternion Matrix
open Function

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C10

/-- A single query with intrinsic support. -/
structure Shot where
  supp : Idx
  atom : supp → QAtom

namespace Shot

/-- A shot placed on anchor set `A`. -/
structure At (A : Type) where
  s : Shot
  emb : s.supp ↪ A

variable {A B C : Type}

/-- Limiting column. -/
def col (s : Shot) : QCol s.supp := .ofFun fun i => (s.atom i).q

theorem col_apply (s : Shot) (i j) : s.col i j = (s.atom i).q := rfl

/-- Constant shot with given column. -/
@[implicit_reducible]
def of [Fintype A] [DecidableEq A] (x : QCol A) : Shot :=
  ⟨.of A, fun i => .const (x i ())⟩

@[simp]
theorem col_of [Fintype A] [DecidableEq A] (x : QCol A) : (of x).col = x := rfl

abbrev place (s : Shot) (f : s.supp ↪ A) : At A := ⟨s,f⟩

namespace At

@[implicit_reducible]
def push (f : A ↪ B) (q : At A) : At B := ⟨q.s, q.emb.trans f⟩

@[simp]
theorem push_s (f : A ↪ B) (q : At A) : (q.push f).s = q.s := rfl

@[simp]
theorem push_emb (f : A ↪ B) (q : At A) : (q.push f).emb = q.emb.trans f := rfl

@[simp]
theorem push_refl (q : At A) : q.push (.refl _) = q := rfl

@[simp]
theorem push_push (f : A ↪ B) (g : B ↪ C) (q : At A) :
    (q.push f).push g = q.push (f.trans g) := rfl

def col (q : At A) : QCol A := qpush q.emb * q.s.col

theorem col_emb (q : At A) (i j) : q.col (q.emb i) j = q.s.col i j :=
  qpush_mul_apply q.emb.injective _ _ _

theorem col_of_notMem (q : At A) {i} (h : i ∉ Set.range q.emb) (j) :
    q.col i j = 0 :=
  qpush_mul_apply_of_notMem h _ _

theorem col_push [Fintype A] (f : A ↪ B) (q : At A) :
    (q.push f).col = qpush f * q.col := by
  change qpush (f ∘ q.emb) * q.s.col = _
  rw [qpush_comp, Matrix.mul_assoc]; rfl

end At

@[simp]
theorem col_place (s : Shot) (f : s.supp ↪ A) :
    (s.place f).col = qpush f * s.col := rfl

/-- One ordinary vertex querying the anchors.
Diagonal `d` assumed positive (default 1);
its effective width is `a * d`. -/
@[implicit_reducible]
def ord (s : Shot) (d : ℝ) : OrdGroup where
  supp := s.supp
  I := .unit
  query i _ := s.atom i
  bg := 0
  diag _ := if 0 < d then d else 1
  pos _ := by split; assumption; exact zero_lt_one

theorem ord_diag (s : Shot) {d : ℝ} (hd : 0 < d) (i) : (s.ord d).diag i = d :=
  ite_eq_left hd

@[simp]
theorem ord_query (s : Shot) (d i j) : (s.ord d).query i j = s.atom i := rfl

@[implicit_reducible]
def pack (s : Shot) (d : ℝ) : Pack palette :=
  .ofOrd _ (.sing (s.ord d))

@[implicit_reducible]
def At.add (c : Cfg) (q : At c.A) (d : ℝ) : Cfg :=
  c.addOrd (q.s.pack d).ord fun _ => q.emb

namespace At

@[implicit_reducible]
def face (c : Cfg) (q : At c.A) (d : ℝ) :
    Face c (q.add c d) (q.s.pack d) :=
  c.addOrdFace (q.s.pack d).ord fun _ => q.emb

@[simp]
theorem face_anc (c : Cfg) (q : At c.A) (d : ℝ) :
    (q.face c d).anc = Embedding.refl c.A := rfl

variable {c c' : Cfg}

/-- Extend a configuration morphism to carry along a shot. -/
@[implicit_reducible]
def addHom (f : c.Hom c') (q : At c.A) (d : ℝ) :
    (q.add c d).Hom ((q.push f.anc).add c' d) :=
  f.addOrd (q.s.pack d).ord fun _ => q.emb

theorem face_sq (f : c.Hom c') (q : At c.A) (d : ℝ) :
    (q.face c d).Sq ((q.push f.anc).face c' d) f (q.addHom f d) :=
  f.addOrd_sq (q.s.pack d).ord fun _ => q.emb

end At
def vert (s : Shot) (d : ℝ) : (s.pack d).Vert := ⟨(), ()⟩

theorem vert_unique (s : Shot) (d : ℝ) (v : (s.pack d).Vert) : v = s.vert d := rfl

theorem pack_ordDiag (s : Shot) {d : ℝ} (hd : 0 < d) (v) :
    (s.pack d).ordDiag v = d := s.ord_diag hd v.2

@[simp]
theorem pack_bg (s : Shot) (d) : (s.pack d).bg = 0 := by
  apply C09.Edges.ext
  intro v w
  rw [s.vert_unique d v, s.vert_unique d w]
  rw [(s.pack d).bg.diag]; rfl

theorem pack_fullLen (s : Shot) {d : ℝ} (hd : 0 < d) (a : ℕ) (v) :
    (s.pack d).fullLen a v = a * d := by
  simp [Pack.fullLen, s.pack_ordDiag hd]

def exit (s : Shot) (d : ℝ) (p : Portion) : Exit (s.pack d) :=
  .ofOrd _ fun _ => p

@[simp]
theorem exit_ord (s : Shot) (d p v) : (s.exit d p).ord v = p := rfl

theorem exit_fits (s : Shot) {d : ℝ} (hd : 0 < d) {p : Portion} {a : ℕ}
    (hp : (p.len : ℝ) ≤ a*d) :
    (s.exit d p).Fits a := fun _ => by simpa [s.pack_fullLen hd] using hp

@[simp]
theorem exit_weight (s : Shot) (d p a) : (s.exit d p).weight a = (p.len : ℝ) := by
  let : Unique (s.pack d).Vert := ⟨⟨s.vert d⟩, s.vert_unique d⟩
  let : IsEmpty (s.pack d).aux.ix := inferInstanceAs (IsEmpty Empty)
  simp [Exit.weight]

theorem exit_le_exit (s : Shot) (d) {p p' : Portion} (h : p.Inside p') :
    s.exit d p ≤ s.exit d p' :=
  ⟨fun _ => h, fun i => Empty.elim i⟩

end Shot
end OAI.NumberTheory.BSD.C10
