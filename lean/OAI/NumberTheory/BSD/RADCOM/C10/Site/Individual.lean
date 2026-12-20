module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.RankLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Star
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Calib
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ops
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Split
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.BoardProducts

/-!
# Individual atoms

Bundling a family of individuals, ink and background.
Evaluate the associated term by simply adjoining all individuals to a desk.
The resulting rank is a volume on the individuals alone.
A subfamily restricts the section term by a corresponding cylinder.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Sheet C09 OAI.NumberTheory.HeckeWeil.AR

/-- An individual system. -/
structure Individuals (I K : Type) where
  ind : K → Ind I
  ink : K ↪ ℕ
  bg : Edges K Packet

namespace Individuals

variable {I I' K L : Type} [Fintype I] [Fintype I'] [Fintype K] [Fintype L]
variable (A : Individuals I K)

@[instance_reducible] def atom : Atom I := .ofInd A.ind A.ink A.bg

omit [Fintype I] in
local instance : IsEmpty A.atom.spr.J := ⟨Empty.elim⟩

/-- Ambient coefficient. -/
def tray (s : Kit) : s.N.Ob := s.tray A.atom

/-- Associated term. -/
def term (s : Kit) (P : Pins I) : Term s P (A.tray s) :=
  (Term.atom s P A.atom).cast (by rw [Kit.panel, Kit.plate_empty, one_mul]; rfl)

/-- Place all individuals on desk. -/
@[instance_reducible]
def adjoin (d : Desk) (f : I ↪ d.I) : Atom d.I where
  spr := d.P
  tint := pinTint d.paint
  K := K
  fin := inferInstance
  ind := fun i => (A.ind i).map f
  ink := A.ink
  bg := A.bg

def asks : QMat I K := A.atom.asks

def res (a : ℕ) (X : HMat I) : HMat K :=
  A.atom.indD a - X.pull A.asks

theorem atom_res (a : ℕ) (X : HMat I) :
    A.atom.res a X = HMat.block 1 0 (A.res a X) := by
  apply HMat.ext; apply QMat.ext
  rintro (e|i) (e|j); exact Empty.elim e; exact Empty.elim e; exact Empty.elim e; rfl


omit [Fintype I] in
theorem clean : A.atom.Clean := fun j => Empty.elim j

def joint (d : Desk) (f : I ↪ d.I) : d.Joint f A.atom (A.adjoin d f) where
  desk :=
    { spr := .refl _
      ind := (show Empty ↪ K from Function.Embedding.ofIsEmpty)
      cols := (PinEmb.refl d.P).compat
      verts := fun i => Empty.elim i
      edges := fun i => Empty.elim i }
  atomEmb :=
    { spr := Function.Embedding.ofIsEmpty
      ind := .refl _
      cols := QMat.ext fun _ j => Empty.elim j
      verts := fun _ => rfl
      edges := fun _ _ => rfl }
  desk_colors := ⟨fun _ => rfl, fun i => Empty.elim i⟩
  atom_colors := ⟨fun j => Empty.elim j, fun _ => rfl⟩
  split := ⟨fun _ j => Empty.elim j, fun j => Or.inl ⟨j, rfl⟩⟩
  surj := Function.surjective_id

variable (s : Kit) {P : Pins I}

theorem eval_term [s.PPLaw] (c : Ctx P) :
    (A.term s P).eval c = s.atom c.shade (A.adjoin c.toDesk c.incl.anc) :=
  Term.eval_atom s A.clean (A.joint c.toDesk c.incl.anc)

theorem len_eval [s.PPLaw] [s.RankLaw] {c : Ctx P} {X} (w : c.Weighs X) :
    len ((A.term s P).eval c) = len (c.core s) * s.indVol A.bg (A.res s.a X) := by
  have e : c.seen c.incl.anc = X := by
    obtain ⟨Y,h,rfl⟩ := w.covariance
    rw [Desk.seen, show c.P.floor = Y from HMat.ext (QMat.inv_eq_of_mul_eq_one h)]
  rw [eval_term, Kit.len_joint (A.joint ..) w.pos, atom_res, e]
  rfl

theorem rk_term [s.PPLaw] [s.RankLaw] [s.PPRank] {X} (hx : P.Legal X) :
    (A.term s P).rk X = s.indVol A.bg (A.res s.a X) := by
  obtain ⟨c,w⟩ := hx.exists_ctx s
  exact mul_left_cancel₀ (w.pos_core s).ne' ((w.len_eval hx _).symm.trans (A.len_eval s w))

variable {A s}

/-- Color-preserving embedding on an anchor extension. -/
structure Sub (A : Individuals I K) (B : Individuals I' L) (f : I ↪ I') (e : K ↪ L) :
    Prop where
  ind (k) : B.ind (e k) = (A.ind k).map f
  ink (k) : B.ink (e k) = A.ink k
  bg (k l) : B.bg (e k) (e l) = A.bg k l

namespace Sub

variable {B : Individuals I' L} {f : I ↪ I'} {e : K ↪ L} (h : A.Sub B f e)
include h

def emb : AtomEmb f A.atom B.atom where
  spr := .refl _
  ind := e
  cols := QMat.ext fun _ j => Empty.elim j
  verts := h.ind
  edges := h.bg

def adjoin (d : Desk) (g : I' ↪ d.I) :
    AtomEmb (.refl _) (A.adjoin d (f.trans g)) (B.adjoin d g) where
  spr := .refl _
  ind := e
  cols := (PinEmb.refl d.P).compat
  verts k := by
    change (B.ind (e k)).map g = ((A.ind k).map (f.trans g)).map (.refl _)
    rw [h.ind, Ind.map_refl, Ind.map_trans]
  edges := h.bg

omit [Fintype I] [Fintype I'] in
theorem preserving (d : Desk) (g : I' ↪ d.I) :
    (h.adjoin d g).Preserving := ⟨fun _ => rfl, h.ink⟩

variable (s)

theorem tray_eq [s.PlugLaw] :
    A.tray s * s.trayOn B.atom (offRange e) = B.tray s :=
  (s.tray_emb h.emb h.ink).symm

omit [Fintype I] in
theorem boardRest (d : Desk) (g : I' ↪ d.I) :
    s.boardRest d.shade (h.adjoin d g) = s.trayOn B.atom (offRange e) := by
  rw [Kit.boardRest, Kit.panelRest,
    offRange_empty (f := .refl d.I) Function.surjective_id,
    offRange_empty (f := (h.adjoin d g).spr) Function.surjective_id,
    Kit.ancOn, Kit.plateOn, Finset.ten_empty, Finset.ten_empty, one_mul, one_mul,
    Kit.trayOn, Kit.trayOn]
  exact Finset.ten_congr rfl fun i _ => s.full_map _ _ _

variable [s.AtomLaw] [s.PPLaw]

theorem eval_le {P : Pins I} {Q : Pins I'} (g : PinEmb P Q) (hf : g.anc = f)
    (c : Ctx Q) :
    (B.term s Q).eval c ≤
      (A.term s P).eval (c.restrict g) * (s.trayOn B.atom (offRange e)).full := by
  subst f
  rw [eval_term, eval_term]
  have k := s.atom_emb c.shade (h.preserving c.toDesk c.incl.anc)
  rwa [boardRest] at k

theorem le_term {P : Pins I} {Q : Pins I'} (g : PinEmb P Q) (hf : g.anc = f) :
    B.term s Q ≤ (((A.term s P).lift g).amp _).cast (h.tray_eq s) :=
  h.eval_le s g hf

end Sub

/-- Two-part individual system. -/
structure Covers {J M : Type} (A : Individuals I K) (B : Individuals J M)
    (C : Individuals I' L) (f : I ↪ I') (g : J ↪ I') (u : K ↪ L) (v : M ↪ L) : Prop where
  left : A.Sub C f u
  right : B.Sub C g v
  split : Split u v

namespace Covers

variable {J M : Type} {B : Individuals J M} {C : Individuals I' L}
  {f : I ↪ I'} {g : J ↪ I'} {u : K ↪ L} {v : M ↪ L}
  (h : A.Covers B C f g u v)
include h

omit [Fintype I] [Fintype I'] [Fintype K] [Fintype L] in
theorem symm : B.Covers A C g f v u := ⟨h.right, h.left, h.split.symm⟩

variable [Fintype J] [Fintype M] (s)

section
variable [s.PlugLaw]

omit [Fintype I] [Fintype K] in
theorem rest : s.trayOn C.atom (offRange u) = B.tray s := by
  rw [h.split.offRange_left]
  refine Finset.ten_map_embedding v _ (s.commuteTrayFull C.atom) ?_
  intro k _
  change _ = s.full (B.ind k) (B.ink k)
  change s.full (C.ind (v k)) (C.ink (v k)) = _
  rw [h.right.ind, h.right.ink, Kit.full_map]

theorem mul : A.tray s * B.tray s = C.tray s := by
  rw [← h.rest s, h.left.tray_eq s]

omit [Fintype I'] [Fintype L] in
theorem apart : (A.tray s).Apart (B.tray s) := by
  unfold tray
  kit_apart
  rename_i i _ j _
  change A.ink i ≠ B.ink j
  rw [← h.left.ink, ← h.right.ink]
  exact C.ink.injective.ne (h.split.disj _ _)

end

variable [s.AtomLaw] [s.PPLaw] {Q : Pins J} {R : Pins I'}

/-- Containment, first subfamily. -/
theorem le_left (e : PinEmb P R) (he : e.anc = f) :
    (C.term s R).cast (h.mul s).symm ≤ ((A.term s P).lift e).amp (B.tray s) := by
  intro c
  simpa only [Term.eval_cast, Term.eval_amp, Term.eval_lift, h.rest s]
    using h.left.eval_le s e he c

/-- Containment, second subfamily. -/
theorem le_right (e : PinEmb Q R) (he : e.anc = g) :
    (C.term s R).cast (h.mul s).symm ≤ ((B.term s Q).lift e).lamp (A.tray s) := by
  rw [Term.lamp, h.symm.apart s]
  have cast_id {V W : s.N.Ob} (eq : V = W) (T : Term s R V) :
      T.map W V.id = T.cast eq := by cases eq; rw [Term.map_id]; rfl
  rw [cast_id ((h.symm.mul s).trans (h.mul s).symm)]
  exact fun c => h.symm.le_left s e he c

end Covers

variable (s)

theorem lift_term [s.PPLaw] (A : Individuals I K) {Q : Pins I}
    (e : PinEmb P Q) (he : e.anc = .refl I) :
    (A.term s P).lift e = A.term s Q := by
  ext c : 1
  rw [Term.eval_lift, eval_term, eval_term]
  change s.atom c.shade (A.adjoin c.toDesk (e.anc.trans _)) = _
  rw [he]; rfl

theorem eval_install_le [s.PPLaw] (A : Individuals I K)
    {R Q : Pins I} {t : PinSplit P R Q} {α c d} (j : t.Pair α c d) :
    (A.term s Q).eval d ≤ (s.plate R (pinTint α)).full * (A.term s P).eval c := by
  rw [← A.lift_term s t.left (by simp)]
  exact j.eval_lift_le _

def single (v : Ind I) (k : ℕ) : Individuals I Unit :=
  ⟨fun _ => v, ⟨fun _ => k, fun _ _ _ => Subsingleton.elim ..⟩, 0⟩

theorem tray_single (v : Ind I) (k : ℕ) :
    (single v k).tray s = s.full v k := by
  let : Subsingleton (single v k).atom.K := inferInstanceAs (Subsingleton Unit)
  exact s.tray_subsingleton (single v k).atom ()

theorem term_single (v : Ind I) (k : ℕ) (P : Pins I) :
    ((single v k).term s P).cast (tray_single s v k) = s.query P v k := by
  rw [Kit.query, ← Term.map_id (((single v k).term s P).cast _), term,
    Term.map_cast, Term.map_cast]
  rfl

end Individuals
end OAI.NumberTheory.BSD.RADCOM.C10
