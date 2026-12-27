module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Stage

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve

open BSD.Common AlgebraicGeometry CategoryTheory

variable {k : Type} [Field k] {A B D : Stage k} {m n : ℕ}

/-- A finite sequence of permissible blowups. -/
inductive Track (A : Stage k) : Stage k → Type 1 where
  | nil : Track A A
  | snoc {B D : Stage k} (t : Track A B) (s : Step B D) : Track A D

namespace Track

variable (t : Track A B) (u : Track B D) (s : Step B D)

def comp : Track A D :=
  rec t (fun _ s r => r.snoc s) u

def p : B.X ⟶ A.X :=
  rec (𝟙 _) (fun _ s r => s.p ≫ r) t

def trace : Set A.Pt :=
  rec ∅ (fun v s r => r ∪ im v.p '' s.C.V) t

def E : Idl B.X :=
  rec 1 (fun _ s r => r.pull s.p * s.E) t

def act (n : ℕ) (I : Idl A.X) : Idl B.X :=
  rec I (fun _ s r => s.act n r) t

/-- Legal for an atom (ideal and mark): centers allowed only where
the current transform has order at least the mark. -/
def Legal (n : ℕ) (I : Idl A.X) : Prop :=
  rec True (fun v s r => r ∧ s.C.V ⊆ (v.act n I).bad n) t

@[simp] lemma comp_nil : t.comp nil = t := rfl

@[simp] lemma comp_snoc {D' : Stage k} (s : Step D D') :
    t.comp (u.snoc s) = (t.comp u).snoc s := rfl

@[simp] lemma p_nil : (nil (A:=A)).p = 𝟙 A.X := rfl

@[simp] lemma p_snoc : (t.snoc s).p = s.p ≫ t.p := rfl

@[simp] lemma E_nil : (nil (A:=A)).E = (1 : Idl A.X) := rfl

@[simp] lemma E_snoc : (t.snoc s).E = t.E.pull s.p * s.E := rfl

@[simp] lemma trace_nil : (nil (A:=A)).trace = (∅ : Set A.Pt) := rfl

@[simp] lemma trace_snoc : (t.snoc s).trace = t.trace ∪ im t.p '' s.C.V := rfl

@[simp] lemma act_nil (I : Idl A.X) : (nil (A:=A)).act n I = I := rfl

@[simp] lemma act_snoc (I : Idl A.X) : (t.snoc s).act n I = s.act n (t.act n I) := rfl

@[simp] lemma legal_nil (I : Idl A.X) : nil.Legal n I := trivial

lemma legal_snoc (I : Idl A.X) :
    (t.snoc s).Legal n I ↔ t.Legal n I ∧ s.C.V ⊆ (t.act n I).bad n := Iff.rfl

lemma p_comp : (t.comp u).p = u.p ≫ t.p := by
  induction u <;> simp_all

lemma trace_comp : (t.comp u).trace = t.trace ∪ im t.p '' u.trace := by
  induction u with
  | nil => simp
  | snoc u s ih =>
    simp [ih,p_comp,Set.image_union,Set.union_assoc,Set.image_image,
      show im (u.p ≫ t.p) = _ from funext (im_comp _ _)]

lemma E_comp : (t.comp u).E = t.E.pull u.p * u.E := by
  induction u <;> simp_all [Idl.pull_comp,mul_assoc]

lemma act_comp (I : Idl A.X) : (t.comp u).act n I = u.act n (t.act n I) := by
  induction u <;> simp_all

lemma legal_comp (I : Idl A.X) :
    (t.comp u).Legal n I ↔ t.Legal n I ∧ u.Legal n (t.act n I) := by
  induction u <;> simp_all [legal_snoc,act_comp,and_assoc]

lemma proper : IsProper t.p.scheme.left := by
  induction t with
  | nil => rw [p_nil,Sch.scheme_id,Over.id_left]; infer_instance
  | snoc t s ih =>
    have := s.proper
    rw [p_snoc,Sch.scheme_comp,Over.comp_left]
    infer_instance

include t in
lemma level [CharZero k] (h : Level n A.X) : Level n B.X := by
  induction t with
  | nil => exact h
  | snoc t s ih => exact ih.blow s.blow

include t in
lemma age : A.age ≤ B.age := by
  induction t with
  | nil => exact le_rfl
  | snoc t s ih => rw [s.age]; exact Nat.le_succ_of_le ih

lemma thru {i} (hi : i < A.age) {y} (m : y ∈ (B.W i).V) :
    im t.p y ∈ (A.W i).V := by
  induction t with
  | nil => rwa [p_nil,im_id]
  | snoc t s ih =>
    rw [p_snoc,im_comp]
    exact ih (s.thru (hi.trans_le t.age).ne m)

lemma away {X : Sch k} {v : X ⟶ A.X} (h : ∀ x, im v x ∉ t.trace) :
    ∃ w, Sch.PtPullback w (𝟙 X) t.p v := by
  induction t with
  | nil => exact ⟨v,rfl,fun _ e => e,fun _ y e => ⟨y,e.symm,rfl⟩⟩
  | snoc t s ih =>
    obtain ⟨w,u⟩ := ih (fun x m => h x (.inl m))
    obtain ⟨g,a⟩ := s.blow.away ((s.C.unit w).mpr fun x m =>
      h x (.inr ⟨_,m,by rw [← im_comp,u.w,Category.id_comp]⟩))
    exact ⟨g,.of (a.pb.paste_vert u.pb)⟩

end Track

namespace Idl

variable {X : Sch k}

lemma one (I : Idl X) (x) : x ∉ I.V ↔ I.st x = 1 := by rw [not_mem,Ideal.one_eq_top]

lemma away_mul (I J : Idl X) (x) :
    x ∉ (I*J).V ↔ x ∉ I.V ∧ x ∉ J.V :=
  ⟨fun n => ⟨fun m => n (anti (I.mul_le J) m),fun m => n (by rw [mul_comm]; exact anti (J.mul_le I) m)⟩,
    fun ⟨a,b⟩ => by rw [one,st_mul,(one _ _).mp a,(one _ _).mp b,mul_one]⟩

end Idl

namespace Track

variable (t : Track A B)

lemma off {y} (h : im t.p y ∉ t.trace) : y ∉ t.E.V := by
  induction t with
  | nil => rw [Idl.one]; rfl
  | snoc t s ih =>
    rw [p_snoc,im_comp] at h
    rw [E_snoc, Idl.away_mul, Idl.mem_pull, Step.E, Idl.mem_pull]
    exact ⟨ih fun m => h (.inl m), fun m => h (.inr ⟨_,m,rfl⟩)⟩

lemma wall {y} (h : y ∉ t.E.V) (i) :
    ((A.W i).pull t.p).st y = (B.W i).st y := by
  induction t with
  | nil => rfl
  | @snoc B D t s ih =>
    rw [E_snoc, Idl.away_mul, Idl.mem_pull, Step.E, Idl.one (s.C.pull _)] at h
    rw [p_snoc,Idl.pull_comp,Idl.st_pull _ _ rfl,ih h.1,← Idl.st_pull]
    rcases eq_or_ne i B.age with rfl|n
    · rw [B.pad _ le_rfl,s.new,h.2,Idl.pull_top,Idl.st_top, Ideal.one_eq_top]
    · rw [s.eq i n,Idl.st_mul,Idl.st_pow,h.2,one_pow,mul_one]

lemma E_iff (y) : y ∉ t.E.V ↔ ∀ i, A.age ≤ i → y ∉ (B.W i).V := by
  constructor
  · intro h i hi
    rw [Idl.not_mem, ← t.wall h, A.pad i hi]
    rfl
  induction t with
  | nil => rw [Idl.one]; exact fun _ => rfl

  | @snoc B D t s ih =>
    intro h
    have g := h _ t.age
    rw [s.new,Idl.one] at g
    rw [E_snoc,Idl.away_mul,Idl.mem_pull,Step.E, Idl.one (s.C.pull _)]
    refine ⟨ih _ (fun i hi => ?_),g⟩
    rcases eq_or_ne i B.age with rfl|n
    · rw [B.pad _ le_rfl,Idl.not_mem]
      rfl
    · rw [← Idl.mem_pull,s.eq i n,Idl.one,Idl.st_mul,Idl.st_pow,g,one_pow,mul_one,
        (Idl.one _ _).mp (h i hi)]

lemma gen [CharZero k] {x y} (a : im t.p y = x) :
    ∃ e, t.E.st y = Ideal.span {e} ∧ Carries (sm t.p a) e := by
  induction t with
  | nil =>
    obtain rfl : y = x := (im_id y).symm.trans a
    refine ⟨1,by simp, .one ?_⟩
    simp only [p_nil,sm_id]
    exact Function.bijective_id
  | snoc t s ih =>
    have w := (im_comp s.p t.p y).symm.trans a
    obtain ⟨e,g,c⟩ := ih w
    obtain ⟨f,h,d⟩ := s.gen y
    simp only [E_snoc,p_snoc,sm_comp _ _ rfl w]
    refine ⟨_,?_,c.comp d⟩
    rw [Idl.st_mul,Idl.st_pull _ _ rfl,g,h,Ideal.map_span,Set.image_singleton,
      Ideal.span_singleton_mul_span_singleton]

lemma cartier [CharZero k] : t.E.Cartier :=
  fun y => let ⟨e,g,c⟩ := t.gen (y:=y) rfl; ⟨e,g,c.reg⟩

variable {I J : Idl A.X}

lemma act_mono (mn : m ≤ n) (ij : I ≤ J) : t.act m I ≤ t.act n J := by
  induction t with
  | nil => exact ij
  | snoc t s ih => exact s.act_mono mn ih

lemma legal_zero (I : Idl A.X) : t.Legal 0 I := by
  induction t <;> simp_all [legal_snoc,Idl.bad_zero]

variable {t}

namespace Legal

lemma comp {u : Track B D} (h : t.Legal n I) (g : u.Legal n (t.act n I)) :
    (t.comp u).Legal n I :=
  (legal_comp ..).mpr ⟨h,g⟩

lemma lower (h : t.Legal n J) (mn : m ≤ n) (ij : I ≤ J) : t.Legal m I := by
  induction t with
  | nil => trivial
  | snoc t s ih =>
    exact ⟨ih h.1,fun _ a => Idl.bad_anti (t.act_mono mn ij) (Idl.bad_lower mn (h.2 a))⟩

variable [CharZero k]

lemma exact (h : t.Legal n I) : I.pull t.p = t.act n I * t.E^n := by
  induction t with
  | nil => simp
  | snoc t s ih =>
    rw [p_snoc,Idl.pull_comp,ih h.1,Idl.pull_mul,s.exact h.2,
      Idl.pull_pow,E_snoc,mul_pow,act_snoc]
    ac_rfl

lemma lp (h : t.Legal n I) (l : I.LP) : (t.act n I).LP :=
  l.after h.exact t.cartier

lemma good {r : Set ℕ} (h : t.Legal 1 I) {y} (a : im t.p y ∈ A.good I r) :
    y ∈ B.good (t.act 1 I) r := by
  induction t with
  | nil => rwa [p_nil,im_id] at a
  | snoc t s ih =>
    rw [p_snoc,im_comp] at a
    rw [act_snoc]
    exact s.good (by rw [← Idl.bad_one (t.act _ _)]; exact h.2) (ih h.1 a)

lemma wall {i} (h : t.Legal 1 (A.W i)) (hi : i < A.age) :
    t.act 1 (A.W i) = B.W i := by
  induction t with
  | nil => rfl
  | snoc t s ih =>
    rw [act_snoc,ih h.1]
    exact s.act_wall (hi.trans_le t.age).ne (by rw [← ih h.1,← Idl.bad_one (t.act _ _)]; exact h.2)

lemma compare (h : t.Legal n I) (mn : m ≤ n+1) {y}
    (b : y ∈ (t.act n I).bad m) : im t.p y ∈ I.bad m := by
  obtain ⟨_,g,c⟩ := t.gen (y:=y) rfl
  exact c.compare (Idl.localize h.exact rfl g).le m mn b

lemma bad (h : t.Legal n I) {y} (b : y ∈ (t.act n I).bad n) :
    im t.p y ∈ I.bad n :=
  h.compare (by omega) b

lemma low (h : t.Legal n I) {y} (l : I.ord (im t.p y) ≤ n) :
    (t.act n I).ord y ≤ n :=
  Idl.ord_bound.mpr fun b => Idl.ord_bound.mp l (h.compare le_rfl b)

lemma trace (h : t.Legal n I) : t.trace ⊆ I.bad n := by
  induction t with
  | nil => exact Set.empty_subset _
  | snoc t s ih =>
    rw [legal_snoc] at h
    exact Set.union_subset (ih h.1) (Set.image_subset_iff.mpr fun _ a => h.1.bad (h.2 a))

lemma drop (h : t.Legal (n+1) I) : t.act n I = t.act (n+1) I * t.E := by
  rw [← (t.cartier.pow n).cancel_eq,← (h.lower (Nat.le_succ n) le_rfl).exact,h.exact,
    pow_succ',mul_assoc]

lemma agree (h : t.Legal n I) (g : t.Legal n J) {y}
    (e : I.st (im t.p y) = J.st (im t.p y)) :
    (t.act n I).st y = (t.act n J).st y := by
  rw [← (t.cartier.pow n y).cancel_eq,← Idl.st_mul,← Idl.st_mul,← h.exact,← g.exact,
    Idl.st_pull _ _ rfl,Idl.st_pull _ _ rfl,e]

lemma diff_le (h : t.Legal (n+1) I) (g : t.Legal n I.diff) :
    t.act n I.diff ≤ (t.act (n+1) I).diff := by
  rw [← (t.cartier.pow n).cancel,← g.exact]
  intro y
  obtain ⟨_,e,c⟩ := t.gen (y:=y) rfl
  rw [Idl.st_pull _ _ rfl,Idl.st_diff,Idl.st_mul,Idl.st_diff,Idl.st_pow,e,
    Ideal.span_singleton_pow]
  exact c.delta_le (Idl.localize h.exact rfl e).le

lemma bot (h : t.Legal n ⊥) : t.act n ⊥ = ⊥ :=
  (t.cartier.pow n).zero h.exact.symm

end Legal

variable [CharZero k] (t)

lemma legal_bot (n) : t.Legal n ⊥ := by
  induction t with
  | nil => trivial
  | snoc t s ih => exact ⟨ih, by simp [ih.bot, Idl.bad_bot]⟩

@[simp] lemma act_bot (n) : t.act n ⊥ = ⊥ := (t.legal_bot n).bot

lemma Legal.iSup {ι : Sort*} {f : ι → Idl A.X} {t : Track A B}
    (h : t.Legal n (⨆ i, f i)) :
    t.act n (⨆ i, f i) = ⨆ i, t.act n (f i) := by
  rw [← (t.cartier.pow n).cancel_eq,← h.exact,Idl.pull_iSup, Idl.iSup_mul]
  exact iSup_congr fun i => (h.lower le_rfl (le_iSup f i)).exact

lemma Legal.sup {t : Track A B} (h : t.Legal n (I ⊔ J)) :
    t.act n (I ⊔ J) = t.act n I ⊔ t.act n J := by
  rw [sup_eq_iSup] at h ⊢
  rw [h.iSup]
  simp [iSup_bool_eq]

end Track

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve
