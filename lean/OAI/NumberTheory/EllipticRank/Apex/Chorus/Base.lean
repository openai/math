module
public import OAI.NumberTheory.EllipticRank.Apex.Burn.Hydro
public import OAI.NumberTheory.RankCircuits.Virtual.Implement

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology

variable {S : Scene} {F : Fleet} {C : Frame S}

variable {D : F.Slot → Set C.M} {K L α : Type} [Field K] [NormedField L]

variable [Finite α] [Nonempty α] {v : K →+* L} {I : Type}

open Real (exp)

/-- Engine at a fixed configuration; semantics in world `showAt` of a log. -/
structure Theater (S : Scene) (v : K →+* L) (α : Type) where
  c : Config S K α
  good : c.Good
  E : Eng S v

/-- Physical records. -/
abbrev Log (S : Scene) (L α : Type) [NormedField L] :=
  {t : Tape S L α // Physical t}

namespace Theater
variable (T : Theater S v α)

def showAt (t : Log S L α) : World S v α :=
  ⟨⟨T.c,T.good,t.1,t.2⟩,T.E⟩

def cost (u : Tape S L α) := T.E.cost T.c u

/-- Safe extension invariant for `Reach`: moving from base to t doesn't
decrease cost even in presence of additional records (subject to freshness).
Not assuming costs monotone on arbitrary extensions. -/
def Keeps (base t : Log S L α) :=
  ∀ q : Tape S L α, Physical q →
    Disjoint (used t.1 \ used base.1) (used q) →
    T.cost (base.1 + q) ≤ T.cost (t.1 + q)

/-- There is a record extension within budget achieving P
(i.e., P holds through all further extensions). -/
def Reach (base : Log S L α) (b : ℝ) (P : Log S L α → Prop) : Prop :=
  ∃ t : Log S L α, base ≤ t ∧ T.Keeps base t ∧ T.cost t.1 ≤ b ∧ ∀ u, t ≤ u → P u

variable {T}
variable {base : Log S L α} {b b' : ℝ} {P Q : Log S L α → Prop}

lemma Reach.map (h : T.Reach base b P) (g : ∀ u, base ≤ u → P u → Q u)
    (le : b ≤ b') : T.Reach base b' Q :=
  let ⟨t,hb,k,hc,i⟩ := h
  ⟨t,hb,k,hc.trans (EReal.coe_le_coe le),fun u l => g u (hb.trans l) (i u l)⟩

omit [Finite α] [Nonempty α] in
lemma used_mono {t u : Tape S L α} (h : t ≤ u) : used t ⊆ used u := by
  obtain ⟨s,rfl⟩ := exists_add_of_le h
  rw [used_add]; exact subset_union_left

variable {t : Log S L α}

lemma Keeps.plus (h : T.Keeps base t)
    {q : Tape S L α} (p : Physical q) (mono : ∀ u, T.cost u ≤ T.cost (u+q)) :
    T.Keeps base ⟨_,t.2.add p⟩ := by
  intro u pu d
  rw [add_right_comm _ q]
  exact (h u pu (d.mono_left (sdiff_subset_sdiff_left (used_mono le_self_add)))).trans
    (mono _)

variable (T base)

/-- An owned, monotone command enforcing P, freely added when P. -/
structure Cmd (P : Log S L α → Prop) (q : Tape S L α) : Prop where
  footprint : used q ⊆ used base.1
  mono (u) : T.cost u ≤ T.cost (u+q)
  achieve (u : Log S L α) : base ≤ u → q ≤ u.1 → P u
  install (t : Log S L α) : base ≤ t → (∀ u, t ≤ u → P u) →
    T.cost (t.1 + q) ≤ T.cost t.1

variable {T base} {q r : Tape S L α}

lemma Cmd.physical (h : T.Cmd base P q) : Physical q :=
  h.footprint.trans base.2

lemma Cmd.zero : T.Cmd base (fun _ => True) 0 :=
  ⟨by simp [used_zero],by simp,by simp,by simp⟩

lemma Cmd.add (h : T.Cmd base P q) (g : T.Cmd base Q r) :
    T.Cmd base (fun u => P u ∧ Q u) (q+r) where
  footprint := by rw [used_add]; exact union_subset h.footprint g.footprint
  mono u := by rw [←add_assoc]; exact (h.mono _).trans (g.mono _)
  achieve u hu hqr :=
    ⟨h.achieve u hu (le_self_add.trans hqr),g.achieve u hu (le_add_self.trans hqr)⟩
  install t ht a := by
    let l : Log S L α := ⟨_,t.2.add h.physical⟩
    have e : t ≤ l := (le_self_add : t.1 ≤ l.1)
    rw [←add_assoc]
    exact (g.install l (ht.trans e) (fun u hu => (a u (e.trans hu)).2)).trans
      (h.install t ht (fun u hu => (a u hu).1))

lemma Cmd.sum {P : I → Log S L α → Prop} {q : I → Tape S L α}
    (h : ∀ i, T.Cmd base (P i) (q i)) (s : Finset I) :
    T.Cmd base (fun u => ∀ i ∈ s, P i u) (∑ i ∈ s, q i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using (zero (T := T) (base := base))
  | cons i _ _ ih => rw [Finset.sum_cons]; simpa using (h i).add ih

/-- Buying semantic P is equivalent to covering literal q. If we
reached P by some other means, add q for free then strip away the
extension via `Keeps`. -/
lemma Cmd.iff (h : T.Cmd base P q) :
    T.Reach base b P ↔ T.cost (base.1 + q) ≤ b := by
  constructor
  · rintro ⟨t,l,k,paid,done⟩
    exact (k q h.physical (disjoint_left.mpr fun _ hx hy => hx.2 (h.footprint hy))).trans
      ((h.install t l done).trans paid)
  · intro paid
    let t : Log S L α := ⟨_,base.2.add h.physical⟩
    have l : base ≤ t := (le_self_add : base.1 ≤ t.1)
    have k : T.Keeps base base := fun _ _ _ => le_rfl
    exact ⟨t,l,k.plus h.physical h.mono,paid,fun u hu =>
      h.achieve u (l.trans hu) (le_add_self.trans hu)⟩

variable (T base) in
/-- Literal implementations related by midpoint mixing. -/
def Trio (P Q R : Log S L α → Prop) :=
  ∃ p q r, T.Cmd base P p ∧ T.Cmd base Q q ∧ T.Cmd base R r ∧ Mix (1/2) p q r

variable {R : Log S L α → Prop}

lemma Trio.and (h : T.Trio base P Q R)
    {P' Q' R' : Log S L α → Prop}
    (g : T.Trio base P' Q' R') :
    T.Trio base (fun u => P u ∧ P' u) (fun u => Q u ∧ Q' u) (fun u => R u ∧ R' u) :=
  let ⟨_,_,_,p,q,r,m⟩ := h
  let ⟨_,_,_,p',q',r',m'⟩ := g
  ⟨_,_,_,p.add p',q.add q',r.add r',m.add m'⟩

lemma Trio.all [Finite I] {P Q R : I → Log S L α → Prop}
    (h : ∀ i, T.Trio base (P i) (Q i) (R i)) :
    T.Trio base (fun u => ∀ i, P i u) (fun u => ∀ i, Q i u) (fun u => ∀ i, R i u) := by
  cases nonempty_fintype I
  suffices ∀ s : Finset I,
      T.Trio base (fun u => ∀ i ∈ s, P i u) (fun u => ∀ i ∈ s, Q i u)
        (fun u => ∀ i ∈ s, R i u) by simpa using this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty =>
    simp
    exact ⟨_,_,_,.zero,.zero,.zero,.refl _⟩
  | cons i _ _ ih => simpa using (h i).and ih

/-- Average budgets for a midpoint target. Use `Cmd.iff` and
convexity of engine cost. -/
lemma Reach.mid (ha : T.Reach base b P) (hb : T.Reach base b' Q)
    (h : T.Trio base P Q R) (finite : ⊥ < T.cost base.1) :
    T.Reach base ((b+b')/2) R := by
  obtain ⟨p,q,r,cp,cq,cr,m⟩ := h
  have est (f : ℝ) (u) (P) (h : T.Reach base f P) (cu : T.Cmd base P u) :
      ∃ x : ℝ, T.cost (base.1+u) = x ∧ x ≤ f := by
    have le := cu.iff.mp h
    have eq := (EReal.coe_toReal (le.trans_lt (EReal.coe_lt_top _)).ne
      (finite.trans_le (cu.mono _)).ne').symm
    exact ⟨_,eq,EReal.coe_le_coe_iff.mp (eq ▸ le)⟩
  obtain ⟨x,e,l⟩ := est _ _ _ ha cp
  obtain ⟨y,f,k⟩ := est _ _ _ hb cq
  apply cr.iff.mpr
  exact (T.E.convex T.good T.good T.good (by constructor <;> norm_num)
    (.refl _) (.add (.refl _) m) _ _ e f).trans (EReal.coe_le_coe (by cash))

end Theater
end OAI.NumberTheory.EllipticRank.Apex
