module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Monomial

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve

open BSD.Common AlgebraicGeometry CategoryTheory

variable {k : Type} [Field k] {A B D : Stage k} {m n : ℕ}
    [CharZero k] {d : ℕ} {P : Marks A} {I J H : Idl A.X}

/-! Principalization theorem. We resolve by induction on ambient
dimension (`SolveAll`). `SolveAll.face` is the dimension drop.
Here we combine this with flexibility of systems, in particular
augmenting and using that steps solving a stronger system give
partial progress for the original. -/

namespace SolveAll

variable (solve : SolveAll k d)

include solve

private lemma skips (level : Level (d+1) A.X)
    {s : Set ℕ} (f : s.Finite) (sub : s ⊆ A.old)
    (l : H.LP) (inc : H ≤ P 1) (a : P.bad ⊆ A.good H s) :
    P.Solved := by
  induction s,f using Set.Finite.induction_on generalizing A with
  | empty => exact solve.face level (.zero l) inc a
  | @insert j s _ _ ih =>
    have hj := sub (Set.mem_insert j s)
    obtain ⟨B,t,h,g,b⟩ :=
      (solve.face level (.wall hj.2 hj.1.ne') (P.add_extra _ _) (Set.subset_univ _)).extra
    apply h.end
    refine ih (t.level level) (fun i m => ?_) ((h.single inc).lp l) (P.stays t inc)
      (fun x m => ?_)
    · have e := sub (Set.mem_insert_of_mem j m)
      exact ⟨e.1,e.2.trans_le t.age⟩
    · refine Stage.good_less ((h.single inc).good (a (h.bad m))) (fun i u n => ?_)
      obtain rfl := u.resolve_right n
      exact ⟨hj.1.ne',by simpa only [g.wall hj.2,Idl.bad_one] using b x m⟩

/-- Single global contact, not assuming crossings. -/
lemma single (level : Level (d+1) A.X)
    (l : H.LP) (inc : H ≤ P 1) (low : ∀ x ∈ P.bad, H.ord x ≤ 1) :
    P.Solved :=
  solve.skips level (Set.finite_Ioo ..) (.refl _) l inc
    (fun x m => Stage.old_good (low x m))

/-- Removing a contact locally: if we can solve the system where H
fails to be smooth, then we can clear the region where it's smooth,
so all remaining bad lies over the stronger bad. -/
lemma remove (level : Level (d+1) A.X)
    (l : H.LP) (inc : H ≤ P 1) (r : (P.add 2 H).Solved) :
    ∃ D, ∃ t : Track A D, P.Legal t ∧
      ∀ z ∈ (P.after t).bad, im t.p z ∈ H.bad 2 := by
  obtain ⟨B,t,h,g,r⟩ := r.extra
  have r' := solve.single (t.level level) (g.lp l)
    ((P.after t).add_extra _ _) (fun y m =>
      Idl.ord_bound.mpr (r _ (Marks.bad_add _ |>.subset m).1))
  obtain ⟨D,u,h',g',not⟩ := r'.extra
  refine ⟨D,_,h.comp h',fun z m => ?_⟩
  rw [Track.p_comp,im_comp]
  rw [Marks.after_comp] at m
  by_contra c
  have e := (Idl.one _ _).mp (t.off (fun w => c (g.trace w)))

  have a := P.stays t inc
  have f : (u.act 1 (t.act 1 H)).st z = (u.act 1 (t.act 2 H)).st z :=
    (h'.single a).agree g' (by rw [g.drop, Idl.st_mul,e,mul_one])
  apply not z m
  rw [Idl.bad_one,Idl.mem, ← f]
  exact Marks.zero_sub _ ((P.after t).stays u a) m

lemma multiple (level : Level (d+1) A.X) {ι : Type}
    {s : Set ι} (f : s.Finite) (G : ι → Idl A.X)
    (l : ∀ i ∈ s, (G i).LP) (inc : ∀ i ∈ s, G i ≤ P 1)
    (low : ∀ x ∈ P.bad, ∃ i ∈ s, (G i).ord x ≤ 1) :
    P.Solved := by
  induction s,f using Set.Finite.induction_on generalizing A with
  | empty =>
    exact Marks.solved (Set.eq_empty_iff_forall_notMem.mpr fun x m => by simpa using low x m)
  | @insert j s _ _ ih =>
    have rest x (b : x ∈ P.bad) (m : x ∈ (G j).bad 2) :
        ∃ i ∈ s, (G i).ord x ≤ 1 := by
      obtain ⟨i,g,h⟩ := low x b
      refine ⟨i,g.resolve_left ?_,h⟩
      rintro rfl
      exact (Idl.ord_bound (n:=1)).mp h m

    have r : (P.add 2 (G j)).Solved :=
      ih level G (fun i u => l i (.inr u))
        (fun i u => (inc i (.inr u)).trans (P.add_le _ _ _))
        (by rw [Marks.bad_add]; exact fun x m => rest x m.1 m.2)
    have z := Set.mem_insert j s
    obtain ⟨_,t,h,a⟩ := solve.remove level (l j z) (inc j z) r
    apply h.end
    refine ih (t.level level) (fun i => t.act 1 (G i))
      (fun i u => (h.single (inc i (.inr u))).lp (l i (.inr u)))
      (fun i u => P.stays t (inc i (.inr u))) (fun x m => ?_)
    obtain ⟨i,u,e⟩ := rest _ (h.bad m) (a x m)
    exact ⟨i,u,(h.single (inc i (.inr u))).low e⟩

/-- Max-order systems. -/
lemma tight (level : Level (d+1) A.X) (tight : P.Tight) :
    P.Solved := by
  obtain ⟨_,_,_,v,e⟩ := (P.spread 1).generated Nice.qp
  apply Marks.of_spread
  refine solve.multiple level Set.finite_univ (fun i => sign (v i)) (fun i _ => sign_lp _)
    (fun i _ => le_iSup (fun j => sign (v j)) i |>.trans e.le) (fun x m => ?_)
  have h := (Idl.ord_bound (n:=1)).mp (tight.low x m)
  rw [← e, Idl.mem_bad_iSup] at h
  obtain ⟨i,n⟩ := not_forall.mp h
  exact ⟨i,trivial, Idl.ord_bound.mpr n⟩

/-- Bound the residual order near bad. Clear that order using a
max-order system; higher powers go into boundary factors. -/
lemma bound (level : Level (d+1) A.X) (n : ℕ) (w : ℕ → ℕ)
    (e : J = A.mon w * I) (l : ∀ x ∈ J.bad m, I.ord x ≤ n) :
    (Marks.atom m J).Solved := by
  induction n generalizing A w with
  | zero =>
    obtain ⟨B,t,g,f,-⟩ := A.mon_solve w m
    have h := g.lower le_rfl (e.le.trans (Idl.mul_le _ _))
    refine Marks.solved_atom.mpr ⟨_,_,h, Set.eq_empty_iff_forall_notMem.mpr fun y b => ?_⟩
    have z : I.ord (im t.p y) = 0 := le_antisymm (l _ (h.bad b)) (by simp)
    refine f.subset (show y ∈ _ from ?_)
    rw [Idl.mem_bad,Idl.ord, ← h.agree g]
    · exact b
    · rw [e,Idl.st_mul,(Idl.one _ _).mp (Idl.ord_zero.mp z),mul_one]
  | succ n ih =>
    let P := Marks.atom m J
    have r : (P.add (n+1) I).Tight := by
      intro x b
      rw [Marks.bad_add, show P.bad = _ from Marks.bad_atom] at b
      exact ⟨_,Nat.succ_pos n, (Idl.ord_anti (P.add_extra _ I) x).trans (l x b.1)⟩

    obtain ⟨B,t,h,g,f⟩ := (solve.tight level r).extra
    apply h.end
    unfold P at *
    rw [Marks.after_atom] at f ⊢
    rw [Marks.bad_atom] at f
    obtain ⟨v,a⟩ := (Marks.legal_atom.mp h).factor g l w e
    exact ih (t.level level) v a (fun x b => Idl.ord_bound.mpr (f x b))

end SolveAll

omit [CharZero k] in
lemma Stage.clopen {C : Idl A.X} (z : ∀ x ∈ C.V, C.st x = ⊥) :
    A.Perm C := by
  refine ⟨fun x => ?_,fun x m => ?_⟩
  · by_cases h : x ∈ C.V
    · rw [z x h]; exact ⟨0,⟨by simp,by simp⟩⟩
    · rw [(Idl.not_mem _ _).mp h]; exact ⟨0,⟨by simp,by simp [sq]⟩⟩
  · rw [z x m]
    exact (A.axes x).subset (Set.subset_univ _)

omit [CharZero k] in
lemma Cart.ne {R : Type} [CommRing R] [Nontrivial R] {I : Ideal R} (c : Cart I) :
    I ≠ ⊥ := by
  obtain ⟨a,e,r⟩ := c
  rw [e,Ne,Ideal.span_singleton_eq_bot]
  exact r.ne_zero

lemma SolveAll.atom (solve : SolveAll k d) (level : Level (d+1) A.X)
    (m : ℕ) (J : Idl A.X) : (Marks.atom m J).Solved := by
  obtain ⟨_,z,f⟩ := J.infinity
  obtain ⟨B,b,rfl⟩ := (Stage.clopen z).next
  have l : b.C.V ⊆ J.bad m := fun x h => by rw [Idl.mem_bad,(f x).mp h]; exact le_top
  apply Marks.solved_next (t:=.snoc .nil b) ⟨trivial,l⟩
  rw [Track.act_snoc, Track.act_nil]
  obtain ⟨n,a⟩ := (b.act m J).bounded

  refine solve.bound (level.blow b.blow) n (fun _ => 0) (I:=b.act m J)
    (by rw [B.mon_zero,one_mul]) (fun y _ => (a y).resolve_right (fun inf => ?_))
  obtain ⟨_,_,c⟩ := b.gen y
  have m : im b.p y ∈ b.C.V := by
    rw [f,Idl.ord_top, ← Ideal.map_eq_bot_iff_of_injective c.injective, ← Idl.st_pull,
      b.exact l,Idl.st_mul,Idl.ord_top.mp inf]
    simp
  exact (b.blow.exc y).ne (by rw [Idl.st_pull _ _ rfl, z _ m,Ideal.map_bot])

theorem solve_all (k : Type) [Field k] [CharZero k] (d : ℕ) : SolveAll k d := by
  induction d with
  | zero =>
    exact fun _ l _ => Marks.solved (Set.eq_empty_iff_forall_notMem.mpr fun x _ => l.empty x)
  | succ d ih =>
    exact fun _ l => Marks.common (fun m _ => ih.atom l m)

theorem Marks.solve (P : Marks A) : P.Solved := by
  obtain ⟨_,l⟩ := exists_level (X:=A.X)
  exact solve_all k _ l P

/-- Embedded principalization in characteristic zero, smooth
quasi-projective case, for ideals with a mark. -/
theorem principalize (A : Stage k) (n : ℕ) (I : Idl A.X) :
    ∃ B, ∃ t : Track A B, t.Legal n I ∧ (t.act n I).bad n = ∅ :=
  Marks.solved_atom.mp (Marks.solve _)

omit [CharZero k] in
lemma Idl.unit_of_bad (e : I.bad 1 = ∅) : I = 1 := by
  rw [Idl.bad_one, Set.eq_empty_iff_forall_notMem] at e
  exact Idl.ext fun x => (Idl.one _ _).mp (e x)

lemma principalize_one (A : Stage k) (I : Idl A.X) :
    ∃ B, ∃ t : Track A B, t.trace ⊆ I.V ∧ I.pull t.p = t.E := by
  obtain ⟨_,t,l,r⟩ := principalize A 1 I
  exact ⟨_,t, by simpa only [Idl.bad_one] using l.trace,
    by rw [l.exact,Idl.unit_of_bad r,one_mul,pow_one]⟩

/-! Strong hypersurface resolution. This time we want to preserve
the locus where we already have crossings, and make it everything. -/

namespace Track

structure Safe (t : Track A B) (I : Idl A.X) : Prop where
  legal : t.Legal 1 I
  off : ∀ x ∈ A.good I ∅, x ∉ t.trace

lemma Safe.comp {t : Track A B} {u : Track B D}
    (h : t.Safe I) (g : u.Safe (t.act 1 I)) : (t.comp u).Safe I := by
  refine ⟨h.legal.comp g.legal,fun x m => ?_⟩
  rw [trace_comp]
  rintro (b | ⟨y,b,rfl⟩)
  · exact h.off x m b
  · exact g.off y (h.legal.good m) b

lemma smooth (I : Idl A.X) :
    ∃ B, ∃ t : Track A B, t.Safe I ∧ ∀ y, (t.act 1 I).ord y ≤ 1 := by
  obtain ⟨B,t,l,r⟩ := principalize A 2 I
  have off x (m : x ∈ A.good I ∅) : x ∉ t.trace :=
    fun a => (Idl.ord_bound (n:=1)).mp (Stage.good_low m (by simp)) (l.trace a)
  obtain ⟨w,e⟩ := t.mon
  obtain ⟨D,u,g,f,h⟩ := B.mon_solve w 1
  rw [← e] at g f
  have v := l.lower (show 1 ≤ _ by decide) le_rfl
  have b : u.Legal 1 (t.act 1 I) :=
    g.lower le_rfl (by rw [l.drop,mul_comm]; exact Idl.mul_le _ _)
  refine ⟨_,t.comp u, ⟨v.comp b,fun x m => ?_⟩, fun y => ?_⟩
  · rw [trace_comp]
    rintro (a|⟨z,a,rfl⟩)
    · exact off x m a
    · exact t.off (off _ m) (by rw [← Idl.bad_one]; exact g.trace a)
  · have eq : u.act 1 (t.act 1 I) = (t.act 2 I).pull u.p := by
      rw [← (u.cartier.pow 1).cancel_eq,← b.exact,l.drop,Idl.pull_mul,g.exact,
        Idl.unit_of_bad f,one_mul]
    have := (Sch.isIso_scheme_iff _).mpr (h rfl)
    rw [act_comp, eq, Idl.ord_open]
    exact (Idl.ord_bound (n:=1)).mpr fun m => r.subset m

end Track

omit [CharZero k] in
lemma Link.good {L : Stage k} {j : ℕ} {s : Set A.Pt} {u : L.X ⟶ A.X}
    (g : Link A j H s u) (z : j ≠ 0) (I : Idl A.X) (y : L.Pt) :
    im u y ∈ A.good I ∅ ↔ y ∈ L.good (I.pull u) ∅ := by
  obtain rfl := g.face.slot z
  have m := (g.piece.mem y).2
  have eq i (n : i ≠ j) : L.overlay (I.pull u) i = (A.overlay I i).pull u := by
    simp only [Stage.overlay]
    split
    · rfl
    · exact g.wall i n
  have e : A.overlay I j = A.W j := _root_.ite_eq_right z
  simp only [Stage.good,_root_.Set.mem_ofPred_eq,Set.compl_empty]
  constructor
  · intro a
    have b := a.cut (Set.mem_univ j) (by rw [e]; exact m) (by rw [e]; exact A.lp _ _)
    rw [e,bot_sup_eq,← g.piece.axes_zero] at b
    refine b.select fun i _ ne => ?_
    have n : i ≠ j := by
      rintro rfl
      exact ne (by rw [Stage.overlay,_root_.ite_eq_right z,g.empty]; rfl)
    exact ⟨⟨trivial,n⟩,by rw [eq i n]⟩
  · intro b
    refine Axes.glue (i:=j) ?_ ?_
    · rw [e]
      exact (A.axes _).single (Set.mem_univ j)
    rw [e,bot_sup_eq,← g.piece.axes_zero]
    exact b.select (fun i hi _ => ⟨trivial, by rw [eq i hi.2]⟩)

private def Fixable (A : Stage k) (I : Idl A.X) : Prop :=
  ∃ B, ∃ t : Track A B, t.Safe I ∧ ∀ y, y ∈ B.good (t.act 1 I) ∅

private lemma fixable {t : Track A B} (h : t.Safe I) (r : Fixable B (t.act 1 I)) :
    Fixable A I :=
  let ⟨_,_,g,a⟩ := r
  ⟨_,_,h.comp g, by rwa [Track.act_comp]⟩

private lemma walls
    (lower : ∀ ⦃L : Stage k⦄, Level d L.X → ∀ ⦃J : Idl L.X⦄, J.LP → Fixable L J)
    (level : Level (d+1) A.X)
    (l : I.LP) {s : Set ℕ} (f : s.Finite) (sub : s ⊆ A.old) (w : ∀ x, x ∈ A.good I s) :
    Fixable A I := by
  induction s,f using Set.Finite.induction_on generalizing A with
  | empty => exact ⟨_,.nil,⟨trivial,fun _ _ => id⟩,w⟩
  | @insert j s _ _ ih =>
    have hj := sub (Set.mem_insert j s)
    have z := hj.1.ne'
    obtain ⟨L,u,g⟩ := (Face.wall hj.2 z).link
    obtain ⟨_,r,b,e⟩ := lower (g.level level) (l.pull u)
    obtain ⟨B,t,v,h,a⟩ := g.first b.legal
    refine fixable (t:=t) ⟨h,fun x m => ?_⟩
      (ih (t.level level) (h.lp l) (fun i n => ?_) (fun y => ?_))
    · rw [a.trace]
      rintro ⟨y,n,rfl⟩
      exact b.off y ((g.good z I y).mp m) n

    · have m := sub (Set.mem_insert_of_mem j n)
      exact ⟨m.1,m.2.trans_le t.age⟩
    · by_cases m : y ∈ (B.W j).V
      · obtain ⟨x,rfl⟩ : y ∈ Set.range (im v) := a.link.piece.range.symm.subset
          ⟨trivial,by rwa [a.link.face.slot z]⟩
        refine Stage.good_inc (Set.empty_subset _) ((a.link.good z _ _).mpr ?_)
        rw [a.act h b.legal]
        exact e x
      · refine Stage.good_less (h.good (w _)) (fun i r n => ?_)
        obtain rfl := r.resolve_right n
        exact ⟨z,m⟩

private lemma fix_all (level : Level d A.X) (l : I.LP) : Fixable A I := by
  induction d generalizing A with
  | zero => exact ⟨_,.nil,⟨trivial,fun _ _ => id⟩,fun y => (level.empty y).elim⟩
  | succ d ih =>
    obtain ⟨_,t,h,w⟩ := Track.smooth I
    exact fixable h (walls (fun _ a _ l => ih a l)
      (t.level level) (h.legal.lp l) (Set.finite_Ioo ..) (.refl _)
        (fun y => Stage.old_good (w y)))

theorem strong (l : I.LP) :
    ∃ B, ∃ t : Track A B, t.Safe I ∧ ∀ y, y ∈ B.good (t.act 1 I) ∅ := by
  obtain ⟨_,level⟩ := exists_level (X:=A.X)
  exact fix_all level l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve
