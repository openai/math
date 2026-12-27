module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Marks

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve

open BSD.Common AlgebraicGeometry CategoryTheory

variable {k : Type} [Field k] {A B D : Stage k} {m n : ℕ}
    {L M N : Stage k} {j : ℕ}

/-- A face is cut by a locally principal H on an open set. It crosses
with the walls (exception of its own index when H is itself a wall). -/
structure Face (A : Stage k) (j : ℕ) (H : Idl A.X) (s : Set A.Pt) : Prop where
  idx : j < A.age
  slot : j ≠ 0 → H = A.W j
  lp : H.LP
  op : IsOpen s
  good : s ⊆ A.good H ({j} \ {0})

/-- A lower stage realizing the face. -/
structure Link (A : Stage k) (j : ℕ) (H : Idl A.X) (s : Set A.Pt)
    {L : Stage k} (u : L.X ⟶ A.X) : Prop where
  face : Face A j H s
  piece : Piece H s u
  age : L.age = A.age
  empty : L.W j = ⊤
  wall : ∀ i, i ≠ j → L.W i = (A.W i).pull u

namespace Face

lemma wall (hj : j < A.age) (z : j ≠ 0) : Face A j (A.W j) Set.univ := by
  refine ⟨hj,fun _ => rfl,A.lp j,isOpen_univ,fun x _ => ?_⟩
  refine (A.axes x).transfer (fun i m => i ≠ j ∧ m = if i = 0 then j else i) ?_ (by grind)
  intro i hi _
  have n : i ≠ j := by rintro rfl; exact hi ⟨rfl,z⟩
  rw [Stage.overlay]
  exact ⟨_,trivial,by split <;> rfl,n,rfl⟩

variable {H : Idl A.X} {s : Set A.Pt}

lemma zero (l : H.LP) : Face A 0 H (A.good H ∅) :=
  ⟨A.pos,by simp,l,Stage.good_open l _,by simp⟩

lemma next [CharZero k] (f : Face A j H s) (b : Step A B)
    (h : b.C.V ⊆ H.V) : Face B j (b.act 1 H) (im b.p ⁻¹' s) where
  idx := b.age.symm ▸ f.idx.trans (Nat.lt_succ_self _)
  slot z := by rw [f.slot z] at h ⊢; exact b.act_wall f.idx.ne h
  lp := f.lp.after (b.exact (n:=1) (by rwa [Idl.bad_one])) b.cartier
  op := f.op.preimage (cont _)
  good := fun _ m => b.good h (f.good m)

lemma low (f : Face A j H s) (x) (m : x ∈ s) : H.ord x ≤ 1 :=
  Stage.good_low (f.good m) (by simp)

lemma clean (f : Face A j H s) (x) (m : x ∈ s) : Clean k (H.st x) := by
  simpa [Stage.overlay] using (Axes.subset (f.good m) (v:={0}) (by simp)).clean
    (Set.finite_singleton _) (by simpa [Stage.overlay] using f.lp x)

lemma axes (f : Face A j H s) (x) (m : x ∈ s ∩ H.V) :
    Axes k (H.st x) (fun i => (A.W i).st x) {j}ᶜ := by
  have a := Axes.cut (f.good m.1) (i:=0) (by simp)
    (by rw [Stage.overlay,_root_.ite_eq_left rfl]; exact m.2) (by rw [Stage.overlay,_root_.ite_eq_left rfl]; exact f.lp _)
  rw [bot_sup_eq,show A.overlay H 0 = H from _root_.ite_eq_left rfl] at a

  refine a.select (fun i hi ne => ?_)
  have z : i ≠ 0 := by rintro rfl; exact ne (by rw [A.zero]; rfl)
  exact ⟨⟨fun h => hi h.1,z⟩,by rw [Stage.overlay,_root_.ite_eq_right z]⟩

end Face

lemma Piece.axes {X Y : Sch k} [Nice X] [Nice Y]
    {u : Y ⟶ X} {s} {H : Idl X} (p : Piece H s u)
    {W : ℕ → Idl X} {v : Set ℕ} {C : Idl X} (le : H ≤ C)
    {y} (m : im u y ∈ C.V) :
    Axes k ((C.pull u).st y) (fun i => ((W i).pull u).st y) v ↔
      Axes k (C.st (im u y)) (fun i => (W i).st (im u y)) v := by
  simp only [Idl.st_pull _ _ (rfl : im u y = _)]
  exact axes_quot (p.surj rfl) ((p.ker rfl).le.trans (le _)) m

lemma Piece.axes_zero {X Y : Sch k} [Nice X] [Nice Y]
    {u : Y ⟶ X} {s} {H : Idl X} (p : Piece H s u)
    {W : ℕ → Idl X} {v : Set ℕ} {y} :
    Axes k ⊥ (fun i => ((W i).pull u).st y) v ↔
      Axes k (H.st (im u y)) (fun i => (W i).st (im u y)) v := by
  rw [← p.axes le_rfl (p.mem y).2,p.zero]
  rfl

variable {u : L.X ⟶ A.X} {s : Set A.Pt} {H : Idl A.X}

lemma Face.link (f : Face A j H s) :
    ∃ (L : Stage k) (u : L.X ⟶ A.X), Link A j H s u := by
  obtain ⟨Y,v,p⟩ := Piece.exists_piece H f.op
  have := p.nice (fun x m => f.clean x m.1)
  refine ⟨⟨Y,‹_›,A.age,A.pos,fun i => if i = j then ⊤ else (A.W i).pull v,?_,
    by simp [A.zero],fun i hi => by simp [A.pad i hi],?_⟩,
    v,f,p,rfl,_root_.ite_eq_left rfl,fun _ n => _root_.ite_eq_right n⟩
  · intro i
    split
    · exact .top
    · exact (A.lp i).pull v
  · exact fun y => (p.axes_zero.mpr (f.axes _ (p.mem y))).select fun i _ ne => by
      split at ne
      · exact (ne rfl).elim
      next n => exact ⟨n,by rw [_root_.ite_eq_right n]⟩

namespace Link

variable [CharZero k]

lemma level (g : Link A j H s u) (a : Level (n+1) A.X) : Level n L.X :=
  a.piece g.piece g.face.low

private lemma center (g : Link A j H s u) (d : Step L M)
    (c : IsClosed (im u '' d.C.V)) :
    ∃ C, A.Perm C ∧ C.pull u = d.C ∧ C.V = im u '' d.C.V ∧ C.V ⊆ H.V ∧
      ∀ i, i ≠ j → (i ∈ A.tag C ↔ i ∈ L.tag d.C) := by
  have := g.piece.immersion
  obtain ⟨C,n,p,e⟩ := push_neat u d.perm.neat c

  have v : C.V ⊆ H.V := by rw [e]; rintro _ ⟨y,-,rfl⟩; exact (g.piece.mem y).2
  have tag (i) (h : i ≠ j) : i ∈ A.tag C ↔ i ∈ L.tag d.C := by
    rw [d.tag_iff,g.wall i h]
    refine ⟨fun t _ m => (Idl.mem_pull ..).mpr (Idl.anti t (e.symm ▸ Set.mem_image_of_mem _ m)),
      fun t => n.le ?_⟩
    rw [e]
    rintro _ ⟨y,m,rfl⟩
    exact (Idl.mem_pull ..).mp (t m)
  refine ⟨C,⟨n,fun x m => ?_⟩,p,e,v,tag⟩
  obtain ⟨y,h,rfl⟩ := e.subset m
  rw [← g.piece.axes (n.le v) m,p]
  refine (d.perm.center y h).select fun i hi ne => ?_
  have z : i ≠ 0 := by rintro rfl; exact ne (by rw [A.zero]; rfl)
  have r : i ≠ j := by
    rintro rfl
    apply hi
    exact (g.face.slot z).ge.trans (n.le v)
  exact ⟨mt (tag i r).mpr hi, by rw [g.wall i r]⟩

/-- One-step lifting. -/
lemma next (g : Link A j H s u) (d : Step L M)
    (c : IsClosed (im u '' d.C.V)) :
    ∃ (B : Stage k) (b : Step A B) (v : M.X ⟶ B.X),
      b.C.V = im u '' d.C.V ∧ b.C.V ⊆ H.V ∧
      v ≫ b.p = d.p ≫ u ∧ b.E.pull v = d.E ∧
      Link B j (b.act 1 H) (im b.p ⁻¹' s) v := by
  obtain ⟨C,perm,p,e,h,tag⟩ := g.center d c
  obtain ⟨B,b,rfl⟩ := perm.next
  have f := g.face.next b h
  have z := g.face.idx.ne
  have z' : j ≠ L.age := g.age.symm ▸ z
  obtain ⟨N,w,r⟩ := f.link
  obtain ⟨q,a,i⟩ := g.piece.strict b.blow (b.first h) r.piece (by
    rw [← b.new, ← r.wall _ z.symm]
    exact N.cartier _)
  rw [p] at i
  obtain ⟨t,x⟩ := d.blow.iso i
  let v := t.hom ≫ w
  have y : v ≫ b.p = d.p ≫ u := by
    unfold v; rw [Category.assoc,← a,← Category.assoc,x]
  have exc : (b.C.pull b.p).pull v = d.C.pull d.p := by rw [← Idl.pull_comp,y,Idl.pull_comp,p]
  refine ⟨B,b,v,e,h,y,exc,f,r.piece.reindex t,by rw [d.age,g.age,b.age],
    Idl.eq_top_of_pull (d.eq j z') g.empty,fun l ne => ?_⟩

  rcases eq_or_ne l L.age with rfl|m
  · rw [d.new,g.age,b.new,exc]
  · rw [← (d.blow.exc.pow (bit (L.tag d.C) l)).cancel_eq, ← d.eq l m, g.wall l ne,
      ← Idl.pull_comp,← y,Idl.pull_comp,b.eq l (by rwa [← g.age]),Idl.pull_mul,
      Idl.pull_pow,exc,bit_eq (tag l ne)]

end Link

/-- Relation on tracks between linked stages. -/
structure Shadow (j : ℕ) (H : Idl A.X) (s : Set A.Pt) (u : L.X ⟶ A.X)
    (t : Track A B) (r : Track L M) (v : M.X ⟶ B.X) : Prop where
  legal : t.Legal 1 H
  link : Link B j (t.act 1 H) (im t.p ⁻¹' s) v
  comm : v ≫ t.p = r.p ≫ u
  exc : t.E.pull v = r.E
  trace : t.trace = im u '' r.trace

namespace Shadow

lemma nil (g : Link A j H s u) : Shadow j H s u .nil .nil u :=
  ⟨trivial, by simpa only [Track.act_nil,Track.p_nil,
                          show im (𝟙 A.X) = id from funext im_id,Set.preimage_id],rfl,rfl,by simp⟩

variable [CharZero k] {t : Track A B} {r : Track L M} {v : M.X ⟶ B.X}
    {I : Idl A.X}

lemma act (a : Shadow j H s u t r v)
    (h : t.Legal n I) (l : r.Legal n (I.pull u)) :
    (t.act n I).pull v = r.act n (I.pull u) := by
  rw [← (r.cartier.pow n).cancel_eq,← l.exact,
    ← Idl.pull_comp,← a.comm,Idl.pull_comp,h.exact, Idl.pull_mul,Idl.pull_pow,a.exc]

lemma next (a : Shadow j H s u t r v) (d : Step M N)
    (c : IsClosed (im v '' d.C.V)) :
    ∃ (D : Stage k) (b : Step B D) (w : N.X ⟶ D.X),
      b.C.V = im v '' d.C.V ∧ Shadow j H s u (t.snoc b) (r.snoc d) w := by
  obtain ⟨D,b,w,e,h,p,x,g⟩ := a.link.next d c
  refine ⟨D,b,w,e, (Track.legal_snoc ..).mpr ⟨a.legal,by rwa [Idl.bad_one]⟩,?_,?_,?_,?_⟩
  · rw [Track.p_snoc, show im (b.p ≫ t.p) = im t.p ∘ im b.p from funext (im_comp _ _)]
    exact g
  · rw [Track.p_snoc,Track.p_snoc, ← Category.assoc,p,Category.assoc,a.comm,Category.assoc]
  · rw [Track.E_snoc, Idl.pull_mul,x,← Idl.pull_comp,p,Idl.pull_comp,a.exc]
    rfl
  · rw [Track.trace_snoc,Track.trace_snoc,e,a.trace,Set.image_union,Set.image_image,Set.image_image]
    simp only [← im_comp,a.comm]

end Shadow

variable [CharZero k]

lemma Link.first (g : Link A j H Set.univ u)
    {r : Track L M} {I : Idl A.X} (l : r.Legal 1 (I.pull u)) :
    ∃ (B : Stage k) (t : Track A B) (v : M.X ⟶ B.X),
      t.Legal 1 I ∧ Shadow j H Set.univ u t r v := by
  induction r with
  | nil => exact ⟨A,.nil,u,trivial,.nil g⟩
  | snoc r d ih =>
    rw [Track.legal_snoc,Idl.bad_one] at l
    obtain ⟨B,t,v,h,a⟩ := ih l.1
    have := a.link.piece.immersion
    obtain ⟨_,_,_,e,z⟩ := a.next d
      (image_closed v d.C.closed (t.act 1 H).closed
        (Set.image_subset_iff.mpr fun y _ => (a.link.piece.mem y).2)
        (by simp [a.link.piece.range]))
    refine ⟨_,_,_,?_,z⟩
    rw [Track.legal_snoc,e,Idl.bad_one]
    exact ⟨h,Set.image_subset_iff.mpr fun _ m => (Idl.mem_pull ..).mp
      (by rw [a.act h l.1]; exact l.2 m)⟩

namespace Marks

variable {P : Marks A}

private lemma bad_image (f : Face A j H s) (diff : P.Differential)
    (inc : H ≤ P 1) (sub : P.bad ⊆ s)
    {t : Track A B} {r : Track L M} {v : M.X ⟶ B.X}
    (a : Shadow j H s u t r v)
    (h : P.Legal t) (l : (P.pull u).Legal r) :
    (P.after t).bad = im v '' ((P.pull u).after r).bad := by
  have e : (P.after t).pull v = (P.pull u).after r :=
    ext fun n => a.act (h n) (l n)
  rw [← e]
  refine Set.Subset.antisymm (fun x b => ?_) (Set.image_subset_iff.mpr fun y m =>
    diff.test h a.legal f.lp f.low a.link.piece y m)
  obtain ⟨y,rfl⟩ : x ∈ Set.range (im v) := a.link.piece.range.symm.subset
    ⟨sub (h.bad b),(P.after t).zero_sub (P.stays t inc) b⟩
  exact ⟨y,fun n => Idl.bad_pull _ _ (b n),rfl⟩

private lemma ascend (g : Link A j H s u) (diff : P.Differential)
    (inc : H ≤ P 1) (sub : P.bad ⊆ s)
    {r : Track L M} (l : (P.pull u).Legal r) :
    ∃ (B : Stage k) (t : Track A B) (v : M.X ⟶ B.X),
      P.Legal t ∧ Shadow j H s u t r v := by
  induction r with
  | nil => exact ⟨A,.nil,_,fun _ => trivial,.nil g⟩
  | snoc r d ih =>
    rw [legal_snoc] at l
    obtain ⟨B,t,v,h,a⟩ := ih l.1

    have e := bad_image g.face diff inc sub a h l.1
    have m := (Set.image_mono l.2).trans e.symm.subset
    have := a.link.piece.immersion
    obtain ⟨_,_,_,c,z⟩ := a.next d (image_closed v d.C.closed
      (P.after t).closed m (e.subset.trans (Set.image_subset_range ..)))
    exact ⟨_,_,_,(legal_snoc ..).mpr ⟨h,c.subset.trans m⟩,z⟩

private lemma solve_lower (g : Link A j H s u) (diff : P.Differential)
    (inc : H ≤ P 1) (sub : P.bad ⊆ s) (sol : (P.pull u).Solved) :
    P.Solved := by
  obtain ⟨_,_,l,e⟩ := sol
  obtain ⟨_,_,_,h,a⟩ := ascend g diff inc sub l
  exact ⟨_,_,h, by rw [bad_image g.face diff inc sub a h l,e,Set.image_empty]⟩

end Marks

/-- Main induction hypothesis. -/
def SolveAll (k : Type) [Field k] [CharZero k] (n : ℕ) : Prop :=
  ∀ ⦃A : Stage k⦄, Level n A.X → ∀ P : Marks A, P.Solved

lemma SolveAll.face (solve : SolveAll k n) (level : Level (n+1) A.X)
    {P : Marks A} (f : Face A j H s) (inc : H ≤ P 1) (sub : P.bad ⊆ s) :
    P.Solved := by
  obtain ⟨L,u,g⟩ := f.link
  exact Marks.of_spread (Marks.solve_lower g P.differential (inc.trans (P.included 1))
    (P.fewer.trans sub) (solve (g.level level) _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve
