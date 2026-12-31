module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Setup

/-!
# Principal shift by internal cutters
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

set_option linter.unusedSectionVars false

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {w : Width}
variable [DivisorTheory] [GeometryTheory]
variable {c d : Compound A} {M : Age.Score G}
variable [Setup A]
variable {x y : Cut S}

/-- A local rule gives fronds. -/
theorem assemble (R : ∀ {P : Post G ι}, Inside P → Cut S → Prop)
    (ex : ∀ {P : Post G ι} (i : Inside P), ∃! x, R i x)
    (has : ∀ {P : Post G ι} {i : Inside P} {x}, R i x → (P.box A).Has x)
    (pkt : ∀ {P : Post G ι} {i : Inside P} {x}, R i x → ∀ g : Sym, R (i.smul g) (pkt.mapSym g • x))
    (twin : ∀ {P Q : Post G ι} {i : Inside P} {x}, R i x → ∀ {a}, Twin A P Q a → Inside a →
      Q.w = P.w → ∀ j : Inside Q, R j (a.image x)) :
    ∃ x : Fronds A, ∀ {P : Post G ι} {i : Inside P} {X}, R i X → ev x i = X := by
  choose E h using fun {P : Post G ι} (i : Inside P) => (ex i).exists
  exact ⟨fun _ => {
    eval i _ := E i
    has i _ := has (h i)
    pkt_eq i _ g := (ex _).unique (pkt (h i) g) (h _)
    twin i e j d _ u k := (ex _).unique (twin (h i) u k (d.trans e.symm) j) (h _)
  }, fun t => (ex _).unique (h _) t⟩

theorem exists_push (hc : Admit c) (x : Fronds A) :
    ∃ y : Fronds A, ∀ {P Q a}, CutOp c P Q a → Inside a →
      ∀ (i : Inside P) (j : Inside Q), ev y i = a.rev.image (ev x j) := by
  refine ( assemble (A:=A) (fun {P} _ X => ∃ Q a, ∃ (j : Inside Q),
    CutOp c P Q a ∧ Inside a ∧ X = a.rev.image (ev x j)) ?_ ?_ ?_ ?_).imp ?_
  · intro P i
    obtain ⟨Q,a,j,s,k⟩ := hc.out i
    refine ⟨_,⟨_,_,j,s,k,rfl⟩,?_⟩
    rintro _ ⟨R,b,l,t,m,rfl⟩
    have u := s.match_twin bs t
    have e := ev_twin x l j (t.width.trans s.width.symm) u.rev (k.rev.seq m).rev
    have f := s.toEpic.epic.seq_factor t.rel (by rw [s.ker,t.ker])
    rw [← e, ← Cut.image_seq, ← Cut.rev_seq, f]
  · rintro _ _ _ ⟨_,_,_,s,_,rfl⟩
    exact s.rel.rev.has_image _
  · rintro _ _ _ ⟨_,_,j,s,k,rfl⟩ g
    exact ⟨_,_,j.smul g,s.smul dataOk _,k.smul g,by rw [Cut.smul_image,Cut.smul_rev,ev_pkt]⟩
  · rintro _ _ _ _ ⟨_,_,j,s,k,rfl⟩ a u m e _
    exact ⟨_,_,j,s.after_twin u.rev e.symm,m.rev.seq k,by rw [Cut.rev_seq,Cut.rev_rev,Cut.image_seq]⟩
  · intro _ h _ _ _ s k _ j; exact h ⟨_,_,j,s,k,rfl⟩

/-- Principal shift. -/
def shear (hc : Admit c) (x : Fronds A) : Fronds A := (exists_push hc x).choose

theorem CutOp.ev_shear (s : CutOp c P Q a) (hc : Admit c) (k : Inside a)
    (x : Fronds A) (i : Inside P) (j : Inside Q) :
    ev (shear hc x) i = a.rev.image (ev x j) := (exists_push hc x).choose_spec s k i j

@[simp] theorem shear_zero (x : Fronds A) : shear .zero x = x := by
  apply fronds_ext; intro P i
  rw [(CutOp.ident P).ev_shear _ i.box.ident x i i,Ivl.rev_ident,(ev_has x i).image_ident]

theorem shear_add (hc : Admit c) (hd : Admit d) (x : Fronds A) :
    shear (hc.add hd) x = shear hc (shear hd x) := by
  apply fronds_ext; intro P i
  obtain ⟨_,_,j,s,k⟩ := hc.out i
  obtain ⟨_,_,l,t,m⟩ := hd.out j
  rw [(s.seq t).ev_shear _ (k.seq m) x i l,s.ev_shear _ k _ i j,t.ev_shear _ m x j l,
    Cut.rev_seq,Cut.image_seq]

theorem shear_congr (hc : Admit c) (hd : Admit d) (e : c = d) : shear hc = shear hd := by
  cases e; rfl

theorem shear_comm (hc : Admit c) (hd : Admit d) (x : Fronds A) :
    shear hc (shear hd x) = shear hd (shear hc x) := by
  rw [← shear_add, ← shear_add, shear_congr _ (hd.add hc) (add_comm c d)]

theorem shear_gap (hc : Admit c) (x y : Fronds A) (w) :
    gap (shear hc x (w+load c)) (shear hc y (w+load c)) = gap (x w) (y w) := by
  obtain ⟨_,j,rfl⟩ := Post.exists_inside (G:=G) (ι:=ι) w
  obtain ⟨_,_,i,s,k⟩ := hc.into j
  rw [eq_sub_iff_add_eq.mp s.width, ← gap_ev _ _ i,
    s.ev_shear _ k y i j,s.ev_shear _ k x i j,pre_gap s.toEpic.epic (ev_has ..) (ev_has ..),gap_ev]

theorem ev_shear_top (hc : Admit c) (i : Inside P) :
    ev (shear hc ⊤) i = P.compound c := by
  obtain ⟨_,_,j,s,k⟩ := hc.out i
  rw [s.ev_shear _ k _ i j,ev_top,s.rel.rev.image_lo,Cut.mulVal_rev,s.ker]

theorem Knob.turn_shear (u : Knob S) (hc : Admit c) (x : Fronds A) :
    u.turn (shear hc x) = shear hc (u.turn x) := by
  apply fronds_ext; intro P i
  obtain ⟨_,_,j,s,k⟩ := hc.out i
  rw [u.ev_turn,s.ev_shear _ k x i j,s.ev_shear _ k _ i j,u.image,u.fixed k.rev,u.ev_turn]

/-- Image coherence would give the range property. We'll obtain coherence
by moving the two images over a common exterior seam test. -/
theorem range_of_image (hc : Admit c) (x : Fronds A)
    (uniq : ∀ {P Q R a b}, CutOp c P Q a → CutOp c R Q b → Inside a → Inside b →
      Inside Q → ∀ (i : Inside P) (l : Inside R), a.image (ev x i) = b.image (ev x l))
    (h : x ≤ shear hc ⊤) : ∃ y, shear hc y = x := by
  refine (assemble (A:=A) (fun {Q} _ X => ∃ P a, ∃ (i : Inside P),
    CutOp c P Q a ∧ Inside a ∧ X = a.image (ev x i)) ?_ ?_ ?_ ?_).imp ?_
  · intro Q j
    obtain ⟨_,_,i,s,k⟩ := hc.into j
    refine ⟨_,⟨_,_,i,s,k,rfl⟩,?_⟩
    rintro _ ⟨_,_,l,t,m,rfl⟩
    exact uniq t s m k j l i
  · rintro _ _ _ ⟨_,_,_,s,_,rfl⟩
    exact s.rel.has_image _
  · rintro _ _ _ ⟨_,_,i,s,k,rfl⟩ g
    exact ⟨_,_,i.smul g,s.smul dataOk _,k.smul g,by rw [Cut.smul_image,ev_pkt]⟩
  · rintro _ _ _ _ ⟨_,_,i,s,k,rfl⟩ a u m e _
    exact ⟨_,_,i,s.then_twin u e,k.seq m,(Cut.image_seq ..).symm⟩
  · intro y e
    apply fronds_ext; intro P i
    obtain ⟨_,_,j,s,k⟩ := hc.out i
    rw [s.ev_shear _ k y i j, e ⟨_,_,i,s,k,rfl⟩, s.hom.rev_image_image (ev_has ..),s.ker,
      sup_eq_left, ← ev_shear_top hc i,ev_le]
    exact h _

end OAI.NumberTheory.Langlands.BlochKato.Square
