module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Book
public import OAI.NumberTheory.Langlands.BlochKato.Square.ForkPieces

/-!
# Compound scalar crowns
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
variable {P' R' : Post G ι}
variable {F F' : Packets G ι}
variable [Zoom] [ZoomGeometry] [SeamTheory]
variable {X Y Z : Cut (zoom S 2)}
variable [Amplification]
variable {u v : Width} {x y z : Fronds A}

/-- Section constraint (lattice dual to the compound kernel). -/
def shadow (c : Compound A) : Fronds A := fun _ => {
  eval {P} _ _ := P.compound c
  has _ _ := Post.has_compound ..
  pkt_eq _ _ _ := Post.smul_compound dataOk ..
  twin _ _ _ _ _ h _ := h.compound_eq dataOk c
}

theorem ev_shadow (c : Compound A) (i : Inside P) :
    ev (shadow c) i = P.compound c := rfl

theorem shadow_zero : shadow (0 : Compound A) = ⊤ :=
  fronds_ext (fun _ => Post.compound_zero _)

theorem shadow_sup (c d : Compound A) : shadow (c ⊔ d) = shadow c ⊓ shadow d :=
  fronds_ext (fun _ => Post.compound_sup dataOk ..)

theorem shadow_anti (h : c ≤ d) : shadow d ≤ shadow c :=
  inf_eq_right.mp (by rw [← shadow_sup,sup_of_le_right h])

theorem shadow_add (hc : Admit c) (hd : 0 ≤ d.1) :
    shadow (c+d) = shear hc (shadow d) := by
  apply fronds_ext; intro P i
  obtain ⟨_,_,j,s,k⟩ := hc.out i
  rw [s.ev_shear _ k _ i j,ev_shadow,ev_shadow,s.preimage hd]

theorem shear_top (hc : Admit c) : shear hc ⊤ = shadow c :=
  fronds_ext (ev_shear_top hc)

theorem fronds_le :
    x ≤ y ↔ ∀ {P : Post G ι} (i : Inside P), ev y i ≤ ev x i := by
  simp only [ev_le]
  refine ⟨fun h _ _ => h _, fun h w => ?_⟩
  obtain ⟨_,i,rfl⟩ := Post.exists_inside (G:=G) (ι:=ι) w
  exact h i

theorem ev_rank (x : Fronds A) (i : Inside P) :
    (P.box A).hi.gap (ev x i) = rk (x P.w) := by
  rw [← ev_bot i,gap_ev]
  simp [gap]

theorem shadow_cost (h : Payload A M) (hc : 0 ≤ c.1) (w : Width) :
    rk (shadow c w) ∈ Set.Icc (vol (w-load c)-M.Q c.1) (vol (w-load c)) := by
  obtain ⟨P,i,rfl⟩ := Post.exists_inside (G:=G) (ι:=ι) w
  rw [← ev_rank _ i]
  exact compound_cost h hc P

theorem Knob.turn_shadow (k : Knob S) (c : Compound A) : k.turn (shadow c) = shadow c :=
  fronds_ext (fun i => k.fixed (i.map (fun P => P.compound c)
    (fun _ => (Post.smul_compound dataOk ..).symm)))

def sliver (A : Slots G ι S) [Setup A] (i : Bool) (U : MP G ι) : Fronds A :=
  shadow (tickets A (Pi.single i U))

theorem ev_sliver (i U) (ip : Inside P) :
    ev (sliver A i U) ip = P.slot A i U := by
  rw [sliver,ev_shadow,P.compound_tickets dataOk,P.kernel_single bs]

namespace Book

variable (L : Book A)

theorem shadow_op (m) : shadow (L.op m) = L.canopy.shift m ⊤ := (shear_top (L.ok m)).symm

theorem natural_op (m) : L.reader.Natural (shadow (L.op m)) := by
  rw [shadow_op,Reader.natural_shift]
  exact fun _ _ => le_top

theorem natural_sliver (i U) : L.reader.Natural (sliver A i U) := by
  rw [sliver, ← L.tag_eq]; exact L.natural_op _

theorem natural_shadow {c : Compound A}
    (axes : ∀ i, ∃ m, L.op m = singleAxis i (c.2 i)) :
    L.reader.Natural (shadow c) := by
  intro e he
  let x := L.reader.read e (shadow c)
  have dom (z) (k : shadow c ≤ z) (t : L.reader.Natural z) : x ≤ z :=
    ((OrderHomClass.mono _ k).trans (t he))
  have a (i) : x ≤ shadow (singleAxis i (c.2 i)) := by
    apply dom
    · rw [fronds_le]
      intro P ip
      rw [ev_shadow,ev_shadow,P.compound_singleAxis,P.compound_eq i]
      exact le_sup_right.trans le_sup_left
    · obtain ⟨_,m⟩ := axes i; rw [← m]; exact L.natural_op _
  suffices x ≤ shadow c from this
  rw [fronds_le]
  intro P ip; rw [ev_shadow]
  have axis i := fronds_le.mp (a i) ip
  simp only [ev_shadow,Post.compound_singleAxis] at axis
  refine sup_le (sup_le ?_ (axis _)) (axis _)
  rw [P.triAge_le]
  refine ⟨(ev_has ..).1, ?_⟩
  intro j s t h
  let U := sliver A true (.single j t.profile) ⊔ sliver A false (.single j s.profile)
  have v {P : Post G ι} (i : Inside P) : ev U i = P.tile A j s t := by
    rw [ev_sup,ev_sliver,ev_sliver,P.tile_eq,P.panel_eq bs]
    rfl
  rw [← v ip]
  apply fronds_le.mp _ ip
  apply dom
  · rw [fronds_le]
    intro Q i; rw [v i,ev_shadow]
    exact (Q.tile_le_triAge _ _ h).trans (le_sup_left.trans le_sup_left)
  · intro w hw
    unfold U; rw [map_sup]
    exact sup_le_sup (L.natural_sliver _ _ hw) (L.natural_sliver _ _ hw)


theorem fork_natural (hx : L.reader.Natural x) (i : Inside P) (p : P.Pos) (j : Inside Q) :
    Fork A P (ev x i) Q (ev x j) := by
  intro F e
  have u : Inside (Q.cut F) := j.map (Post.cut · F) (fun _ => rfl)
  obtain ⟨_,v,k⟩ := inside_twin (A:=A) e u i
  have pc : (Q.cut F).Pos := by change Wide _; rw [e]; exact p
  have s := (Post.op_proj dataOk pc).then_twin v e.symm
  refine ⟨_,v,(s.hom.image_le_iff (ev_has ..) (ev_has ..)).mpr ?_⟩
  rw [← s.ev_shear (.tickets _) (u.box.ident.seq k) x j i, ← L.shift_tag]
  exact fronds_le.mp (hx.shift_le _) j

private theorem axisTest (i) (D : A.Divisor) : Growing.AxisTest A i D where
  has := D.has
  apart h := (D.apart (Chart.apart_iff.mpr h).symm).symm
  twin t _ := t.axis_eq dataOk.toScene _ D


theorem detect (hx : L.reader.Natural x) (h : ¬ x ≤ shadow c) :
    ∃ (i : Bool) (a b : ℝ), 0 < b ∧ ∀ B : ℝ, ∃ t ≥ B,
      b*t ≤ gap (x (wp i a t)) (shadow c (wp i a t)) := by
  rw [fronds_le] at h
  push Not at h
  obtain ⟨P,i,h⟩ := h
  have p : P.Pos := by
    by_contra k; exact h ((ev_has ..).2.trans ((Post.thin k).symm.trans_le (ev_has ..).1))
  have g : ∃ j, Growing A P (ev x i) j (fun Q => Q.compound c) := by
    rw [ev_shadow,Post.compound,sup_le_iff,sup_le_iff,not_and_or,not_and_or] at h
    rcases h with (h | h) | h
    · exact ⟨true,(Growing.triAge bs (ev_has ..).1 h).mono
        (fun _ => le_sup_left.trans le_sup_left)⟩
    · exact ⟨true,(Growing.axis bs (axisTest true _) h).mono
        (fun _ => le_sup_right.trans le_sup_left)⟩
    · exact ⟨false,(Growing.axis bs (axisTest false _) h).mono
        (fun _ => le_sup_right)⟩
  obtain ⟨j,b,bp,t,g⟩ := g
  refine ⟨!j,P.w (!j),b,bp,fun B => ⟨max B t, le_max_left .., ?_⟩⟩
  obtain ⟨Q,k,e⟩ := Post.exists_inside (G:=G) (ι:=ι) (wp (!j) (P.w (!j)) (max B t))
  have w : Q.w j = max B t := by rw [e]; cases j <;> rfl
  have w' : Q.w (!j) = P.w (!j) := by rw [e,wp_self]
  rw [← e,← gap_ev _ _ k,ev_shadow,← w]
  exact g _ _ (by rw [w]; exact le_max_right ..) w' (L.fork_natural hx i p k)

end Book

end OAI.NumberTheory.Langlands.BlochKato.Square
