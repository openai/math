module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence.Match
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence.Quote

/-!
# Adding the spare pins

Bringing together
* the detection argument (on any spare axes, one of which is z),
* matching and cost.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat QSlot Grid
open scoped Cut

open RefinesPole
variable {C : Type*} [Category* C] [Abelian C]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
variable {I P : Type} [Fintype I] [LinearOrder I]
variable [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P] [PoleSite P]
variable {F : Sh I (Twist I P Seam) C} {ps : List (Cut (Twist I P Seam))}
variable {X Z : Cut Pole} {x y z : I} {E G : Cut Seam} {δ : ℝ} {p : Nat.Primes}

local notation "T" => Twist I P Seam
variable {A : Type*} [Category* A] [Abelian A] [LengthInf A]
variable {Q : C ⥤ A} [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
variable {c : ℝ}

variable {b : Cut ℝ}

open scoped ENNReal Topology
open Filter

private lemma waive {v : ℝ≥0∞} (M : ℝ) (h : ∀ δ > 0,
    v ≤ ENNReal.ofReal (M * δ) + ENNReal.ofReal (M * δ)) : v = 0 := by
  have c : Continuous (fun δ => ENNReal.ofReal (M * δ)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id')
  have l := ge_of_tendsto ((c.add c).continuousWithinAt (x := 0) (s := Set.Ioi 0))
    (eventually_nhdsWithin_of_forall h)
  simpa using l


namespace Account

private lemma after_box (h : Account F Q c)
    (xy : x ≠ y) (xz : x ≠ z) (zy : z ≠ y)
    (cE : E.val.Compact) (cG : G.val.Compact)
    (leX : lift P X ≤ pinCut P (.finite p) b) (pin : Z.val.IsPin)
    (braid : ∀ δ > 0, Braid X E G Z δ)
    {box : List (Cut T)} (pins : Pins p x box)
    (zbox : unaryCut z (lift P Z) ∈ box)
    (r : ∀ a ∈ unaryCut x (lift P X)::box, Killed (QSlot F ps) a)
    (zmem : unaryCut z (lift P Z) ∈ ps)
    (emem : seamCut x y E ∈ ps) :
    Killed (Γ (QSlot F ps) ⋙ Q) (seamCut x y G) := by
  intro d
  obtain ⟨M,_,g⟩ := h.quote pins xz (lift P X) leX
  have put := pins.pinned (fun _ m => r _ (List.mem_cons_of_mem _ m))
    ((r _ List.mem_cons_self).mono ((Twist.unaryHom _).monotone' leX))
  apply h.unpaid put
  apply waive M
  intro δ hδ
  obtain ⟨R,S,tr,ts,k⟩ := match_braid h.deck xy xz zy cE cG zmem emem (braid δ hδ)
  have cost (a : Cut Seam) (t : Thick X Z δ a) :
      fee (post I Q) F ps d (seamCut x z a) ≤ ENNReal.ofReal (M * δ) := by
    refine (fee_res _ _ r _ _).trans (g d a t.compact ?_ δ ?_)
    · have cp : costPin (revCut a).val (lift P Z).val (lift P X).val :=
        ⟨_,_,rfl,rfl,Z.2,pin,t.guard⟩
      apply h.deck.killed_rule (.costPin xz.symm cp)
      · rw [seamCut_rev]
        exact killed _ List.mem_cons_self
      · exact killed _ (List.mem_cons_of_mem _ zbox)
    · unfold lift
      rw [mass_ordinary]
      exact t.large
  exact (fee_le _ _ k _).trans (add_le_add (cost R tr) (cost S ts))

end Account

/-- Contact list in rooted order. -/
def pair (P : Type) [AddCommGroup P] [PartialOrder P] [HasOrdinary P]
    (x y : I) (X : Cut Pole) (E : Cut Seam) : List (Cut (Twist I P Seam)) :=
  [unaryCut x (lift P X), seamCut x y E]

def Small (p : Nat.Primes) (X : Cut Pole) : Prop :=
  ∃ b : Cut ℝ, X.val ≤ b.val • Pole.atBase (.finite p)

lemma Small.pin (s : Small p X) : X.val.IsPin := by
  obtain ⟨b,h⟩ := s
  intro z
  exact le_antisymm ((h (.inr z)).trans (by simp)) (X.2 _)

lemma Small.finite (P : Type) [AddCommGroup P] [Lattice P] [HasOrdinary P]
    (s : Small p X) :
    ∃ b, lift P X ≤ pinCut P (.finite p) b :=
  let ⟨b,h⟩ := s
  ⟨b,(ordinary P).monotone' h⟩

lemma both (h : Deck F) (xy : x ≠ y) (cE : E.val.Compact) (s : Small p X)
    (i : I) (hi : i ∈ ({x,y} : Set I)) :
    ∃ b, Killed (QSlot F (pair P x y X E)) (unaryCut i (pinCut P (.finite p) b)) := by
  obtain ⟨b,hb⟩ := s.finite P
  have k : Killed (QSlot F (pair P x y X E)) (unaryCut x (pinCut P (.finite p) b)) :=
    (killed F (show _ ∈ pair P x y X E from List.mem_cons_self)).mono
      ((Twist.unaryHom x).monotone' hb)
  rcases hi with rfl|rfl
  · exact ⟨_,k⟩
  · obtain ⟨_,l⟩ := exists_costPin P E (.of_edge cE) (.finite p) b
    exact ⟨_,h.killed_rule (.costPin xy l) (killed _ (by simp [pair])) k⟩

omit [Fintype I] [LinearOrder I] [IsOrderedAddMonoid P] [Mass P ℝ] [Apart P]
  [Controls P] [RefinesPole P] [PoleSite P] in
lemma rooted (xy : x ≠ y) (cE : E.val.Compact) :
    Twist.EdgeRooted cEdges (pair P x y X E) [x,y] :=
  (Rooted.edge xy.symm ⟨revCut E,cEdges.rev cE,(seamCut_rev ..).symm⟩).cons_mark
    ⟨_,rfl⟩ (by simp [xy])

namespace Account

private lemma fill (h : Account F Q c)
    (xy : x ≠ y) (xz : x ≠ z) (zy : z ≠ y)
    (cE : E.val.Compact) (cG : G.val.Compact)
    (s : Small p X) (t : Small p Z)
    (braid : ∀ δ > 0, Braid X E G Z δ)
    {vs : List I} (nd : vs.Nodup) (hv : ∀ i, i ∈ vs ↔ i ≠ x ∧ i ≠ y) :
    Killed (Γ (QSlot F (vs.map (fun i => unaryCut i (lift P Z)) ++ pair P x y X E)) ⋙ Q)
      (seamCut x y G) := by
  obtain ⟨b,k⟩ := both h.deck xy cE s y (by simp)
  let w := pinCut P (.finite p) b
  let f (i : I) : Cut T := unaryCut i (lift P Z)
  have g : Gates Twist.rectangleHom vs (vs.map f) := by
    simp [Gates]
    exact fun _ _ => ⟨_,rfl⟩
  have pins : Pins p x (unaryCut y w::vs.map f) := by
    refine ⟨⟨y::vs, .cons ⟨_,rfl⟩ g, by simp [nd,hv], ?_⟩, ?_⟩
    · intro i
      by_cases e : i = y
      · subst i; simp [xy.symm]
      · simp [hv,e]
    · intro i ne
      by_cases e : i = y
      · subst i; exact ⟨_,List.mem_cons_self,b,le_rfl⟩
      obtain ⟨a,l⟩ := t.finite P
      exact ⟨_,List.mem_cons_of_mem _ (List.mem_map_of_mem ((hv _).mpr ⟨ne,e⟩)), a,
        (Twist.unaryHom i).monotone' l⟩
  have mem : f z ∈ vs.map f := List.mem_map_of_mem ((hv _).mpr ⟨xz.symm,zy⟩)
  obtain ⟨_,l⟩ := s.finite P
  refine h.after_box xy xz zy cE cG l t.pin braid pins
    (List.mem_cons_of_mem _ mem) ?_ (List.mem_append_left _ mem) (by simp [pair])
  simp only [List.mem_cons, forall_eq_or_imp]
  exact ⟨killed _ (by simp [pair]), k.res (killed_of_subset _ (by simp)),
    fun a ha => killed _ (List.mem_append_left _ ha)⟩

lemma spare (h : Account F Q c)
    (xy : x ≠ y) (xz : x ≠ z) (zy : z ≠ y)
    (cE : E.val.Compact) (cG : G.val.Compact)
    (s : Small p X) (cast : Cast p X E G) :
    Killed (Γ (QSlot F (pair P x y X E)) ⋙ Q) (seamCut x y G) := by
  intro d
  let vs := ((Finset.univ.erase y).erase x).toList
  have nd : vs.Nodup := Finset.nodup_toList _
  have hv (i) : i ∈ vs ↔ i ≠ x ∧ i ≠ y := by simp [vs]
  have n : (vs ++ [x,y]).Nodup := by simp [List.nodup_append,hv,nd,xy]
  have r := rooted (P := P) (X := X) xy cE
  have frame := h.deck.1
  obtain ⟨w,l⟩ := frame.eventual.lowerBand (frame.allows pays_edges) r d
  obtain ⟨u,ub⟩ := (Set.finite_range w).bddAbove
  obtain ⟨Z,b,lz,hz,braid⟩ := cast u
  let extra : List (Cut T) := vs.map (fun i => unaryCut i (lift P Z))
  have t : List.Forall₂ (Toll Twist.rectangleHom Set.univ w) vs extra := by
    simp [extra]
    intro i _
    refine ⟨trivial,_,rfl, (ub (Set.mem_range_self i)).trans ?_⟩
    unfold lift
    rw [mass_ordinary]
    exact lz
  have r' := r.prepend (List.Forall₂.imp (fun _ _ => Toll.gate) t) n
  have mono := l.detect_all frame.freePoles t n (h.deck.regular_forest r'.forest)
  have k : Q.map (inc (Γ (QSlot F (extra ++ pair P x y X E))) (seamCut x y G) d) = 0 :=
    h.fill xy xz zy cE cG s ⟨b,hz⟩ braid nd hv d
  change Q.map (inc (Γ (QSlot F (pair P x y X E))) (seamCut x y G) d) = 0
  unfold inc at k
  rw [← cancel_mono (Q.map (gridRes F d (pair P x y X E) (extra ++ pair P x y X E) (by simp))),
    zero_comp, inc, ← Q.map_comp, gridRes, NatTrans.naturality,
    Q.map_comp, k, comp_zero]

end Account
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
