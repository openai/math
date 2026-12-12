import OAI.Geometry.Skein.LeePhase.LocalRelations

/-!
A sorting word resolves successive descents of a permutation. Local phase relations show that
choices of descents agree and that sorting reduces an admissible word to planar form.
-/

namespace OAI.Geometry.Skein.LeePhase

open Function List

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Complexes.ChainComplex Lee.ColoringSystem Lee.Diagram.Position
open Lee.BasedTangle hiding identityResolution
open LocalRelations
open RelativePhase
open scoped Matrix Classical
noncomputable section
variable {A B C : OrientedBoundary}

lemma phaseEquiv_cons {Y Z : Word B C} (t : Step A B) (p : PhaseEquiv Y Z) :
    PhaseEquiv (.cons t Y) (.cons t Z) :=
  (PhaseEquiv.refl (LocalRelations.singleton t)).append p

namespace OrientationGauge
variable {n : ℕ}

abbrev FixedWidthWord (v w : Diagram.Orientations n) :=
  Word (⟨n, v⟩ : OrientedBoundary) (⟨n, w⟩ : OrientedBoundary)

inductive Sorts :
    {n : ℕ}→ (p : Permutation n)→{x y : Diagram.Orientations n}→FixedWidthWord x y→Prop where
 | nil {n:ℕ}{x:Diagram.Orientations n} : Sorts 1 (.nil (⟨n,x⟩:OrientedBoundary))
 | cons_descent {n:ℕ}{i:Position n}{x y z:Diagram.Orientations (n+2)}{h:y=x∘ Permutation.swap i}{V: FixedWidthWord y z}{p:Permutation (n+2)} (u:p.IsDescent i) (v:Sorts (p.swapAt i) V): Sorts p (.cons (.cross i false x y h) V)

namespace Sorts
variable {A B : Diagram.Orientations n} {V : FixedWidthWord A B} {r : Permutation n}

lemma cable (t:Sorts r V) : Lee.BasedTangle.BijectiveEnds V.basedComplex:=by induction t with
 | nil=> exact BasedTangle.bijectiveEnds_unit _
 | cons_descent _ _ ih=> exact BasedTangle.bijectiveEnds_comp _ _ BraidConjugation.crossing_bijective ih

lemma boundary_eq (t:Sorts r V) : B∘r=A:=by induction t with
 | nil=>rfl
 | @cons_descent n i x y z h p d u v ih=>
    have E : z∘d ∘ Permutation.swap i = (x∘ Permutation.swap i) := ih.trans h
    exact (Permutation.swap i).surjective.injective_comp_right E

private lemma checks_descent {n : ℕ} {i : Position n} {x y : Diagram.Orientations (n+2)}
    {h : y = x∘Permutation.swap i} {p} (u : p.IsDescent i) :
    (Step.cross i false x y h).CompatiblePermutations p (p.swapAt i) :=
      ⟨rfl, decide_eq_false (not_lt.mpr (le_of_lt u))⟩

end Sorts
section
variable {i j : Position n} {x y z : Diagram.Orientations (n+2)} {h : y = x∘Permutation.swap i}
variable (p : Permutation (n+2)) (d : i.val < j.val)

include h in
lemma boundary_after_swap (e : z∘p = x) : z ∘ p.swapAt i = y := by
  rw [show ∀ z : Diagram.Orientations (n+2), z ∘ p.swapAt i = (z∘p) ∘ Permutation.swap i from fun _ => rfl, e]; exact h.symm

lemma exists_sort_of_pair_width {A B : Diagram.Orientations (n+2)} (p : Permutation (n+2))
    (v : B∘p = A) :
    ∃ V : FixedWidthWord A B, Sorts p V := by
 induction p using (measure Permutation.sortingWeight).wf.induction generalizing A B with
 | h p ih=>
   by_cases t : ∃ j : Position n, p.IsDescent j
   · obtain ⟨j, d⟩ := t
     let k := LocalRelations.crossStep j false A
     obtain ⟨V, h⟩ :=
       ih _ (Permutation.sortingWeight_lt p d) (boundary_after_swap (h := rfl) p v (i := j))
     exact ⟨.cons k V, .cons_descent d h⟩
   push Not at t
   cases (Permutation.eq_one_of_no_descent p (Permutation.strictMono_of_no_descent p t)).symm
   cases show B = A from v
   exact ⟨_, Sorts.nil⟩

private lemma compare_descents {A B C B' : Diagram.Orientations (n+2)}
  (r : i.val ≤ j.val)
  {h : B = A∘Permutation.swap i}{h' : B' = A∘Permutation.swap j}
  {S : FixedWidthWord B C} {T : FixedWidthWord B' C}
  (u : p.IsDescent i) (v : p.IsDescent j) (s : Sorts (p.swapAt i) S)(t : Sorts (p.swapAt j) T)
  (F : ∀ q : Permutation (n+2), Permutation.sortingWeight q < p.sortingWeight→∀
      {A B : Diagram.Orientations (n+2)}{M N : FixedWidthWord A B}, Sorts q M → Sorts q N →
      PhaseEquiv M N) :
 PhaseEquiv (.cons (.cross i false _ _ h) S) (.cons (.cross j false _ _ h') T) := by
 classical
 by_cases z : i.val = j.val
 · obtain rfl : i = j := Fin.ext z
   obtain rfl : B' = B := h'.trans h.symm
   exact phaseEquiv_cons _ (F _ (Permutation.sortingWeight_lt p u) s t)
 by_cases c : i.val+1 = j.val
 · obtain ⟨a, b, d, e, l⟩ := p.loc_dip c u v
   let x := B∘ Permutation.swap j; let y := x∘Permutation.swap i; let x' := B' ∘ Permutation.swap i
   have H : C∘ (((p.swapAt i).swapAt j).swapAt i) = y :=
     boundary_after_swap (h := rfl) _ (boundary_after_swap (h := rfl) _ s.boundary_eq)
   have E : y = x'∘Permutation.swap j :=
     Eq.symm H|>.trans (Eq.trans (congrArg (fun p : Permutation _ => C∘p) l)
         (boundary_after_swap (h := rfl) _ (boundary_after_swap (h := rfl) _ t.boundary_eq)))
   let U := Step.cross i false A B h;let V := Step.cross j false A B' h'
   let P := Step.cross j false B x rfl;let Q := Step.cross i false x y rfl
   let J := Step.cross i false B' x' rfl; let D := Step.cross j false x' y E
   obtain ⟨w, K⟩ := exists_sort_of_pair_width _ H
   let Y := Word.cons P (.cons Q w); let Z := Word.cons J (.cons D w)
   have A0 :=
     phaseEquiv_cons U (F _ (p.sortingWeight_lt u) s (show Sorts _ Y from .cons_descent a
           (.cons_descent b K)))
   have B0 :=
     phaseEquiv_cons V (F _ (p.sortingWeight_lt v) t (show Sorts _ Z from .cons_descent d
           (.cons_descent e (l ▸ K))))
   have C0 : (Word.cons V (.cons J (LocalRelations.singleton D))).CompatiblePermutations p _ :=
     (show (Word.cons V (.cons J (LocalRelations.singleton D))).CompatiblePermutations p
         (((p.swapAt j).swapAt i).swapAt j) from ⟨_, Sorts.checks_descent v, _,
           Sorts.checks_descent d, (checks_singleton _).mpr (Sorts.checks_descent e)⟩)
   exact (A0.trans ((braid_relation c h rfl rfl h' rfl E C0).append (PhaseEquiv.refl w))).trans
     B0.symm
 obtain ⟨n, rfl⟩ : ∃k, n = k+2 := ⟨n-2, by omega⟩
 have Q:i.val+1<j.val:=by omega
 obtain ⟨l, s', G⟩ := Permutation.far Q
 let U := Step.cross i false A B h;let V := Step.cross j false A B' h'
 let x := B ∘Permutation.swap j
 have Xt : p.swapAt i|>.IsDescent j := p.disj_top Q v; have Zt : p.swapAt j|>.IsDescent i := p.disj_bot Q u
 have M := p.commute Q
 have H : C ∘((p.swapAt i).swapAt j) = x := boundary_after_swap (h := rfl) _ s.boundary_eq
 obtain ⟨w, K⟩ := exists_sort_of_pair_width _ H
 have X : x = B'∘ Permutation.swap i :=
   Eq.symm H|>.trans (Eq.trans (congrArg (fun p : Permutation _ => C ∘ p) M)
       (boundary_after_swap (h := rfl) _ t.boundary_eq))
 let P := Step.cross j false B x rfl;let Y := Step.cross i false B' x X
 have A0 := phaseEquiv_cons U (F _ (p.sortingWeight_lt u) s (show Sorts _ (.cons P w) from .cons_descent Xt K)); have B0 := phaseEquiv_cons V (F _ (p.sortingWeight_lt v) t (show Sorts _ (.cons Y w) from .cons_descent Zt (M ▸ K)))
 have C0 : (Word.cons V (LocalRelations.singleton Y)).CompatiblePermutations p _ :=
   (show (Word.cons V (LocalRelations.singleton Y)).CompatiblePermutations p
       ((p.swapAt j).swapAt i) from ⟨_, Sorts.checks_descent v, (checks_singleton _).mpr
         (Sorts.checks_descent Zt)⟩)
 exact (A0.trans ((commute_crossings Q G h rfl h' X C0).append (PhaseEquiv.refl w))).trans B0.symm

end

variable {p : Permutation n} {A B : Diagram.Orientations n}

lemma exists_sort (h : B∘p = A) : ∃V : FixedWidthWord A B, Sorts p V := by
 obtain e|e:= Permutation.one_or_two_le p
 · subst p; cases show B = A from h; exact ⟨_, Sorts.nil⟩
 obtain ⟨n, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
 exact exists_sort_of_pair_width p h

lemma sort_id_eq_nil {p : Permutation n} {A B : Diagram.Orientations n} {V : FixedWidthWord A B}
    (v : Sorts p V) (e : p = 1) :
   (∃s : A = B, V = s ▸ (Word.nil _)) := by
   cases v with
   | nil => exact ⟨rfl,rfl⟩
   | cons_descent t u=> rw [e] at t; have h:= t; unfold Permutation.IsDescent at h; simp only [Equiv.Perm.coe_one,id_eq,bot,top,Fin.lt_def] at h;omega

lemma sort_phaseEquiv {p : Permutation n} {A B : Diagram.Orientations n} {V W : FixedWidthWord A B}
    (v : Sorts p V) (w : Sorts p W) :
    PhaseEquiv V W := by
 by_cases d : n ≤ 1
 · have i : p = 1 := (Permutation.one_or_two_le p).resolve_right (by omega)
   obtain rfl : B = A := (i ▸ v.boundary_eq : B∘(1 : Permutation n) = A)
   obtain ⟨_, rfl⟩ := sort_id_eq_nil v i; obtain ⟨_, rfl⟩ := sort_id_eq_nil w i
   exact PhaseEquiv.refl _
 obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
 clear d
 induction p using (measure Permutation.sortingWeight).wf.induction generalizing A B with | h p ih =>
 cases v with
 | nil=>
   obtain ⟨_, rfl⟩ := sort_id_eq_nil w rfl;exact PhaseEquiv.refl _
 | @cons_descent _ i x y z h S p d V =>
   cases w with
   | nil=>
      simp only [Permutation.IsDescent, Equiv.Perm.coe_one, id_eq, Fin.lt_def, bot, top] at d;omega
   | @cons_descent _ j x y' z h' T q e t=>
      by_cases Z : i ≤ j
      exact compare_descents _ Z d e V t (fun _ r _ _ _ _ => ih _ r)
      exact (compare_descents _ (le_of_not_ge Z) e d t V (fun _ r _ _ _ _ => ih _ r)).symm

lemma sort_starts_at_descent (i : Position n) {p : Permutation (n+2)} (s : p.IsDescent i)
    {x y : Diagram.Orientations (n+2)} {S : FixedWidthWord x y} (K : Sorts p S) :
 ∃t : FixedWidthWord (x∘Permutation.swap i) y, Sorts (p.swapAt i) t ∧ PhaseEquiv S
   (.cons (crossStep i false x) t) := by
 obtain ⟨T, g⟩ :=
   exists_sort_of_pair_width (p.swapAt i) (boundary_after_swap (h := rfl) p K.boundary_eq)
 exact ⟨_, g, sort_phaseEquiv K (.cons_descent s g)⟩

lemma exists_inverse_sort {A B : Diagram.Orientations n} {V : FixedWidthWord A B}
 (v : Sorts p V) : ∃W : FixedWidthWord B A, Lee.BasedTangle.BijectiveEnds W.basedComplex ∧ PhaseEquiv (V.cat W)
   (.nil _) ∧ PhaseEquiv (W.cat V) (.nil _) := by
 induction v with
 | @nil n x => exact ⟨Word.nil _,BasedTangle.bijectiveEnds_unit _,PhaseEquiv.refl _,PhaseEquiv.refl _⟩
 | @cons_descent n i x y z h S p d u w =>
   obtain ⟨W, K, L, C⟩ := w
   have a:x=y∘ Permutation.swap i:=by ext; simp [h, Permutation.swap]
   let J := Step.cross i false x y h;let Z := Step.cross i true y x a
   let t' := LocalRelations.singleton Z
   let W' := Word.cat W t'
   have y : Lee.BasedTangle.BijectiveEnds W'.basedComplex := by
       let e := (W.concatEquiv t').basedEquiv
       have u : Lee.BasedTangle.BijectiveEnds (W.basedComplex ⋆ t'.basedComplex) :=
         BasedTangle.bijectiveEnds_comp _ _ K (cable_cross ..)

       have H (x : (W.basedComplex⋆t'.basedComplex).IsolatedState) :
           (W.basedComplex⋆t'.basedComplex).leftColors x = W'.basedComplex.leftColors (e.equiv x) ∧
             (W.basedComplex⋆t'.basedComplex).rightColors x = W'.basedComplex.rightColors
             (e.equiv x) :=
         e.compatible_image _
       constructor
       · exact (show W'.basedComplex.leftColors = (W.basedComplex⋆t'.basedComplex).leftColors ∘
             e.equiv.symm from funext
             (fun x => by simpa [comp_apply] using ((H (e.equiv.symm x)).1.symm))) ▸
           (u.left.comp e.equiv.symm.bijective)
       exact (show W'.basedComplex.rightColors = (W.basedComplex⋆t'.basedComplex).rightColors ∘
           e.equiv.symm from funext
           (fun x => by simpa [comp_apply] using ((H (e.equiv.symm x)).2.symm))) ▸
         (u.right.comp e.equiv.symm.bijective)
   refine ⟨_, y, ?_, ?_⟩
   · have x := L.append (PhaseEquiv.refl t'); rw [Word.cat_assoc] at x; exact (phaseEquiv_cons J x).trans (cancel i false _ _ h a)
   change PhaseEquiv (W'.cat (Word.cons J S)) _
   unfold W'; rw [Word.cat_assoc];
   exact ((PhaseEquiv.refl W).append ((cancel i true _ _ a h).append (PhaseEquiv.refl S))).trans C

end OrientationGauge
end

end OAI.Geometry.Skein.LeePhase

namespace OAI.Geometry.Skein.LeePhase.OrientationGauge

open Function List

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Complexes.ChainComplex Lee.ColoringSystem Lee.Diagram.Position
open Lee.BasedTangle hiding identityResolution
open LocalRelations
open RelativePhase
open scoped Matrix Classical
noncomputable section
variable {n : ℕ}

section transport
variable {p : Permutation n} {s : Permutation (n+2)} {i k : Position n}
  (e : Permutation.ExtendsAcrossPair i k p s)
include e
private lemma insert_symm : Permutation.ExtendsAcrossPair k i p.symm s.symm := by
 intro x; apply s.injective
 rw [s.apply_symm_apply, e (p.symm x), p.apply_symm_apply]

lemma arc_transport {x : Diagram.Orientations n} {y : Diagram.Orientations (n+2)} {a b}
    (u : a ∘ p = x) (v : b ∘ s = y) (d : CupDirections i x y) :
    CupDirections k a b := by
 have G: y (top i)≠y (bot i):= by rw [d.1];simp
 constructor
 · apply Bool.eq_not.mpr

   have h := (insert_symm e).pair (x := top k) (.inl rfl); have w := (insert_symm e).pair (x := bot k) (.inr rfl)
   have M := s.symm.injective.ne (Position.top_ne_bot k)
   have H(z): y (s.symm z)=b z:=by rw [← v]; simp
   rcases h with h|h <;> rcases w with w|w <;> first| exact False.elim (M (h.trans w.symm))| (rw [← H,← H,h,w]; first | exact G|exact G.symm)
 ext x; obtain ⟨x, rfl⟩ := p.surjective x; simp only [comp_apply]; rw [← e]; exact (congrFun v (Position.skipPair i x)).trans ((congrFun d.2 x).trans (congrFun u x).symm)

lemma arc_pullback {x : Diagram.Orientations n} {y : Diagram.Orientations (n+2)} {a b}
    (u : a ∘ p = x) (v : b ∘ s = y) (d : CupDirections k a b) :
    CupDirections i x y :=
  arc_transport (insert_symm e) (by rw [← u]; funext z; simp) (by rw [← v];funext z;simp) d

end transport
variable {i k : Position n} {A B : Diagram.Orientations n} {C D : Diagram.Orientations (n+2)}

abbrev CommutesWithArc (u : CupDirections i A C) (w : CupDirections k B D) (L : FixedWidthWord A B)
    (S : FixedWidthWord C D) :=
 PhaseEquiv (.cons (.cup i _ _ u) S) (L.cat (LocalRelations.singleton (.cup k _ _ w))) ∧
 PhaseEquiv (.cons (.cap i _ _ u) L) (S.cat (LocalRelations.singleton (.cap k _ _ w)))

private lemma cross_checks {n : ℕ} {j : Position n} {x y : Diagram.Orientations (n+2)}
    {h : y = x ∘ Permutation.swap j} {p} (d : p.IsDescent j) :
    (Step.cross j false _ _ h).CompatiblePermutations p (p.swapAt j) :=
  ⟨rfl, decide_eq_false (not_lt.mpr (le_of_lt d))⟩

private lemma commute_pair_crossing {p R} (s : Permutation.ExtendsAcrossPair i k p R)
    (l : R.IsDescent i) {L : FixedWidthWord A B} {S : FixedWidthWord C D} (t : Sorts p L)
    (r : Sorts R S) {d : CupDirections i A C} {q : CupDirections k B D}
 (H : ∀ {C} (S : FixedWidthWord C D), Sorts (R.swapAt i) S → ∀ d : CupDirections i A C,
     CommutesWithArc d q L S) : CommutesWithArc d q L S := by
 obtain ⟨T, K, U⟩ := sort_starts_at_descent i l r
 let u : C∘Permutation.swap i = C∘Permutation.swap i := rfl
 let x := Step.cross i false _ _ u
 let G := Permutation.ExtendsAcrossPair.flip s; let V := arc_pullback G t.boundary_eq K.boundary_eq q
 obtain ⟨M, N⟩ := H T K V
 let F := cup_kink i d u V p (R.swapAt i) (show _ from (by exact Exists.intro k G))
 let Y := cap_kink i u V d R p (show _ from (by exact Exists.intro k s))
 refine ⟨((phaseEquiv_cons _ U).trans ((F.append (PhaseEquiv.refl T)).trans M)), ?_⟩

 exact ( (Y.symm.append (PhaseEquiv.refl L)).trans
    ((phaseEquiv_cons x N).trans ((U.append (PhaseEquiv.refl (LocalRelations.singleton (.cap k _ _ q)))).symm)))

private lemma commute_adjacent_crossings {p R} {j : Position n}
    (s : Permutation.ExtendsAcrossPair i k p R) (v : Near i j) (l : R.IsDescent j)
    {L : FixedWidthWord A B} {S : FixedWidthWord C D}
   (t : Sorts p L) (r : Sorts R S) {d : CupDirections i A C}{q : CupDirections k B D}
 (H : ∀ {C} (S : FixedWidthWord C D), Sorts ((R.swapAt j).swapAt i) S → ∀d : CupDirections j A C,
     CommutesWithArc d q L S) : CommutesWithArc d q L S := by
 obtain ⟨α, β⟩ := s.next_ v l
 obtain ⟨T, G, Q⟩ := sort_starts_at_descent j l r; obtain ⟨V, U, P⟩ := sort_starts_at_descent i α G
 let C' := C∘Permutation.swap j; let C'' := C' ∘ Permutation.swap i
 let f : C' = C∘Permutation.swap j := rfl; let g : C'' = C'∘Permutation.swap i := rfl
 let X := Step.cross j false _ _ f; let Y := Step.cross i false _ _ g
 have V0 : CupDirections j A C'' := arc_pullback β t.boundary_eq U.boundary_eq q
 obtain ⟨s0, t0⟩ := H V U V0
 let o : (Step.cup j _ _ V0).CompatiblePermutations p ((R.swapAt j).swapAt i) := Exists.intro k β
 let O :
     (Word.cons X (.cons Y (LocalRelations.singleton (.cap j _ _ V0)))).CompatiblePermutations R
       p :=
   ⟨_, cross_checks l, _, cross_checks α, (checks_singleton _).mpr (Exists.intro k β)⟩
 have e0 :
     PhaseEquiv (.cons (.cup i _ _ d) (.cons X (LocalRelations.singleton Y)))
       (LocalRelations.singleton (.cup j _ _ V0)) := by
   rcases v with v|v
   exacts [slide_cup_right v d f g V0 _ _ o, slide_cup_left v d f g V0 _ _ o]
 have e1 :
     PhaseEquiv (LocalRelations.singleton (Step.cap i _ _ d))
       (.cons X (.cons Y (LocalRelations.singleton (.cap j _ _ V0)))) := by
   rcases v with v|v
   exacts [slide_cap_left v d f g V0 _ _ O, slide_cap_right v d f g V0 _ _ O]
 have v := Q.trans (phaseEquiv_cons X P)
 exact ⟨((phaseEquiv_cons _ v).trans (e0.append (PhaseEquiv.refl V))).trans s0,
    ((e1.append (PhaseEquiv.refl L)).trans (phaseEquiv_cons X (phaseEquiv_cons Y t0))).trans ((v.append (PhaseEquiv.refl _)).symm)⟩

section
variable {i j k : Position (n+2)} {a b : Position n}

lemma commute_distant_crossing {p : Permutation (n+2)} {R : Permutation (n+2+2)}
    (P : Permutation.ExtendsAcrossPair i k p R) (H : Apart i j a b) (r : R.IsDescent j)
    {X Y : Diagram.Orientations (n+2)}{C D : Diagram.Orientations (n+2+2)}{d :
        CupDirections i X C}{q : CupDirections k Y D}
    {L : FixedWidthWord X Y}{S : FixedWidthWord C D}(U : Sorts p L)(V : Sorts R S)
    (W : ∀ {X C} (L : FixedWidthWord X Y)(S : FixedWidthWord C D), Sorts (p.swapAt b) L→ Sorts
        (R.swapAt j) S→ ∀ d : CupDirections i X C, CommutesWithArc d q L S) :
      CommutesWithArc d q L S := by
 obtain ⟨K, s⟩ := P.remote H r
 obtain ⟨l', pL, A⟩ := sort_starts_at_descent b K U; obtain ⟨s', rL, B⟩ := sort_starts_at_descent j r V
 let X' := X∘Permutation.swap b; let C' := C∘Permutation.swap j; let f : X' = X∘Permutation.swap b := rfl; let g : C' = C∘Permutation.swap j := rfl
 let Z := Step.cross b false _ _ f; let J := Step.cross j false _ _ g
 have D' : CupDirections i X' C' := arc_pullback s pL.boundary_eq rL.boundary_eq q
 obtain ⟨m, t⟩ := W l' s' pL rL D'
 have z : (Step.cup i _ _ d).CompatiblePermutations p R := Exists.intro k P
 have v : (Step.cup i _ _ D').CompatiblePermutations (p.swapAt b) (R.swapAt j) := Exists.intro k s
 have Q :
     (Word.cons Z (LocalRelations.singleton (.cup i _ _ D'))).CompatiblePermutations p
       (R.swapAt j) :=
   ⟨_, cross_checks K, (checks_singleton _).mpr v⟩
 have M :
     (Word.cons (.cap i _ _ d) (LocalRelations.singleton Z)).CompatiblePermutations R
       (p.swapAt b) :=
   ⟨p, Exists.intro k P, (checks_singleton _).mpr (cross_checks K)⟩
 have e:i.val+1 < j.val∨ j.val+1 < i.val:=by unfold Apart at H; omega
 have p0:PhaseEquiv (.cons (.cup i _ _ d) (LocalRelations.singleton J)) (.cons Z (LocalRelations.singleton (.cup i _ _ D'))):=by rcases e with h|h; exacts [commute_cup_left h H d g f D' Q,commute_cup_right h (Position.apart_symm H) d g f D' Q]
 have p1:PhaseEquiv (.cons J (LocalRelations.singleton (.cap i _ _ D'))) (.cons (.cap i _ _ d) (LocalRelations.singleton Z)):=by rcases e with h|h;exacts [commute_cap_left h H d g f D' M,commute_cap_right h (Position.apart_symm H) d g f D' M]
 exact ⟨(((phaseEquiv_cons _ B).trans (p0.append (PhaseEquiv.refl s'))).trans
       (phaseEquiv_cons Z m)).trans ((A.append (PhaseEquiv.refl _)).symm),
   (((phaseEquiv_cons _ A).trans ((p1.symm.append (PhaseEquiv.refl l')))).trans (phaseEquiv_cons J t)).trans ((B.append (PhaseEquiv.refl _)).symm)⟩

end

lemma sorting_commutes_with_arc (p : Permutation n) (R : Permutation (n+2))
    (s : Permutation.ExtendsAcrossPair i k p R)
  {X Z : Diagram.Orientations n}{Y W : Diagram.Orientations (n+2)} {a : CupDirections i X Y}
    {b : CupDirections k Z W}{L : FixedWidthWord X Z}{S : FixedWidthWord Y W}
  (h : Sorts p L)(n' : Sorts R S) : CommutesWithArc a b L S := by
 induction R using (measure Permutation.sortingWeight).wf.induction generalizing i k p X Z Y W with
 | h R ih=>
  by_cases t : ∃j, R.IsDescent j
  · obtain ⟨j, Q⟩ := t
    by_cases v : i = j
    · subst j
      exact commute_pair_crossing s Q h n' fun S v d => ih _ (Permutation.sortingWeight_lt R Q) _
        (Permutation.ExtendsAcrossPair.flip s) h v
    by_cases w : Near i j
    · apply commute_adjacent_crossings s w Q h n'
      obtain ⟨c, e⟩ := s.next_ w Q
      intro k S v d; exact ih _ ((Permutation.sortingWeight_lt _ c).trans (Permutation.sortingWeight_lt R Q)) p e h v
    obtain ⟨n, rfl⟩ : ∃k, n = k+2 := ⟨n-2, by have := Permutation.disj v w; omega⟩
    by_cases r : i.val+1 < j.val
    · obtain ⟨a, b, Z⟩ := Permutation.far r
      exact commute_distant_crossing s Z Q h n' fun _ _ f s0 _ => ih _
        (Permutation.sortingWeight_lt R Q) _ (s.remote Z Q).2 f s0
    have l:j.val+1 < i.val:=by unfold Near at w; have q:=mt Fin.ext v; omega
    obtain ⟨_, _, U⟩ := Permutation.far l
    exact commute_distant_crossing s (Position.apart_symm U) Q h n' fun _ _ f s0 _ => ih _
      (Permutation.sortingWeight_lt R Q) _ (s.remote (Position.apart_symm U) Q).2 f s0
  push Not at t; obtain g : R = 1 := Permutation.eq_one_of_no_descent _ (Permutation.strictMono_of_no_descent _ t); subst R; obtain ⟨rfl, rfl⟩ := Permutation.ExtendsAcrossPair.end_ s
  obtain rfl : X = Z := h.boundary_eq.symm
  obtain rfl : Y = W := n'.boundary_eq.symm
  obtain ⟨_, rfl⟩ := sort_id_eq_nil h rfl; obtain ⟨_, rfl⟩ := sort_id_eq_nil n' rfl
  exact ⟨PhaseEquiv.refl _, PhaseEquiv.refl _⟩

lemma sort_crossing {x y c : Diagram.Orientations (n+2)} (i : Position n) (e : Bit)
    (u : y = x∘Permutation.swap i) (p q : Permutation (n+2))
   (f : (Step.cross i e x y u).CompatiblePermutations p q) {P : FixedWidthWord x c}{Q :
       FixedWidthWord y c}(l : Sorts p P)(s : Sorts q Q) : PhaseEquiv (.cons (.cross i e _ _ u) Q)
     P := by
 obtain ⟨rfl, d⟩ := f
 cases e
 · apply sort_phaseEquiv (Sorts.cons_descent ?_ s) l
   unfold Permutation.IsDescent; unfold Permutation.increasing at d
   exact lt_of_le_of_ne (le_of_not_gt (by simpa using d)) (p.injective.ne (Ne.symm (top_ne_bot _)))
 have Z:x=y∘Permutation.swap i:=by ext; simp [u,Permutation.swap]
 have g:(p.swapAt i).IsDescent i:=by unfold Permutation.increasing at d; simp only [decide_eq_true_eq] at d; unfold Permutation.IsDescent; simpa
 have t := Permutation.invert p i
 let W : Step ⟨n+2, y⟩ ⟨n+2, x⟩ := Step.cross i false y x Z
 have y := sort_phaseEquiv s (show Sorts _ (.cons W P) from .cons_descent g (by rw [t]; exact l))
 exact (phaseEquiv_cons (Step.cross i true x _ u) y).trans ((cancel i true _ _ u Z).append
     (PhaseEquiv.refl P))

end

end OAI.Geometry.Skein.LeePhase.OrientationGauge

namespace OAI.Geometry.Skein.LeePhase

open Function List

open Lee Lee.Complexes Lee.Complexes.GradedSum Lee.Tangle Lee.Tangle.Boundary Lee.Diagram
  Lee.Diagram.Position Lee.Complexes.ChainComplex Lee.ColoringSystem
open Lee.BasedTangle hiding identityResolution
open Lee.ExtremalSupport LocalRelations OrientationGauge RelativePhase
open scoped Matrix Classical
noncomputable section
variable {A B C : OrientedBoundary} {v x w : Word A B}

inductive PlanarStep : {A B : OrientedBoundary}→ Step A B→ Prop where
| cup {n:ℕ}(i:Position n){x y}{g}: PlanarStep (.cup i x y g)
| cap {n:ℕ}(i:Position n){x y}{g}: PlanarStep (.cap i x y g)
inductive PlanarWord : {A B : OrientedBoundary}→ Word A B→ Prop where
| nil {A:OrientedBoundary}:PlanarWord (.nil A)
| cons {A B C:OrientedBoundary}{t:Step A B}{b:Word B C}(s:PlanarStep t)(r:PlanarWord b):PlanarWord (.cons t b)
lemma PlanarWord.append {a : Word A B} {b : Word B C} (s : PlanarWord a) (r : PlanarWord b) :
    PlanarWord (a.cat b) := by
 induction s with | nil=> exact r | cons s k ih=>exact .cons s (ih r)

namespace OrientationGauge

abbrev sortedBoundary (A : OrientedBoundary) (p : Permutation A.n) : OrientedBoundary :=
  ⟨A.n, A.directions∘p.symm⟩

variable {p : Permutation A.n} {q : Permutation B.n} (Y : Word A (sortedBoundary A p))
  (Z : Word B (sortedBoundary B q))

abbrev IsSortingWord (A : OrientedBoundary) (p : Permutation A.n)
    (f : Word A (sortedBoundary A p)) := Sorts p f

private lemma comp_symm_comp {n} (i : Permutation n) (u : Diagram.Orientations n) :
    (u∘i.symm)∘i = u := by
  ext; simp

lemma exists_sorting_word (A : OrientedBoundary) (p : Permutation A.n) :
    ∃V : Word A (sortedBoundary A p), Sorts p V := by
  exact exists_sort (comp_symm_comp p A.directions)

variable (e : IsSortingWord A p Y) (b : IsSortingWord B q Z)
include e b
lemma sort_step (t : Step A B) (h : t.CompatiblePermutations p q) :
    ∃W : Word (sortedBoundary A p) (sortedBoundary B q), PlanarWord W ∧ PhaseEquiv (.cons t Z)
      (Y.cat W) := by
 cases t with
 | @cup n i x y h'=>
   obtain ⟨v, r⟩ := h
   let z := arc_transport r (Sorts.boundary_eq e) b.boundary_eq h'
   exact ⟨LocalRelations.singleton (Step.cup v _ _ z), PlanarWord.cons (.cup _) .nil,
       (sorting_commutes_with_arc p q r (a := h') (b := z) e b).1⟩
 | @cap n i x y h'=>
   obtain ⟨v, r⟩ := h
   let z := arc_transport r b.boundary_eq e.boundary_eq h'
   exact ⟨LocalRelations.singleton (Step.cap v _ _ z), PlanarWord.cons (.cap _) .nil,
       (OrientationGauge.sorting_commutes_with_arc q p r (a := h') (b := z) b e).2⟩
 | @cross n i x y z g =>
   obtain ⟨r, d⟩ := h
   have V : (sortedBoundary ⟨_, z⟩ q).directions = (sortedBoundary ⟨_, y⟩ p).directions := by
     have a := boundary_after_swap (i := i) (h := g) p (Sorts.boundary_eq e); rw [← r] at a
     exact q.surjective.injective_comp_right (Eq.trans b.boundary_eq a.symm)
   let P := sortedBoundary ⟨_, y⟩ p; let Q := sortedBoundary ⟨_, z⟩ q
   have iss {c c' : Diagram.Orientations (n+2)} (v : c = c'){Y : FixedWidthWord y c}{Z :
         FixedWidthWord z c'}
        (e : Sorts p Y)(b : Sorts q Z) :
        ∃W : FixedWidthWord c c', PlanarWord W ∧ PhaseEquiv (.cons (.cross i x y z g) Z) (Y.cat W) := by
       subst c'; exact ⟨.nil _, .nil, by rw [Word.cat_nil];exact sort_crossing i x g _ _ ⟨r, d⟩ e b⟩
   exact iss V.symm e b

lemma sort_word {x : Word A B} (h : x.CompatiblePermutations p q) :
    ∃W : Word (sortedBoundary A p) (sortedBoundary B q), PlanarWord W ∧ PhaseEquiv (x.cat Z)
      (Y.cat W) := by
 induction x with
 | nil =>
   cases h; refine ⟨.nil _, .nil, ?_⟩;rw [Word.cat_nil]; exact sort_phaseEquiv b e
 | @cons A B C f T ih=>
   obtain ⟨r, v, w⟩ := h
   obtain ⟨M, K⟩ := exists_sorting_word B r
   obtain ⟨W, l, g⟩ := ih M Z K b w
   obtain ⟨X, d, i⟩ := sort_step Y M e K f v
   refine ⟨X.cat W, d.append l, ?_⟩
   rw [← Word.cat_assoc]
   apply (phaseEquiv_cons f g).trans
   exact i.append (PhaseEquiv.refl _)

lemma planarize {T : Word (sortedBoundary A p) A} (d : PhaseEquiv (T.cat Y)
      (.nil (sortedBoundary A p))) {x : Word A B} (h : x.CompatiblePermutations p q) :
    ∃ W : Word (sortedBoundary A p) (sortedBoundary B q), PlanarWord W ∧
      PhaseEquiv (T.cat (x.cat Z)) W := by
 obtain ⟨W, l, g⟩ := sort_word _ _ e b h
 have i := (PhaseEquiv.refl T).append g
 rw [← Word.cat_assoc T Y W] at i
 exact ⟨W, l, i.trans (d.append (PhaseEquiv.refl _))⟩

end OrientationGauge
end

end OAI.Geometry.Skein.LeePhase
