import OAI.Combinatorics.NoncrossingMatching
import OAI.Geometry.Skein.SignedDisk.WebSector.Boundary
import OAI.Geometry.Skein.SignedDisk.WebSector.Model

/-!
Boundary orders determine the graded matrices between arc diagrams.
-/

namespace OAI.Geometry.Skein.SignedDisk.WebSector

noncomputable section

open scoped Matrix Classical

open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram Lee.Diagram.Position
open BoundaryWord (PreservesProduct SymmetricGroupThree)
open TangleMovie TangleMovie.Foam

section

namespace BoundaryOrder
open Function OAI.Combinatorics.NoncrossingMatching Skein BoundaryWord
variable {A B : BoundaryDegree}

abbrev arcDiagram (f : BoundaryEnds A B ≃ BoundaryEnds B A) : Diagram.Resolution A.size B.size :=
  throughWithLoops (V := Empty) f

abbrev Boundary (A B : BoundaryDegree) := Fin (A.size+B.size)

def order (A B : BoundaryDegree) : (BoundaryEnds A B ⊕ BoundaryEnds B A) ≃ BoundaryOrder.Boundary A B :=
 let g : (BoundaryEnds A B ⊕ BoundaryEnds B A)≃((boundary A.size).Points ⊕ (boundary B.size).Points) :=
    { toFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inr)) (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inl∘Sum.inr))
      invFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inr))
        (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inr))
      left_inv := by rintro ((a|a)|(b|b))<;>rfl
      right_inv := by rintro ((a|a)|(b|b))<;>rfl }
 (g.trans (Equiv.sumCongr (endpointEquiv A.size) ((endpointEquiv B.size).trans Fin.revPerm))).trans finSumFinEquiv

def weightOf (c : (boundary A.size).Points → SymmetricGroupThree)
    (b : (boundary B.size).Points→SymmetricGroupThree) :
    BoundaryOrder.Boundary A B→SymmetricGroupThree :=
 Fin.append (m := A.size) (n := B.size) (signedLetter c) fun i => (signedLetter b i.rev)⁻¹

private lemma rev (n : ℕ) (g : Fin n→SymmetricGroupThree) :
    (List.ofFn (fun i => (g (Fin.rev i))⁻¹)).prod = (List.ofFn g).prod⁻¹ := by
 induction n with
 | zero => simp
 | succ n h=>
   rw [List.ofFn_succ (f := fun i => (g (Fin.rev i))⁻¹), List.prod_cons,
       List.ofFn_succ_last (f := g), List.prod_append, List.prod_singleton, mul_inv_rev]
   erw [Fin.rev_zero]
   refine congrArg (_ * ·) ((?_ : _ = _).trans (h (fun i => g i.castSucc)))
   congr 2; ext1 i; simp [Fin.rev_succ]

lemma circuit (a : (boundary A.size).Points→SymmetricGroupThree)
    (b : (boundary B.size).Points→ SymmetricGroupThree) :
    (List.ofFn (weightOf (A := A) (B := B) a b)).prod = BoundaryWord.wordProduct A.size a *
      (BoundaryWord.wordProduct B.size b)⁻¹ := by
  unfold weightOf
  rw [List.ofFn_fin_append, List.prod_append, rev]; rfl

private theorem incoming {p : Diagram.Resolution A.size B.size} (x : p.Coloring SymmetricGroupThree)
    (i : BoundaryEnds A B) :
    weightOf (A := A) (B := B) (Boundary.sourceColors x) (Boundary.targetColors x)
      ((order A B) (Sum.inl i)) = x.L i := by
  cases i with
  | inl j=>
    let u : (boundary A.size).Points := Sum.inl j
    change Fin.append _ _ (Fin.castAdd B.size ((endpointEquiv A.size) u)) = _
    rw [Fin.append_left]
    unfold signedLetter; rw [Equiv.symm_apply_apply]; change (if Diagram.checkerboard j.val then _ else _) = _; rw [ite_eq_left j.prop];rfl
  | inr j=>
    let u : (boundary B.size).Points := Sum.inr j
    change Fin.append _ _ (Fin.natAdd A.size (((endpointEquiv B.size) u).rev)) = _
    rw [Fin.append_right]; unfold signedLetter; rw [Fin.rev_rev, Equiv.symm_apply_apply]; change (if Diagram.checkerboard j.val then _ else _)⁻¹ = _; rw [ite_eq_right j.prop, inv_inv]; rfl

private theorem outgoing {p : Diagram.Resolution A.size B.size} (x : p.Coloring SymmetricGroupThree)
    (i : BoundaryEnds B A) :
   weightOf (A := A) (B := B) (Boundary.sourceColors x) (Boundary.targetColors x)
     ((order A B) (.inr i)) = (x.R i)⁻¹ := by
   cases i with
   | inl j=>
     let u : (boundary B.size).Points := Sum.inl j
     change Fin.append _ _ (Fin.natAdd A.size (((endpointEquiv B.size) u).rev)) = _
     rw [Fin.append_right]; unfold signedLetter; rw [Fin.rev_rev, Equiv.symm_apply_apply]
     change (if Diagram.checkerboard j.val then _ else _)⁻¹ = _; rw [ite_eq_left j.prop]; rfl
   | inr j =>
     let u : (boundary A.size).Points := Sum.inr j
     change Fin.append _ _ (Fin.castAdd B.size ((endpointEquiv A.size) u)) = _
     rw [Fin.append_left]; unfold signedLetter; rw [Equiv.symm_apply_apply]
     change (if Diagram.checkerboard j.val then _ else _) = _; rw [ite_eq_right j.prop]; rfl

variable (f : BoundaryEnds A B ≃ BoundaryEnds B A)

def pairing (i : BoundaryOrder.Boundary A B) :=
 order A B (Sum.elim (Sum.inr∘⇑f) (Sum.inl∘⇑f.symm) ((order A B).symm i))

lemma at_left (i) : pairing f (order A B (.inl i)) = order A B (.inr (f i)) := by simp [pairing]

lemma at_right (i) : pairing f (order A B (.inr i)) = order A B (.inl (f.symm i)) := by
  simp[pairing]

lemma invol : Involutive (pairing f) := by
 intro x; obtain ⟨a|b,rfl⟩ := (order A B).surjective x <;> simp [pairing]

lemma no_points (j) : pairing f j ≠ j := by
 obtain ⟨a|b,rfl⟩:= (order A B).surjective j <;> simp [pairing]

lemma intRec_home :
    PreservesProduct (arcDiagram f) ↔ ∀ c : BoundaryOrder.Boundary A B→SymmetricGroupThree,
      (∀ i, c (pairing f i) = (c i)⁻¹) → (List.ofFn c).prod = 1 := by
 let u := Components.throughComponents f Empty
 constructor
 · intro h c t
   let n := fun i => c ((order A B) (Sum.inl i))
   let p := u.coloringEquiv SymmetricGroupThree (n, fun x => Empty.elim x)
   have g : c = weightOf (A := A) (B := B) (Boundary.sourceColors p) (Boundary.targetColors p) := by
     ext1 i; obtain ⟨j|j,rfl⟩:=(order A B).surjective i
     · rw [incoming p]; exact (congrFun (u.left_extend n (fun x => Empty.elim x)) j).symm
     obtain ⟨j, rfl⟩ := f.surjective j; rw [outgoing p, ←u.across, ←at_left, t]; exact congrArg Inv.inv (congrFun (u.left_extend n (fun x => Empty.elim x)) j).symm
   rw [g, circuit, h p, mul_inv_cancel]
 intro k v
 have h :
     (List.ofFn (weightOf (A := A) (B := B) (Boundary.sourceColors v)
           (Boundary.targetColors v))).prod = 1 := k _ (by
   intro i; obtain ⟨j|j,rfl⟩:=(order A B).surjective i
   · rw [at_left, incoming, outgoing, u.across v j]
   rw [at_right, incoming, outgoing, inv_inv, u.across v (f.symm j), Equiv.apply_symm_apply])
 rw [circuit, mul_inv_eq_one] at h; exact h

section
variable {G : Type}[Group G]

private theorem prod_filter_eq {V : Type} (f : V→G) (x : List V) (p : V→ Bool)
    (h : ∀ y, p y = false → f y = 1) :
   (x.map f).prod = ((x.filter p).map f).prod := by
 induction x with
 | nil=>rfl
 | cons a l u=> cases i:p a <;> first|simp [i,h a i,u]|simp [i,u]

variable {n : ℕ}

private lemma sorted (n : ℕ) : (List.finRange n).Pairwise (·<·) := by
 rw [← List.ofFn_id]; exact (show StrictMono (id : Fin n → Fin n) from strictMono_id).sortedLT_ofFn.pairwise

private lemma prod_ofFn_four {c : Fin n→G} {i j k l : Fin n} (p : i < j) (q : j < k) (r : k < l)
    (h : ∀ x, x ≠ i→x ≠ j→x ≠ k→x ≠ l→c x = 1) :
   (List.ofFn c).prod = c i*(c j*(c k*c l)) := by
 let P := fun x : Fin n => decide (x∈[i, j, k, l])
 rw [List.ofFn_eq_map, prod_filter_eq c (List.finRange _) P (fun x v => ?_)]
 · have f : (List.finRange n).filter P = [i, j, k, l] := ((sorted _).filter _).eq_of_mem_iff (by
     simp [p,q,r,p.trans q,p.trans (q.trans r),q.trans r]) (fun x=>by simp [P])
   simp [f]
 simp [P] at v; exact h _ v.1 v.2.1 v.2.2.1 v.2.2.2

private abbrev firstIndex := (0 : Fin 3)

private abbrev swapFirst : SymmetricGroupThree := Equiv.swap firstIndex 1

private abbrev swapLast : SymmetricGroupThree := Equiv.swap firstIndex 2

private lemma permutationCriterion : swapFirst*(swapLast*(swapFirst*swapLast)) ≠ 1 := by
 intro h
 have e := Equiv.ext_iff.mp h firstIndex
 exact (show (swapFirst*(swapLast*(swapFirst*swapLast))) firstIndex ≠
     (1 : SymmetricGroupThree) firstIndex by decide) e

private theorem coherent {f : Fin n→Fin n} (d : Involutive f)
    (w : ∀ v : Fin n→SymmetricGroupThree, (∀i, v (f i) = (v i)⁻¹) → (List.ofFn v).prod = 1)
    {i j : Fin n} (a : i < j)(b : j < f i)(c : f i < f j) : False := by
 let k := f i; let l := f j
 let T :=
   fun s : Fin n => if s = i ∨ s = k then swapFirst else if s = j ∨ s = l then swapLast else 1
 have e : (List.ofFn T).prod = 1 := w T (fun z => by
   unfold T
   have m : f z = i ↔ z = k := ⟨fun t => ((d z).symm.trans (congrArg f t)), fun t => t.symm ▸ d i⟩
   have u : f z = j ↔ z = l := ⟨fun t => ((d z).symm.trans (congrArg f t)), fun t => t.symm ▸ d j⟩
   have x : f z = k ↔ z = i := d.injective.eq_iff
   have y : f z = l ↔ z = j := d.injective.eq_iff
   simp only [m, u, x, y, or_comm (a := z = k) (b := z = i), or_comm (a := z = l) (b := z = j)]
   split <;> first|rfl| (split <;> rfl))
 have v (x : Fin n) (g₁:x≠i) (g₂:x≠j) (g₃:x≠k) (g₄:x≠l) : T x=1:= by simp [T,g₁,g₂,g₃,g₄]
 rw [prod_ofFn_four a b c v] at e
 change T i*(T j*(T k*T l)) = 1 at e
 have x₁ : k ≠ i := (a.trans b).ne'
 have x₂ : l ≠ i := (lt_trans (a.trans b) c).ne'
 have x₃ : l ≠ k := c.ne'
 have ti : T i = swapFirst := ite_eq_left (Or.inl rfl)
 have tj:T j=swapLast:=by simp [T,a.ne',show j≠k from b.ne]
 have tl:T l=swapLast:=by simp [T,x₂,x₃]
 simp only [ti, tj, show T k = swapFirst from ite_eq_left (Or.inr rfl), tl] at e
 exact permutationCriterion e

lemma variant (f : BoundaryEnds A B ≃ BoundaryEnds B A) (h : BoundaryWord.PreservesProduct (arcDiagram f)) :
    ∀ i j, i < j→j < pairing f i→ i < pairing f j ∧ pairing f j < pairing f i := by
 let p := pairing f
 intro i j u q; change i < p j ∧ p j < p i
 by_contra! g
 have c := invol f
 have d : p i ≠ p j := c.injective.ne u.ne
 have m : p j ≠ i := fun t => q.ne ((c j).symm.trans (congrArg p t))
 rcases lt_or_gt_of_ne m with w|w
 · exact coherent c ((intRec_home f).mp h) w (by change i < p (p j); rwa [show p (p j) = j from c j]) (by change p (p j) < p i; rwa [show p (p j) = j from c j])
 exact coherent c ((intRec_home f).mp h) u q (lt_of_le_of_ne (g w) d)

private theorem reset {n : ℕ} (f : Pairing n) (v : Fin n→G) (z : ∀ i, v (f.partner i) = (v i)⁻¹)
    (x : List (Fin n)) (p : x.Pairwise (·<·)) (t : ∀a ∈ x, f.partner a ∈ x) :
    (x.map v).prod = 1 := by
  induction x using (measure (fun x:List (Fin n)=>x.length)).wf.induction with | h x ih
  cases x with
  | nil=> simp
  | cons a x =>
    have m := f.partner_ne a
    have u : f.partner a ∈ x := (List.mem_cons.mp (t a (List.mem_cons_self ..))).resolve_left m
    obtain ⟨s, r, rfl⟩ := List.append_of_mem u
    simp only [List.pairwise_cons, List.pairwise_append, List.mem_append, List.mem_cons] at p
    obtain ⟨a1, P, Q, d⟩ := p
    have e (i)(h : i ∈ s) : a < i ∧ i < f.partner a := ⟨a1 _ (Or.inl h), d i h _ (Or.inl rfl)⟩
    have L (i)(h : i ∈ r) : f.partner a < i := Q.1 i h
    have g (j) (h : j ∈ s) : f.partner j ∈ s := by
      have i := f.nested a j (e j h).1 (e j h).2
      have o := t j (by simp [h])
      simp at o
      grind
    have u(j)(h : j ∈ r) : f.partner j ∈ r := by
      have i := t j (by simp[h]); have v := L j h
      have y : f.partner j ≠ a := fun k => v.ne (by rw[← k, f.partner_involutive])
      have xj : a < f.partner a := a1 _ (Or.inr (Or.inl rfl)); have zz := f.partner_involutive j
      have w : f.partner j ≠ f.partner a := f.partner_involutive.injective.ne (lt_trans xj v).ne'
      simp [y,w] at i; rcases i with i|i
      · obtain ⟨q, l⟩ := e (f.partner j) i
        have x := f.nested a (f.partner j) q l; rw [f.partner_involutive] at x; omega
      exact i
    have H := ih s (show s.length < _ by simp) P g
    have J := ih r (show r.length < _ by simp; omega) Q.2 u
    simp [H, J, z]

lemma allFixed (m : Pairing n) (p : Fin n → G) (h : ∀ i, p (m.partner i) = (p i)⁻¹) :
    (List.ofFn p).prod = 1 := by
 rw [List.ofFn_eq_map]
 exact reset m p h _ (sorted n) (by simp)

end

lemma began (x : BoundaryEnds A B) (h : 2∣A.size+B.size) : parityBit ((order A B) (.inl x)) = false := by
 cases x with
 | inl y=>
   have v := y.prop
   change decide (((Fin.castAdd B.size y.val) : Fin _).val%2 = 1) = false
   change checkerboard y.val = true at v
   simp only [Diagram.checkerboard, decide_eq_true_eq] at v
   simp [v]
 | inr y=>
   have v := y.prop
   change decide ((A.size+y.val.rev.val)%2 = 1) = false
   change ¬ Diagram.checkerboard y.val = true at v
   simp only [Diagram.checkerboard, decide_eq_true_eq] at v
   have e := y.val.isLt
   apply decide_eq_false_iff_not.mpr; simp only [Fin.val_rev]; omega

lemma ended (x : BoundaryEnds B A) (h : 2 ∣ A.size+B.size) : parityBit ((order A B) (.inr x)) = true := by
 cases x with
 | inl y=>
   have v := y.prop
   change Diagram.checkerboard y.val = true at v
   change decide ((A.size+y.val.rev.val)%2 = 1) = true
   simp only [Diagram.checkerboard, decide_eq_true_eq] at v
   have e := y.val.isLt
   simp only [decide_eq_true_eq, Fin.val_rev]; omega
 | inr y=>
   have v := y.prop
   change ¬ Diagram.checkerboard y.val = true at v
   change decide (_%2 = 1) = true
   change decide (y.val.val%2 = 1) = true
   simp only [Diagram.checkerboard, decide_eq_true_eq] at v ⊢
   omega

theorem allPairings (w : 2 ∣ A.size + B.size) :
   ∀ m : Pairing (A.size+B.size), ∃ e : BoundaryEnds A B ≃ BoundaryEnds B A,
     PreservesProduct (arcDiagram e) ∧ pairing e = m.partner := by
 intro m
 let O := order A B
 have forward (x : BoundaryEnds A B) : ∃ y : BoundaryEnds B A, m.partner (O (.inl x)) = O (.inr y) := by
   obtain ⟨a|b,h⟩:= O.surjective (m.partner _)
   · have g : parityBit (m.partner (O (.inl x))) = !false :=
       (parityBit_partner _ _).trans (congrArg _ (began x w))
     rw [← h, began _ w] at g; contradiction
   exact ⟨b, h.symm⟩
 have reverse (y : BoundaryEnds B A) : ∃ x : BoundaryEnds A B, m.partner (O (.inr y)) = O (.inl x) := by
   obtain ⟨a|b,h⟩:= O.surjective (m.partner _)
   · exact ⟨_, h.symm⟩
   have g : parityBit (m.partner (O (.inr y))) = !true :=
     (parityBit_partner _ _).trans (congrArg _ (ended y w))
   rw [← h, ended _ w] at g; contradiction
 choose F f using forward
 choose G g using reverse
 have i (x : BoundaryEnds A B) : G (F x) = x := by
   apply Sum.inl_injective (β := BoundaryEnds B A); apply O.injective
   rw [← g, ← f, m.partner_involutive]
 have l (y:BoundaryEnds B A): F (G y)=y := by apply Sum.inr_injective (α:=BoundaryEnds A B); apply O.injective; rw [←f,←g,m.partner_involutive]
 let e : BoundaryEnds A B ≃ BoundaryEnds B A := ⟨F, G, i, l⟩
 have t : pairing e = m.partner := by
   ext1 j; obtain ⟨a|b,rfl⟩:= O.surjective j
   · exact (at_left e a).trans (f a).symm
   exact (at_right e b).trans (g b).symm
 exact ⟨e, (intRec_home _).mpr fun c hc => allFixed m c (by rw [t] at hc; exact hc), t⟩

end BoundaryOrder
end

section

open BoundaryOrder

@[ext] structure Matching (a b : BoundaryDegree) where
  arc : BoundaryEnds a b ≃ BoundaryEnds b a
  balanced : a.charge = b.charge
  planar : PreservesProduct (arcDiagram arc)

namespace Matching

variable {a b : BoundaryDegree}

def web (e : WebSector.Matching a b) : Web a b where
  indexType := .empty
  pairing := (arcDiagram e.arc).strands
  balanced := e.balanced
  planar := e.planar

def pairingEquiv (e : WebSector.Matching a b) : ThroughMatching e.web.diagram e.arc :=
  Components.throughComponents _ _

def chords (e : WebSector.Matching a b) :
    Combinatorics.NoncrossingMatching.Pairing (a.size+b.size) where
  partner := pairing e.arc
  partner_involutive := invol _
  partner_ne := no_points _
  nested := variant _ e.planar

theorem chords_inj : Function.Injective (chords (a := a) (b := b)) := by
  intro e f h
  apply Matching.ext
  ext i
  have :=
    congrArg (fun x => Combinatorics.NoncrossingMatching.Pairing.partner x (order a b (.inl i))) h
  change pairing _ _ = pairing _ _ at this
  rw [at_left, at_left] at this
  exact Sum.inr.inj ((order a b).injective this)

theorem width (h : a.charge = b.charge) : 2 ∣ a.size+b.size := by
  have := a.parity
  have := b.parity
  omega

theorem chords_surj (h : a.charge = b.charge) : Function.Surjective (chords (a := a) (b := b)) := by
  intro m
  obtain ⟨f, v, q⟩ := allPairings (width h) m
  exact ⟨⟨f, h, v⟩, Combinatorics.NoncrossingMatching.Pairing.ext q⟩

instance : Fintype (WebSector.Matching a b) := Fintype.ofInjective _ chords_inj

variable {r s : BoundaryList}

def fromMatch (x : PlanarMatching r s) :
    Combinatorics.NoncrossingMatching.Pairing (size r + size s) where
  partner := x.mate
  partner_involutive := x.symm
  partner_ne := x.free
  nested i j ij ji := by
    have hij : i < x.mate j := by
      by_contra! m
      rcases m.eq_or_lt with e|e
      · rw [← e, x.symm] at ji
        exact (lt_irrefl _) ji
      apply x.planar (x.mate j) i
      rw [x.symm]
      exact ⟨e, ij, ji⟩
    refine ⟨hij, ?_⟩
    exact (le_of_not_gt (fun h => x.planar i j ⟨ij, ji, h⟩)).lt_of_ne (x.symm.injective.ne ij.ne')

theorem match_ext {x y : PlanarMatching r s} (h : x.mate = y.mate) : x = y := by
  cases x; cases y
  cases h; rfl

def matchOf (e : WebSector.Matching (boundaryDegree r) (boundaryDegree s)) :
    PlanarMatching r s where
  ok := e.balanced
  mate := e.chords.partner
  symm := e.chords.partner_involutive
  free := e.chords.partner_ne
  planar := fun _ _ ⟨i, j, k⟩ => k.not_gt (e.chords.nested _ _ i j).2

def matching (r s : BoundaryList) :
    WebSector.Matching (boundaryDegree r) (boundaryDegree s) ≃ PlanarMatching r s := by
  refine Equiv.ofBijective matchOf ⟨?_, ?_⟩
  · intro x y h
    exact chords_inj (congrArg fromMatch h)
  · intro x
    obtain ⟨e, h⟩ := chords_surj (a := boundaryDegree r) (b := boundaryDegree s) x.ok (fromMatch x)
    exact ⟨e, match_ext (congrArg Combinatorics.NoncrossingMatching.Pairing.partner h)⟩

/-- Every web sits over a line and some free circles. -/
theorem resolve (x : Web a b) :
    ∃ (V : Type), Finite V ∧ ∃ e : WebSector.Matching a b,
      Nonempty (Components x.diagram e.arc V) := by
  obtain ⟨V, i, f, ⟨w⟩⟩ := Components.exists_components x.diagram
  exact ⟨V, i, ⟨f, x.balanced, BoundaryWord.preservesProduct_endpointMatching w x.planar⟩, ⟨w⟩⟩

end Matching

end

section

open BoundaryOrder

abbrev webModel (a b : BoundaryDegree) : WebModel where
  Incoming := BoundaryEnds a b
  Outgoing := BoundaryEnds b a
  Obj := Web a b
  diagram x := x.diagram

abbrev rowModel (r s : BoundaryList) := webModel (boundaryDegree r) (boundaryDegree s)

variable {a b : BoundaryDegree}

def outer {M : Diagram.Resolution a.size b.size} {X : Type} (s : M.Coloring X) :
    BoundaryOrder.Boundary a b → X :=
  Sum.elim s.L s.R ∘ (order a b).symm

theorem outer_left {M : Diagram.Resolution a.size b.size} {X : Type} (s : M.Coloring X) (i) :
    outer s (order a b (.inl i)) = s.L i := by simp [outer]

theorem outer_right {M : Diagram.Resolution a.size b.size} {X : Type} (s : M.Coloring X) (i) :
    outer s (order a b (.inr i)) = s.R i := by simp [outer]

theorem reads_matching (e : WebSector.Matching a b) {X : Type} (s : e.web.diagram.Coloring X) (i) :
    outer s (e.chords.partner i) = outer s i := by
  change outer s (pairing e.arc i) = _
  obtain ⟨j|j,rfl⟩ := (order a b).surjective i
  · rw [at_left, outer_left, outer_right, e.pairingEquiv.across]
  · rw [at_right, outer_left, outer_right, e.pairingEquiv.across, Equiv.apply_symm_apply]

theorem fill_matching (e : WebSector.Matching a b) {X : Type} (p : BoundaryOrder.Boundary a b → X)
    (hp : ∀ i, p (pairing e.arc i) = p i) :
    ∃! s : e.web.diagram.Coloring X, outer s = p := by

  let f := p ∘ order a b ∘ Sum.inl
  let s := e.pairingEquiv.extend f
  have sl : s.L = f := ThroughMatching.left_extend e.pairingEquiv f
  refine ⟨s, ?_, ?_⟩
  · funext i
    obtain ⟨j|j,rfl⟩ := (order a b).surjective i
    · rw [outer_left, sl]; rfl
    · obtain ⟨j, rfl⟩ := e.arc.surjective j
      rw [outer_right, ← e.pairingEquiv.across s j, sl]
      rw [← at_left, hp]
      rfl
  · intro t h
    apply ThroughMatching.unique e.pairingEquiv
    funext i
    rw [sl]
    rw [← outer_left (a := a) (b := b), h]
    rfl

def sites (w : 2 ∣ a.size + b.size) :
    BoundaryEnds a b ≃ {i : BoundaryOrder.Boundary a b // i.val % 2 = 0} :=
  Equiv.ofBijective (fun i => ⟨order a b (.inl i), by
    have := began i w
    unfold Combinatorics.NoncrossingMatching.parityBit at this
    simp only [decide_eq_false_iff_not] at this
    omega⟩) (by
    constructor
    · intro i j h; exact Sum.inl.inj ((order a b).injective (congrArg Subtype.val h))
    · rintro ⟨i, hi⟩
      obtain ⟨j|j,rfl⟩ := (order a b).surjective i
      · exact ⟨j, rfl⟩
      · have := ended j w
        simp [Combinatorics.NoncrossingMatching.parityBit, hi] at this)

variable {r s : BoundaryList}

def toMatching (x : PlanarMatching r s) :=
  (Matching.matching r s).symm x

theorem toMatching_pairing (x : PlanarMatching r s) :
    pairing (toMatching x).arc = x.mate :=
  congrArg PlanarMatching.mate ((Matching.matching r s).apply_symm_apply x)

theorem outer_nat {M : Diagram.Resolution a.size b.size} {X Y : Type} (s : M.Coloring X)
    (f : X → Y) :
    outer (s.recolor f) = f ∘ outer s := by
  funext i
  obtain ⟨j|j,rfl⟩ := (order a b).surjective i <;>
    simp only [outer_left, outer_right, Function.comp_apply] <;> rfl

theorem outer_aligned {M N : Diagram.Resolution a.size b.size} {X : Type} (s : M.Coloring X)
    (t : N.Coloring X) :
    SameEnds s t ↔ outer s = outer t := by
  constructor
  · rintro ⟨h, k⟩
    unfold outer
    rw [h, k]
  · intro h
    constructor
    · funext i; rw [← outer_left, ← outer_left, h]
    · funext i; rw [← outer_right, ← outer_right, h]

def matchingModel (r s : BoundaryList) : MatchingModel (rowModel r s) r s where
  representative x := (toMatching x).web
  boundaryColors := outer (a := boundaryDegree r) (b := boundaryDegree s)
  natural := outer_nat
  aligned := outer_aligned
  reads {x} _ a i := by
    rw [← toMatching_pairing]
    exact reads_matching (toMatching x) a i
  extends_colors x _ p h := fill_matching (toMatching x) p (by rw [toMatching_pairing]; exact h)

  inward x := by
    let e := sites (Matching.width (toMatching x).balanced)
    refine ⟨e.symm, ?_⟩
    intro X t i
    obtain ⟨j, rfl⟩ := e.surjective i
    erw [e.symm_apply_apply j]
    exact outer_left (a := boundaryDegree r) (b := boundaryDegree s) t j

end

section

variable {A B A' B' : Type} [Fintype A] [Fintype A']
variable {M N : Complexes.Matching A B} {M' N' : Complexes.Matching A' B'} {q : ℤ}

theorem inDegree_via_baseChangeIso {f : M.StateMatrix N} (u : IsPolynomialAt q f)
    (k : (M'.pairSystem N').NaturalEquiv (M.pairSystem N)) {g : M'.StateMatrix N'}
    (hg : g ∈ M'.supportedMaps N')
    (t : ∀ d : CompatiblePair M' N' Bool, normalizedEntry g d = normalizedEntry f
        (k.equiv Bool d)) :
    IsPolynomialAt (q + Fintype.card A' - Fintype.card A) g := by
  refine ⟨hg, ?_⟩
  intro C _ b a h
  have price : DiskBasis.normalizedEntries b g = DiskBasis.normalizedEntries (b.trans k) f :=
    funext fun p => t (b.equiv Bool p)
  rw [DiskBasis.coeff_apply, price] at h
  have hp := u.2 C (b.trans k) a h
  unfold DiskBasis.degree at *
  rwa [show q + Fintype.card A' - Fintype.card A - (degree a + Fintype.card A') =
    q - (degree a + Fintype.card A) by omega]

theorem inDegree_transpose {f : M.StateMatrix N} (u : IsPolynomialAt q f) :
    IsPolynomialAt q f.transpose := by
  let k : (N.pairSystem M).NaturalEquiv (M.pairSystem N) :=
    ⟨fun _ => ⟨fun d => ⟨d.target, d.source, d.left_eq.symm, d.right_eq.symm⟩,
      fun d => ⟨d.target, d.source, d.left_eq.symm, d.right_eq.symm⟩, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩

  rw [← add_sub_cancel_right q (Fintype.card A)]
  apply inDegree_via_baseChangeIso u k
  · exact fun a b h => u.1 _ _ (fun e => h e.symm)
  · intro d
    change _ / boundaryFactor d.source.L = _ / boundaryFactor d.target.L
    rw [d.left_eq]
    rfl

theorem inDegree_turn [Finite B] {s : A ≃ B} (w : ThroughMatching M s) {V : Type} [Fintype V]
    (p : Components N s V) (a : Colors V) :
    IsPolynomialAt (degree a) (ThroughMatching.loopMatrix M p a) := by
  have hw := ThroughMatching.loopMatrix_filtered w p a
  refine (isPolynomialAt_iff_coeff (w.pairCoordinates p)).mpr ⟨(mem_filteredMaps_iff.mp hw).1, ?_⟩
  intro d h
  have pull : DiskBasis.normalizedEntries (w.pairCoordinates p) (ThroughMatching.loopMatrix M p a) =
      monomial (Sum.elim (undotted A) (Sum.elim Empty.elim a)) :=
    ThroughMatching.pull_loopMatrix w p a
  rw [DiskBasis.coeff_apply, pull, @coeff_monomial _ _ (fun a b => Classical.propDecidable
        (a = b))] at h
  split at h
  · subst d
    unfold DiskBasis.degree
    rw [degree_pair, degree_pair, degree_undotted, show degree (Empty.elim : Colors Empty) =
        0 by simp [degree]]
    rw [isParameterDegree_iff]; omega
  · contradiction

end

variable {r s : BoundaryList}

/-- Circle splitting. -/
theorem split (y : rowModel r s) :
    Nonempty (Decomposition (matchingModel r s).representative y) := by
  obtain ⟨V, i, e, p⟩ := Matching.resolve y
  let x := Matching.matching r s e
  let w := (toMatching x).pairingEquiv
  have h : e = toMatching x := ((Matching.matching r s).symm_apply_apply e).symm
  rw [h] at p
  obtain ⟨p⟩ := p
  let := Fintype.ofFinite V
  exact ⟨{
    Part := Colors V
    summand := fun _ => x
    inclusion := fun a => ThroughMatching.loopMatrix _ p a
    projection := fun a => (ThroughMatching.loopMatrix _ p (ThroughMatching.complement a)).transpose
    degree := fun a => ⟨_, inDegree_turn w p a, by
      have ht := inDegree_transpose (inDegree_turn w p (ThroughMatching.complement a))
      rw [ThroughMatching.degree_complement] at ht
      exact ht⟩
    total := ThroughMatching.sum_loopMatrix w p
  }⟩

end

end OAI.Geometry.Skein.SignedDisk.WebSector
