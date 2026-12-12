import OAI.CategoryTheory.BigradedDG.BarMappingCone
import OAI.CategoryTheory.DGCat.Basic

/-!
The Drinfeld quotient adjoins a contracting homotopy for each of a family of objects.
-/

namespace OAI.CategoryTheory.DGCat.DrinfeldQuotient

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
variable {A : DGCategory} {ι : Type} (K : ι → A.Obj) (L : LeftModule (A : Semicategory))

def words : ℕ → A.Obj → Cochain
 | 0 => L.C
 | n+1 => fun x => tensorSum (fun i => A.homComplex (K i) x) (fun i => words n (K i))

def cons (n) (i : ι) (x : A.Obj) :
    Pairing (A.homComplex (K i) x) (words K L n (K i)) (words K L (n+1) x) :=
 TensorSum.wrap (fun i => A.homComplex (K i) x) (fun i => words K L n (K i)) i

lemma words_induction (n x) (p : words K L (n+1) x → Prop) (_zero : p 0)
    (_pepper : ∀ i y w, p ((cons K L n i x).e y w)) (_add : ∀ y w, p y → p w → p (y+w)) (z) : p z :=
      TensorSum.induction p z _zero _pepper _add

def wordAction : ∀ n x y, Pairing (A.homComplex x y) (words K L n x) (words K L n y)
 | 0 => L.act
 | n+1 => fun x y => TensorSum.bind (fun i => A.comp (K i) x y) fun i => cons K L n i y

lemma wordAction_cons (n x y i s u z) :
    (wordAction K L (n+1) x y).e s ((cons K L n i x).e u z) = (cons K L n i y).e
      ((A.comp (K i) x y).e s u) z := by
 rw [wordAction]; exact TensorSum.bind_wrap ..

lemma wordAction_assoc (n) (x y z) (s u v) :
    (wordAction K L n y z).e s ((wordAction K L n x y).e u v) = (wordAction K L n x z).e
      ((A.comp x y z).e s u) v := by
 cases n
 · exact L.assoc' s u v
 · induction v using words_induction with
   | _zero => simp
   | _add => simp [*]
   | _pepper => rw [wordAction_cons,wordAction_cons,wordAction_cons,A.assoc']

def boundary : ∀ n x, Hom (words K L (n+1) x) (words K L n x)
 | 0 => fun x => TensorSum.cases (fun i => wordAction K L 0 (K i) x)
 | n+1 => fun x => TensorSum.cases fun i => (wordAction K L (n+1) (K i) x).sub ((cons K L n i x).arg₂ (boundary n (K i)))

lemma boundary_cons_zero {i : ι} {x} (u z) :
    boundary K L 0 x ((cons K L 0 i x).e u z) = (L.act (K i) x).e u z := by
 rw [boundary]; exact TensorSum.cases_wrap (A := fun i => A.homComplex (K i) x) (B := fun i => words K L 0 (K i)) (fun i => wordAction K L 0 (K i) x) i u z

lemma boundary_cons_succ (n) {i : ι} {x} (u z) :
    boundary K L (n+1) x ((cons K L (n+1) i x).e u z) = (wordAction K L (n+1) (K i) x).e u z -
      (cons K L n i x).e u (boundary K L n (K i) z) := by
  rw [boundary]; exact TensorSum.cases_wrap (A := fun i => A.homComplex (K i) x) (B := fun i => words K L (n+1) (K i)) (fun i => (wordAction K L (n+1) (K i) x).sub ((cons K L n i x).arg₂ (boundary K L n (K i)))) i u z

lemma boundary_wordAction (n x y s u) :
    boundary K L n y ((wordAction K L (n+1) x y).e s u) = (wordAction K L n x y).e s
      (boundary K L n x u) := by
 induction u using words_induction with
 | _zero => simp
 | _add => simp [*]
 | _pepper =>
   rw [wordAction_cons]
   cases n with
   | zero => rw [boundary_cons_zero,boundary_cons_zero]; exact (L.assoc' ..).symm
   | succ n => rw [boundary_cons_succ,boundary_cons_succ,map_sub,wordAction_cons,wordAction_assoc]

lemma boundary_sq (n x u) : boundary K L n x (boundary K L (n+1) x u) = 0 := by
 induction n generalizing x with
 | zero =>
    induction u using words_induction with
    | _zero => simp
    | _add => simp [*]
    | _pepper => rw [boundary_cons_succ,CochainMap.map_sub,boundary_wordAction,boundary_cons_zero]; exact sub_self _
 | succ n h =>
    induction u using words_induction with
    | _zero => simp
    | _add => simp [*]
    | _pepper => rw [boundary_cons_succ,CochainMap.map_sub,boundary_wordAction,boundary_cons_succ,h,map_zero,sub_zero,sub_self]

def barComplex (x : A.Obj) : DoubleComplex where
 lv n := words K L n x
 bd n := boundary K L n x
 bd_bd n := boundary_sq K L n x

def barAction (x y) :
    DoubleComplex.Act (A.homComplex x y) (barComplex K L x) (barComplex K L y) where
 p n := wordAction K L n x y
 horz n := boundary_wordAction K L n x y

def extendedModule : LeftModule (A : Semicategory) where
 C x := (barComplex K L x).tot
 act x y := (barAction K L x y).total
 assoc' := @fun x y z s u v => (barAction K L x y).compose (barAction K L y z) (barAction K L x z)
                                 _ (wordAction_assoc K L · x y z) s u v

lemma action_of_word {x y n s i} (h : s ∈ (A.homComplex x y).G i) (u) :
    ((extendedModule K L).act x y).e s ((barComplex K L x).inc n u) =
          DoubleComplex.braid i n • (barComplex K L y).inc n ((wordAction K L n x y).e s u) :=
            DoubleComplex.Act.use_total _ h ..

lemma action_of_base {x y s} (u) : ((extendedModule K L).act x y).e s ((barComplex K L x).base u) =
           (barComplex K L y).base ((L.act x y).e s u) := DoubleComplex.Act.use_zero ..

variable (l : L.Unital A.units)

include l in
lemma wordAction_unit (n x v) : (wordAction K L n x x).e (A.unit x) v = v := by
 cases n
 · exact l x v
 · induction v using words_induction with
   | _zero => simp
   | _add => simp [*]
   | _pepper => rw [wordAction_cons,A.comp_id]

include l in
lemma unital : (extendedModule K L).Unital A.units := by
 intro x v
 induction v using (barComplex K L x).induction with
 | _zero => exact map_zero (((extendedModule K L).act ..).e _)
 | _add x y h g => exact (map_add (((extendedModule K L).act ..).e _) x y).trans (congrArg₂ (·+·) h g)
 | _inc => erw [action_of_word K L A.unit_deg,wordAction_unit K L l,DoubleComplex.zero_braid,one_smul]

def inclusion : L.Morphism (extendedModule K L) where
 hom x := (barComplex K L x).base
 naturality _x _y _s u := (action_of_base K L u).symm

def contract (i : ι) : (barComplex K L (K i)).tot →ₗ[ℂ] (barComplex K L (K i)).tot :=
 (barComplex K L (K i)).caseL (fun n => ((barComplex K L (K i)).inc (n+1)).comp
     ((cons K L n i (K i)).e (A.unit _)))

lemma contract_word (n) (i : ι) (v) : contract K L i ((barComplex K L (K i)).inc n v) =
           (barComplex K L (K i)).inc (n+1) ((cons K L n i (K i)).e (A.unit _) v) :=
             (barComplex K L (K i)).caseL_inc ..

lemma contract_degree (i : ι) {y a} (p : y ∈ ((barComplex K L (K i)).tot).G a) :
    contract K L i y ∈ ((barComplex K L (K i)).tot).G (a-step) := by
 refine (barComplex K L (K i)).part (fun v => contract K L i v ∈ ((barComplex K L (K i)).tot).G (a-step)) (by rw [map_zero]; apply Submodule.zero_mem) ?_
           (fun _ _ p q => by rw [map_add _]; exact Submodule.add_mem _ p q) p
 intro n u q; rw [contract_word]
 have z := ((barComplex K L (K i))).inc_G (n := n+1) ((cons K L n i (K i)).deg A.unit_deg q)
 rw [zero_add, DoubleComplex.degreeShift_succ, show a-DoubleComplex.degreeShift n+(DoubleComplex.degreeShift n-step) = a-step by abel] at z; exact z

private lemma d_cons_unit (i : ι) (n y) :
    (words K L (n+1) (K i)).d ((cons K L n i (K i)).e (A.unit _) y) =
    (cons K L n i (K i)).e (A.unit _) ((words K L n (K i)).d y) := by rw [(cons K L n i (K i)).diff A.unit_deg,A.unit_closed,sign_zero,map_zero,LinearMap.zero_apply,zero_add,one_smul]

include l in
lemma contracting (i : ι) (v) :
    ((barComplex K L (K i)).tot).d (contract K L i v) + contract K L i
      (((barComplex K L (K i)).tot).d v) = v := by
 induction v using (barComplex K L (K i)).induction with
 | _zero => simp
 | _add x y h k => simp only [map_add]; rw [add_add_add_comm,h,k]
 | _inc n v =>
   erw [contract_word, DoubleComplex.d_succ]
   cases n with
   | zero =>
     rw [DoubleComplex.d_base, contract_word]

     erw [boundary_cons_zero, l _ _, d_cons_unit]; simp
     rw [add_assoc]; erw [neg_add_cancel]; rw [add_zero]
   | succ n =>
     rw [DoubleComplex.d_succ, map_add (contract ..), map_smul (contract ..), contract_word,
         contract_word]
     change (barComplex K L (K i)).inc (n+1) (boundary K L (n+1) (K i) _) +
                  (-1 : ℂ)^(n+2) • (barComplex K L (K i)).inc _ ((words K L (n+2) _).d _) + (_+_) = _
     erw [d_cons_unit K L i (n+1) v, boundary_cons_succ K L n (i := i) (A.unit _) v,
         wordAction_unit K L l (n+1) (K i) v]
     erw [map_sub ((barComplex K L (K i)).inc (n+1)) v]
     rw [pow_succ (-1 : ℂ) (n+1)]; simp only [mul_neg_one, neg_smul];
     have cancel (x y z : (barComplex K L (K i)).tot) : x - y + (-z) + (y + z) = x := by abel
     exact cancel _ _ _

end

end OAI.CategoryTheory.DGCat.DrinfeldQuotient

namespace OAI.CategoryTheory.DGCat.DrinfeldQuotient

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
variable {A : DGCategory} {ι : Type} {K : ι → A.Obj} {L M : LeftModule A} {X : Cochain}

structure Contractions (K : ι → A.Obj) (M : LeftModule A) : Type where
 h (i : ι) : M.C (K i) →ₗ[ℂ] M.C (K i)
 degree (i) {a z} : z ∈ (M.C (K i)).G a → h i z ∈ (M.C (K i)).G (a-step)
 homotopy (i z) : (M.C (K i)).d (h i z) + h i ((M.C (K i)).d z) = z

def contractions (K : ι → A.Obj) (l : L.Unital A.units) : Contractions K (extendedModule K L) where
 h := contract K L
 degree i _ _ h := contract_degree K L i h
 homotopy := contracting K L l

namespace ExtendAction
attribute [local implicit_reducible] extendedModule barComplex
variable (C : Contractions K M) (F : L.TerminalAction M X)
variable {V : Cochain}

private def consAction (n : ℕ) (b : ι) (i : A.Obj)
    (f : words K L n (K b) →ₗ[ℂ] X →ₗ[ℂ] M.C (K b)) :
    A.homComplex (K b) i →ₗ[ℂ] words K L n (K b) →ₗ[ℂ] X →ₗ[ℂ] M.C i :=
  (A.homComplex ..).cx.toGrading.sumMaps (fun d => DoubleComplex.braid d (n+1) •
        LinearMap.mk₂ ℂ (fun x y => ((M.act ..).e x).comp (C.h b) |>.comp (f y))
           (fun x y z => by ext t; exact map_add ((M.act ..).e.flip _) x y)
           (fun a x z => by ext t; exact map_smul ((M.act ..).e.flip _) a x)
           (fun x y z => by ext t; simp)
           (fun x a y => by ext t; simp))

set_option maxHeartbeats 500000 in
private lemma consAction_apply (n b i) (x : words K L n (K b) →ₗ[ℂ] X →ₗ[ℂ] M.C (K b)) {y j}
    (l : y ∈ (A.homComplex (K b) i).G j) z u :
    consAction C n b i x y z u =
      DoubleComplex.braid j (n+1) • (M.act ..).e y (C.h _ (x z u)) := by rw [consAction, Grading.sumMaps_apply _ l]; rfl

def wordAction : (n : ℕ) → ∀ i : A.Obj, words K L n i →ₗ[ℂ] X →ₗ[ℂ] M.C i
 | 0, i => (F.pairAt i).e
 | n+1, i => Coprod.casesL fun b => Tensor.linear (consAction C n b i (ExtendAction.wordAction n (K b)))

private lemma wordAction_cons (n b i x) {y j} (l : y ∈ (A.homComplex (K b) i).G j) u :
    ExtendAction.wordAction C F (n+1) i ((cons K L n b i).e y x) u =
      DoubleComplex.braid j (n+1) • (M.act ..).e y
        (C.h _ (ExtendAction.wordAction C F n _ x u)) := by
 rw [ExtendAction.wordAction]
 apply Eq.trans (b := consAction (L := L) (X := X) C n b i (ExtendAction.wordAction C F n (K b)) y x
     u) (congrArg (fun f : X →ₗ[ℂ] M.C i => f u)
     ((Coprod.casesL_put (fun d => Tensor.linear (consAction (X := X) (L := L) C n d i
         (ExtendAction.wordAction C F n (K d)))) b _).trans (Tensor.linear_prod ..)))
 exact consAction_apply C n b i (ExtendAction.wordAction C F n (K b)) l x u

def extension (i : A.Obj) : (extendedModule K L).C i →ₗ[ℂ] X →ₗ[ℂ] M.C i :=
  (barComplex K L i).caseL (fun n => ExtendAction.wordAction C F n i)

lemma extension_word (n i x u) :
    extension C F i ((barComplex K L i).inc n x) u = ExtendAction.wordAction C F n i x u :=
  DFunLike.congr_fun ((barComplex K L i).caseL_inc ..) u

lemma extension_base (i x u) : extension C F i ((inclusion K L).hom i x) u = (F.pairAt i).e x u :=
  extension_word C F 0 i x u

lemma extension_action (i j f v u) :
    extension C F j (((extendedModule K L).act i j).e f v) u = (M.act ..).e f
      (extension C F i v u) := by
 induction f using (A.homComplex i j).cx.toGrading.induction with
 | A x y p q => simp [*]
 | H r f e =>
 induction v using (barComplex K L i).induction with
 | _zero => simp
 | _add => simp [*]
 | _inc n y =>
   cases n with
   | zero => erw [action_of_word K L e,extension_word,DoubleComplex.braid_zero,one_smul,extension_word]; exact F.natural ..
   | succ n =>
     induction y using words_induction with
     | _zero => simp
     | _add => simp [*]
     | _pepper b x y =>
       induction x using (A.homComplex (K b) i).cx.toGrading.induction with
       | A => simp [*]
       | H d x h =>
         rw [action_of_word K L e, DrinfeldQuotient.wordAction_cons, map_smul, LinearMap.smul_apply,
             extension_word, extension_word, ExtendAction.wordAction_cons C F n b i y h, ExtendAction.wordAction_cons C F _ _ j y ((A.comp ..).deg e h), map_smul, M.assoc']
         rw [DoubleComplex.braid_add, smul_smul, ← mul_assoc, DoubleComplex.braid_sq, one_mul]

variable (k : M.Unital A.units)

include k in
lemma extension_contract (b y u) :
    extension C F (K b) (contract K L b y) u = C.h b (extension C F (K b) y u) := by
 induction y using (barComplex K L (K b)).induction with
 | _zero => simp
 | _add => simp [*]
 | _inc => rw [contract_word,extension_word,ExtendAction.wordAction_cons _ _ _ _ _ _ A.unit_deg, DoubleComplex.zero_braid,one_smul,k,extension_word]

private lemma graded_word_induction (n x) (p : words K L (n+1) x → Prop)
   (i) (_zero : p 0)
   (_spice : ∀ b y z j k, i = j+k → y ∈ (A.homComplex (K b) x).G j → z ∈ (words K L n (K b)).G k →
       p ((cons K L n b x).e y z))
   (_add : ∀ x y, p x → p y → p (x+y)) z (hz : z ∈ (words K L (n+1) x).G i) : p z := by
 let V : ι → Cochain := fun b => tensor (A.homComplex (K b) x) (words K L n (K b))
 refine Coprod.on_degree (A := V) p _zero (fun b y e => ?_) _add hz
 refine Tensor.on_degree _ _ (fun y => p (Coprod.put V b y)) ?_ ?_ ?_ e
 · rw [CochainMap.map_zero]; exact _zero
 · rintro r s t y z' h k; exact _spice b y h r s t z' k
 · intro x y p q; rw [(Coprod.put V b).map_add]; exact _add _ _ p q

private lemma wordAction_degree (n x) {r s y u} (w : y ∈ (words K L n x).G r) (h : u ∈ X.G s) :
   ExtendAction.wordAction C F n x y u ∈ (M.C x).G (r + DoubleComplex.degreeShift n + s) := by
 induction n generalizing r x with
 | zero => rw [DoubleComplex.degreeShift_zero,add_zero]; exact (F.pairAt x).deg w h
 | succ n ih =>
   refine graded_word_induction (K := K) (L := L) n x (fun y => ExtendAction.wordAction C F
       (n+1) x y u ∈ (M.C x).G (r+DoubleComplex.degreeShift (n+1)+s)) r ?_ ?_ ?_ y w
   · simp
   · intro b a y i j e q p
     rw [ExtendAction.wordAction_cons _ _ _ _ _ _ q, e]
     apply Submodule.smul_mem
     rw [DoubleComplex.degreeShift_succ, show i+j+(DoubleComplex.degreeShift n-step)+s =
         i+(j+DoubleComplex.degreeShift n+s-step) by abel]
     exact (M.act ..).deg q (C.degree _ (ih _ p))
   intro x y q p; rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ q p

lemma extension_degree (x) {r s y u} (h : y ∈ ((extendedModule K L).C x).G r) (k : u ∈ X.G s) :
    extension C F x y u ∈ (M.C x).G (r+s) := by
 refine (barComplex K L x).part (fun y => extension C F x y u ∈ (M.C x).G (r+s)) ?_
   (fun n z hz => ?_) ?_ h
 · simp
 · rw [extension_word]; simpa only [sub_add_cancel] using (wordAction_degree C F n x hz k)
 intro x y g h
 rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ g h

variable (l : L.Unital A.units)

omit l in
protected lemma extension_induction (_l : L.Unital A.units) (p : ∀ x : A.Obj,
      (extendedModule K L).C x → Prop) (_zero : ∀ x, p x 0) (_add : ∀ x u v, p x u→ p x v →
      p x (u+v))
    (_scale : ∀ x a (k : ℂ), p x a → p x (k • a))
    (_base : ∀ x y, p x ((inclusion K L).hom x y))
    (_play : ∀ x y a u, p x u→ p y (((extendedModule K L).act x y).e a u))
    (_mark : ∀ i u, p (K i) u → p (K i) (contract K L i u))
    (x : A.Obj) (u : (extendedModule K L).C x) : p x u := by
 induction u using (barComplex K L x).induction with
 | _zero => apply _zero
 | _add => apply _add <;> assumption
 | _inc n y =>
   induction n generalizing x with
   | zero => exact _base x y
   | succ n ih =>
     induction y using words_induction with
     | _zero => rw [map_zero]; apply _zero
     | _add => rw [map_add]; apply _add <;> assumption
     | _pepper i z y =>
       induction z using (A.homComplex (K i) x).cx.toGrading.induction with
       | A a b h g => rw [map_add,LinearMap.add_apply,map_add]; exact _add _ _ _ h g
       | H r z h =>
         have t :=
           _scale x _ (DoubleComplex.braid r (n+1)) (_play (K i) x z _ (_mark i _ (ih (K i) y)))
         rw [contract_word, action_of_word K L h, DrinfeldQuotient.wordAction_cons, A.id_comp,
             smul_smul, DoubleComplex.braid_sq, one_smul] at t
         exact t

private lemma parity_contract {i} (x : (extendedModule K L).C (K i)) :
   ((extendedModule K L).C (K i)).parity (contract K L i x) = - contract K L i
     (((extendedModule K L).C (K i)).parity x) := by
 induction x using ((extendedModule K L).C (K i)).cx.toGrading.induction with
 | A => simp [*,add_comm]
 | H d x h =>
    change (barComplex K L (K i)).tot.parity _ = _
    rw [Cochain.parity_G _ (contract_degree K L i h), Cochain.parity_G
        ((extendedModule K L).C (K i)) h, map_smul]
    rw [sub_eq_add_neg, sign_add, sign_neg, sign_step, mul_neg_one, neg_smul]

include l k in
lemma extension_diff (y x u) :
    (M.C y).d (extension C F y x u) = extension C F y (((extendedModule K L).C y).d x) u +
      extension C F y (((extendedModule K L).C y).parity x) (X.d u) := by
 induction y, x using ExtendAction.extension_induction l with
 | _zero => simp
 | _add y x t p q => simp only [map_add,LinearMap.add_apply, *]; abel
 | _scale x y v e => simp [e,smul_add]
 | _base x y =>
    rw [show ((extendedModule K L).C x).d _ = _ from (CochainMap.commute_d
          ((inclusion K L).hom x) y).symm,
        ← Cochain.hom_parity _ ((inclusion K L).hom x), extension_base, extension_base, extension_base]
    exact Pairing.deriv (F.pairAt x) ..
 | _play i j f x e =>
    rw [extension_action, Pairing.parity_e, Pairing.deriv, extension_action, Pairing.deriv, map_add,
        LinearMap.add_apply,
        extension_action, extension_action]
    rw [e, map_add]; abel
 | _mark i x e =>
    have a :
        ((extendedModule K L).C (K i)).d (contract K L i x) =
          (show (barComplex K L (K i)).tot.V from x) - contract K L i
          (((extendedModule K L).C _).d x) :=
       eq_sub_of_add_eq (contracting K L l i x)
    rw [extension_contract C F k, a, parity_contract, map_sub, map_neg, LinearMap.sub_apply,
        LinearMap.neg_apply,
        extension_contract C F k, extension_contract C F k, eq_sub_of_add_eq (C.homotopy i _), e, map_add]
    abel

def extendedAction (l : L.Unital A.units) (k : M.Unital A.units) :
    (extendedModule K L).TerminalAction M X where
 pairAt i := {
   e := extension C F i
   deg a b x y p q := extension_degree C F i p q
   diff a x h y := by rw [extension_diff C F k l]; rw [Cochain.parity_G _ h,map_smul]; rfl }
 natural {a b} f x y := extension_action C F a b ..

end ExtendAction

end

end OAI.CategoryTheory.DGCat.DrinfeldQuotient

/-! ## The quotient category -/

namespace OAI.CategoryTheory.DGCat.DrinfeldQuotient

noncomputable section

open BigradedDG OAI.Algebra.BigradedComplex
open ExtendAction
variable {A : DGCategory} {ι : Type} (K : ι → A.Obj)
variable {L M : LeftModule A} {X : Cochain}
attribute [local implicit_reducible] extendedModule barComplex
abbrev extendedRepresentable (x : A.Obj) := extendedModule K ((A : Semicategory).repr x)

lemma extendedRepresentable_unital (x : A.Obj) : (extendedRepresentable K x).Unital A.units :=
  unital K _ ((A : Semicategory).repr_unital A.units x)

def action {K : ι → A.Obj} (C : Contractions K M) (k : M.Unital A.units) (x : A.Obj) :
    (extendedRepresentable K x).TerminalAction M (M.C x) :=
 extendedAction C (show ((A : Semicategory).repr x).TerminalAction M
     (M.C x) from ⟨fun y => M.act x y, fun f k y => (M.assoc' f k y).symm⟩)
   ((A : Semicategory).repr_unital A.units x) k

variable {K}

lemma action_inclusion (C : Contractions K M) (k : M.Unital A.units) (x y f t) :
 ((action C k x).pairAt y).e ((inclusion K ((A : Semicategory).repr x)).hom y f) t =
   (M.act x y).e f t := extension_base ..

lemma action_contract (C : Contractions K M) (k : M.Unital A.units) (x i z t) :
 ((action C k x).pairAt (K i)).e (contract K _ i z) t =
   C.h i (((action C k x).pairAt (K i)).e z t) := extension_contract C _ k _ _ _

variable (K)

abbrev homComplex (x y : A.Obj) := (extendedRepresentable K x).C y

abbrev includeHom {x y : A.Obj} : Hom (A.homComplex x y) (homComplex K x y) :=
  (inclusion K ((A : Semicategory).repr x)).hom y

abbrev representableContractions (x : A.Obj) :=
  contractions K ((A : Semicategory).repr_unital A.units x)

def comp (x y z : A.Obj) : Pairing (homComplex K y z) (homComplex K x y) (homComplex K x z) :=
  (action (representableContractions K x) (extendedRepresentable_unital K x) y).pairAt z

abbrev compose {x y z : A.Obj} := (comp K x y z).e

lemma compose_includeHom (x y z f t) :
    compose K (x := x) (y := y) (z := z) (includeHom K f) t =
      ((extendedRepresentable K x).act y z).e f t :=
  action_inclusion ..

lemma compose_contract (x y i f t) :
   compose K (x := x) (y := y) (contract K _ i f) t = contract K _ i (compose K f t) :=
     action_contract (representableContractions K x) (extendedRepresentable_unital K x) ..

lemma compose_action (x y z w s f t) :
   compose K (x := x) (z := w) (((extendedRepresentable K y).act z w).e s f) t =
      ((extendedRepresentable K x).act z w).e s (compose K f t) := by
  exact (action ..).natural s f t

lemma action_comp (C : Contractions K M) (k : M.Unital A.units) (x y z f g t) :
   ((action C k y).pairAt z).e f (((action C k x).pairAt y).e g t) =
       ((action C k x).pairAt z).e (compose K f g) t := by
 induction z, f using ExtendAction.extension_induction ((A : Semicategory).repr_unital A.units y) with
 | _zero => simp
 | _add => simp [*]
 | _scale => simp [*]
 | _base z f =>
   rw [action_inclusion, show compose K ((inclusion ..).hom z f) g =
       _ from compose_includeHom K _ _ _ _ _, LeftModule.TerminalAction.natural]
 | _play y z a u p => rw [LeftModule.TerminalAction.natural, compose_action, LeftModule.TerminalAction.natural,p]
 | _mark i u p => rw [action_contract, compose_contract,action_contract,p]

lemma unit_comp (x y f) : compose K (x := x) (z := y) (includeHom K (A.unit y)) f = f :=
   (compose_includeHom K x y y (A.unit _) f).trans (extendedRepresentable_unital K x y f)

lemma comp_unit (x y f) : compose K (x := x) (z := y) f (includeHom K (A.unit x)) = f := by
 induction y, f using ExtendAction.extension_induction ((A : Semicategory).repr_unital A.units x) with
 | _zero => simp
 | _add => simp [*]
 | _scale => simp [*]
 | _base y f =>
    rw [show (inclusion K ((A : Semicategory).repr x)).hom y f = includeHom K f from rfl,
        compose_includeHom]
    erw [← LeftModule.Morphism.naturality, A.id_comp]
 | _play y z f u p => rw [compose_action,p]
 | _mark i u p => rw [compose_contract,p]

def quotientCategory : DGCategory where
 Obj := A.Obj
 homComplex := homComplex K
 comp := comp K
 assoc' := @fun x y z u f g h => action_comp K (representableContractions K x) (extendedRepresentable_unital K x) y z u f g h
 units := {
   u x := includeHom K (A.unit x)
   deg x := (includeHom K).preservesDegree A.unit_deg
   d x := by
     change ((homComplex K x x).cx.d ((includeHom K).map _)) = _
     rw [← (includeHom K).comm, A.unit_closed, map_zero]
   after := unit_comp K
   before := comp_unit K
 }

def quotientFunctor : DGFunctor A (quotientCategory K) where
 obj := id
 map x y := includeHom K
 map_comp := @fun x y z s f => by
   change includeHom K ((A.comp ..).e s f) = compose K (includeHom K s) (includeHom K f)
   rw [compose_includeHom]; exact (inclusion K ((A : Semicategory).repr x)).naturality y z s f
 map_unit x := rfl

abbrev contractingHomotopy (i : ι) :=
  contract K ((A : Semicategory).repr (K i)) i ((quotientCategory K).unit (K i))

lemma d_contractingHomotopy (i) :
    ((quotientCategory K).homComplex (K i) (K i)).d (contractingHomotopy K i) =
      (quotientCategory K).unit (K i) := by
 let u := (quotientCategory K).unit (K i)
 have h :=
   contracting K ((A : Semicategory).repr (K i)) ((A : Semicategory).repr_unital A.units (K i)) i u
 rw [show (barComplex K ((A : Semicategory).repr (K i)) _).tot.d u = 0 from (quotientCategory K).unit_closed _, map_zero, add_zero] at h; exact h

end

end OAI.CategoryTheory.DGCat.DrinfeldQuotient
