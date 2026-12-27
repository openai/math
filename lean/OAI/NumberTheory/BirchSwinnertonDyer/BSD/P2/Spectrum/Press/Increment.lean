module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Press.External
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Press.Setup.Local

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Press

open Gauss
open scoped Classical

universe u v
variable {Op : Type v} [Ring Op] [Algebra ℚ Op]
variable {M : Arena Op} {d Tag : Type} [Fintype d]

/-!
# Scalar linear model and increment inequality
-/

variable {S : System M Tag} {x : M.Row} {J Item : Type} [Fintype J]

theorem Fresh.union {S' : System M Tag} (h : Fresh x S) (h' : Fresh x S') :
    Fresh x (S ∪ S') := fun _ ht => (Finset.mem_union.mp ht).elim (h _) (h' _)

def run (t : Item → Tag) (F : J → M.A) (W : Board J Item) : System M Tag :=
  W.image fun i => (lc F i.1, t i.2)

variable {t : Item → Tag} {F : J → M.A} {W : Board J Item}

theorem in_run {i} (hi : i ∈ W) : (lc F i.1,t i.2) ∈ run t F W :=
  Finset.mem_image.mpr ⟨i,hi,rfl⟩

theorem fresh_lc (hf : ∀ j, M.Fresh x (F j)) (v : J → ℚ) :
    M.Fresh x (lc F v) :=
  Finset.sum_induction _ _ (fun _ _ => Arena.Fresh.add) (Arena.fresh_zero x) (fun j _ => (hf j).smul _)

theorem fresh_run (hf : ∀ j, M.Fresh x (F j)) : Fresh x (run t F W) := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
  exact fresh_lc hf _

theorem face_lc {d : M.Axis} {F' : J → M.A} {r : ℝ}
    (h : ∀ j, M.Face d (F j) (F' j) r) (v : J → ℚ) :
    M.Face d (lc F v) (lc F' v) r := by
  unfold lc
  induction (Finset.univ : Finset J) using Finset.induction with
  | empty => simpa using Arena.Face.zero
  | insert j _ hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact ((h j).smul _).add ih

theorem face_run {d : M.Axis} {F' : J → M.A} {r : ℝ}
    (h : ∀ j, M.Face d (F j) (F' j) r) :
    Face d (run t F W) (run t F' W) := by
  rintro f u hx
  obtain ⟨i,hi,e⟩ := Finset.mem_image.mp hx
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact ⟨_,_,in_run hi,face_lc h i.1⟩

theorem lc_add (F G : J → M.A) (v : J → ℚ) : lc (F+G) v = lc F v + lc G v := by
  simp [lc,smul_add,Finset.sum_add_distrib]

namespace Setup

open MvPolynomial

variable (C : Setup Op d Tag)

theorem can_prod {k : C.K} {I : Type} {s : Finset I} {f : I → M.A} {b : I → ℝ}
    (h : ∀ i ∈ s, C.Can S k (f i) (b i)) :
    C.Can S k (∏ i ∈ s, f i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction with
  | empty => simpa using Can.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun i hi => h i (by simp [hi]))

variable (t W)

abbrev model := Model.game W (C.leg ∘ t) (C.bonus ∘ t) C.T C.a

abbrev Count (k : C.K) := Model.Count W (C.leg ∘ t) k

variable {C t W} {k : C.K}

abbrev reward (m : C.Count t W k) := Model.bonus (C.bonus ∘ t) m

abbrev Pair (C : Setup Op d Tag) (S : System M Tag)
    (t : Item → Tag) (W : Board J Item) (k : C.K) :=
  C.Word S k × C.Count t W k

def merge (F : J → M.A) (p : C.Pair S t W k) : C.Word (S ∪ run t F W) k where
  val := aeval F (Model.expr p.2) * p.1.val
  bonus := reward p.2 + p.1.bonus
  can := by
    refine Can.mul ?_ (p.1.can.mono (fun _ _ h _ => Finset.mem_union_left _ h))
    rw [Model.expr,map_prod]
    refine C.can_prod fun i _ => ?_
    simp only [map_pow,lc,map_sum,map_smul,aeval_X]
    exact (Can.atom (Finset.mem_union_right _ (in_run i.val.property)) i.property).pow _

theorem merge_surj : Function.Surjective
    (merge F : C.Pair S t W k → C.Word (S ∪ run t F W) k) := by
  rintro ⟨f,b,h⟩
  suffices ∃ p : C.Pair S t W k, (merge F p).val = f ∧ (merge F p).bonus = b from by
    obtain ⟨p,rfl,rfl⟩ := this; exact ⟨p,rfl⟩
  have old (w : C.Word S k) :
      ∃ p : C.Pair S t W k, (merge F p).val = w.val ∧ (merge F p).bonus = w.bonus :=
    ⟨(w,0), by simp [merge,reward,Model.expr,Model.bonus]⟩
  induction h with
  | one => exact old ⟨_,_,.one⟩
  | atom m e =>
    rcases Finset.mem_union.mp m with h|h
    · exact old ⟨_,_,.atom h e⟩
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    refine ⟨(⟨_,_,.one⟩,Pi.single ⟨⟨i,hi⟩,e⟩ 1), ?_⟩
    simp [merge,reward,Model.expr,Model.bonus,Pi.single_apply,pow_ite,lc]
  | mul _ _ ih jh =>
    obtain ⟨⟨w,m⟩,rfl,rfl⟩ := ih
    obtain ⟨⟨v,n⟩,rfl,rfl⟩ := jh
    refine ⟨(⟨_,_,w.can.mul v.can⟩,m+n),?_⟩
    simp only [merge,reward,Model.expr,Model.bonus,Pi.add_apply,Nat.cast_add,
      pow_add,Finset.prod_mul_distrib,map_mul,mul_add,Finset.sum_add_distrib]
    constructor <;> ac_rfl

abbrev product (C : Setup Op d Tag) (S : System M Tag) (t : Item → Tag) (W : Board J Item) :=
  (C.game S).prod (C.model t W)

section
variable (p : ∀ k, C.Pair S t W k)

abbrev left : C.Words S := fun k => (p k).1

def poly : MvPolynomial J ℚ := ∏ k, Model.expr (p k).2

theorem merged (F : J → M.A) :
    Words.val (fun k => merge F (p k)) = aeval F (poly p) * (left p).val := by
  simp only [Words.val,merge,left,poly,Finset.prod_mul_distrib,map_prod]

theorem product_entry (u : M.Exp) (m : J →₀ ℕ) :
    (C.product S t W).entry ((C.product S t W).plug (u,m) p) =
      (poly p).coeff m • M.coeff u (left p).val := rfl

theorem product_score (F : J → M.A) (u : M.Exp) (m : J →₀ ℕ) :
    (C.product S t W).score ((C.product S t W).plug (u,m) p) =
      (Words.bonus (fun k => merge F (p k)) - C.a * (u.degree + m.degree : ℝ)) / C.T := by
  change ((left p).bonus - C.a * u.degree) / C.T +
    ((∑ k, reward (p k).2) - C.a * m.degree) / C.T = _
  simp only [left,Words.bonus,merge,Finset.sum_add_distrib]
  ring

end

variable {z : ℝ} {y : J → M.Row}

theorem cap_replace (hF : ∀ j, M.aug (F j) = 0)
    (h : (C.product S t W).Cap C.E z) :
    C.Cap (S ∪ run t F W) z := by
  choose f hf using fun k (w : C.Word (S ∪ run t F W) k) => merge_surj w
  refine Game.cap_rows h C.origin f fun i => ?_
  obtain ⟨n,u,m,r,deg,e⟩ := M.substitute F hF i
  refine ⟨slot (Fin n), fun j => (u j,m j), r, ?_⟩
  intro w p
  have eq : (fun k => merge F (p k)) = w := funext fun k => hf _ _
  change M.coeff i (Words.val w) = _ ∧ _
  constructor
  · rw [←eq, merged]; exact e _ _
  · intro j
    rw [play_score,product_score p F,eq,score]
    have := C.T_pos
    have := C.a_pos
    gcongr
    exact_mod_cast deg j

theorem cap_product (hy : Function.Injective y) (hx : ∀ j, Fresh (y j) S)
    (h : C.Cap (S ∪ run t (M.X ∘ y) W) z) :
    (C.product S t W).Cap C.E z := by
  refine Game.cap_row h C.origin (fun _ => merge (M.X ∘ y)) ?_
  rintro ⟨u : M.Exp, m : J →₀ ℕ⟩
  by_cases hu : ∀ j, u (y j) = 0
  · right
    refine ⟨m.mapDomain y + u,fun p => ?_⟩
    simp only [product_entry,play_entry,merged,play_score]
    rw [M.substitute_fresh y hy _ _ hu _ (fun j => (left p).fresh (hx j)),
      product_score p (M.X ∘ y),score,map_add,Finsupp.degree_mapDomain,Nat.cast_add,add_comm (m.degree:ℝ)]
    exact ⟨rfl,le_rfl⟩
  left; intro p
  rw [product_entry,not_ne_iff.mp (fun h => hu (fun j => (left p).fresh (hx j) h)),smul_zero]

/-- Exact rate from scalar model. -/
def Quote (C : Setup Op d Tag) (t : Item → Tag) (W : Board J Item) (r : ℝ) : Prop :=
  ∀ z, (C.model t W).ScalarCap C.E.p C.pos z ↔ r ≤ z

variable {r : ℝ}

theorem Quote.upper (h : C.Quote t W r) (hF : ∀ j, M.aug (F j) = 0) (hs : C.Cap S z) :
    C.Cap (S ∪ run t F W) (z+r) :=
  cap_replace hF (Game.cap_prod _ (Model.score_stat W _ _ _ _) hs ((h r).mpr le_rfl))

theorem Quote.lower (h : C.Quote t W r) (hy : Function.Injective y)
    (hx : ∀ j, Fresh (y j) S) (hs : C.Cap (S ∪ run t (M.X ∘ y) W) z) :
    C.Cap S (z-r) :=
  Game.cap_of_prod (cap_product hy hx hs) (fun z => (h z).mp)

theorem Quote.step (h : C.Quote t W r) (hy : Function.Injective y)
    (hx : ∀ j, Fresh (y j) S) :
    C.Cap S z ↔ C.Cap (S ∪ run t (M.X ∘ y) W) (z+r) :=
  ⟨h.upper (fun _ => M.aug_X _),fun hs => by simpa using h.lower hy hx hs⟩

end Setup
theorem fresh_family (S : System M Tag) (F : J → M.A) :
    ∃ y : J → M.Row, Function.Injective y ∧ (∀ j, Fresh (y j) S) ∧
        ∀ j i, M.Fresh (y j) (F i) := by
  let A := (S.image Prod.fst ∪ Finset.univ.image F).biUnion M.vars
  let e := Fintype.equivFin J
  let g := A.finite_toSet.infinite_compl.natEmbedding _
  let y j := (g (e j).val).val
  have h (j) : y j ∉ A := (g _).property
  simp only [A,Finset.mem_biUnion,not_exists,not_and,←M.fresh_iff] at h
  exact ⟨y,fun _ _ he => e.injective (Fin.ext (g.injective (Subtype.ext he))),
    fun j t ht => h j _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht)),
    fun j i => h j _ (by simp)⟩

namespace Setup

variable {C : Setup Op d Tag} {z r r' : ℝ}

/-- Pressure increment for linear taps via scalar translation. -/
theorem cap_increment {W'} (h : C.Cap S z)
    (hw : C.Quote t W r) (hw' : C.Quote t W' r') (hsub : W ⊆ W')
    (hF : ∀ j, M.aug (F j) = 0)
    (hs : ∀ i ∈ W, C.Span S (C.leg (t i.2)) (lc F i.1) (C.bonus (t i.2))) :
    C.Cap (S ∪ run t F W') (z + (r' - r)) := by
  obtain ⟨y,hy,hx,hf⟩ := fresh_family S F
  let X := M.X ∘ y
  rw [←add_sub_assoc]
  apply hw.lower hy (fun j => (hx j).union (fresh_run (hf j)))
  -- Degenerate translated taps to their fresh-X-degree-zero part.
  let d := M.axis y (-1)
  have hX j : M.Face d (X j) (X j) (-1) := M.face_X y _ hy j
  have hXF j : M.Face d (F j) ((X+F) j) 0 := by
    simpa using ((hX j).hide (show (-1:ℝ) < 0 by norm_num)).add
      (M.face_fixed y _ (fun i => hf i j))
  apply cap_face (((face_fixed hx _).union (face_run hXF)).union (face_run hX))
  -- restore old board on X
  refine cap_union (hw'.upper (by simp [X,hF]) h) ?_
  intro f u hm
  obtain ⟨i,hi,e⟩ := Finset.mem_image.mp hm
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rw [show lc X i.1 = lc (X+F) i.1 - lc F i.1 from by simp [lc_add]]
  exact (tap (Finset.mem_union_right _ (in_run (hsub hi)))).sub
    ((hs i hi).extend Finset.subset_union_left)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Press.Setup
