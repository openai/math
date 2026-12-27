module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.Seen

/-!
# Lines

A line (data on an effective object) has realization a Tate
line with a specified generator in specified degree.

In particular, here we prove the padding sign rule for edges.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable

open CategoryTheory CategoryTheory.Category MonoidalCategory
open Function

variable {X Y Z S T : Obj} {i j a b : ℤ}

/-- Betti line of degree i, Tate(-a). -/
structure Line (S : Obj) (i a : ℤ) where
  thread : Coat a ⇒ᶜ H S
  bij : Bijective thread
  degree : S.BQ.Deg i (thread (1 : ℚ))

namespace Line

variable (L : Line S i a) (K : Line T j b)

include L
def gen : S.BQ := L.thread (1 : ℚ)

lemma thread_apply (r : ℚ) : L.thread r = r • L.gen :=
  calc _ = L.thread (r • (1 : ℚ)) := congrArg _ (mul_one r).symm
       _ = _ := map_smul L.thread r _

lemma span (x : S.BQ) : ∃ r : ℚ, r • L.gen = x := by
  obtain ⟨r,rfl⟩ := L.bij.2 x
  exact ⟨r,(L.thread_apply r).symm⟩

lemma single : S.BQ.Single i := by
  intro x
  obtain ⟨r,rfl⟩ := L.span x
  exact L.degree.smul r

lemma ext (h : i = j) {f g : S ⟶ T} (e : see f K.gen = see g K.gen) : f = g := by
  refine single_ext L.single (h.symm ▸ K.single) (CM.ext fun x => ?_)
  obtain ⟨r,rfl⟩ := K.span x
  rw [map_smul,map_smul,e]


lemma see_bij_of_gen (f : S ⟶ T) (e : see f K.gen = L.gen) : Bijective (see f) := by
  let s : ℚ → S.BQ := L.thread
  let t : ℚ → T.BQ := K.thread
  have : (see f) ∘ t = s := by
    funext r
    simp [s,t,L.thread_apply,K.thread_apply,e]
  exact (Bijective.of_comp_iff _ K.bij).mp (by rw [this]; exact L.bij)

/-- If isomorphic, we can match generators. -/
lemma match_gen (h : Nonempty (S ≅ T)) : ∃ f : S ≅ T, see f.hom K.gen = L.gen := by
  obtain ⟨e⟩ := h
  obtain ⟨r,h⟩ := K.span (see e.inv L.gen)
  have t : see (r • e.hom) K.gen = L.gen := by
    rw [map_rat_smul, CM.smul_apply, ← map_smul,h,see_hom_inv]
  have := see_iso (L.see_bij_of_gen K _ t)
  exact ⟨asIso _, t⟩

/-! ## Padding -/

/-- Insertion on the left. -/
def insert (X : Obj) : H X ⇒ᶜ (H (S ⊗ X)).twist a :=
  (cross S X).twist a ⊚ L.thread.insertL _

lemma insert_bij (X) : Bijective (L.insert X) :=
  (cross_bij S X).comp (CM.insertL_bij L.bij _)

lemma insert_apply (X x) : L.insert X x = pair S X L.gen x := by
  erw [insert, CM.comp_apply, CM.insertL_apply, CM.twist_apply]

lemma insert_degree (X : Obj) : X.BQ.OfDeg (S ⊗ X).BQ i (L.insert X) := by
  intro j x hx
  rw [insert_apply,add_comm]
  exact pair_grade L.degree hx

lemma insert_natural (f : X ⟶ Y) (y) :
    see (S ◁ f) (L.insert Y y) = L.insert X (see f y) := by
  rw [insert_apply,insert_apply,see_pairL]

lemma ghost_left_iff (f : X ⟶ Y) : see (S ◁ f) = 0 ↔ see f = 0 := by
  constructor
  · intro h
    ext y
    apply (L.insert_bij X).1
    rw [← insert_natural,h,CM.zero_apply,CM.zero_apply,map_zero]
  · intro h
    ext y
    obtain ⟨y,rfl⟩ := (L.insert_bij Y).2 y
    rw [insert_natural,h,CM.zero_apply,map_zero,CM.zero_apply]

open BraidedCategory SymmetricCategory

/-- Padding by a degree-i line on the left tensors the edge with a sign. -/
lemma edge_insert {f : X ⟶ Y} (h : see f = 0) :
    Tr (edge f) (tw i (edge (S ◁ f))) (L.insert Y) (L.insert X) := by
  -- Tensor on the right.
  have r : see (f ▷ S) = 0 := by rw [see_right,h,CM.zero_right]
  have l := (L.ghost_left_iff f).mpr h
  let k (X : Obj) : (H X).tensor (H S) ⇒ᶜ H (S ⊗ X) :=
    see (β_ S X).hom ⊚ cross X S
  have kl : CM.Sq (Cord.Ext.tensorRight (H S) (edge f))
      (edge (S ◁ f)) (k Y) (k X) :=
    CM.Sq.trans (edge_right_tensor h S)
      (edge_square r l (braiding_naturality_right _ _).symm)


  have rightward : Tr (edge f) (edge (S ◁ f))
      (L.insert Y ⊚ parity Y i) (L.insert X ⊚ parity X i) := by
    have e (X : Obj) x :
        k X (L.thread.insertR (H X) x) = L.insert X (parity X i x) := by
      unfold k
      erw [CM.insertR_apply,CM.comp_apply,cross_pair,see_braid L.degree,insert_apply,gen]
    exact (Tr.insertR _ L.thread).trans ((Tr.plain ..).mpr kl) (zero_add _) (e Y) (e X)
  -- Correct the parity.
  have p : CM.Sq (edge f) (tw i (edge f)) (parity Y i) (parity X i) := by
    rw [CM.Sq,map_tw,edge_parity h]
  exact ((Tr.plain ..).mpr p).trans (rightward.sign i) (add_zero _)
    (by simp [parity_twice]) (by simp [parity_twice])

lemma left_injective : Injective (fun f : X ⟶ Y => S ◁ f) := by
  let t := AddMonoidHom.mk' (fun f : X ⟶ Y => S ◁ f) (by intros; simp)
  refine (injective_iff_map_eq_zero t).mpr ?_
  intro f hf
  change S ◁ f = 0 at hf
  have h := (L.ghost_left_iff f).mp (by simp [hf])
  have e := L.edge_insert h
  rw [hf,edge_zero,tw_zero] at e
  exact detect h (e.left_eq (Tr.zero ..) (L.insert_bij X))

open CM

/-! ## Tensor -/

def tensor : Line (S ⊗ T) (i+j) (a+b) where
  thread := cool _ ⊚ (L.insert T).rise (-a) 0 (by omega) ⊚ (K.thread.twist (-a)) ⊚
    double _ (-b) (-a) (-(a+b)) (by omega)
  bij := (L.insert_bij T).comp K.bij
  degree := by
    change (S ⊗ T).BQ.Deg (i+j) (L.insert T K.gen)
    rw [insert_apply]
    exact pair_grade L.degree K.degree

lemma gen_tensor : (L.tensor K).gen = pair S T L.gen K.gen :=
  L.insert_apply T K.gen

def adjust (h : i = j) (k : a = b) : Line S j b := by
  clear K
  subst j b
  exact L

lemma gen_adjust (h : i = j) (k : a = b) : (L.adjust h k).gen = L.gen := by
  subst j b; rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Stable.Line
