module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Cert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Spelling
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Affine equations and a localization

In particular we can spell out changes of coordinates
by polynomials in these coordinates and one more, the
inverse of an element.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data
open MvPolynomial
variable {n m N : ℕ} {R S A : Type} [CommRing R] [CommRing S] [CommRing A]

/-! ## Coefficients -/

abbrev Base (N : ℕ) := Localization.Away (N:ℤ)

def slot (N : ℕ) : Base N := IsLocalization.Away.invSelf (N:ℤ)

lemma slot_mul (N) : slot N * N = 1 := by
  rw [mul_comm]
  simpa [slot] using (IsLocalization.Away.mul_invSelf (N:ℤ) (S := Base N))

lemma sent {z : R} (h : z*N=1) (f : R →+* S) : f z * N = 1 := by
  simpa using congrArg f h

lemma slot_sent (f : Base N →+* S) : f (slot N) * N = 1 := sent (slot_mul N) _

lemma exists_base_hom {z : R} (h : z*N=1) :
    ∃ f : Base N →+* R, f (slot N) = z := by
  rw [mul_comm] at h
  have : IsUnit (algebraMap ℤ R N) := by simpa using IsUnit.of_mul_eq_one z h
  exact ⟨IsLocalization.Away.lift _ this,left_inv_eq_right_inv (slot_sent _) h⟩

lemma ink_slot_surjective : Function.Surjective (ink (slot N)) := by
  intro y
  obtain ⟨k,a,h⟩ := IsLocalization.Away.surj (N:ℤ) y
  simp only [map_natCast,eq_intCast] at h
  refine ⟨(a,k),?_⟩
  dsimp only [ink]
  rw [← h, mul_assoc, ← mul_pow, mul_comm _ (slot N), slot_mul, one_pow, mul_one]

lemma map_ink (f : R →+* S) (z a) : f (ink z a) = ink (f z) a := by
  simp [ink]

lemma map_mark (f : R →+* S) (z s) (x : Vec n R) :
    f (mark z s x) = mark (f z) s (f ∘ x) := by
  simp [mark,evalTerms,map_list_sum,map_list_prod,map_ink,Function.comp_def]

lemma var_surjective : Function.Surjective (var n) := fun i => ⟨_,var_val i⟩

abbrev Clay (n : ℕ) (R : Type) [CommRing R] := MvPolynomial (Fin (n+1)) R

def printPoly (n : ℕ) (z : R) (s : Script) : Clay n R :=
  spell (ink z) (var n) s

lemma print_surjective {z : R} (hz : Function.Surjective (ink z)) :
    Function.Surjective (printPoly n z) :=
  fun p => let ⟨s,e,_⟩ := exists_spell hz var_surjective p; ⟨s,e⟩

variable [Algebra R S] [Algebra R A]

lemma aeval_print (z s) (x : Vec n S) :
    aeval x (printPoly n z s) = mark (algebraMap R S z) s x := by
  change eval₂Hom _ _ (spell _ _ s) = _
  rw [eval_spell]
  simp only [map_ink]; rfl

lemma alg_marks (f : S →ₐ[R] A) (z : R) (s) (x : Vec n S) :
    f ∘ marks (m := m) (algebraMap R S z) s x =
    marks (algebraMap R A z) s (f ∘ x) := by
  ext i
  simp only [Function.comp_apply,marks]
  rw [← f.commutes]
  exact map_mark f.toRingHom _ _ _

/-! ## Affine equations -/

structure Cut (n : ℕ) (R : Type) [CommRing R] where
  eqs : Set (Clay n R)

namespace Cut

variable (c : Cut n R)

def ideal : Ideal (Clay n R) := Ideal.span c.eqs

abbrev Ring := Clay n R ⧸ c.ideal

def mkAlg : Clay n R →ₐ[R] c.Ring := Ideal.Quotient.mkₐ R c.ideal

def tuple : Vec n c.Ring := c.mkAlg ∘ X

def Knot (x : Vec n S) : Prop := ∀ p ∈ c.eqs, aeval x p = 0

lemma aeval_tuple : aeval c.tuple = c.mkAlg := (aeval_unique _).symm

lemma knot_tuple : c.Knot c.tuple := by
  intro p hp
  rw [aeval_tuple]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)

lemma aeval_map_tuple (f : c.Ring →ₐ[R] S) (p) :
    aeval (f ∘ c.tuple) p = f (c.mkAlg p) := by
  rw [Function.comp_def, ← comp_aeval, aeval_tuple]; rfl

lemma knot_map_tuple (f : c.Ring →ₐ[R] S) : c.Knot (f ∘ c.tuple) := by
  intro p hp
  rw [aeval_map_tuple,← c.aeval_tuple,c.knot_tuple p hp,map_zero]

lemma exists_lift {x : Vec n S} (h : c.Knot x) :
    ∃ f : c.Ring →ₐ[R] S, f ∘ c.tuple = x := by
  have hu : c.ideal ≤ RingHom.ker (aeval x) := Ideal.span_le.mpr (fun p hp => h p hp)
  refine ⟨Ideal.Quotient.liftₐ _ (aeval x) hu,funext fun i => ?_⟩
  exact aeval_X ..

lemma ext {f g : c.Ring →ₐ[R] S} (h : f ∘ c.tuple = g ∘ c.tuple) : f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => congrFun h i)

/-! ## Extra coordinate -/

variable (u : Clay n R)

abbrev Away := Localization.Away (c.mkAlg u)

def liftAlg : c.Ring →ₐ[R] c.Away u := IsScalarTower.toAlgHom ..

def KnotPlus (x : Vec (n+1) S) : Prop :=
  c.Knot (rowTail x) ∧ aeval (rowTail x) u * x 0 = 1

def seed : Vec (n+1) (c.Away u) :=
  Fin.cons (IsLocalization.Away.invSelf (c.mkAlg u)) (c.liftAlg u ∘ c.tuple)

lemma tail_seed : rowTail (c.seed u) = c.liftAlg u ∘ c.tuple := by
  ext; simp [rowTail,seed]

lemma knot_seed : c.KnotPlus u (c.seed u) := by
  rw [KnotPlus,tail_seed]
  refine ⟨c.knot_map_tuple _,?_⟩
  rw [aeval_map_tuple,seed,Fin.cons_zero]
  exact IsLocalization.Away.mul_invSelf _

lemma knot_map_seed (f : c.Away u →ₐ[R] S) : c.KnotPlus u (f ∘ c.seed u) := by
  obtain ⟨h,hx⟩ := c.knot_seed u
  change c.Knot (fun i => f (rowTail (c.seed u) i)) ∧
    aeval (fun i => f (rowTail (c.seed u) i)) u * f (c.seed u 0) = 1
  constructor
  · intro p hp
    rw [← comp_aeval,AlgHom.comp_apply,h p hp,map_zero]
  · rw [← comp_aeval,AlgHom.comp_apply,← map_mul,hx,map_one]

lemma exists_map {x : Vec (n+1) S} (h : c.KnotPlus u x) :
    ∃ f : c.Away u →ₐ[R] S, f ∘ c.seed u = x := by
  obtain ⟨g,hg⟩ := c.exists_lift h.1
  have k := h.2
  rw [← hg,aeval_map_tuple] at k
  let f : c.Away u →ₐ[R] S := IsLocalization.Away.liftAlgHom _ (IsUnit.of_mul_eq_one _ k)
  have he (y) : f (c.liftAlg u y) = g y := by
    simp [f,liftAlg]
  have htail : rowTail (f ∘ c.seed u) = rowTail x := by
    change f ∘ rowTail (c.seed u) = _
    rw [tail_seed,← hg]
    exact funext fun _ => he _
  refine ⟨f,funext <| Fin.cases ?_ (congrFun htail)⟩
  have h0 := (c.knot_map_seed u f).2
  rw [htail,mul_comm] at h0
  exact left_inv_eq_right_inv h0 h.2

/-- All elements are polynomials in the augmented coordinates. -/
lemma seed_generates (a : c.Away u) : ∃ p : Clay (n+1) R, aeval (c.seed u) p = a := by
  obtain ⟨k,b,h⟩ := IsLocalization.Away.surj (c.mkAlg u) a
  obtain ⟨p,rfl⟩ : ∃ p, c.mkAlg p = b := Ideal.Quotient.mk_surjective b
  refine ⟨rename Fin.succ p * X 0 ^ k,?_⟩
  rw [map_mul,map_pow,aeval_X,aeval_rename]
  change aeval (rowTail (c.seed u)) p * _ = _
  rw [tail_seed,aeval_map_tuple]
  change algebraMap _ _ _ * _ = _
  rw [← h,mul_assoc,← mul_pow,seed,Fin.cons_zero,IsLocalization.Away.mul_invSelf,one_pow,mul_one]

lemma seed_ext {f g : c.Away u →ₐ[R] S} (h : f ∘ c.seed u = g ∘ c.seed u) : f = g := by
  apply AlgHom.ext
  intro a
  obtain ⟨p,rfl⟩ := c.seed_generates u a
  simp only [Function.comp_def] at h
  rw [← AlgHom.comp_apply,comp_aeval,h,← comp_aeval]; rfl

/-! ## Changes of coordinates -/

variable (d : Cut m R) (v : Clay m R)

def Visits (z : R) (s t : List Script) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra R A] (x : Vec (n+1) A),
    let y := marks (algebraMap R A z) s x
    c.KnotPlus u x → d.KnotPlus v y ∧ marks (algebraMap R A z) t y = x

variable {c d u v} {z : R} {s t : List Script}

lemma equiv_of_visits (h : c.Visits u d v z s t) (k : d.Visits v c u z t s) :
    Nonempty (c.Away u ≃ₐ[R] d.Away v) := by
  obtain ⟨hs,he⟩ := h _ _ (c.knot_seed u)
  obtain ⟨kt,ke⟩ := k _ _ (d.knot_seed v)
  obtain ⟨f,hf⟩ := c.exists_map u kt
  obtain ⟨g,hg⟩ := d.exists_map v hs
  refine ⟨.ofAlgHom f g (d.seed_ext v ?_) (c.seed_ext u ?_)⟩
  · change f ∘ (g ∘ d.seed v) = d.seed v
    rw [hg,alg_marks,hf,ke]
  · change g ∘ (f ∘ c.seed u) = c.seed u
    rw [hf,alg_marks,hg,he]

private lemma scripts_exist (hz : Function.Surjective (ink z)) (y : Vec m (c.Away u)) :
    ∃ s, marks (algebraMap _ _ z) s (c.seed u) = y := by
  choose p hp using fun i => c.seed_generates u (y i)
  choose s hs using fun i => print_surjective hz (p i)
  refine ⟨List.ofFn s, funext fun i => ?_⟩
  rw [marks, fetch, ← aeval_print, hs, hp]

private lemma visits_of_scripts (e : c.Away u ≃ₐ[R] d.Away v)
    (hs : marks (algebraMap _ _ z) s (c.seed u) = e.symm ∘ d.seed v)
    (ht : marks (algebraMap _ _ z) t (d.seed v) = e ∘ c.seed u) :
    c.Visits u d v z s t := by
  intro A _ _ x
  dsimp only
  intro hx
  obtain ⟨f,rfl⟩ := c.exists_map u hx
  rw [← alg_marks,hs]
  let g := f.comp e.symm.toAlgHom
  refine ⟨d.knot_map_seed v g, ?_⟩
  change marks _ t (g ∘ d.seed v) = _
  rw [← alg_marks,ht]
  ext
  simp [g]

lemma exists_visits (hz : Function.Surjective (ink z)) (e : c.Away u ≃ₐ[R] d.Away v) :
    ∃ s t, c.Visits u d v z s t ∧ d.Visits v c u z t s := by
  obtain ⟨s,hs⟩ := scripts_exist hz (e.symm ∘ d.seed v)
  obtain ⟨t,ht⟩ := scripts_exist hz (e ∘ c.seed u)
  exact ⟨s,t,visits_of_scripts e hs ht,visits_of_scripts e.symm ht hs⟩

end Cut

/-! ## Applying to each page -/

def rootPoly (n) (z : R) (r : Root) := printPoly n z (headTerms n r)

lemma aeval_root (z r) (x : Vec n S) :
    aeval x (rootPoly n z r) = root (algebraMap R S z) r x :=
  aeval_print ..

def sheet (n) (z : R) (s : Surface) : Cut n R := ⟨{rootPoly n z s.1}⟩

abbrev SheetRing (n) (z : R) (s : Surface) := (sheet n z s).Away (printPoly n z s.2)

lemma surface_iff (z s) (x : Vec (n+1) S) :
    OnSurface (algebraMap R S z) s x ↔
    (sheet n z s).KnotPlus (printPoly n z s.2) x := by
  simp [OnSurface,Cut.KnotPlus,Cut.Knot,sheet,aeval_root,aeval_print]

variable (M : Data)

def face (R : Type) [CommRing R] (i : M.Ix) : Cut M.n R :=
  ⟨insert (X i - 1) ((fun e => map (algebraMap ℤ R) (M.polyEq e)) '' {e | e ∈ M.eqns})⟩

def key (i : M.Ix) (z : R) (h : Script) : (M.face R i).Ring :=
  (M.face R i).mkAlg (printPoly M.n z h)

lemma key_surjective (i : M.Ix) : Function.Surjective (M.key i (slot N)) :=
  Ideal.Quotient.mk_surjective.comp (print_surjective ink_slot_surjective)

abbrev FaceRing (i : M.Ix) (z : R) (h : Script) :=
  Localization.Away (M.key i z h)

lemma knot_face (i : M.Ix) (x : M.Tuple S) :
    (M.face R i).Knot x ↔ M.Patch i x := by
  have h (e) : aeval x (M.polyEq e) = M.eval e x := M.eval_polyEq ..
  simp only [Cut.Knot,face,Set.forall_mem_insert,Set.forall_mem_image,_root_.Set.mem_ofPred_eq,
    aeval_map_algebraMap,h,map_sub,aeval_X,map_one,sub_eq_zero,Patch,Lies]

lemma key_eval (i : M.Ix) (z h) (f : (M.face R i).Ring →ₐ[R] S) :
    f (M.key i z h) =
      mark (algebraMap R S z) h (f ∘ (M.face R i).tuple) := by
  rw [key,← Cut.aeval_map_tuple,aeval_print]

lemma onPatch_iff (i : M.Ix) (h) (z : R) (x : Vec (M.n+1) S) :
    M.OnPatch (algebraMap R S z) i h x ↔
      (M.face R i).KnotPlus (printPoly M.n z h) x := by
  rw [OnPatch,Cut.KnotPlus,knot_face,aeval_print]

lemma rings_equivalent {i p} (hp : M.SoundPage N i p) {z : R} (hz : z*N=1) :
    Nonempty (M.FaceRing i z p.1 ≃ₐ[R] SheetRing M.g z (pageSurface p)) := by
  apply Cut.equiv_of_visits (c := M.face R i) (u := printPoly M.n z p.1)
    (z := z) (s := p.2.2.1) (t := p.2.2.2)
  · intro A _ _ x
    dsimp only
    rw [← onPatch_iff, ← surface_iff]
    exact ((hp A _ (sent hz _)).1 x 0).1
  · intro A _ _ y
    dsimp only
    rw [← surface_iff, ← onPatch_iff]
    exact ((hp A _ (sent hz _)).1 0 y).2

/-- Having found the standard presentation, we get the rest of this
page of the certificate. -/
lemma exists_page {i h s}
    (e : M.FaceRing i (slot N) h ≃ₐ[Base N] SheetRing M.g (slot N) s)
    (hs : ∀ (A : Type) [CommRing A] [Algebra (Base N) A] x y,
      Simple (n := M.g) (algebraMap _ A (slot N)) s x y) :
    ∃ p, M.SoundPage N i p ∧ p.1 = h := by
  obtain ⟨a,b,ha,hb⟩ := Cut.exists_visits (c := M.face _ i) (u := printPoly _ _ h)
    ink_slot_surjective e
  refine ⟨(h,s,a,b),?_,rfl⟩
  intro A _ z hz
  obtain ⟨f,rfl⟩ := exists_base_hom hz
  let := f.toAlgebra
  change (∀ x y, M.Travel (algebraMap _ A (slot N)) _ _ x y) ∧ _
  refine ⟨fun x y => ?_,hs A⟩
  simp only [Travel,onPatch_iff,surface_iff]
  exact ⟨ha A x,hb A y⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data
