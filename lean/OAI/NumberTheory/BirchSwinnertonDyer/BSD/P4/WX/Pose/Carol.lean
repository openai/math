module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haven
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd.Dual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Returns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parse

/-!
# Single-place slot arithmetic

Individual finite markers only: scaled inversion of cutoff change
(in Letter * Right), hence equivalence after inverting the prime for
words differing only in cutoff lots. At the infinite place each
letter equivalent to a scalar block (`page_arch`). All this is done
by actual isomorphisms (or arrows admitting scaled inverses) on
the *single pin* quotient of the PMat presentation, prior to any
additional spoke constraints.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose

open _root_.CategoryTheory CategoryTheory SharedCat P2
variable {C : Context} {W : WX C}
variable (p : W.Pose) (v : W.Plc) (t : W.Depth)
variable {x y z : Wrd Unit}

abbrev beam (x : Wrd Unit) := p.face fun _ => x

abbrev page (x : Wrd Unit) :=
  QSlot (W.station.X (p.beam x)) [W.pin p.root v t]

abbrev beamMap (x y : Wrd Unit) (f : Matrix y.ι x.ι ℤ) :=
  W.station.ofMatrix (p.beam x) (p.beam y) (fun _ => f)

abbrev pageMap (x y : Wrd Unit) (f : Matrix y.ι x.ι ℤ) :
    p.page v t x ⟶ p.page v t y :=
  QSlot.map _ (p.beamMap x y f)

-- We're proving individual arithmetic, so can assume a singleton window
variable [Subsingleton W.α]

lemma beam_works {f} (hf : Wrd.Unary x y f) :
    W.station.WorksCoeff (p.beam x) (p.beam y) (fun _ => f) :=
  (hf.ctrl _).works (Log.Budget.light_finite _) _

lemma beam_valid (x) : W.station.Valid (p.beam x) :=
  (p.beam_works (.one x)).src

lemma beam_one (x) : p.beamMap x x 1 = 𝟙 _ :=
  Station.WorksCoeff.ofMatrix_one (p.beam_valid x)

lemma beam_mul {f g} (hf : Wrd.Unary x y f) (hg : Wrd.Unary y z g) :
    p.beamMap x z (g*f) = p.beamMap x y f ≫ p.beamMap y z g :=
  (p.beam_works hg).ofMatrix_mul (p.beam_works hf)

lemma page_one (x) : p.pageMap v t x x 1 = 𝟙 _ := by rw [pageMap,p.beam_one,QSlot.map_id]

lemma page_mul {f g} (hf : Wrd.Unary x y f) (hg : Wrd.Unary y z g) :
    p.pageMap v t x z (g*f) = p.pageMap v t x y f ≫ p.pageMap v t y z g := by
  rw [pageMap,p.beam_mul hf hg,QSlot.map_comp]

lemma page_weave (w : WW.Weave x y) :
    IsIso (p.pageMap v t x y w.mat) :=
  ⟨_,((p.page_mul v t (.weave w) (.weave w.symm)).symm.trans
      (by rw [w.symm_mul_mat,p.page_one])),
     ((p.page_mul v t (.weave w.symm) (.weave w)).symm.trans
      (by rw [w.mat_mul_symm,p.page_one]))⟩

private lemma poly [Nonempty W.α] (f : W.α → ℝ) : Bound.Poly W.b.u f :=
  (Bound.Poly.const _ (f Classical.ofNonempty)).congr fun _ => congrArg f (Subsingleton.elim ..)

variable {a : Letter} {c d : ℝ}
open Wrd

abbrev south (W : WX C) (q : Nat.Primes) : W.Plc := .const _ (.finite (ratPlace q))

omit [Subsingleton W.α] in
lemma fin_pin (q : Nat.Primes) :
    W.dial.cut ((PinPrime.const _ q).cut p.root (W.span t)) =
      W.pin p.root (south W q) t := by
  apply Subtype.ext
  rw [W.coe_pin, W.pole_apply, Places.uniform_single]
  rfl

private lemma cutRight (h : a.Before c d) (w) :
    Unary (ins a () c * w) (ins a () d * w) 1 := by
  simpa using (Unary.cutoff h).tensor (Unary.one w)

private lemma beam_letter (a c) :
    W.station.Valid (fun _ => ins a p.root c) :=
  p.beam_valid (ins a () c)

private lemma beam_right (h : a.Before c d) (w) :
    W.station.evalX0 (fun i => (WOp.cutoff a p.root c d).right (p.beam w i)) =
      p.beamMap (ins a () c * w) (ins a () d * w) 1 :=
  ((Station.Ports.cutoff a p.root (fun _ => c) (fun _ => d)
    (fun _ => h) (p.beam_letter ..) (p.beam_letter ..)).right
    (p.beam_valid w)).ofMatrix (by simp)

lemma page_cut_right (q : Nat.Primes) (h : a.Before c d) (w) (i) :
    CatCenter.Invertible (↑((q : ℕ)^(repay q c d (max (t i) 0) * a.height)))
      (p.pageMap (south W q) t (ins a () c * w) (ins a () d * w) 1) := by
  have : Nonempty W.α := ⟨i⟩
  have s : Affordable W.b (fun _ => c) (fun _ => d) (W.span t) :=
    ⟨Log.Budget.light_finite _,.const ..,.const ..,poly _⟩
  have eq : s.toll (PinPrime.const _ q) ^ a.height = ↑((q : ℕ)^(repay q c d (max (t i) 0) * a.height)) := by
    ext j
    rw [Subsingleton.elim j i]
    simp [span, pow_mul]
  have r := (Station.Returns.repays_right (PinPrime.const _ q) a p.root s
    (fun _ => h) (p.beam_letter ..) (p.beam_letter ..) (p.beam_valid w)).inv
  rw [eq,map_natCast,p.fin_pin] at r
  unfold pageMap
  rw [← p.beam_right h]
  exact r

lemma page_cut (q : Nat.Primes) (h : a.Before c d) (i) :
    CatCenter.Invertible (↑((q : ℕ)^(repay q c d (max (t i) 0) * a.height)))
      (p.pageMap (south W q) t (ins a () c) (ins a () d) 1) := by
  let u b := WW.Weave.rUnit (ins a () b)
  let v := south W q
  have := p.page_weave v t (u c).symm
  have := p.page_weave v t (u d)
  have e : (u d).mat * ((1 : Matrix (ins a () d * 1).ι (ins a () c * 1).ι ℤ) * (u c).symm.mat) = 1 := by
    rw [Matrix.one_mul]
    exact (u d).mat_mul_symm
  have uc := Unary.weave (u c).symm
  have m := cutRight h 1
  rw [← e,p.page_mul _ _ (uc.mul m) (.weave (u d)),p.page_mul _ _ uc m]
  exact ((p.page_cut_right t q h 1 i).iso_comp _).comp_iso _

lemma page_arch_right [Nonempty W.α] (a c w) :
    Nonempty (p.page W.north t (ins a () c * w) ≅ p.page W.north t (WW.base a.ι * w)) := by
  unfold page
  rw [← W.span_cuts]
  have O := (Station.Ports.bettiOut a p.root (fun _ => c) (W.span t)
    (p.beam_letter ..) (fun _ => poly _)).right (p.beam_valid w)
  have I := (Station.Ports.bettiIn a p.root (fun _ => c) (W.span t)
    (p.beam_letter ..) (fun _ => poly _)).right (p.beam_valid w)
  refine ⟨⟨_,_,O.eval0_inv I ?_,I.eval0_inv O ?_⟩⟩
  all_goals intro _ _ _ _; rw [WOp.mat_right,WOp.mat_right,← Matrix.mul_kronecker_mul]
  · erw [WOp.mat_atom,WOp.mat_atom,WAtom.bettiIn_out,mul_one,Matrix.one_kronecker_one]
  · erw [WOp.mat_atom,WOp.mat_atom,WAtom.bettiOut_in,mul_one,Matrix.one_kronecker_one]

-- equivalence through a power n, also when right context present
def Echo (n : ℕ) (x y : Wrd Unit) : Prop :=
  ∃ (k : ℕ) (f : p.page v t x ⟶ p.page v t y), CatCenter.Invertible (↑(n ^ k)) f

def Chorus (n : ℕ) (x y : Wrd Unit) : Prop :=
  ∀ w, Echo p v t n (x*w) (y*w)

variable {p v t} {n : ℕ}

omit [Subsingleton W.α] in
lemma Echo.iso (i : p.page v t x ≅ p.page v t y) : Echo p v t n x y :=
  ⟨0,i.hom,.of_iso ..⟩

lemma Echo.weave (i : WW.Weave x y) : Echo p v t n x y :=
  have := p.page_weave v t i
  .iso (asIso (p.pageMap v t x y i.mat))

omit [Subsingleton W.α] in
lemma Echo.symm : Echo p v t n x y → Echo p v t n y x
  | ⟨_,_,_,h,k⟩ => ⟨_,_,_,k,h⟩

omit [Subsingleton W.α] in
lemma Echo.trans : Echo p v t n x y → Echo p v t n y z → Echo p v t n x z
  | ⟨k,f,h⟩, ⟨l,g,j⟩ => ⟨k+l,f ≫ g, by rw [pow_add,Nat.cast_mul]; exact h.comp j⟩

namespace Chorus

omit [Subsingleton W.α] in
lemma trans (h : Chorus p v t n x y) (j : Chorus p v t n y z) : Chorus p v t n x z :=
  fun w => (h w).trans (j w)

lemma weave (i : WW.Weave x y) : Chorus p v t n x y :=
  fun _ => .weave (i.prod (.refl _))

lemma echo (h : Chorus p v t n x y) : Echo p v t n x y :=
  (Echo.weave (.rUnit _)).symm.trans ((h 1).trans (.weave (.rUnit _)))

lemma left (h : Chorus p v t n x y) (z) : Chorus p v t n (x*z) (y*z) :=
  fun w => (Echo.weave (.assoc ..)).trans ((h (z*w)).trans (Echo.weave (.assoc ..)).symm)

lemma mul {x' y'} (h : Chorus p v t n x y) (j : Chorus p v t n x' y') :
    Chorus p v t n (x*x') (y*y') :=
  (h.left _).trans ((weave (.swap ..)).trans ((j.left _).trans (weave (.swap ..))))

variable [Nonempty W.α]

lemma finite (q : Nat.Primes) (h : x.bare = y.bare) :
    Chorus p (south W q) t q x y := by
  induction x using WW.ind generalizing y with
  | base b =>
    obtain rfl := WW.eq_base_of_bare_eq h.symm
    exact weave (.refl _)
  | atom a c =>
    obtain ⟨d,rfl⟩ := WW.atom_of_bare_eq h.symm
    intro w
    rcases (show a.Before c.2 d.2 ∨ a.Before d.2 c.2 by
      unfold Letter.Before; split <;> exact le_total ..) with le|le
    · exact ⟨_,_,p.page_cut_right t q le w Classical.ofNonempty⟩
    · exact Echo.symm ⟨_,_,p.page_cut_right t q le w Classical.ofNonempty⟩
  | mul _ _ ih jh =>
    rw [WW.bare_mul] at h
    obtain ⟨_,_,rfl,e,e'⟩ := WW.prod_of_bare_eq h.symm
    exact (ih e.symm).mul (jh e'.symm)

lemma arch (x) : Chorus p W.north t 1 x (WW.base x.ι) := by
  induction x using WW.ind with
  | base => exact weave (.refl _)
  | atom a c =>
    intro w
    obtain ⟨e⟩ := p.page_arch_right t a c.2 w
    exact .iso e
  | mul _ _ ih jh =>
    exact (ih.mul jh).trans (weave (.scalar rfl rfl (.refl _)))

end Chorus

variable (p v t) [Nonempty W.α]

lemma page_finite (q : Nat.Primes) (h : x.bare = y.bare) :
    Echo p (south W q) t q x y :=
  (Chorus.finite q h).echo

lemma page_arch (x) : Nonempty (p.page W.north t x ≅ p.page W.north t (WW.base x.ι)) := by
  obtain ⟨_,f,h⟩ := (Chorus.arch (p:=p) (t:=t) x).echo
  rw [one_pow,Nat.cast_one,CatCenter.invertible_one] at h
  exact ⟨asIso f⟩

open WW Preadditive
omit [Nonempty W.α] in
lemma page_zero (x y) : p.pageMap v t x y 0 = 0 := by
  have e : p.beamMap x y 0 = 0 :=
    Station.WorksCoeff.ofMatrix_zero (p.beam_valid x) (p.beam_valid y)
  rw [pageMap,e,QSlot.map_zero]

omit [Nonempty W.α] in
lemma page_add {f g} (hf : Unary x y f) (hg : Unary x y g) :
    p.pageMap v t x y (f+g) = p.pageMap v t x y f + p.pageMap v t x y g := by
  have e : p.beamMap x y (f+g) = p.beamMap x y f + p.beamMap x y g :=
    (p.beam_works hf).ofMatrix_add (p.beam_works hg)
  unfold pageMap
  rw [← cancel_epi (QSlot.π _ _),comp_add,QSlot.π_map,QSlot.π_map,QSlot.π_map,e,add_comp]

omit [Nonempty W.α] in
lemma page_matrix (b : Shape) :
    let row (i : b) := p.pageMap v t (base b) (base .one) (Matrix.single () i 1)
    let col (i : b) := p.pageMap v t (base .one) (base b) (Matrix.single i () 1)
    (∑ i, row i ≫ col i) = 𝟙 _ ∧ ∀ i j, col i ≫ row j = if i = j then 𝟙 _ else 0 := by
  dsimp only
  constructor
  · simp only [← p.page_mul _ _ (Unary.base _) (Unary.base _),
      Matrix.single_mul_single_same,one_mul]
    refine (map_sum (AddMonoidHom.mk' (p.pageMap v t (base b) (base b))
      (fun _ _ => p.page_add _ _ (Unary.base _) (Unary.base _))) (fun i : b => Matrix.single i i 1) Finset.univ).symm.trans ?_
    rw [Matrix.sum_single_one]
    exact p.page_one ..
  · intro i j
    rw [← p.page_mul _ _ (Unary.base _) (Unary.base _)]
    split
    · subst j
      rw [Matrix.single_mul_single_same,one_mul,← p.page_one]
      exact congrArg _ (by ext ⟨⟩ ⟨⟩; simp)
    · next h => rw [Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm h), page_zero]

lemma page_arch_rows (x : Wrd Unit) :
    ∃ (row : x.ι → (p.page W.north t x ⟶ p.page W.north t 1))
      (col : x.ι → (p.page W.north t 1 ⟶ p.page W.north t x)),
      (∑ i, row i ≫ col i) = 𝟙 _ ∧ ∀ i j, col i ≫ row j = if i = j then 𝟙 _ else 0 := by
  obtain ⟨e⟩ := p.page_arch t x
  obtain ⟨a,b⟩ := p.page_matrix W.north t x.ι
  refine ⟨fun i => e.hom ≫ p.pageMap _ _ (base x.ι) (base .one) (Matrix.single () i 1),
    fun i => p.pageMap _ _ (base .one) (base x.ι) (Matrix.single i () 1) ≫ e.inv,?_,?_⟩
  · simp only [Category.assoc]
    rw [← comp_sum]
    simp only [← Category.assoc _ _ e.inv]
    rw [← sum_comp,a, Category.id_comp,e.hom_inv_id]
  · intro i j
    rw [Category.assoc,Iso.inv_hom_id_assoc]
    exact b i j

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose
