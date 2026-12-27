module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mu
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Object
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SplitMV


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Ribbon

inductive Forge
  | plain : Primary → Forge
  | minus : Forge → ℝ → ℝ → ℕ → Forge

namespace Forge

variable (a : Forge)

def height : ℕ :=
  Forge.rec (motive := fun _ => ℕ) Primary.height (fun _ _ _ _ => id) a

@[simp] lemma height_plain (A) : (plain A).height = A.height := rfl
@[simp] lemma height_minus (q r n) : (a.minus q r n).height = a.height := rfl

/-- Coefficient of an iterated twist. -/
@[instance_reducible]
def word : ℝ → Wrd Unit :=
  Forge.rec
    (motive := fun _ => ℝ → Wrd Unit)
    (fun A t => Wrd.ins (.plus A) () t)
    (fun _ q r n w t => (w t).minus () q r n) a

@[simp] lemma word_plain (A t) : (plain A).word t = Wrd.ins (.plus A) () t := rfl

@[simp] lemma word_minus (q r n t) :
    (a.minus q r n).word t = (a.word t).minus () q r n := rfl

@[instance_reducible]
def «on» (X : Ribbon) (t : ℝ) : Ribbon := X.tag (a.word t)

@[simp] lemma on_plain (A X t) : (plain A).on X t = X.prim A t := rfl

@[simp] lemma on_minus (q r n X t) : (a.minus q r n).on X t = (a.on X t).minus q r n := rfl

variable {C : Context} {X : Ribbon} {q r s t : ℝ}

lemma rises (h : q ≤ r) : Wrd.Rise (a.word q) (a.word r) := by
  induction a with
  | plain => exact .ins h
  | minus _ _ _ _ ih => exact .mul ih (Wrd.rise_refl _)

variable (v : X.Valid C) (n : ℕ)

abbrev rise (C : Context) (X : Ribbon) (q r : ℝ) : (a.on X q).wide C ⟶ (a.on X r).wide C :=
  res C _ _

include v

lemma valid (t) : (a.on X t).Valid C := v.tag _

lemma link (h : q ≤ r) : Link C (a.on X q) (a.on X r) :=
  rise_link v (a.rises h)

lemma fits (h : q ≤ r) : (a.rise C X q r).Fits 1 :=
  rise_fits v (a.rises h)

@[instance_reducible]
def tide : Tide (Place ℚ) (Log.Raw C.R.A) where
  X t := (a.on X t).wide C
  split _ := isSplit ..
  inc {_ _} _ := a.rise C X _ _
  fits e := a.fits v e
  inc_refl q := res_self (a.valid v q)
  inc_inc h k := (a.link v h).comp (a.link v k)

/-- Leg multiplication is a morphism of cutoff families. -/
def mu (h : q ≤ r) : (a.minus q r n).tide v ⟶ a.tide v where
  app t := (a.on X t).mu C q r n
  comm k := (mu_res h (a.link v k) ((a.minus q r n).link (X := X) v k)).symm

lemma mu_app (h : q ≤ r) (t) :
    (a.mu v n h).app t = (a.on X t).mu C q r n := rfl

lemma fits_mu (h : q ≤ r) (t) : ((a.mu v n h).app t).Fits 1 :=
  Ribbon.mu_fits (a.valid v t) h n

end Forge

/-- Compatibility with another interval. -/
theorem Ribbon.mu_link {C : Context} {q r q' r' : ℝ} {X Y : Ribbon} {n : ℕ}
    (h : q ≤ r) (h' : q' ≤ r') (l : Link C X Y)
    (m : Link C (X.minus q r n) (Y.minus q' r' n)) :
    X.mu C q r n ≫ res C X Y =
    res C (X.minus q r n) (Y.minus q' r' n) ≫ Y.mu C q' r' n := by
  symm
  apply m.naturality l (mu_has l.src h n) (mu_has l.tgt h' n)
  change HEq (WW.eraseMat n X.coeff.ι) (WW.eraseMat n Y.coeff.ι)
  rw [l.shape]

namespace Forge

variable (a : Forge) {C : Context} {X : Ribbon} (v : X.Valid C) {q r q' r' t : ℝ} (n : ℕ)

lemma plate_rise (l : q ≤ q') (u : r' ≤ r) :
    Wrd.Rise (Leg.plate () q r n) (Leg.plate () q' r' n) := by
  induction n with
  | zero => exact Wrd.rise_refl _
  | succ n ih =>
    rw [Leg.plate_succ, Leg.plate_succ]
    exact .mul ih (.mul (.ins u) (.ins l))

include v in
lemma minus_link (l : q ≤ q') (u : r' ≤ r) (s) :
    Link C ((a.minus q r n).on X s) ((a.minus q' r' n).on X s) :=
  rise_link v (.mul (Wrd.rise_refl (a.word s)) (plate_rise n l u))

def contract (l : q ≤ q') (u : r' ≤ r) :
    (a.minus q r n).tide v ⟶ (a.minus q' r' n).tide v where
  app _ := res C _ _
  comm h := ((a.minus q r n).link v h).comm (a.minus_link v n l u _)
    (a.minus_link v n l u _) ((a.minus q' r' n).link v h)

lemma contract_mu (h : q ≤ r) (h' : q' ≤ r') (l : q ≤ q') (u : r' ≤ r) :
    a.contract v n l u ≫ a.mu v n h' = a.mu v n h := by
  apply Tide.hom_ext
  intro t
  have e := Ribbon.mu_link h h' (a.link v (le_refl t)) (a.minus_link v n l u t)
  rw [res_self (a.valid v t), Category.comp_id] at e
  exact e.symm

/-! ## Section arrows -/

abbrev High (C : Context) (X : Ribbon) (t : ℝ) := ((a.on X t).wide C).High

abbrev Q := (a.tide v).push (Shore.rat C.R)

variable {d : Wide.Pole (Place ℚ)}

abbrev alphaQ (h : q ≤ r) (hq : a.High C X q d) (hr : a.High C X r d) :=
  (Shore.rat C.R).map ((a.rise C X q r).onE hq hr ((a.fits v h).refl _))

abbrev muQ (h : q ≤ r) (ht : (a.minus q r n).High C X t d) (ht' : a.High C X t d) :=
  (Shore.rat C.R).map (((a.on X t).mu C q r n).onE ht ht'
    ((Ribbon.mu_fits (a.valid v t) h n).refl _))

theorem alpha_eq (h : q ≤ r) (hq : a.High C X q d) (hr : a.High C X r d) :
    (a.Q v).alpha h hq hr = a.alphaQ v h hq hr :=
  (a.tide v).push_alpha _ h hq hr

theorem fits_push_mu (h : q ≤ r) (t) :
    (((a.mu v n h).push (Shore.rat C.R)).app t).Fits 1 :=
  (a.fits_mu v n h t).push _ _ _

theorem mu_eq (h : q ≤ r) (ht : (a.minus q r n).High C X t d) (ht' : a.High C X t d) :
    (((a.mu v n h).push (Shore.rat C.R)).app t).onE ht ht'
      ((a.fits_push_mu v n h t).refl _) = a.muQ v n h ht ht' :=
  (a.mu v n h).push_onE _ t ht ht' ((a.fits_mu v n h t).refl _)

structure Sound : Prop where
  alpha_split {q r : ℝ} (h : q ≤ r) {d : Wide.Pole (Place ℚ)} (hq : a.High C X q d) (hr : a.High C X r d) :
    IsSplitMono (a.alphaQ v h hq hr)
  mu_split (n : ℕ) {q r : ℝ} (h : q ≤ r) {t : ℝ} {d : Wide.Pole (Place ℚ)} (mt : (a.minus q r n).High C X t d) (ht : a.High C X t d) :
    IsSplitMono (a.muQ v n h mt ht)
  factors {n : ℕ} (hn : a.height ≤ n) {q r : ℝ} (h : q ≤ r) {d : Wide.Pole (Place ℚ)} (mr : (a.minus q r n).High C X r d)
      (hq : a.High C X q d) (hr : a.High C X r d) :
    ∃ f, f ≫ a.alphaQ v h hq hr = a.muQ v n h mr hr
  mv (n : ℕ) {q r t : ℝ} (h : q ≤ r) (k : r ≤ t) {d : Wide.Pole (Place ℚ)}
      (mr : (a.minus q r n).High C X r d) (mt : (a.minus q r n).High C X t d)
      (hr : a.High C X r d) (ht : a.High C X t d) :
    SharedCat.SplitMV
      (a.muQ v n h mr hr) ((a.minus q r n).alphaQ v k mr mt)
      (a.alphaQ v k hr ht) (a.muQ v n h mt ht)

end Forge

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
