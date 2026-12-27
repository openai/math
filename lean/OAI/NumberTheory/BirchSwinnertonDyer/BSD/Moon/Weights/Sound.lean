module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Unit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedBaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Hex.Notes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Prism

/-!
# The integral groups in the lower-bound argument

`Piece p A i` is Ext from A to U. We apply it to pullback
of coefficients to a fiber. Then we get actions from endomorphisms
of the fiber (think Galois). We check compatibility with the maps
arising from the cocartesian and cartesian calculations used later.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

open CategoryTheory

namespace BSD.Moon.Weights

open Box Preadditive

variable {X Y : Land} {p : Nat.Primes} {A B C : Box X} {i : ℤ}

/-- Ext group into U. -/
def Piece (p : Nat.Primes) (A : Box X) (i : ℤ) : AddSubgroup (A ⟶ U p X) :=
  (A.D (U p X)).slice i

def un (p : Nat.Primes) (X : Land) (r : ℤ_[p]) : U p X ⟶ U p X :=
  dcl (uScale p X r)

theorem deg_un (r) : Deg 0 (un p X r) := (closed_uScale _).deg_dcl

theorem pb_un (f : X ⟶ Y) (r) : pb f (un p Y r) = un p X r := by
  rw [un, pb_dcl _ (closed_uScale _).cyc, rp_uScale,← un]

instance : Module ℤ_[p] (Piece p A i) where
  smul r h := ⟨h.val ≫ un p X r, Deg.compR h.prop (deg_un _)⟩
  one_smul h := Subtype.ext (show h.val ≫ un p X 1 = _ by simp [un])
  mul_smul a b h := Subtype.ext (show h.val ≫ un p X (a*b) = (h.val ≫ un p X b) ≫ un p X a by
    rw [Category.assoc]
    simp only [un,uScale_mul,(closed_uScale _).dcl_comp (closed_uScale _)])
  smul_zero r := Subtype.ext (Limits.zero_comp ..)
  smul_add r h k := Subtype.ext (add_comp ..)
  add_smul a b h := Subtype.ext (show h.val ≫ un p X (a+b) = (h.val ≫ un p X a) + (h.val ≫ un p X b) by
    simp only [un,uScale_add,dcl_add (closed_uScale _).cyc (closed_uScale _).cyc,comp_add])
  zero_smul h := Subtype.ext (show h.val ≫ un p X 0 = 0 by simp [un])

theorem coe_smul (r) (h : Piece p A i) :
    (r • h).val = h.val ≫ un p X r := rfl

def premap {f : A ⟶ B} {k j} (df : Deg k f) (e : k+i=j) :
    Piece p B i →ₗ[ℤ_[p]] Piece p A j where
  toFun h := ⟨f ≫ h.val,(df.comp h.prop).cast e⟩
  map_add' _ _ := Subtype.ext (comp_add ..)
  map_smul' _ _ := Subtype.ext (Category.assoc ..).symm

theorem premap_exact {f : A ⟶ B} {g : B ⟶ C} {k l j t} (df : Deg k f) (dg : Deg l g)
    (h : Exact f g) (e : l+i=j) (e' : k+j=t) :
    Function.Exact (premap (p:=p) dg e) (premap df e') := by
  intro y
  constructor
  · intro e
    obtain ⟨z,hz⟩ := h.desc y.val (congrArg Subtype.val e)
    refine ⟨⟨part i z, deg_part ..⟩,Subtype.ext (show g ≫ part i z = y.val from ?_)⟩
    rw [show i = j-l by omega, ← dg.part_comp, hz]
    exact y.prop
  · rintro ⟨z,rfl⟩
    exact Subtype.ext (show f ≫ g ≫ z.val = 0 by rw [← Category.assoc,h.zero]; simp)

def stair {f : X ⟶ Y} {D : Box Y} {e : A ⟶ pull f D} {k : ℤ} (de : Deg k e) :
    Piece p D (i-k) →ₗ[ℤ_[p]] Piece p A i where
  toFun h := ⟨e ≫ pb f h.val,(de.comp (Deg.pb (show Deg (i-k) h.val from h.prop) f)).cast (by omega)⟩
  map_add' h h' := Subtype.ext (show e ≫ pb f (h.val+h'.val) = _ by rw [map_add,comp_add]; rfl)
  map_smul' r h := Subtype.ext (show e ≫ pb f (r • h).val = _ by
    rw [coe_smul,pb_comp,pb_un,← Category.assoc]
    rfl)

theorem stair_bijective {f : X ⟶ Y} {D : Box Y} {e : A ⟶ pull f D} {k : ℤ}
    (he : Cocart f e k) : Function.Bijective (stair (p:=p) (i:=i) he.deg) :=
  ⟨fun _ _ e => Subtype.ext (he.ext (congrArg Subtype.val e)),
    fun h => ⟨⟨he.desc (C:=U p Y) h.val,he.deg_desc h.prop⟩,Subtype.ext (he.desc_fac _)⟩⟩

variable {X' Y' : Land} {a : X' ⟶ X} {r : X' ⟶ X'}

/-- Action of an endomorphism of the fiber. -/
def turn (p : Nat.Primes) (A : Box X) (i) (hr : r ≫ a = a) :
    Module.End ℤ_[p] (Piece p (pull a A) i) where
  toFun h := ⟨reindex hr.symm A ≫ pb r h.val, (deg_reindex ..).compL (Deg.pb h.prop r)⟩
  map_add' h h' := Subtype.ext (show reindex hr.symm A ≫ pb r (h.val+h'.val) = _ by
    rw [map_add,comp_add]; rfl)
  map_smul' c h := Subtype.ext (show reindex hr.symm A ≫ pb r (c • h).val = _ by
    rw [coe_smul,pb_comp,pb_un,← Category.assoc]
    rfl)

theorem turn_val (hr : r ≫ a = a) (h) :
    (turn p A i hr h).val = reindex hr.symm A ≫ pb r h.val := rfl

theorem turn_premap (hr : r ≫ a = a) {f : A ⟶ B} {k j}
    (df : Deg k f) (e : k+j=i) (h) :
    turn p A i hr (premap (df.pb a) e h) = premap (df.pb a) e (turn p B j hr h) := by
  refine Subtype.ext (show reindex hr.symm A ≫ pb r (pb a f ≫ h.val) = _ from ?_)
  rw [pb_comp,pb_pb,← pb_reindex_comm_assoc]
  rfl

variable {b : Y' ⟶ Y} {s : Y' ⟶ Y'} {f : X ⟶ Y} {g : X' ⟶ Y'} {D : Box Y}
variable (w : a ≫ f = g ≫ b) (hr : r ≫ a = a) (hs : s ≫ b = b)
  (hsq : r ≫ g = g ≫ s)

include hsq in
theorem turn_stair {e : A ⟶ pull f D} {k} (de : Deg k e) (h) :
    turn p A i hr (stair (de.shiftCocart w) h) =
      stair (de.shiftCocart w) (turn p D (i-k) hs h) := by
  apply Subtype.ext
  change reindex hr.symm A ≫ pb r (shiftCocart w e ≫ pb g h.val) =
    shiftCocart w e ≫ pb g (reindex hs.symm D ≫ pb s h.val)
  erw [shiftCocart_apply, pb_comp,pb_comp,pb_comp,pb_pb r a e,pb_pb r g h.val,pb_pb g s h.val,
    pb_congr hsq h.val,Category.assoc (pb (r ≫ a) e),
    ← pb_reindex_comm_assoc hr.symm e]
  erw [show reindex hsq.symm (U p Y') = 𝟙 (U p X') from rfl,Category.comp_id,
    Category.assoc (pb a e), reindex_pull,reindex_pull,pb_reindex r w D,pb_reindex g hs.symm D,
    reindex_trans_assoc,reindex_trans_assoc,reindex_trans_assoc]

include hsq in
private theorem rotate (e : pull f D ⟶ U p X) (v : U p Y' ⟶ pull b D) :
    reindex hr.symm (U p X) ≫ pb r (pb g v ≫ shiftCart w e) =
      pb g (pb s v ≫ reindex hs D) ≫ shiftCart w e := by
  erw [shiftCart_apply,pb_comp,pb_comp,pb_comp,pb_pb r a e,pb_pb r g v,pb_pb g s v,
    pb_congr hsq v,pb_congr hr e]
  erw [show reindex hr.symm (U p X) = 𝟙 (U p X') from rfl, Category.id_comp, Category.comp_id,
    Category.id_comp]
  erw [Category.assoc (pb (g ≫ s) v), Category.assoc (pb (g ≫ s) v),
    reindex_pull,reindex_pull,pb_reindex r w.symm D,pb_reindex g hs D]
  erw [reindex_trans_assoc,reindex_trans_assoc,reindex_trans_assoc]

include hsq in
theorem lift_turn {e : pull f D ⟶ U p X} (he : Cart g (shiftCart w e)) (h) :
    he.lift (C:=U p Y') (turn p (U p X) i hr h).val =
      pb s (he.lift (C:=U p Y') h.val) ≫ reindex hs D := by
  rw [he.lift_eq_iff]
  refine Eq.trans ?_ (rotate w hr hs hsq e (he.lift (C := U p Y') h.val))
  rw [he.lift_fac]
  rfl

/-- Assuming centrality (from tensor), Cart lift respects scalars. -/
theorem lift_smul {e : pull f D ⟶ U p X} (he : Cart f e)
    (hc : ∀ c (v : U p X ⟶ U p X), v ≫ un p X c = un p X c ≫ v)
    (h : Piece p (U p X) i) (c) :
    he.lift (C:=U p Y) (c • h).val = un p Y c ≫ he.lift (C:=U p Y) h.val := by
  erw [coe_smul,hc,← he.lift_natural,pb_un]

end BSD.Moon.Weights

end

/-!
# Stability of the weight property

Finite-dimensional + Frobenius eigenvalues good, stable
under subquotients and extensions; also with integral lattices.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace BSD.Moon.Weights

open Weight.Hex
open scoped TensorProduct

variable {K L : Type} [Field K] [Field L] [Algebra K L]

section

variable {A B C : Type} [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]

/-- Finite-dimensional, with eigenvalues satisfying P. -/
structure Sound (P : L → Prop) (a : Module.End K A) : Prop where
  finite : Module.Finite K A
  tones : ∀ z, Tone a z → P z

namespace Sound

variable {P : L → Prop} {a : Module.End K A} {b : Module.End K B} {c : Module.End K C}

theorem of_subsingleton [Subsingleton A] : Sound P a where
  finite := by infer_instance
  tones _ h := by
    obtain ⟨x,ne,-⟩ := h.heard
    exact False.elim (ne (Subsingleton.elim ..))

theorem of_exact (ha : Sound P a) (hc : Sound P c)
    (f : A →ₗ[K] B) (g : B →ₗ[K] C)
    (hf : ∀ x, b (f x) = f (a x)) (hg : ∀ x, c (g x) = g (b x)) (h : Function.Exact f g) :
    Sound P b := by
  have := ha.finite
  have := hc.finite
  refine ⟨?_,fun z hz => ?_⟩
  · refine Module.Finite.of_exact (f:=f) (g:=g.rangeRestrict) ?_ g.surjective_rangeRestrict
    intro x
    rw [← h]
    exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
  · rcases hz.either (r:=c) f g 1 hf (by simpa using hg) h with ha'|hc'
    · exact ha.tones z ha'
    · exact hc.tones z (by simpa using hc')

theorem of_injective (hb : Sound P b)
    (f : A →ₗ[K] B) (hf : ∀ x, b (f x) = f (a x)) (hi : Function.Injective f) :
    Sound P a :=
  have := hb.finite
  ⟨Module.Finite.of_injective f hi,fun z hz => hb.tones z (hz.of_injective f hf hi)⟩

end Sound

variable {P : L → Prop} {a : Module.End K A} {b : Module.End K B} {c : Module.End K C}

def Matches (a : Module.End K A) (b : Module.End K B) :=
  ∃ e : A ≃ₗ[K] B, ∀ x, b (e x) = e (a x)

theorem Matches.mk (f : A →ₗ[K] B) (hf : ∀ x, b (f x) = f (a x))
    (bi : Function.Bijective f) : Matches a b :=
  ⟨LinearEquiv.ofBijective f bi,hf⟩

theorem Matches.symm : Matches a b → Matches b a
  | ⟨e,h⟩ => ⟨e.symm,fun _ => e.injective (by rw [← h]; simp)⟩

theorem Matches.trans : Matches a b → Matches b c → Matches a c
  | ⟨e,h⟩, ⟨f,g⟩ => ⟨e.trans f,by simp [h,g]⟩

theorem Matches.sound : Matches a b → Sound P b → Sound P a
  | ⟨e,h⟩, s => s.of_injective e.toLinearMap h e.injective
end

variable {p : Nat.Primes} [Algebra ℚ_[p] L]
variable {P : L → Prop}

section
variable {A B C : Type} [AddCommGroup A] [Module ℤ_[p] A]
  [AddCommGroup B] [Module ℤ_[p] B] [AddCommGroup C] [Module ℤ_[p] C]

def Heard (P : L → Prop) (a : Module.End ℤ_[p] A) : Prop :=
  Sound P (a.baseChange ℚ_[p])

variable {a : Module.End ℤ_[p] A} {b : Module.End ℤ_[p] B} {c : Module.End ℤ_[p] C}

theorem Heard.of_subsingleton [Subsingleton A] : Heard P a := Sound.of_subsingleton

theorem base_commute (f : A →ₗ[ℤ_[p]] B) (hf : ∀ x, b (f x) = f (a x)) (x) :
    b.baseChange ℚ_[p] (f.baseChange ℚ_[p] x) =
    f.baseChange ℚ_[p] (a.baseChange ℚ_[p] x) := by
  rw [← LinearMap.comp_apply,← LinearMap.comp_apply (f.baseChange _),
    ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
    show b ∘ₗ f = f ∘ₗ a from DFunLike.ext _ _ hf]

open scoped nonZeroDivisors

theorem Heard.of_exact (ha : Heard P a) (hc : Heard P c)
    (f : A →ₗ[ℤ_[p]] B) (g : B →ₗ[ℤ_[p]] C)
    (hf : ∀ x, b (f x) = f (a x)) (hg : ∀ x, c (g x) = g (b x)) (h : Function.Exact f g) :
    Heard P b := by
  have := IsLocalization.flat ℚ_[p] (ℤ_[p])⁰
  exact Sound.of_exact ha hc _ _ (base_commute f hf) (base_commute g hg) (Module.Flat.lTensor_exact _ h)

theorem match_integral (f : A →ₗ[ℤ_[p]] B) (hf : ∀ x, b (f x) = f (a x))
    (bi : Function.Bijective f) :
    Matches (a.baseChange ℚ_[p]) (b.baseChange ℚ_[p]) :=
  Matches.mk _ (base_commute f hf)
    ((LinearEquiv.ofBijective f bi).baseChange _ ℚ_[p] _ _).bijective

variable {V : Type} [AddCommGroup V] [Module ℚ_[p] V] {t : Module.End ℚ_[p] V}
variable (f : A →+ V)
    (l : ∀ (z : ℤ_[p]) x, f (z • x) = algebraMap ℤ_[p] ℚ_[p] z • f x)

include l in
private theorem lift :
    ∃ g : ℚ_[p] ⊗[ℤ_[p]] A →ₗ[ℚ_[p]] V, ∀ z x, g (z ⊗ₜ x) = z • f x := by
  let := Module.compHom V (algebraMap ℤ_[p] ℚ_[p])
  have : IsScalarTower ℤ_[p] ℚ_[p] V := .of_algebraMap_smul (fun _ _ => rfl)
  let h : A →ₗ[ℤ_[p]] V := ⟨f,l⟩
  exact ⟨h.liftBaseChange _,by simp [h]⟩

private theorem bc (hf : ∀ x, t (f x) = f (a x)) {g : ℚ_[p] ⊗[ℤ_[p]] A →ₗ[ℚ_[p]] V}
    (hg : ∀ z x, g (z ⊗ₜ x) = z • f x) (x) :
    t (g x) = g (a.baseChange ℚ_[p] x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ h h' => simp [h,h']
  | tmul => simp [hg,hf]

include l

theorem match_lattice (hf : ∀ x, t (f x) = f (a x))
    (hi : ∀ x, f x = 0 → ∃ n : ℕ, p.val ^ n • x = 0)
    (hs : ∀ v, ∃ (r : ℚ_[p]) (x : A), v = r • f x) :
    Matches (a.baseChange ℚ_[p]) t := by
  obtain ⟨g,hg⟩ := lift f l
  refine Matches.mk g (bc f hf hg) ⟨?_, fun v => ?_⟩
  case refine_2 =>
    obtain ⟨r,x,rfl⟩ := hs v
    exact ⟨_,hg r x⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  let j := TensorProduct.mk ℤ_[p] ℚ_[p] A 1
  obtain ⟨⟨y,z⟩,e⟩ := IsLocalizedModule.surj (ℤ_[p])⁰ j x
  have eq : algebraMap ℤ_[p] ℚ_[p] z • x = j y := by
    rw [IsScalarTower.algebraMap_smul]; exact e
  have h0 : g (j y) = 0 := by rw [← eq,map_smul,hx,smul_zero]
  rw [show g (j y) = f y from (hg 1 y).trans (one_smul _ _)] at h0
  obtain ⟨n,hn⟩ := hi y h0
  have nz : algebraMap ℤ_[p] ℚ_[p] z ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.coe_ne_zero z)
  have np : ((p.val ^ n : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast pow_ne_zero n p.prop.ne_zero
  rw [← smul_eq_zero_iff_right nz, eq, ← smul_eq_zero_iff_right np, Nat.cast_smul_eq_nsmul,
    ← map_nsmul,hn,map_zero]

end

open Box

variable {X X' Y Y' : Land}
variable {a : X' ⟶ X} {r : X' ⟶ X'} {hr : r ≫ a = a}
variable {A B C : Box X} {i : ℤ}

theorem heard_turn_exact {f : A ⟶ B} {g : B ⟶ C}
    (df : Deg 0 f) (dg : Deg 0 g) (h : Exact f g)
    (ha : Heard P (turn p A i hr)) (hc : Heard P (turn p C i hr)) :
    Heard P (turn p B i hr) :=
  Heard.of_exact hc ha _ _ (turn_premap hr dg (zero_add _)) (turn_premap hr df (zero_add _))
    (premap_exact (df.pb _) (dg.pb _) (h.pb df _) _ _)

abbrev rationalTurn (p : Nat.Primes) (A : Box X) (i) (hr : r ≫ a = a) :=
  (turn p A i hr).baseChange ℚ_[p]

theorem match_stair {b : Y' ⟶ Y} {s : Y' ⟶ Y'}
    (hr : r ≫ a = a) (hs : s ≫ b = b)
    {f : X ⟶ Y} {g : X' ⟶ Y'}
    (w : a ≫ f = g ≫ b) (h : r ≫ g = g ≫ s)
    {D : Box Y} {e : A ⟶ pull f D} {k} (de : Deg k e)
    (he : Cocart g (shiftCocart w e) k) :
    Matches (rationalTurn p A i hr) (rationalTurn p D (i-k) hs) :=
  (match_integral _ (turn_stair w hr hs h de) (stair_bijective he)).symm
end BSD.Moon.Weights

end
end OAI.NumberTheory.BirchSwinnertonDyer
