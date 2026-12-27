module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Residual.Row

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
namespace BSD.P4.Wide.Residual
open Category Limits Preadditive

universe w u
variable {C : Type u} [Category.{w} C] [Preadditive C]
variable {V I : Type} [Nontrivial V]

/-!
# Corrected transitions and projectors
-/

namespace Roll

section

variable {X₁ X₂ X₃ Y₁ Y₂ Y₃ Z : C}
variable (D : Roll X₁ Y₁) (E : Roll X₂ Y₂) (F : Roll X₃ Y₃)

/-- Transition corrected by a homotopy. -/
def cor (f h : Y₁ ⟶ Y₂) : Y₁ ⟶ Y₂ :=
  f - (D.d ≫ h + h ≫ E.d)

variable {D E F} {f h : Y₁ ⟶ Y₂} {g k : Y₂ ⟶ Y₃}

@[reassoc]
lemma d_cor (ef : D.d ≫ f = f ≫ E.d) :
    D.d ≫ D.cor E f h = D.cor E f h ≫ E.d := by
  rw [cor, comp_sub, sub_comp, ef, add_comp, comp_add, dd_assoc, zero_comp,
    assoc, assoc, dd, comp_zero, zero_add, add_zero]

lemma cor_cor (ef : D.d ≫ f = f ≫ E.d) (eg : E.d ≫ g = g ≫ F.d) :
    D.cor E f h ≫ E.cor F g k =
      D.cor F (f ≫ g) (h ≫ g + D.cor E f h ≫ k) := by
  conv => lhs; rhs; rw [cor]
  conv => rhs; rw [cor]
  rw [comp_sub, comp_add, comp_add, add_comp, d_cor_assoc ef]
  conv => lhs; lhs; rw [cor]
  rw [sub_comp, add_comp]
  simp only [assoc, eg]
  abel

lemma cor_eq {c} (e : D.d ≫ h + h ≫ E.d + c = f) :
    D.cor E f h = c := by
  rw [cor, ← e, add_sub_cancel_left]

lemma killed {j : X₁ ⟶ X₂} (ef : D.d ≫ f = f ≫ E.d)
    (e : D.d ≫ h + h ≫ E.d + D.y ≫ j ≫ E.x = f) :
    D.d ≫ D.y ≫ j = 0 := by
  have a := d_cor (h := h) ef =≫ E.y
  simpa [cor_eq e, xy, xd_assoc] using a

end

variable {X Y Z : C}

/-- The contraction / projector obtained *before*
choosing an idempotent image. -/
structure Token (D : Roll X Y) where
  P : X ⟶ X
  h : Y ⟶ Y
  resolve : D.d ≫ h + h ≫ D.d + D.y ≫ P ≫ D.x = 𝟙 _

namespace Token
variable {D : Roll X Y} (t : D.Token)

@[reassoc]
lemma zero : D.d ≫ D.y ≫ t.P = 0 :=
  killed (by simp) t.resolve

lemma fix {f : X ⟶ Z} (z : D.d ≫ D.y ≫ f = 0) :
    t.P ≫ f = f := by
  simpa [comp_add, add_comp, xd_assoc, xy_assoc, z] using
    (D.x ≫= t.resolve =≫ D.y ≫ f)

lemma idem : t.P ≫ t.P = t.P := t.fix t.zero

def aug (p : X ⟶ Z) (s : Z ⟶ X) (a : p ≫ s = t.P) (b : s ≫ p = 𝟙 _) :
    D.Aug p :=
  ⟨s, t.h, b, by rw [← assoc p, a]; exact t.resolve⟩

end Token

namespace Aug

variable {D : Roll X Y} {p : X ⟶ Z} (A : D.Aug p)

attribute [reassoc] sp

def token : D.Token :=
  ⟨p ≫ A.s, A.h, by rw [assoc]; exact A.resolve⟩

include A

lemma epi : Epi p :=
  (SplitEpi.mk _ A.sp).epi

@[reassoc]
lemma zero : D.d ≫ D.y ≫ p = 0 := by
  simpa [token, sp] using A.token.zero =≫ p

/-- Cokernel property in split form. -/
@[reassoc]
lemma lift {W : C} {f : X ⟶ W} (hf : D.d ≫ D.y ≫ f = 0) :
    p ≫ A.s ≫ f = f := by
  rw [← assoc]
  exact A.token.fix hf

end Aug

section Normalize

variable (D : Roll X Y) (h : Y ⟶ Y)

abbrev q : Y ⟶ Y := D.cor D (𝟙 _) h

/-- Corrected identity kills all "positive degrees". -/
def Vanishes : Prop := D.y ≫ D.x ≫ D.q h = D.q h

/-- From vanishing to a projector on the marked summand.
The adjustment on h lets us postcompose the corrected
identity with y,x (since we didn't require grading). -/
def normalize (v : D.Vanishes h) : D.Token where
  P := D.x ≫ D.q h ≫ D.y
  h := h - D.q h ≫ D.y ≫ D.x ≫ h
  resolve := by
    unfold Vanishes at v
    -- q commutes with d. In fact qd=dq=0 since q
    -- only reads the marked summand.
    have c : D.d ≫ D.q h = D.q h ≫ D.d :=
      d_cor (by simp)
    have z : D.d ≫ D.q h = 0 := by
      rw [c, ← v, assoc, assoc, ← c, xd_assoc]
      simp
    have a : D.q h + (D.d ≫ h + h ≫ D.d) = 𝟙 _ :=
      sub_add_cancel _ _
    -- Precompose by projection and postcompose by q: idempotence.
    have b := a =≫ D.q h
    rw [add_comp, add_comp, assoc, assoc, z, comp_zero, add_zero] at b
    have id := D.y ≫= D.x ≫= b
    rw [comp_add, xd_assoc, zero_comp, add_zero, id_comp, reassoc_of% v, v] at id
    -- Precompose by q then projection: cost of the adjustment.
    have r := D.q h ≫= D.y ≫= D.x ≫= a
    simp only [comp_add, xd_assoc, zero_comp, zero_add, comp_id, v, id] at r
    simp only [assoc, comp_sub, sub_comp]
    rw [reassoc_of% z, zero_comp, sub_zero, reassoc_of% v, ← r]
    rw [← a]; abel

end Normalize

variable (T : TameSys C) (u : I → ℝ)

structure Token.Tame {X Y : I → C} {D : ∀ i, Roll (X i) (Y i)}
    (t : ∀ i, (D i).Token) : Prop where
  P : T.GoodMap u (fun i => (t i).P)
  h : T.GoodMap u (fun i => (t i).h)

namespace Tame

variable {T u} [T.Law] {X Y X' Y' : I → C}
  {D : ∀ i, Roll (X i) (Y i)} {E : ∀ i, Roll (X' i) (Y' i)}
  (m : Tame T u D)
include m

theorem cor {f h : ∀ i, Y i ⟶ Y' i}
    (n : Tame T u E) (mf : T.GoodMap u f) (mh : T.GoodMap u h) :
    T.GoodMap u (fun i => (D i).cor (E i) (f i) (h i)) :=
  mf.sub ((m.d.comp mh).add (mh.comp n.d))

theorem normalize (my : T.GoodObj u Y) {h} (mh : T.GoodMap u h)
    (v : ∀ i, (D i).Vanishes (h i)) :
    Token.Tame T u (fun i => (D i).normalize _ (v i)) :=
  have q := m.cor m my.id mh
  ⟨m.x.comp (q.comp m.y), mh.sub (q.comp (m.y.comp (m.x.comp mh)))⟩

end Tame
end Roll

/-!
## Evaluation of row data

The identities from the removal homotopies can immediately
be evaluated at all bands (strictly away from payment) and
on sections after increase by the fee.
-/

variable {X : Wide V C} {r : Residual X} (R : Row r)

@[reassoc]
lemma Row.killed (i) : R.D.d ≫ R.D.y ≫ r.J i = 0 :=
  Roll.killed (by simp) (R.resolve i)

namespace Row

section
variable {i : Bool} {v : V} (w : v ≠ r.p i)

include w in
lemma fits_away : ((R.h i).localMap v).Fits 1 :=
  r.fee_away w ▸ R.fits i v

def tokenB (k l) : (R.B v k l).Token where
  P := here (r.fits_away w) k l
  h := here (R.fits_away w) k l
  resolve := by
    dsimp only [B]
    simp only [here_comp, here_add]
    rw [here_congr (R.resolve _), here_id]

end
end Row

section

abbrev Pays (r : Residual X) (i : Bool) (a b : Pole V) :=
  a + r.pole i ≤ b

variable {i : Bool} {a b : Pole V}

omit [Nontrivial V] in
lemma pays (r : Residual X) (i a) : r.Pays i a (a + r.pole i) := le_rfl

namespace Pays
omit [Nontrivial V]

lemma le (k : r.Pays i a b) : a ≤ b :=
  (le_add_of_nonneg_right (r.pole_nonneg i)).trans k

lemma high (k : r.Pays i a b) (ha : X.High a) : X.High b := ha.mono k.le

lemma fee (k : r.Pays i a b) : (r.fee i).pay a ≤ b := by simpa [Residual.fee]

lemma allows (k : r.Pays i a b) : (r.J i).Allows a b :=
  (r.fits i).allows k.fee

end Pays

def act (ha : X.High a) (k : r.Pays i a b) : X.E a ⟶ X.E b :=
  (r.J i).onE ha (k.high ha) k.allows

namespace Row

def move (ha : X.High a) (k : r.Pays i a b) : R.Y.E a ⟶ R.Y.E b :=
  (R.h i).onE (R.high ha) (R.high (k.high ha)) ((R.fits i).allows k.fee)

variable (ha : X.High a) (k : r.Pays i a b)

@[reassoc]
lemma move_tail : R.move ha k ≫ (R.E (k.high ha)).y = 0 := by
  dsimp only [E, move]
  rw [Hom.onE_onE, Hom.congr_onE (R.tail i), Hom.onE_zero]

lemma resolveE :
    (R.E ha).d ≫ R.move ha k + R.move ha k ≫ (R.E (k.high ha)).d +
    (R.E ha).y ≫ act ha k ≫ (R.E (k.high ha)).x = R.Y.inc (R.high ha) k.le := by
  dsimp only [E, move, act]
  simp only [Hom.onE_onE, ← Hom.onE_add]
  rw [Hom.congr_onE (R.resolve i), Hom.onE_id _ _ k.le]

lemma cor_move :
    (R.E ha).cor (R.E (k.high ha)) (R.Y.inc (R.high ha) k.le) (R.move ha k) =
      (R.E ha).y ≫ act ha k ≫ (R.E (k.high ha)).x :=
  Roll.cor_eq (R.resolveE ha k)

@[reassoc]
lemma d_inc (ab : a ≤ b) :
    (R.E ha).d ≫ R.Y.inc (R.high ha) ab =
      R.Y.inc (R.high ha) ab ≫ (R.E (ha.mono ab)).d := by simp [E]

@[reassoc]
lemma inc_y (ab : a ≤ b) :
    R.Y.inc (R.high ha) ab ≫ (R.E (ha.mono ab)).y =
      (R.E ha).y ≫ X.inc ha ab := by simp [E]

@[reassoc]
lemma d_read (v : V) {j} (l) (h : j ≤ -a v) :
    (R.E ha).d ≫ R.Y.read v l (R.high ha) h =
      R.Y.read v l (R.high ha) h ≫ (R.B v j l).d :=
  (R.D.d.read_app' _ _ (R.d.refl a) ..).symm

@[reassoc]
lemma killedE : (R.E ha).d ≫ (R.E ha).y ≫ act ha k = 0 :=
  Roll.killed (R.d_inc ha _) (R.resolveE ha k)

end Row
end

namespace Row.Tame

variable {T : TameSys C} {l : V → ℝ} {u : I → ℝ} {X : I → Wide V C}
  {r : ∀ i, Residual (X i)} {R : ∀ i, Row (r i)}

section
variable [T.Law]

omit [Nontrivial V] in
lemma tameHere {Y : I → Wide V C} {f : Bool → ∀ i, X i ⟶ Y i} {v k k'}
    (hf : ∀ j, MapTame T l u (f j))
    (mv : Moderate u (l ∘ v)) (mk : Moderate u k) (mk' : Moderate u k')
    (j : I → Bool) (w : ∀ i, ((f (j i) i).localMap (v i)).Fits 1) :
    T.GoodMap u (fun i => here (w i) (k i) (k' i)) := by
  have part {K : Type} (e : K → I) (b : Bool) (eq : ∀ i, j (e i) = b) :
      T.GoodMap (u ∘ e) (fun i => here (w (e i)) (k (e i)) (k' (e i))) := by
    have h : MapTame T l (u ∘ e) (fun i => f (j (e i)) (e i)) := by
      simp_rw [eq]
      exact (hf b).reindex e
    exact (h.here.localMap (mv.comp e)).app (mk.comp e) (mk'.comp e) (mk.comp e) (mk'.comp e) _ _
  exact .glue (fun i => j i = true) (part _ true fun i => i.2)
    (part _ false fun i => Bool.eq_false_iff.mpr i.2)

theorem tokenB (hR : Row.Tame T l u R) {v k k'} {j : I → Bool}
    (mv : Moderate u (l ∘ v)) (mk : Moderate u k) (mk' : Moderate u k')
    (w : ∀ i, v i ≠ (r i).p (j i)) :
    Roll.Token.Tame T u (fun i => (R i).tokenB (w i) (k i) (k' i)) :=
  ⟨tameHere hR.residual.J mv mk mk' j (fun i => (r i).fits_away (w i)),
    tameHere hR.h mv mk mk' j (fun i => (R i).fits_away (w i))⟩

end

theorem move (hR : Row.Tame T l u R) {a b j}
    (ma : SmallPole l u a) (mb : SmallPole l u b)
    (ha : ∀ i, (X i).High (a i)) (w : ∀ i, (r i).Pays j (a i) (b i)) :
    T.GoodMap u (fun i => (R i).move (ha i) (w i)) :=
  (hR.h _).here.onE ma mb _ _ _

end Row.Tame


namespace Roll

/-- A chain map respecting the marked decomposition. -/
structure Square {U V W Z : C} (D : Roll U V) (E : Roll W Z)
    (f : U ⟶ W) (g : V ⟶ Z) : Prop where
  x : D.x ≫ g = f ≫ E.x
  y : D.y ≫ f = g ≫ E.y
  d : D.d ≫ g = g ≫ E.d

attribute [reassoc] Square.x Square.y Square.d

namespace Aug

section

variable {X₁ X₂ X₃ Y₁ Y₂ Y₃ Z₁ Z₂ Z₃ : C}
  {D₁ : Roll X₁ Y₁} {D₂ : Roll X₂ Y₂} {D₃ : Roll X₃ Y₃}
  {p₁ : X₁ ⟶ Z₁} {p₂ : X₂ ⟶ Z₂} {p₃ : X₃ ⟶ Z₃}
  (A₁ : D₁.Aug p₁) (A₂ : D₂.Aug p₂) (A₃ : D₃.Aug p₃)

/-- Descend to homology. -/
def desc (_A₂ : D₂.Aug p₂) (f : Y₁ ⟶ Y₂) : Z₁ ⟶ Z₂ :=
  A₁.s ≫ D₁.x ≫ f ≫ D₂.y ≫ p₂

lemma desc_id : A₁.desc A₁ (𝟙 _) = 𝟙 _ := by simp [desc, xy_assoc, sp]

lemma desc_zero : A₁.desc A₂ 0 = 0 := by simp [desc]

lemma desc_add (f g) :
    A₁.desc A₂ (f + g) = A₁.desc A₂ f + A₁.desc A₂ g := by
  simp [desc, add_comp, comp_add]

variable {f : Y₁ ⟶ Y₂} {g : Y₂ ⟶ Y₃}

lemma desc_desc
    (ef : D₁.d ≫ f = f ≫ D₂.d) (eg : D₂.d ≫ g = g ≫ D₃.d) :
    A₁.desc A₂ f ≫ A₂.desc A₃ g = A₁.desc A₃ (f ≫ g) := by
  have h := A₁.s ≫= D₁.x ≫= f ≫= A₂.resolve =≫ g ≫ D₃.y ≫ p₃
  simpa [desc, comp_add, add_comp, reassoc_of% ef.symm, reassoc_of% eg,
    xd_assoc, A₃.zero] using h

@[reassoc]
lemma proj_desc {i} (e : D₁.Square D₂ i f) :
    p₁ ≫ A₁.desc A₂ f = i ≫ p₂ := by
  rw [desc, e.x_assoc, xy_assoc, A₁.lift]
  rw [e.y_assoc, e.d_assoc, A₂.zero, comp_zero]

/-- Section lifted through cycles: lift the marked contribution
into marked, and lift the contracting remainder by lifting
its homotopy. -/
def through (D₂ : Roll X₂ Y₂) (s : Y₃ ⟶ Y₂) : Y₃ ⟶ Y₂ :=
  D₃.d ≫ A₃.h ≫ s + A₃.h ≫ s ≫ D₂.d +
    D₃.y ≫ p₃ ≫ A₃.s ≫ D₃.x ≫ s ≫ D₂.y ≫ D₂.x

lemma d_through (s) : D₃.d ≫ A₃.through D₂ s = A₃.through D₂ s ≫ D₂.d := by
  simp [through, comp_add, add_comp, dd, dd_assoc, A₃.zero_assoc, xd]

variable {j : X₂ ⟶ X₃} (e : D₂.Square D₃ j g) (t : Splitting f g)

/-- Chain splitting. -/
def chain : Splitting f g :=
  Splitting.adjust t.r (A₃.through D₂ t.s) t.i_r
    (by simpa [through, add_comp, e.d, e.x, e.y_assoc, t.s_p_assoc, t.s_p, xy_assoc]
      using A₃.resolve)
    t.zero t.ses.kernel

/-- Row homology preserves termwise split exactness (preserve marking on second map). -/
def split (ef : D₁.d ≫ f = f ≫ D₂.d) :
    Splitting (A₁.desc A₂ f) (A₂.desc A₃ g) := by
  let w := A₃.chain e t
  have s : D₃.d ≫ w.s = w.s ≫ D₂.d := A₃.d_through _
  have r : D₂.d ≫ w.r = w.r ≫ D₁.d := by
    have := w.ses.mono
    have h : w.r ≫ f = 𝟙 _ - g ≫ w.s := eq_sub_of_add_eq w.total
    rw [← cancel_mono f, assoc, h, assoc, ef, reassoc_of% h, comp_sub,
      e.d_assoc, s, sub_comp, id_comp, comp_id, assoc]
  exact
    ⟨A₂.desc A₁ w.r, A₃.desc A₂ w.s,
      by rw [desc_desc _ _ _ ef e.d, w.zero, desc_zero],
      by rw [desc_desc _ _ _ ef r, w.i_r, desc_id],
      by rw [desc_desc _ _ _ s e.d, w.s_p, desc_id],
      by rw [desc_desc _ _ _ r ef, desc_desc _ _ _ e.d s, ← desc_add, w.total, desc_id]⟩

end

namespace Tame

variable {T : TameSys C} [T.Law] {u : I → ℝ}
  {X₁ X₂ X₃ Y₁ Y₂ Y₃ Z₁ Z₂ Z₃ : I → C}
  {D₁ : ∀ i, Roll (X₁ i) (Y₁ i)}
  {D₂ : ∀ i, Roll (X₂ i) (Y₂ i)}
  {D₃ : ∀ i, Roll (X₃ i) (Y₃ i)}
  {p₁ : ∀ i, X₁ i ⟶ Z₁ i} {p₂ : ∀ i, X₂ i ⟶ Z₂ i} {p₃ : ∀ i, X₃ i ⟶ Z₃ i}
  {A₁ : ∀ i, (D₁ i).Aug (p₁ i)}
  {A₂ : ∀ i, (D₂ i).Aug (p₂ i)}
  {A₃ : ∀ i, (D₃ i).Aug (p₃ i)}
  (a : Tame T u A₁) (b : Tame T u A₂) (c : Tame T u A₃)
  {f : ∀ i, Y₁ i ⟶ Y₂ i} {g : ∀ i, Y₂ i ⟶ Y₃ i}

include a b

lemma desc (m : T.GoodMap u f) :
    T.GoodMap u (fun i => (A₁ i).desc (A₂ i) (f i)) :=
  a.s.comp (a.roll.x.comp (m.comp (b.roll.y.comp b.proj)))

include c

theorem split {t : ∀ i, Splitting (f i) (g i)}
    (m : Splitting.Tame T u t) (mg : T.GoodMap u g)
    {j : ∀ i, X₂ i ⟶ X₃ i}
    (e : ∀ i, (D₂ i).Square (D₃ i) (j i) (g i))
    (ef : ∀ i, (D₁ i).d ≫ f i = f i ≫ (D₂ i).d) :
    Splitting.Tame T u (fun i => (A₁ i).split (A₂ i) (A₃ i) (e i) (t i) (ef i)) := by
  have s : T.GoodMap u (fun i => ((A₃ i).chain (e i) (t i)).s) :=
    ((c.roll.d.comp (c.h.comp m.s)).add (c.h.comp (m.s.comp b.roll.d))).add
      (c.roll.y.comp (c.proj.comp (c.s.comp (c.roll.x.comp
        (m.s.comp (b.roll.y.comp b.roll.x))))))
  have r : T.GoodMap u (fun i => ((A₃ i).chain (e i) (t i)).r) := by
    refine (m.r.sub ((mg.comp s).comp m.r)).congr (fun i => ?_)
    dsimp only [chain, Splitting.adjust]
    rw [sub_comp, id_comp]
  exact ⟨b.desc a r, c.desc b s⟩

end Tame
end Aug
end Roll

namespace Row
variable {X : Wide V C} {r : Residual X} (R : Row r)
  {a b : Pole V}

lemma square_inc (ha : X.High a) (ab : a ≤ b) :
    (R.E ha).Square (R.E (ha.mono ab))
      (X.inc ha ab) (R.Y.inc (R.high ha) ab) := by
  constructor <;> simp [E]

lemma square_tr (v) {k l k' l'} (i : k' ≤ k) (j : l' ≤ l) :
    (R.B v k l).Square (R.B v k' l')
      ((X.localData v).tr i j) ((R.Y.localData v).tr i j) := by
  constructor <;> simp [B, here]

lemma square_read (v) {k} (l) (ha : X.High a) (i : k ≤ -a v) :
    (R.E ha).Square (R.B v k l)
      (X.read v l ha i) (R.Y.read v l (R.high ha) i) where
  x := (R.D.x.read_app' _ _ (R.x.refl a) ..).symm
  y := (R.D.y.read_app' _ _ (R.y.refl a) ..).symm
  d := R.d_read ha ..

end Row

end BSD.P4.Wide.Residual

end OAI.NumberTheory.BirchSwinnertonDyer
