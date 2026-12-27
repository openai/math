module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Kummer.FiberTwo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RawBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Kummer.Detect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.EtBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Serre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Edge.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Land.ZMT
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Generic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.NoethPrimary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.PrimeCover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Const
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Raw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral

/-!
# Affine vanishing

On a strict open of the projective line over a countable
algebraically closed field, H² vanishes for noetherian p-primary
sheaves when p is invertible (`open_ruler_impl`). For constant
ℤ/p coefficients, use Kummer theory and divisibility of Pic.
The general case follows by induction on a bound for the sizes of
stalks at nonclosed points.
-/

/-!
## Reduction to a smooth curve
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Moon

namespace Box.Kummer
open CategoryTheory Land

variable {p : Nat.Primes}
  {k : Type} [Field k] [Countable k] [IsAlgClosed k]
  {U P X Y : Land} {f : X ⟶ U}
  {A : Box X}

/-- Base data for affine vanishing. -/
structure Beach (U : Land) (k : Type) [Field k] [Countable k] (p : Nat.Primes) where
  v : (spec k).Inv p
  P : Land
  g : P ⟶ spec k
  x : P ⟶ ruler
  ruled : IsRuler g x
  i : U ⟶ P
  op : Op i
  strict : ¬ Function.Surjective i

namespace Beach

variable (b : Beach U k p)

def base (f : X ⟶ U) : X ⟶ spec k := f ≫ b.i ≫ b.g

omit [IsAlgClosed k] in
lemma ft (hf : FinMap f) : Ft (b.base f) :=
  hf.ft.comp (b.op.ft.comp b.ruled.ft)

include b in
omit [IsAlgClosed k] in
lemma dim (hf : FinMap f) : topologicalKrullDim X.scm ≤ 1 :=
  dim_curve b.ruled (hf.lqf.comp b.op.lqf)

open AlgebraicGeometry

lemma reduce (hf : FinMap f) (a : A.RawSingle 0)
    (main : ∀ {Y} (h : Y ⟶ X), FinMap h → IsIntegral Y.scm → SM (b.base (h ≫ f)) →
      (∀ L : Y.Pic, ∃ M, p.val • M = L) → Gap (pull h A) 2) :
    Gap A 2 := by
  have points {Y} (h : Y ⟶ X) (hh : FinMap h) (w : ∀ y : Y.Pt, ¬ Wild y) :
      Gap (pull h A) 2 :=
    gap_punctual (b.ft (hh.comp hf)) (a.pull _) (fun y m => (w y m).elim) (by decide)
  have duo {Y} (h : Y ⟶ X) (hh : FinMap h) {Z W} {i : Z ⟶ Y} {j : W ⟶ Y}
      (d : Duo i j) (l : Gap (pull (i ≫ h) A) 2) (r : Gap (pull (j ≫ h) A) 2) :
      Gap (pull h A) 2 :=
    fun _ dt => d.detect (b.ft (hh.comp hf)) (a.pull h) dt (l _ (dt.pb i)) (r _ (dt.pb j))
  refine components (fun h => Gap (pull h A) 2) (fun _ m => b.dim (m.comp hf))
    points duo ?_ (𝟙 X) (.id X)
  intro Y h hh int
  by_cases w : ∃ y : Y.Pt, Wild y
  · obtain ⟨_,w⟩ := w
    obtain ⟨_,i,e,hsm,m,t,pic⟩ :=
      Edge.pic_open b.ruled b.op b.strict (hh.comp hf) ⟨_,w⟩
    obtain ⟨_,_,no,d⟩ := duo_solo m t
    refine duo h hh d (main _ (m.comp hh) e hsm (pic _ ?_))
      (points _ (d.right.comp hh) (fun y => (no y).elim))
    simpa using (Fr.ac_unit b.v 1).ne_zero
  · exact points h hh (not_exists.mp w)

include b in
lemma cyc (hf : FinMap f) : Gap (Cyc p 1 X) 2 := by
  apply b.reduce hf (constant_rawSingle _ _)
  intro Y h hh int _ d
  obtain ⟨s⟩ := Fr.ac b.v 1
  exact (s.pull (b.base (h ≫ f))).two_zero
    (brauer (b.ft (hh.comp hf)) (b.dim (hh.comp hf))) (by rw [pow_one]; exact d)

end Beach
end Box.Kummer
end BSD.Moon

/-!
## Extending finite maps
-/

namespace BSD.Moon

namespace Box.Kummer
open CategoryTheory AlgebraicGeometry Land

/-- Extend a finite map over an open to a finite map over the whole. -/
lemma extend_finite {X V W : Land} {j : V ⟶ X} {f : W ⟶ V}
    (hj : Op j) (hf : FinMap f) :
    ∃ (Y : Land) (i : W ⟶ Y) (g : Y ⟶ X), FinMap g ∧ PB i f g j := by
  obtain ⟨_,i,g,hi,m,hg,e⟩ := dense_open_finite (hf.sepMap.comp hj.sepMap)
    (hf.ft.comp hj.ft) (hf.lqf.comp hj.lqf)
  obtain ⟨_,a,b,p⟩ := hg.ft.pb j
  obtain ⟨h,rfl,rfl⟩ := p.exists_lift _ _ e
  have ha := hj.bc p.flip
  have hh := FinMap.of_comp hf (hg.bc p).sepMap
  rw [comp_scm] at m
  have : IsDominant h.scm := .of_comp_of_isOpenImmersion _ a.scm
  have : IsIso h := by
    rw [isIso_iff_scm,isIso_iff_isOpenImmersion_and_surjective]
    exact ⟨Op.of_comp hi ha.et, inferInstance⟩
  have q : PB h (h ≫ b) b (𝟙 V) := PB.of_horiz_isIso rfl
  exact ⟨_,_,_,hg,q.paste_horiz p⟩

end Box.Kummer
end BSD.Moon

/-!
## Finding a constant subgroup after a split cover
-/

namespace BSD.Moon

namespace Box.Kummer
open CategoryTheory Land

variable {p : Nat.Primes} {X Y : Land} {A B C : Box X} {n : ℕ}

/-- A primary constructible sheaf in degree zero with a generic size bound. -/
structure Light (p : Nat.Primes) (n : ℕ) (A : Box X) : Prop where
  single : A.RawSingle 0
  primary : RawPrimary p A
  noeth : Noeth A
  bound (x) : Wild x → Nat.card (A.stalk x) ≤ n

lemma Light.finite (h : Light p n A) (x) : Finite (A.stalk x) := by
  exact h.noeth.finite h.primary x

lemma Light.pulls (h : Light p n A) {f : Y ⟶ X} (hf : FinMap f) : Light p n (pull f A) := by
  exact ⟨h.single.pull _, h.primary.pull _, h.noeth.pull _, fun _ w => h.bound _ (w.map hf.lqf)⟩

variable {k : Type} [Field k] [Countable k]

open AlgebraicGeometry in
private lemma normal_open {s : X ⟶ spec k} (hs : SM s) (x : X.Pt) :
    ∃ (R : Type) (_ : CommRing R) (_ : Countable R) (_ : IsNoetherianRing R)
      (_ : IsDomain R) (_ : IsIntegrallyClosed R) (i : spec R ⟶ X),
      Op i ∧ x ∈ Set.range i := by
  obtain ⟨R,_,i,_,w,_,_⟩ := Common.SmoothIntegral.normalChart (R := k) s.scm x.top
  let Y := X.over i
  have : IsNoetherianRing R :=
    (isLocallyNoetherian_Spec (R := .of R)).mp (inferInstanceAs (IsLocallyNoetherian Y.scm))
  have : Countable R :=
    letI : Countable Γ(Spec (.of R), ⊤) := Y.countableSections _
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.surjective.countable
  have h : Op (arrow i : spec R ⟶ X) := by rw [Op,arrow_scm]; infer_instance
  exact ⟨R,_,_,_,inferInstance,inferInstance,_,h,
    (h.ft.mem_range x).mpr (by rw [arrow_scm]; exact w)⟩

lemma Light.surf (h : Light p n A) [AlgebraicGeometry.IsIntegral X.scm] {s : X ⟶ spec k}
    (hs : SM s) (d : topologicalKrullDim X.scm ≤ 1) (m : ¬ Punctual A) :
    ∃ (V : Land) (j : V ⟶ X), Op j ∧ (∀ x, Wild x → x ∈ Set.range j) ∧
    ∃ (W : Land) (f : W ⟶ V), FinMap f ∧
    (∃ r, dcl (pushUnit f (pull j A)) ≫ r = 𝟙 _) ∧
    ∃ u : (constant W (ZMod p.val)).raw (pull (f ≫ j) A), u.Monic := by
  obtain ⟨x,hx⟩ := not_forall.mp m
  obtain ⟨wx,nx⟩ := Classical.not_imp.mp hx
  have : Nontrivial (A.stalk x) := not_subsingleton_iff_nontrivial.mp nx
  have e : Generic x := by
    rw [Generic, wx.generic d]
    exact genericPoint_spec _
  obtain ⟨Y,g,y,w,hg,_,_,b,_⟩ := h.noeth.generic e
  obtain ⟨_,q,z,hq,eq,r⟩ := (Patch.range hg.ft).cut e ⟨_,w⟩
  obtain ⟨R,_,_,_,_,_,i,hi,⟨_,rfl⟩⟩ := normal_open (hq.et.sm.comp hs) z
  let j := i ≫ q
  have hj : Op j := hi.comp hq
  have mj : x ∈ Set.range j := ⟨_,eq⟩
  have rg (t) : j t ∈ Set.range g := r ⟨i t,rfl⟩
  have a : (pull j A).Lives := by
    apply lives_of_loc
    constructor
    intro Z k P l t
    obtain ⟨_,m⟩ := rg (k t)
    obtain ⟨_,p,q,u,hq,e,_,rfl⟩ := hg.common (k ≫ j) m
    apply l q hq _ u
    change (pull (q ≫ k ≫ j) A).Lives
    rw [← e]
    exact ((RawMap.Bij.lives_iff b).mp (lives_const ..)).pull p
  have nt (t) : Nontrivial ((pull j A).stalk t) := by
    obtain ⟨s,w⟩ := rg t
    change Nontrivial (A.stalk (j t))
    rw [← w]
    exact (show Function.Injective (α:=A.stalk x) _ from (b s).1).nontrivial
  have prim := h.primary.pull j
  obtain ⟨W,f,hf,et,c,u,-,m⟩ := normal_prime_cover a prim (h.single.pull _)
    (fun t => h.finite (j t)) nt
  obtain ⟨r,cr,t⟩ := split_pushUnit a prim et hf c
  refine ⟨_,j,hj,?_,_,f,hf,⟨dcl r,?_⟩,u,m⟩
  · intro t wt
    rw [hj.ft.mem_range,wt.generic d,← wx.generic d,← hj.ft.mem_range]
    exact mj
  · rw [← cr.dcl_comp (closed_pushUnit ..),t,dcl_rid]

lemma exists_light (ha : Noeth A) (hp : RawPrimary p A) (s : A.RawSingle 0) :
    ∃ n, Light p n A := by
  have b : ∃ n, ∀ x, Nat.card (A.stalk x) ≤ n := by
    apply Patch.bound
    · intro n m
      exact ⟨max n m, fun _ l => l.trans (le_max_left ..), fun _ l => l.trans (le_max_right ..)⟩
    · intro x
      obtain ⟨_,i,y,_,hi,e,rfl⟩ := x.envelope
      obtain ⟨_,j,z,w,hj,u,-,b,-⟩ := (ha.pull i).generic e
      refine ⟨_,Nat.card (A.stalk (i y)),Patch.range (hj.ft.comp hi.ft),
        ⟨z, congrArg i w⟩,?_⟩
      rintro _ ⟨t,rfl⟩
      exact le_of_eq (Nat.card_congr (Equiv.ofBijective (u t) (b t))).symm
  obtain ⟨n,r⟩ := b
  exact ⟨n,s,hp,ha,fun x _ => r x⟩

end Box.Kummer
end BSD.Moon

/-!
## A transfer principle
-/

namespace BSD.Moon

namespace Box.Kummer
open CategoryTheory Land

variable {X Y V W : Land} {A B : Box X}
  {k : Type} [Field k] [Countable k] [IsAlgClosed k] {s : X ⟶ spec k}
  {g : Y ⟶ X} {j : V ⟶ X} {i : W ⟶ Y} {f : W ⟶ V}

lemma fromLeft_bij (hj : Op j) (A : Box X) {x : X.Pt} (m : x ∈ Set.range j) :
    Function.Bijective (fromLeft hj.et A x) := by
  obtain ⟨y,rfl⟩ := m
  apply ((bij_toLeft hj.et hj.injective (pull j A) y).of_comp_iff _).mp
  change Function.Bijective (((rp j (fromLeft hj.et A)).comp _) y)
  rw [from_toLeft]; exact Function.bijective_id

lemma fromLeft_monic (hj : Op j) (A : Box X) : (fromLeft hj.et A).Monic := by
  intro x
  by_cases m : x ∈ Set.range j
  · exact (fromLeft_bij hj A m).1
  · intro a b _; rw [left_empty _ m a, left_empty _ m b]

lemma gap_left (hs : Ft s) (hj : Op j) (m : ∀ x, Wild x → x ∈ Set.range j)
    (a : A.RawSingle 0) :
    Gap (left hj.et (pull j A)) 2 ↔ Gap A 2 :=
  (match_map hs ((a.pull j).left hj.et) a (closed_fromLeft hj.et A)
    (fun x w => fromLeft_bij hj A (m x w))).gap

lemma gap_left_cart (p : Et j) {C D : Box V} {E : Box W}
    {u : pull f C ⟶ E} {v : pull f D ⟶ E}
    (m : Cart f u) (n : Cart f v)
    (h : Gap (left p D) 2) : Gap (left p C) 2 := by
  have := m.isIso_lift n
  exact Gap.iso h ((m.deg_lift₀ n.deg).lm p)

lemma transfer (hs : Ft s) (hj : Op j) (m : ∀ x, Wild x → x ∈ Set.range j)
    (hg : FinMap g) (p : PB i f g j)
    (a : A.RawSingle 0)
    (r : push f (pull f (pull j A)) ⟶ pull j A)
    (e : dcl (pushUnit f (pull j A)) ≫ r = 𝟙 _)
    (z : Gap (pull g A) 2) : Gap A 2 := by
  have z₀ := (gap_left hs hj m ((a.pull g).push g)).mpr ((gap_push hg).mpr z)
  have z₁ : Gap (left hj.et (push f (pull f (pull j A)))) 2 := by
    change Gap (left hj.et (push f (pull (f ≫ j) A))) 2
    rw [← p.w]
    exact gap_left_cart _ (finite_cart (hg.bc p) (pull i (pull g A)))
      ((finite_cart hg (pull g A)).bc_et p hj.et) z₀
  apply (gap_left hs hj m a).mp
  intro t d
  rw [← Category.comp_id t,← lm_id,← e,lm_comp,← Category.assoc,
    z₁ _ (d.compR ((closed_pushUnit ..).deg_dcl.lm _)), Limits.zero_comp]

end Box.Kummer
end BSD.Moon

/-!
## Affine vanishing
-/

namespace BSD.Moon

namespace Box.Kummer
open CategoryTheory Land

variable {p : Nat.Primes} {U X Y : Land} {A B C : Box X} {n : ℕ}

lemma Light.shrink (h : Light p (n+1) B)
    {u : A.raw B} {v : B.raw C} (s : u.SES v)
    (t : ∀ x, Wild x → Nontrivial (A.stalk x)) :
    Light p n C := by
  refine ⟨single_epic s.right s.epic h.single,
    fun x => (h.primary x).of_surjective (s.epic x), h.noeth.of_epic s.epic,?_⟩
  intro x w
  have := h.finite x
  have := Finite.of_surjective _ (s.epic x)
  apply Nat.le_of_lt_succ
  apply lt_of_lt_of_le _ (h.bound _ w)
  cases nonempty_fintype (B.stalk x)
  cases nonempty_fintype (C.stalk x)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_surjective_not_injective _ (s.epic x)
  rintro i
  obtain ⟨⟨a,b,e⟩⟩ := t x w
  apply e
  apply s.monic x
  apply i
  rw [(s.exact x _).mpr ⟨a,rfl⟩,(s.exact x _).mpr ⟨b,rfl⟩]

namespace Beach

variable {k : Type} [Field k] [Countable k] [IsAlgClosed k] (b : Beach U k p)
  {r : X ⟶ U}

include b in
lemma swept (hr : FinMap r)
    (ih : ∀ B : Box X, Light p n B → Gap B 2)
    (h : Light p (n+1) A)
    {i : Y ⟶ X} (hi : Op i) (m : ∀ x, Wild x → x ∈ Set.range i)
    (u : (constant Y (ZMod p.val)).raw (pull i A)) (mu : u.Monic) :
    Gap A 2 := by
  -- Successive dévissage: one copy of the constant sheaf on the big open.
  let D := constant X (ZMod p.val)
  have a : Gap D 2 := by
    have e := b.cyc hr
    rw [Cyc,pow_one] at e
    exact e
  have d : D.RawSingle 0 := constant_rawSingle _ _
  have l := (gap_left (b.ft hr) hi m d).mpr a
  let v : (left hi.et (pull i D)).raw A :=
    (fromLeft hi.et A).comp (leftMap hi.et u)
  have s := (closed_single ((d.pull i).left hi.et) h.single v).ses_range
    (fun x => (fromLeft_monic hi A x).comp (mu.leftMap hi.et x))
  refine Gap.middle l (ih _ (h.shrink s ?_)) s.triangle.middle s.triangle.df s.triangle.dg
  intro x w
  have : Nontrivial (D.stalk x) := inferInstanceAs (Nontrivial (ZMod p.val))
  exact (fromLeft_bij hi D (m x w)).2.nontrivial

include b in
lemma step (hr : FinMap r)
    (ih : ∀ {Y} (f : Y ⟶ U), FinMap f → ∀ B, Light p n (B : Box Y) → Gap B 2)
    [AlgebraicGeometry.IsIntegral X.scm] (hs : SM (b.base r)) (h : Light p (n+1) A) :
    Gap A 2 := by
  by_cases a : Punctual A
  · exact gap_punctual (b.ft hr) h.single a (by decide)
  obtain ⟨_,j,hj,m,_,f,hf,⟨z,e⟩,mono⟩ := h.surf hs (b.dim hr) a
  obtain ⟨_,i,g,hg,q⟩ := extend_finite hj hf
  refine transfer (b.ft hr) hj m hg q h.single z e ?_
  rw [← q.w] at mono
  obtain ⟨u,t⟩ := mono
  refine b.swept (hg.comp hr) (ih _ (hg.comp hr)) (h.pulls hg) (hj.bc q.flip) ?_ u t
  exact fun y w => (q.flip.mem_range y).mpr (m _ (w.map hg.lqf))

include b in
lemma affine (hr : FinMap r) (h : Light p n A) : Gap A 2 := by
  induction n generalizing X with
  | zero =>
    refine gap_punctual (b.ft hr) h.single (fun x w => ?_) (by decide)
    have := h.finite x
    exact (not_lt_of_ge (h.bound x w) Nat.card_pos).elim
  | succ n ih =>
    apply b.reduce hr h.single
    intro Y f hf _ hs _
    exact b.step (hf.comp hr) (fun _ h _ => ih h) hs (h.pulls hf)

end Beach

theorem open_ruler_impl {k : Type} [Field k] [Countable k] [IsAlgClosed k]
    (v : (spec k).Inv p)
    {f : Y ⟶ spec k} (h : IsP f) {j : X ⟶ Y} (hj : Op j) (nr : ¬ Function.Surjective j)
    (hn : Noeth A) (hp : RawPrimary p A) (hs : RawSingle A 0) :
    Gap A 2 := by
  obtain ⟨x,h⟩ := h
  obtain ⟨_,a⟩ := exists_light hn hp hs
  exact Beach.affine ⟨v,_,_,x,h,_,hj,nr⟩ (.id _) a

end Box.Kummer
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
