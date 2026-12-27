module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RawMap.SES.SES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Gen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.BoxPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Pred
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Kummer.Pieces
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Sub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.NoethCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Coloring
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ThinH
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Generator
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Local

/-!
# Detection on H²

On a scheme of finite type over a countable algebraically
closed field, a sheaf supported on closed points has vanishing
higher cohomology (`gap_punctual`). Suppose each geometric point
over a nonclosed point lifts uniquely along one of two finite maps
and has no lift along the other. By `Duo.detect`, an H² class
vanishes if both pullbacks vanish.
-/

/-!
## Cohomology vanishing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Moon

namespace Box.Kummer
open CategoryTheory Land Plate

variable {X Y : Land} {A B C : Box X} {i : ℤ}

/-- Vanishing of degree-i hypercohomology. -/
def Gap (A : Box X) (i : ℤ) : Prop :=
  ∀ t : constant X ℤ ⟶ A, Deg i t → t = 0

lemma Gap.iso {f : A ⟶ B} [IsIso f] (h : Gap A i) (d : Deg 0 f) : Gap B i := by
  intro t dt
  have e := h _ (dt.compR d.inv₀)
  rw [← cancel_mono (inv f), Limits.zero_comp, e]

lemma Gap.middle {f : A ⟶ B} {g : B ⟶ C}
    (l : Gap A i) (r : Gap C i) (s : Exact f g) (df : Deg 0 f) (dg : Deg 0 g) :
    Gap B i := by
  intro t dt
  obtain ⟨u,d,rfl⟩ := s.lift_deg df dt (r _ (dt.compR dg))
  rw [l _ (d.cast (by omega)), Limits.zero_comp]

lemma Gap.left {u : A.raw B} {v : B.raw C} (s : u.SES v)
    (l : Gap B i) (r : Gap C (i-1)) : Gap A i := by
  intro t dt
  obtain ⟨w,d,rfl⟩ := s.triangle.left.lift_deg s.triangle.dh dt
    (l _ (dt.compR s.triangle.df))
  rw [r _ d, Limits.zero_comp]

lemma gap_cart {f : Y ⟶ X} {D : Box Y} {e : pull f A ⟶ D}
    (h : Cart f e) (g : Gap D i) : Gap A i := by
  intro t dt
  apply h.ext
  rw [g _ ((dt.pb _).compR h.deg),map_zero,Limits.zero_comp]

lemma Gap.boundary (h : Gap A i) (a : A.Inj)
    {s : A.sec} (d : A.sec.Deg i s) (c : A.sec.Cycle s) :
    A.sec.Boundary s := by
  rw [← atOne_fromInt s]
  exact atOne.boundary ((a.dcl_eq_zero (fromInt.cycle c)).mp (h _ (deg_dcl (fromInt.deg₀ d))))

lemma gap_of_ge
    (h : ∀ j ≤ i, ∀ x s, (A.stalk x).Deg j s → (A.stalk x).Cycle s → (A.stalk x).Boundary s) :
    Gap A i := by
  have k : A.GE (i+1) := ge_iff.mpr fun j hj x =>
    DG.vanishes_H_iff.mpr (h j (by omega) x)
  exact fun _ d => d.zero_of_bounds (constant_rawSingle X ℤ).derived.le k (by omega)

end Box.Kummer
end BSD.Moon

/-!
## Cohomology across finite maps
-/

namespace BSD.Moon

namespace Box.Kummer
open CategoryTheory Land Plate

variable {X Y : Land} {f : Y ⟶ X} {A : Box X} {B : Box Y} {i : ℤ}

lemma finite_cart (hf : FinMap f) (B : Box Y) : Cart f (dcl (revPush f B)) := by
  exact cart_revPush hf.thin _

lemma gap_push (hf : FinMap f) : Gap (push f B) i ↔ Gap B i := by
  have c := finite_cart hf B
  refine ⟨fun h t dt => ?_,gap_cart c⟩
  rw [← c.lift_fac (C := constant X ℤ) t,h _ (c.deg_lift₀ dt),map_zero,Limits.zero_comp]

/-- Stalk of raw direct image under finite map with (geometric) fiber singleton. -/
lemma finite_one (hf : FinMap f) (B : Box Y) (y : Y.Pt) (k : ∀ z, f z = f y → z = y) :
    Function.Bijective (revPush f B y) := by
  refine ⟨fun _ _ h => pushCoord_ext hf.thin.uc ?_, (cartPush f B).epic_thin hf.thin y⟩
  intro z p
  obtain rfl := k z p
  exact h

/-- Stalk of raw direct image under finite map with empty (geometric) fiber. -/
lemma finite_empty (hf : FinMap f) (B : Box Y) {x} (k : x ∉ Set.range f) :
    Subsingleton ((push f B).stalk x) := by
  exact ⟨fun _ _ => (push_empty hf.thin.uc k _).trans (push_empty hf.thin.uc k _).symm⟩

lemma unit_one (hf : FinMap f) (A : Box X) (y : Y.Pt) (k : ∀ z, f z = f y → z = y) :
    Function.Bijective (pushUnit f A (f y)) := by
  apply ((finite_one hf (pull f A) y k).of_comp_iff' _).mp
  change Function.Bijective (((revPush _ _).comp (rp f (pushUnit f A))) y)
  rw [rev_pushUnit]
  exact Function.bijective_id

end Box.Kummer
end BSD.Moon

/-!
## Punctual sheaves
-/

namespace BSD.Moon

namespace Box.Kummer
open CategoryTheory Land Plate Topology

variable {X Y : Land} {K : Type} [Field K] [IsAlgClosed K] [Countable K]
  {A B : Box X} {f : X ⟶ spec K} {i : ℤ}

lemma gap_ac {A : Box (spec K)} (h : A.RawSingle 0) (ne : i ≠ 0) : Gap A i := by
  intro z dz
  obtain ⟨s,d,c,rfl⟩ := exists_resolved dz
  apply (resolved_eq_zero c).mpr
  obtain ⟨x,_⟩ := (spec K).top_surjective (show (spec K).scm from
    (default : PrimeSpectrum K))
  obtain ⟨t,e⟩ := h.boundary ne (sec.deg_iff.mp d x) (sec.cycle_iff.mp c x)
  obtain ⟨t,rfl⟩ := (ac_eval A.resolve x).2 t
  exact ⟨_, (ac_eval A.resolve x).1 e⟩

def Punctual (A : Box X) : Prop :=
  ∀ x, Wild x → Subsingleton (A.stalk x)

lemma Punctual.sub (p : Punctual A) (S : A.Sub) : Punctual S.sub :=
  fun x w => let _ := p _ w; (S.monic_ι x).subsingleton

lemma single_monic {u : A.raw B} (d : u.Closed 0) (m : u.Monic) (h : B.RawSingle 0) :
    A.RawSingle 0 :=
  fun x _ => (d.hom x).deg_of₀ (m x) (h x _)

lemma single_epic {u : A.raw B} (d : u.Closed 0) (m : u.Epic) (h : A.RawSingle 0) :
    B.RawSingle 0 :=
  fun x a => by obtain ⟨_,rfl⟩ := m x a; exact (d.hom x).deg₀ (h x _)

private lemma finite_case (k : Ft f) (h : A.RawSingle 0) (p : Punctual A)
    (n : Noeth A) (ne : i ≠ 0) : Gap A i := by
  obtain ⟨s,hs,e⟩ : ∃ s : Set X.scm, IsConstructible s ∧
      ∀ x, Subsingleton (A.stalk x) ↔ x.top ∈ s := by
    obtain ⟨s,h,e⟩ := n.zero_locus
    exact ⟨s,h,fun x => Set.ext_iff.mp e.symm x⟩
  have c (x) (m : x ∈ sᶜ) : IsClosed {x} := by
    obtain ⟨x,rfl⟩ := X.top_surjective x
    by_contra w
    exact m ((e x).mp (p x w))
  obtain ⟨Z,j,d,t,w⟩ := finite_support k hs.compl c
  have hj := d.finMap
  have b : (pushUnit j A).Bij := by
    intro x
    by_cases m : x ∈ Set.range j
    · obtain ⟨y,rfl⟩ := m
      exact unit_one hj _ y (fun _ e => d.injective e)
    have := (e x).mpr (by_contra fun h => m (w x h))
    have := finite_empty hj (pull j A) m
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0,Subsingleton.elim ..⟩⟩
  have m := closed_pushUnit j A
  have := (m.qi_of_bij b).iso
  refine Gap.iso ((gap_push hj).mpr ((gap_push t).mp ?_)) m.deg_dcl.inv₀
  exact gap_ac (RawSingle.push _ (fun x => h (j x))) ne

lemma noeth_factor (z : constant X ℤ ⟶ A) (d : Deg i z) :
    ∃ S : A.Sub, Noeth S.sub ∧ ∃ t, Deg i t ∧ t ≫ dcl S.ι = z := by
  exact (DNoeth.constant X ℤ).factor_id d

/-- A sheaf living on closed points has no positive cohomology. -/
lemma gap_punctual (k : Ft f) (h : A.RawSingle 0) (p : Punctual A) (ne : i ≠ 0) :
    Gap A i := by
  intro z dz
  obtain ⟨S,n,t,d,rfl⟩ := noeth_factor z dz
  rw [finite_case k (single_monic S.closed_ι S.monic_ι h) (p.sub S) n ne t d, Limits.zero_comp]

end Box.Kummer
end BSD.Moon

/-!
## Degree-two detection off closed points
-/

namespace BSD.Moon

namespace Box.Kummer
open CategoryTheory Land

variable {X : Land} {K : Type} [Field K] [IsAlgClosed K] [Countable K]
  {f : X ⟶ spec K} {A B : Box X} {u : A.raw B}

structure Match (t : A ⟶ B) : Prop where
  deg : Deg 0 t
  detect {a : constant X ℤ ⟶ A} : Deg 2 a → a ≫ t = 0 → a = 0
  lift {b : constant X ℤ ⟶ B} : Deg 2 b → ∃ a, Deg 2 a ∧ a ≫ t = b

lemma Match.comp {C : Box X} {t : A ⟶ B} {s : B ⟶ C}
    (a : Match t) (b : Match s) : Match (t ≫ s) where
  deg := a.deg.compR b.deg
  detect d e := a.detect d (b.detect (d.compR a.deg) (by rwa [Category.assoc]))
  lift d := by
    obtain ⟨y,v,rfl⟩ := b.lift d
    obtain ⟨x,w,rfl⟩ := a.lift v
    exact ⟨x,w,(Category.assoc ..).symm⟩

lemma Match.gap {t : A ⟶ B} (h : Match t) : Gap A 2 ↔ Gap B 2 := by
  constructor
  · intro g y d
    obtain ⟨x,w,rfl⟩ := h.lift d
    rw [g _ w,Limits.zero_comp]
  · intro g x d
    exact h.detect d (g _ (d.compR h.deg))

lemma match_map (hf : Ft f) (a : A.RawSingle 0) (b : B.RawSingle 0)
    (d : u.Closed 0) (w : ∀ x, Wild x → Function.Bijective (u x)) :
    Match (dcl u) := by
  have l := d.closed_rangeRestrict
  have r := d.range.closed_ι
  suffices Match (dcl d.rangeRestrict ≫ dcl d.range.ι) by
    rwa [← r.dcl_comp l,d.ι_comp_rangeRestrict] at this
  apply Match.comp
  · have s := l.ses_ker d.epic_rangeRestrict
    have p : Punctual l.ker.sub := by
      intro x h
      have z (t : l.ker.sub.stalk x) : d.rangeRestrict x (l.ker.ι x t) = 0 :=
        (s.exact x _).mpr ⟨_,rfl⟩
      exact ⟨fun y z' => s.monic x ((w _ h).1 (congrArg (d.range.ι x) ((z y).trans (z z').symm)))⟩
    have g {i} := gap_punctual (i := i) hf (single_monic s.left s.monic a) p
    refine ⟨l.deg_dcl,fun dv e => ?_,fun dv => ?_⟩
    · obtain ⟨v,h,rfl⟩ := s.triangle.middle.lift_deg s.triangle.df dv e
      rw [g (by decide) _ h,Limits.zero_comp]
    · exact s.triangle.right.lift_deg s.triangle.dg dv
        (g (by decide) _ (dv.comp s.deg_δ))
  · have s := d.range.ses
    have p : Punctual d.range.quot := by
      intro x h
      have z (t : d.range.quot.stalk x) : t = 0 := by
        obtain ⟨_,rfl⟩ := s.epic x t
        exact (d.exact_range x _).mpr ((w x h).2 _)
      exact ⟨fun _ _ => (z _).trans (z _).symm⟩
    have g {i} := gap_punctual (i := i) hf (single_epic s.right s.epic b) p
    refine ⟨r.deg_dcl,fun dv e => ?_,fun dv => ?_⟩
    · obtain ⟨v,h,rfl⟩ := s.triangle.left.lift_deg s.deg_δ dv e
      rw [g (by decide) _ h,Limits.zero_comp]
    · exact s.triangle.middle.lift_deg s.triangle.df dv
        (g (by decide) _ (dv.compR s.triangle.dg))

end Box.Kummer
end BSD.Moon

/-!
## Degree-two detection by splitting
-/

namespace BSD.Moon

namespace Box.Kummer
open CategoryTheory Land

variable {X Y Z : Land} {A : Box X} {f : Y ⟶ X} {g : Z ⟶ X}
  {K : Type} [Field K] [IsAlgClosed K] [Countable K] {k : X ⟶ spec K}

lemma pushUnit_zero (hf : FinMap f) (t : constant X ℤ ⟶ A) (h : pb f t = 0) :
    t ≫ dcl (pushUnit f A) = 0 := by
  apply (finite_cart hf _).ext
  simp [h]

lemma Duo.bij (d : Duo f g) (A : Box X) (x : X.Pt) (w : Wild x) :
    Function.Bijective (prod.lift (pushUnit f A) (pushUnit g A) x) := by
  rcases d.one x w with ⟨⟨y,rfl,u⟩,v⟩|⟨⟨z,rfl,u⟩,v⟩
  · have h := unit_one d.left A y u
    have := finite_empty d.right (pull g A) v
    constructor
    · intro _ _ e
      rw [prod.lift_apply,prod.lift_apply] at e
      exact h.1 (congrArg Prod.fst e)
    · intro p
      obtain ⟨t,e⟩ := h.2 p.1
      exact ⟨t,by rw [prod.lift_apply]; exact Prod.ext e (Subsingleton.elim ..)⟩
  · have h := unit_one d.right A z u
    have := finite_empty d.left (pull f A) v
    constructor
    · intro _ _ e
      rw [prod.lift_apply,prod.lift_apply] at e
      exact h.1 (congrArg Prod.snd e)
    · intro p
      obtain ⟨t,e⟩ := h.2 p.2
      exact ⟨t,by rw [prod.lift_apply]; exact Prod.ext (Subsingleton.elim ..) e⟩

lemma Duo.detect (d : Duo f g) (hf : Ft k) (h : A.RawSingle 0)
    {t : constant X ℤ ⟶ A} (dt : Deg 2 t) (l : pb f t = 0) (r : pb g t = 0) : t = 0 := by
  have L := closed_pushUnit f A
  have R := closed_pushUnit g A
  have s : (push f (pull f A)).RawSingle 0 := RawSingle.push _ (fun x => h (f x))
  have s' : (push g (pull g A)).RawSingle 0 := RawSingle.push _ (fun x => h (g x))
  apply (match_map hf h (s.prod s') (prod.closed_lift L R) (d.bij A)).detect dt
  rw [prod.lift,dcl_add ((prod.closed_inl ..).comp_left L).cyc
    ((prod.closed_inr ..).comp_left R).cyc,Preadditive.comp_add,
    (prod.closed_inl ..).dcl_comp L,(prod.closed_inr ..).dcl_comp R,
    ← Category.assoc,← Category.assoc,pushUnit_zero d.left t l,pushUnit_zero d.right t r,
    Limits.zero_comp,Limits.zero_comp,add_zero]

end Box.Kummer
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
