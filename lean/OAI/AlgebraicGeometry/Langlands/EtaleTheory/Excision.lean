module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.EBasic
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Compact
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GoodSupport
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.Noetherian

/-! # Excision and the top-degree pullback property -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Site Function

variable {X Y U V Z : Spc} {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime]

namespace Adic

variable {A B C : Adic ℓ etale X} {a : A.Hom B} {b : B.Hom C}

abbrev vanishAt (C : Adic ℓ etale X) (p : etale.Pt X) :=
  ∀ n, Subsingleton ((C.obj n).pt p)

/-- Localization short exact sequence. -/
structure Lip (i : U ⟶ X) (a : A.Hom B) (b : B.Hom C) : Prop where
  ses : SES a b
  left : A.Good
  mid : B.Good
  support : A.Supported i
  off (p) : p.Hit i → vanishAt C p

namespace Lip

variable {i : U ⟶ X}

lemma right (h : Lip i a b) : C.Good :=
  h.ses.good_right h.left h.mid

lemma base (h : Lip i a b) {g : Y ⟶ X} {j : V ⟶ Y} {p : V ⟶ U}
    (sq : IsPullback p j i g) : Lip j (a.pull g) (b.pull g) where
  ses := h.ses.pullSES g
  left := h.left.pull g
  mid := h.mid.pull g
  support := h.support.base sq
  off q t := h.off (q.map g) ((Pt.hit_base sq q).mp t)

lemma exists_lip [Concrete] (hi : OpenImm i) (m : B.Good) :
    ∃ A C, ∃ a : Hom A B, ∃ b : Hom B C, Lip i a b := by
  have c : etale.Chart i := Spatial.chart hi
  let a := B.uncut c
  refine ⟨_,_,a,a.range.π, ?_, m.cut hi.immersion c, m,
    B.supported_cut c, ?_⟩
  · exact fun n p => ⟨B.injective_uncut c n p, a.exact_quot n p, a.range.surjective n p⟩
  rintro _ ⟨p,rfl⟩ n
  have z y : y = (0 : (a.range.quot.obj n).pt (p.map i)) := by
    obtain ⟨x,rfl⟩ := a.range.surjective n (p.map i) y
    exact (a.exact_quot n _ x).mpr ((B.pull_uncut c n p).2 x)
  exact ⟨fun x y => (z x).trans (z y).symm⟩

/-- Restriction to a closed complement identifies the right map in LES. -/
lemma restriction (h : Lip i a b) {k : Z ⟶ X} (e : etale.ClosedEmbed k)
    (hc : ∀ p : etale.Pt X, p.Hit k ↔ ¬ p.Hit i) (m) :
    ∃ r : ((B.pull k).H m).Q ≃ₗ[ℚ_[ℓ]] (C.H m).Q,
      ∀ x, r ((B.pullH k m).Q x) = (b.H m).Q x := by
  have s : C.Supported k := fun n p hp =>
    h.off p (by by_contra hi; exact hp ((hc p).mpr hi)) n
  have u : (b.pull k).Bijective := by
    intro n q
    have z := h.support n (q.map k) ((hc _).mp (q.hit k))
    refine ⟨(injective_iff_map_eq_zero _).mpr (fun y hy => ?_), h.ses.surj n (q.map k)⟩
    obtain ⟨x,rfl⟩ := (h.ses.exact n (q.map k) y).mp hy
    rw [z.allEq x 0, map_zero]
  let r := LinearEquiv.ofBijective _ (e.pullH_adic s m).Q
  refine ⟨(LinearEquiv.ofBijective _ (u.H m).Q).trans r.symm, fun x => r.symm_apply_eq.mpr ?_⟩
  have t := congrArg Tower.Hom.Q (b.pullH k m)
  rw [Tower.Hom.comp_Q,Tower.Hom.comp_Q] at t
  exact DFunLike.congr_fun t.symm x

variable [ProperAdic] [IsAlgClosed K]
    (inv : InvertibleOn (spec K) ℓ) {x : X ⟶ spec K} (hx : Proper x)
    (h : Lip i a b)
include inv hx h

lemma injective (m) (d : ∀ r, r+1=m → ∀ y, (h.ses.δ r).Q y = 0) :
    Injective (a.H m).Q := by
  cases m with
  | zero => exact h.ses.injective.Q
  | succ m =>
    refine (injective_iff_map_eq_zero _).mpr (fun z hz => ?_)
    obtain ⟨y,rfl⟩ := ((h.ses.exact_left m).Q (h.right.finite_H hx inv m) z).mp hz
    exact d m rfl y

variable {k : Z ⟶ X} (e : etale.ClosedEmbed k)
    (hc : ∀ p : etale.Pt X, p.Hit k ↔ ¬ p.Hit i)
include e hc

lemma exact (m) : Function.Exact (a.H m).Q (B.pullH k m).Q := by
  obtain ⟨r,t⟩ := h.restriction e hc m
  intro z
  rw [← r.injective.eq_iff, t, map_zero]
  exact (h.ses.exact_middle m).Q (h.left.finite_H hx inv m) z

lemma surj_iff (m) :
    Surjective (B.pullH k m).Q ↔ ∀ y, (h.ses.δ m).Q y = 0 := by
  obtain ⟨r,t⟩ := h.restriction e hc m
  simp only [((h.ses.exact_right m).Q (h.mid.finite_H hx inv m)) _]
  rw [r.surjective.forall]
  simp only [Set.mem_range, ← t, r.injective.eq_iff]
  rfl

end Lip

lemma Hom.pull_Q (g : Y ⟶ X) (a : A.Hom B) (m z) :
    (B.pullH g m).Q ((a.H m).Q z) =
    ((a.pull g).H m).Q ((A.pullH g m).Q z) := by
  have e := congrArg Tower.Hom.Q (a.pullH g m)
  rw [Tower.Hom.comp_Q, Tower.Hom.comp_Q] at e
  exact DFunLike.congr_fun e z

end Adic

namespace RAdic
open Adic HTheory

variable [Concrete] [ProperBC] [ProperAdic] [IsAlgClosed K]

public lemma mv (inv : InvertibleOn (spec K) ℓ) (c : Chern K ℓ)
    {B E Z Y : Over (spec K)} (hy : Proper Y.hom) (hb : Proper B.hom)
    {π : B ⟶ Y} {i : Z ⟶ Y} {j : E ⟶ B} {p : E ⟶ Z}
    (sq : IsPullback j.left p.left π.left i.left)
    (hp : Proper π.left) (hi : ClosedImm i.left)
    (iso : IsoOver π.left (Set.range (ptMap i.left))ᶜ)
    (surj : ∀ n, Surjective ((theory c).pull j n))
    (inj : ∀ n, Injective ((theory c).pull p n)) :
    (theory c).Descent π j p := by
  have := hy.finiteType.noetherian
  have := hb.finiteType.noetherian
  let u := (Y.left.onSet (Set.range (ptMap i.left))ᶜ).ι
  have hu : OpenImm u := openImm_onSet hi.pt.isClosed_range.isOpen_compl
  have r : Set.range (ptMap u) = _ := range_ptMap_onSet _
  rw [← r] at iso
  let A := Adic.unit ℓ etale Y.left
  obtain ⟨L,C,a,b,h⟩ := Lip.exists_lip (B := A) hu (good_unit ..)
  have sq' := pb.isPullback u π.left
  have h' := h.base sq'
  have ei := closedEmbed hi
  have ej := closedEmbed (hi.base sq.flip)
  have hc (q : etale.Pt Y.left) : q.Hit i.left ↔ ¬ q.Hit u := by
    rw [Pt.hit_immersion hi.immersion, Pt.hit_open hu,r,Set.mem_compl_iff,not_not]
  have hc' (q : etale.Pt _) : Pt.Hit q j.left ↔ ¬ q.Hit (pb.snd u π.left) := by
    rw [Pt.hit_base sq.flip,Pt.hit_base sq']
    exact hc _
  have k n : Bijective (L.pullH π.left n).Q :=
    Tower.Hom.Bijective.Q (fun m => Sh.compact_iso (inv.pull Y.hom) hp hu iso
      (h.support m) (L.killed m) n)
  have d n := (h'.surj_iff inv hb ej hc' n).mp (surj n)
  have s n : Surjective ((theory c).pull i n) := by
    refine (h.surj_iff inv hy ei hc n).mpr (fun y => (k _).1 ?_)
    rw [map_zero]
    have t := congrArg Tower.Hom.Q (h.ses.pullH π.left n)
    rw [Tower.Hom.comp_Q,Tower.Hom.comp_Q] at t
    exact (DFunLike.congr_fun t y).trans (d n _)
  have e : j ≫ π = p ≫ i := Over.OverMorphism.ext sq.w
  have comm n x : (theory c).pull j n ((theory c).pull π n x) =
      (theory c).pull p n ((theory c).pull i n x) := by
    rw [← pull_comp_apply,e,pull_comp_apply]
  constructor
  · intro n
    refine (injective_iff_map_eq_zero _).mpr (fun x hx => ?_)
    have hz : (theory c).pull i n x = 0 := inj n (by rw [← comm,hx,map_zero,map_zero])
    obtain ⟨z,rfl⟩ := (h.exact inv hy ei hc n x).mp hz
    have : z = 0 := by
      apply (k n).1
      apply h'.injective inv hb n (fun r _ => d r)
      rw [← Hom.pull_Q,map_zero,map_zero]
      exact hx
    rw [this,map_zero]
  · intro n x z g
    obtain ⟨y,rfl⟩ := s n z
    have hz : (theory c).pull j n (x - (theory c).pull π n y) = 0 := by
      rw [map_sub,comm,g,sub_self]
    obtain ⟨w,ew⟩ := (h'.exact inv hb ej hc' n _).mp hz
    obtain ⟨v,rfl⟩ := (k n).2 w
    rw [← Hom.pull_Q] at ew
    exact ⟨(a.H n).Q v + y, by rw [map_add]; exact eq_sub_iff_add_eq.mp ew⟩

end RAdic

namespace Adic

lemma small_off [IsScheme X] [IrreducibleSpace X.Pt]
    {d : ℕ} (e : dim X = d) {s : Set X.Pt} (o : IsOpen s) (ne : s.Nonempty)
    {x : X.Pt} (hx : x ∉ s) (m : ℕ) (hm : 2*d ≤ m+1) :
    2 * dimCl x < (m : ℕ∞) := by
  have := pt_quasiSober X
  have g := genericPoint_spec X.Pt
  have hg := (g.mem_open_set_iff o).mpr (by rwa [Set.univ_inter])
  have t : genericPoint X.Pt < x :=
    lt_iff_le_not_ge.mpr
      ⟨g.specializes (Set.mem_univ x), fun h => hx (Specializes.mem_open h o hg)⟩
  have gdim : dimCl (genericPoint X.Pt) ≤ (d : ℕ∞) :=
    WithBot.coe_le_coe.mp (by simpa [e] using dimCl_le_dim (genericPoint X.Pt))
  have := (dimCl_add_one_le t).trans gdim
  generalize dimCl x = z at *
  induction z with
  | top => simp at this
  | coe k =>
    have : k+1 ≤ d := by exact_mod_cast this
    exact_mod_cast show 2*k < m by omega

lemma Lip.top [ProperAdic] [ProperConstructible] [IsAlgClosed K]
    (inv : InvertibleOn (spec K) ℓ)
    {A B C : Adic ℓ etale X} {a : A.Hom B} {b : B.Hom C}
    [IrreducibleSpace X.Pt] {x : X ⟶ spec K} (hx : Proper x)
    {d : ℕ} (ed : dim X = d) {i : U ⟶ X} [Nonempty U.Pt] (hi : OpenImm i)
    (h : Lip i a b) :
    Bijective (a.H (2*d)).Q := by
  have := hx.finiteType.noetherian
  have van (m : ℕ) (hm : 2*d ≤ m+1) : Subsingleton (C.H m).Q :=
    Tower.zero_Q _ (fun n => ProperConstructible.vanish hx inv
      (C.killed n) (h.right.constructible n) m
      (fun p t => small_off ed hi.pt.isOpen_range (Set.range_nonempty _)
        (fun hp => not_nontrivial_iff_subsingleton.mpr
          (h.off p ((Pt.hit_open hi).mpr hp) n) t)
        m hm))
  refine ⟨h.injective inv hx _ (fun m e y => ?_), fun z => ?_⟩
  · rw [(van m e.ge).allEq y 0, map_zero]
  · exact ((h.ses.exact_middle (2*d)).Q (h.left.finite_H hx inv (2*d)) z).mp
      ((van _ (Nat.le_succ _)).allEq _ _)

lemma compact_injective [ProperBC] [Concrete] [IsScheme Y]
    [IsScheme V] [ConnectedSpace V.Pt] (inv : InvertibleOn Y ℓ)
    {f : X ⟶ Y} {j : V ⟶ Y} (hf : Proper f) (hj : OpenImm j)
    {v : U ⟶ X} {g : U ⟶ V} (sq : IsPullback v g f j)
    (hg : FiniteMap g) (he : Etale g) (hs : Surjective (ptMap g))
    {A : Adic ℓ etale Y} (s : A.Supported j) (m) :
    Injective (A.pullH f m).Q := by
  obtain ⟨d,hd,t⟩ := Sh.compact_kernel inv hf hj sq hg he hs
  refine (injective_iff_map_eq_zero _).mpr (fun x hx => ?_)
  obtain ⟨r,x,rfl,h⟩ := (A.pullH f m).clear_kernel hx
  have zero : d • x = 0 := Tower.lim.ext' fun n => by
    rw [Tower.lim.nsmul_val]
    exact t (s n) (A.killed n) m _ (congrArg (fun y => y.val n) h)
  have : (d : ℚ_[ℓ]) • ((A.H m).of x) = 0 := by
    rw [Nat.cast_smul_eq_nsmul,← map_nsmul,zero,map_zero]
  rw [(smul_eq_zero.mp this).resolve_left (by exact_mod_cast hd.ne'), smul_zero]

end Adic

open Adic HTheory

public lemma RAdic.top [Concrete] [ProperAdic] [ProperConstructible] [ProperBC] [IsAlgClosed K]
    (inv : InvertibleOn (spec K) ℓ)
    {X Y : Over (spec K)} {d : ℕ} (hx : IntegralProper X d) (hy : IntegralProper Y d)
    {f : X ⟶ Y} (hp : Proper f.left) (hf : GenericCover f.left) :
    Injective (RAdic.pull etale ℓ f.left (2*d)) := by
  obtain ⟨U,V,i,g,j,hj,_,sq,hg,he,hs⟩ := hf
  have := hy.proper.finiteType.noetherian
  have := hx.irreducible
  have := hy.irreducible
  have := hj.locNoetherian
  have := hj.pt.irreducibleSpace
  have := hs.nonempty
  obtain ⟨A,C,a,b,h⟩ := Lip.exists_lip hj (good_unit ℓ etale Y.left)
  have h' := h.base sq.flip
  have k := compact_injective (inv.pull Y.hom) hp hj sq hg he hs h.support (2*d)
  refine (injective_iff_map_eq_zero _).mpr (fun y e => ?_)
  obtain ⟨z,rfl⟩ := (h.top inv hy.proper hy.dim_eq hj).2 y
  have : z = 0 := by
    apply k
    apply (h'.top inv hx.proper hx.dim_eq (hj.base sq.flip)).1
    rw [map_zero,map_zero, ← Hom.pull_Q]
    exact e
  rw [this,map_zero]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
