module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FiTest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rep


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

section
open Filter
variable {P : Type*} [Category* P] [Preadditive P]
variable {I W T : Type} [Finite I] [LinearOrder I]
variable [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {r : RayData I W T} {X Y : Sh I T (Obj P)}
variable (hx : IsPMat r X) (hy : IsPMat r Y)

open scoped Cut
include hx hy

private lemma stitch {p : T → Prop} (hp : ∀ᶠ d in r.high, p d)
    (a : ∀ d, p d → ((Γ X).obj d ⟶ (Γ Y).obj d))
    (nat : ∀ {d e} (hd : p d) (he : p e) (h : d ⟶ e),
      (Γ X).map h ≫ a e he = a d hd ≫ (Γ Y).map h) :
    ∃ f : X ⟶ Y, ∀ d (hd : p d), (Γmap f).app d = a d hd := by
  obtain ⟨f,hf⟩ := hx.toIsSheaf.sat_lift_high (d := 0) hy.toIsSheaf hp
    (fun d hd => a d hd ≫ (Γ Y).map (homOfLE (by simp))) fun hd he h => by
      rw [← Category.assoc, nat hd he, Category.assoc, Category.assoc,
        ← Functor.map_comp, ← Functor.map_comp]
      rfl
  refine ⟨f.nat, fun d hd => ?_⟩
  change f.Γ.app d d (by simp) = _
  rw [← f.Γ.post le_rfl (homOfLE (show d + 0 ≤ d by simp)), hf d hd,
    Category.assoc, ← Functor.map_comp]
  simp

end

namespace P2.Txn
universe h
variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
variable {T U V : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]

variable {X X₁ : Sh I T (Obj P)} {Y Y₁ : Sh J U (Obj Q)} {Z Z₁ : Sh K V (Obj R)}
variable {F : P ⥤ Q} [F.Additive] {G : Q ⥤ R} [G.Additive] {H : P ⥤ R} [hadd : H.Additive]
variable {τ : TMap T U} {σ : TMap U V}
variable (S : Txn (Obj.change F) τ X Y) (S₁ : Txn (Obj.change F) τ X₁ Y₁)
    (M : Txn (Obj.change G) σ Y Z) (M₁ : Txn (Obj.change G) σ Y₁ Z₁)

variable {t t₁ : T} {x x₁ : P}
variable (r : RepAt X t x) (r₁ : RepAt X₁ t₁ x₁)

lemma trans_same_chain : (S.trans M).Same (S.chain M) :=
  Same.change (S.trans M) (Obj.change_comp F G).symm

lemma viaTxn_send_trans {L : Txn (Obj.change H) (τ.trans σ) X Z}
    {L₁ : Txn (Obj.change H) (τ.trans σ) X₁ Z₁}
    (h : (S.trans M).Same L) (h₁ : (S₁.trans M₁).Same L₁)
    (e : F ⋙ G = H)
    {f : _} {g : _}
    (hs : (Obj.change G).map f ≫ (M₁.app (τ t₁)).hom = (M.app (τ t)).hom ≫ g) :
    HEq (G.map ((r.viaTxn S).send (r₁.viaTxn S₁) f))
      ((r.viaTxn L).send (r₁.viaTxn L₁) g) := by
  subst H
  rw [← (((trans_same_chain S M).symm.trans h).eq),
      ← (((trans_same_chain S₁ M₁).symm.trans h₁).eq),
      viaTxn_chain, viaTxn_chain]
  exact heq_of_eq (M.viaTxn_send M₁ _ _ hs).symm

lemma viaTxn_back (g : _) {a : x ⟶ x₁}
    (h : (r.viaTxn S).send (r₁.viaTxn S₁) g = F.map a) :
    (Obj.change F).map (r.back r₁ a) ≫ (S₁.app t₁).hom = (S.app t).hom ≫ g := by
  refine (((r.rel_viaTxn S).comp ((RepBy.send_eq ..).mp h)).inject ?_).symm
  simpa using ((r.rel_back r₁ a).change F).comp (r₁.rel_viaTxn S₁)

end P2.Txn

namespace P4.WX

variable {C : Context} {W : WX C} {p : Nat.Primes}

attribute [local instance] Vec.pushComp

private lemma testFi_red_eq {i : W.α} {m n} (e : m ≤ n) :
    (W.FiTest p i n ⋙ (probe% W p i n).sense.redOver e) = W.FiTest p i m :=
  @Vec.SamePush.eq _ _ _ _ _ _ _ _ (_) (_) (W.same_FiTest_red p i n e)

section VP

variable {X Y : W.vpG (.towerIntPlus _ p)}

lemma testFi_joint {f g : X ⟶ Y} (h : ∀ i n, (W.FiTest p i n).map f = (W.FiTest p i n).map g) :
    f = g := by
  refine VP.Hom.ext fun i => Proj.Hom.ext_matrix (Matrix.ext fun u v => ?_)
  exact C.R.redF_ext p fun n => congrArg (fun a => a.raw.matrix u v) (h i n)

private lemma matrix_congr {R : Type*} [Ring R] {S : Subring R} {x x' y y' : RawOver S}
    (hx : x = x') (hy : y = y')
    {f : x ⟶ y} {g : x' ⟶ y'} (e : HEq f g) : HEq f.raw.matrix g.raw.matrix := by
  subst x' y'
  cases e
  rfl

private lemma redMatrix_ext {M N : Type*} {f g : Matrix M N (C.R.Fi p)}
    (h : ∀ n, f.map (C.R.redF p n) = g.map (C.R.redF p n)) : f = g :=
  Matrix.ext fun i j => C.R.redF_ext p fun n => congrFun (congrFun (h n) i) j

lemma testFi_lift (a : ∀ i n, (W.FiTest p i n).obj X ⟶ (W.FiTest p i n).obj Y)
    (h : ∀ i {m n} (e : m ≤ n), HEq
      (((probe% W p i n).sense.redOver e).map (a i n))
      (a i m)) :
    ∃ f : X ⟶ Y, ∀ i n, (W.FiTest p i n).map f = a i n := by
  have hm (i) {m n} (e : m ≤ n) :
      (a i n).raw.matrix.map (C.R.red (pow_dvd_pow _ e)) = (a i m).raw.matrix := by
    have eq (X) := congrArg (fun F => F.obj X) (testFi_red_eq (W := W) (p := p) (i := i) e)
    exact eq_of_heq (matrix_congr (eq X) (eq Y) (h i e))
  let b i : Matrix (Y.raw i).shape (X.raw i).shape (C.R.Fi p) :=
    Matrix.of fun u v => C.R.mkFi p (fun n => (a i n).raw.matrix u v)
      (fun _ _ e => congrFun (congrFun (hm i e) u) v)
  have hb (i n) : (b i).map (C.R.redF p n) = (a i n).raw.matrix :=
    Matrix.ext fun _ _ => by simp only [b, Matrix.map_apply, Matrix.of_apply,Realization.redF_mkFi]
  let f (i) : X.raw i ⟶ Y.raw i := Raw.hom (b i)
    (redMatrix_ext fun n => by rw [Matrix.map_mul,hb]; exact (a i n).raw.right_matrix)
    (redMatrix_ext fun n => by rw [Matrix.map_mul,hb]; exact (a i n).raw.left_matrix)
  refine ⟨⟨f,?_,VP.good_any _⟩, fun i n => Proj.Hom.raw_ext (Proj.Hom.ext_matrix (hb i n))⟩
  intro i u v
  refine (C.R.mem_paletteFiPlus_live p (b i u v)).mpr fun n => ?_
  change (b i).map (C.R.redF p n) u v ∈ _
  rw [hb]
  exact (a i n).raw_over u v

end VP

lemma testFi_joint_obj {X Y : Obj (W.vpG (.towerIntPlus _ p))}
    (hx : (reps _).essImage X) (hy : (reps _).essImage Y)
    {f g : X ⟶ Y}
    (h : ∀ i n, (Obj.change (W.FiTest p i n)).map f = (Obj.change (W.FiTest p i n)).map g) :
    f = g := by
  obtain ⟨_, ⟨r⟩⟩ := RepBy.exists_repBy hx
  obtain ⟨_, ⟨s⟩⟩ := RepBy.exists_repBy hy
  apply (RepBy.send_inj r s).mp
  exact testFi_joint fun i n => by rw [← r.change_send, ← r.change_send, h]

namespace Tray.Solid

variable {x y : W.Tray} (hx : x.Solid) (hy : y.Solid)

local notation "D " p:max i:max n:max => (Sonde.tw (probe% W p i n) (dial W))
local notation "Sec " x:max p:max t:max => (Functor.obj (Γ (slotFi x p)) t)
local notation "Tst " x:max p:max i:max n:max t:max =>
  (Functor.obj (Γ (probeSlot x (probe% W p i n))) ((D p i n) t))

def Sqr {t u : W.T} (f : Sec x p t ⟶ Sec y p u)
    (a : ∀ i n, Tst x p i n t ⟶ Tst y p i n u) :=
  ∀ i n, (Obj.change (W.FiTest p i n)).map f ≫ ((hy.testFi p i n).app u).hom =
    ((hx.testFi p i n).app t).hom ≫ a i n

lemma sqr_lift {t u : W.T} (ht : (reps _).essImage (Sec x p t))
    (hu : (reps _).essImage (Sec y p u))
    (a : ∀ i n, Tst x p i n t ⟶ Tst y p i n u)
    (h : ∀ i {m n} (e : m ≤ n),
      (Obj.change ((probe% W p i n).sense.redOver e)).map (a i n) ≫
        ((hy.redSlot (probe% W p i n) e).app _).hom =
      ((hx.redSlot (probe% W p i n) e).app _).hom ≫ a i m) :
    ∃ f, Sqr hx hy f a := by
  obtain ⟨_, ⟨r⟩⟩ := RepBy.exists_repBy ht
  obtain ⟨_, ⟨s⟩⟩ := RepBy.exists_repBy hu
  obtain ⟨b,hb⟩ := testFi_lift
    (fun i n => (r.viaTxn (hx.testFi p i n)).send (s.viaTxn (hy.testFi p i n)) (a i n))
    (fun i {m n} e => Txn.viaTxn_send_trans (hadd := inferInstanceAs (W.FiTest p i m).Additive) _ _ _ _ r s
      (hx.testFi_red p i e) (hy.testFi_red p i e)
      (testFi_red_eq (W := W) (p := p) (i := i) e) (h i e))
  exact ⟨r.back s b,fun i n => Txn.viaTxn_back _ _ r s _ (hb i n).symm⟩

lemma of_sqr {t u : W.T} (ht : (reps _).essImage (Sec x p t))
    (hu : (reps _).essImage (Sec y p u))
    (a : ∀ i n, Tst x p i n t ⟶ Tst y p i n u)
    {f g} (hf : Sqr hx hy f a) (hg : Sqr hx hy g a) :
    f = g :=
  testFi_joint_obj ht hu fun i n => (cancel_mono ((hy.testFi p i n).app u).hom).mp
    ((hf i n).trans (hg i n).symm)

lemma sqr_pre {s t u : W.T} (k : s ≤ t) {f : Sec x p t ⟶ Sec y p u} {a}
    (hf : Sqr hx hy f a) :
    Sqr hx hy ((Γ _).map (homOfLE k) ≫ f)
      (fun i n => (Γ _).map (homOfLE ((D p i n).monotone k)) ≫ a i n) := by
  intro i n
  rw [Functor.map_comp_assoc, hf, Txn.naturality_assoc]

lemma sqr_post {s t u : W.T} (k : t ≤ u) {f : Sec x p s ⟶ Sec y p t} {a}
    (hf : Sqr hx hy f a) :
    Sqr hx hy (f ≫ (Γ _).map (homOfLE k))
      (fun i n => a i n ≫ (Γ _).map (homOfLE ((D p i n).monotone k))) := by
  intro i n
  rw [Functor.map_comp_assoc, Txn.naturality, ← Category.assoc, hf, Category.assoc]

open scoped Cut
open Filter

include hx in
lemma pmFi (p : Nat.Primes) : IsPMat W.rays (x.slotFi p) :=
  (hx.blank.more (Glass.towerIntPlus _ p)).pm

theorem sqr_lift_nat (g : ∀ i n, x.probeSlot (probe% W p i n) ⟶ y.probeSlot (probe% W p i n))
    (h : ∀ i {m n} (e : m ≤ n), (hx.redSlot (probe% W p i n) e).NatRel
      (hy.redSlot (probe% W p i n) e) (g i n) (g i m)) :
    ∃ f, ∀ i n, (hx.testFi p i n).NatRel (hy.testFi p i n) f (g i n) := by
  have r := ((hx.pmFi p).repr_high.and (hy.pmFi p).repr_high)
  let a (t) (i) (n) := (Γmap (g i n)).app ((D p i n) t)
  choose b hb using fun t (ht : (reps _).essImage (Sec x p t) ∧ (reps _).essImage (Sec y p t)) =>
    sqr_lift hx hy ht.1 ht.2 (a t) (fun i {_ _} e => (h i e).comm _)
  obtain ⟨f,hf⟩ := stitch (hx.pmFi p) (hy.pmFi p) r b (by
    intro s t hs ht k
    apply of_sqr hx hy hs.1 ht.2 _ (sqr_pre hx hy k.le (hb t ht))
    intro i n
    dsimp only [a]
    rw [NatTrans.naturality]
    exact sqr_post hx hy k.le (hb s hs) i n)
  refine ⟨f, fun i n => Txn.natRel_high ((probe% W p i n).rays_tw W.dial)
    (hy.scan.pmSense _).toIsWeak ?_⟩
  filter_upwards [r] with t ht
  rw [hf t ht]
  exact hb t ht i n

theorem sqr_ext {d : W.T} {f g : Sat (x.slotFi p) (y.slotFi p) d}
    {e : W.α → ℕ → STw p W.I} (a : ∀ i n, Sat (x.probeSlot (probe% W p i n)) (y.probeSlot (probe% W p i n)) (e i n))
    (hf : ∀ i n, (hx.testFi p i n).Rel (hy.testFi p i n) f (a i n))
    (hg : ∀ i n, (hx.testFi p i n).Rel (hy.testFi p i n) g (a i n)) :
    f = g := by
  apply Sat.ext_Γ_high (hx.pmFi p).toIsSheaf (hy.pmFi p).toIsSheaf
  filter_upwards [(hx.pmFi p).repr_high, (W.rays.high_shift d).eventually (hy.pmFi p).repr_high]
    with t ht hu
  exact of_sqr hx hy ht hu _ (fun i n => (hf i n).comm _ _ le_rfl)
    (fun i n => (hg i n).comm _ _ le_rfl)


lemma eq_of_testFi {u v : Pt (x.slotFi p)} (deg : u.deg = v.deg)
    (h : ∀ i n, (hx.testFi p i n).pt u = (hx.testFi p i n).pt v) :
    u = v := by
  refine Pt.eq_of_le ((Pt.Flow.id _).ge_of_high (hx.pmFi p).toIsWeak deg.le ?_) deg
  filter_upwards [(hx.pmFi p).repr_high] with d hd
  intro hv
  let hu : u.deg ≤ d := deg.le.trans hv
  suffices e : u.raise hu = v.raise hv from (u.le_raise hu).trans e.le
  apply Pt.mk_eq_mk.mpr
  apply Vec.ext
  apply testFi_joint_obj ⟨vunit _, ⟨Iso.refl _⟩⟩ hd
  intro i n
  have e := Pt.eq_of_common ((hx.testFi p i n).pt_mono (u.le_raise hu))
    ((h i n).le.trans ((hx.testFi p i n).pt_mono (v.le_raise hv))) rfl
  rw [← cancel_epi (Vec.pushIso _).hom, ← Vec.hom_push, ← Vec.hom_push]
  exact (cancel_mono ((hx.testFi p i n).app d).hom).mp
    (congrArg Vec.hom (Pt.mk_eq_mk.mp e))

end Tray.Solid
end P4.WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
