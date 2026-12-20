module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Isogeny
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Sec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Character
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Frame
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.RigidSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.DescSection
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange

/-!
# Descent character

Suppose f : A → B, K maps into ker f, and a line L on B pulls back
to the trivial class along f. Choose a frame t of the pullback.

We show t(x+k)/t(x) gives a character on K (using rigidity of A).
This depends only on the class L; and when f is faithfully flat
and K = ker f, the character remembers the class.
-/

@[expose] public noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

variable {S T : Scheme.{0}} {A B K : AGp S}

/-- Translation law of a raw unit. -/
def Translates (i : K ⟶ A) (t : A.alg.X.Rawˣ) (c : Γ(K.alg.X, ⊤)ˣ) : Prop :=
  ∀ {X : Scheme} {s : X ⟶ S} (x : Sec A s) (k : Sec K s),
    (x + Sec.map i k).hom.rawUnitMap t / x.hom.rawUnitMap t =
      k.hom.rawUnitMap (K.alg.X.rawΓ c)

/-- Descent character c of a line class. -/
def DescChar (i : K ⟶ A) (f : A ⟶ B) (L : B.alg.X.Pic) (c : Γ(K.alg.X, ⊤)ˣ) : Prop :=
  ∃ (M : B.alg.X.Line) (t : A.alg.X.Rawˣ),
    B.alg.X.pic M = L ∧ A.alg.X.principalLine t = f.alg.hom.lineMap M ∧ Translates i t c

variable {i : K ⟶ A} {f : A ⟶ B} {L N : B.alg.X.Pic} {c d : Γ(K.alg.X, ⊤)ˣ}

lemma Translates.isChar {t} (h : Translates i t c) : IsChar K c := by
  have add {X : Scheme} {s : X ⟶ S} (k l : Sec K s) :
      (k+l).hom.unitMap c = k.hom.unitMap c * l.hom.unitMap c := by
    apply X.rawΓ_injective
    rw [map_mul, ← Scheme.Hom.rawUnitMap_rawΓ, ← Scheme.Hom.rawUnitMap_rawΓ,
      ← Scheme.Hom.rawUnitMap_rawΓ, ← h 0 (k+l), ← h 0 k, ← h (0+Sec.map i k) l,
      map_add, ← add_assoc]
    rw [mul_comm, div_mul_div_cancel]
  constructor
  · intro R _ s
    have e : (Sec.ofPt (0 : K.pt s)).hom.unitMap c = 1 := by
      rw [map_zero]
      have h := add (0 : Sec K s.hom) 0
      rw [add_zero] at h
      exact mul_eq_left.mp h.symm
    exact (congrArg Sp.global.symm (congrArg Units.val e)).trans (map_one _)
  · intro R _ s x y
    have e := add (Sec.ofPt x) (Sec.ofPt y)
    rw [← map_add] at e
    exact (congrArg Sp.global.symm (congrArg Units.val e)).trans (map_mul _ _ _)

lemma DescChar.isChar (h : DescChar i f L c) : IsChar K c := by
  obtain ⟨_,_,_,_,h⟩ := h
  exact h.isChar

namespace DescChar

lemma sub (h : DescChar i f L c) (g : DescChar i f N d) : DescChar i f (L - N) (c / d) := by
  obtain ⟨M,t,rfl,e,h⟩ := h
  obtain ⟨P,u,rfl,a,g⟩ := g
  refine ⟨M/P,t/u,rfl, by rw [map_div,e,a,map_div], fun x k => ?_⟩
  rw [map_div,map_div,map_div,map_div,div_div_div_comm,h x k,g x k]

lemma zero : DescChar i f 0 1 :=
  ⟨1,1,rfl,by simp,fun _ _ => by simp⟩

lemma natural (h : DescChar i f L c)
    {u : T ⟶ S} {A' B' K' : AGp T} {i' : K' ⟶ A'} {f' : A' ⟶ B'}
    (k : HomRel K' K u) (a : HomRel A' A u) (b : HomRel B' B u)
    (e : i'.alg.hom ≫ a.hom = k.hom ≫ i.alg.hom)
    (j : f'.alg.hom ≫ b.hom = a.hom ≫ f.alg.hom) :
    DescChar i' f' (b.hom.picMap L) (k.hom.unitMap c) := by
  obtain ⟨M,t,rfl,ht,h⟩ := h
  refine ⟨b.hom.lineMap M, a.hom.rawUnitMap t, rfl, ?_, fun x z => ?_⟩
  · rw [Scheme.Hom.principal_rawUnitMap, ht, ← MonoidHom.comp_apply,
      ← Scheme.Hom.comp_lineMap, ← j, Scheme.Hom.comp_lineMap, MonoidHom.comp_apply]
  · have p : a.push rfl (Sec.map i' z) = Sec.map i (k.push rfl z) := by
      ext1
      simp only [Sec.map_hom, HomRel.push_hom, Category.assoc, e]
    have q := h (a.push rfl x) (k.push rfl z)
    rw [← p, ← map_add] at q
    rw [Scheme.Hom.rawUnitMap_comp, Scheme.Hom.rawUnitMap_comp,
      ← Scheme.Hom.rawUnitMap_rawΓ, Scheme.Hom.rawUnitMap_comp]
    exact q

lemma base (h : DescChar i f L c)
    {u : T ⟶ S} {A' B' K' : AGp T} {i' : K' ⟶ A'} {f' : A' ⟶ B'}
    {k : Cart u K' K} {a : Cart u A' A} {b : Cart u B' B}
    (e : k.Comm a i' i) (j : a.Comm b f' f) :
    DescChar i' f' (b.alg.hom.picMap L) (k.alg.hom.unitMap c) :=
  h.natural (.ofCart k) (.ofCart a) (.ofCart b) e j

lemma pull (h : DescChar i f L c) {A' B' K' : AGp S} {i' : K' ⟶ A'} {f' : A' ⟶ B'}
    (k : K' ⟶ K) (a : A' ⟶ A) (b : B' ⟶ B)
    (e : i' ≫ a = k ≫ i) (j : f' ≫ b = a ≫ f) :
    DescChar i' f' (b.alg.hom.picMap L) (k.alg.hom.unitMap c) :=
  h.natural (.ofHom k) (.ofHom a) (.ofHom b)
    (by simp only [HomRel.ofHom_hom, ← SFT.comp_hom, ← comp_alg, e])
    (by simp only [HomRel.ofHom_hom, ← SFT.comp_hom, ← comp_alg, j])

end DescChar

lemma _root_.OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.Sec.zero_sec_hom {s : T ⟶ S} :
    (0 : Sec A s).hom = s ≫ A.zeroHom.hom := by
  have h := congrArg Sec.hom (Sec.map_zeroHom (B := A) (0 : Sec A s))
  rw [Sec.map_hom, zero_alg, SFT.comp_hom] at h
  rw [← h, ← Category.assoc, show A.alg.toBase.hom = A.alg.π from rfl, Sec.over]

lemma IsKernel.exact_sec (h : IsKernel i f) {s : T ⟶ S} (x : Sec A s) :
    Sec.map f x = 0 ↔ ∃ k, Sec.map i k = x := by
  constructor
  · intro hx
    have e := congrArg Sec.hom hx
    rw [Sec.map_hom, Sec.zero_sec_hom] at e
    exact ⟨⟨h.pb.lift _ _ e,h.pb.lift_snd ..⟩,Sec.ext (h.pb.lift_fst ..)⟩
  · rintro ⟨k,rfl⟩
    rw [← Sec.map_comp,h.comp,Sec.map_zeroHom]

lemma IsKernel.inj_sec (h : IsKernel i f) {s : T ⟶ S} :
    Function.Injective (Sec.map (s := s) i) := by
  have := h.closed
  intro x y e
  exact Sec.ext ((cancel_mono i.alg.hom).mp (congrArg Sec.hom e))

namespace DescChar

lemma eq_zero [Flat f.alg.hom] [Surjective f.alg.hom] (hi : IsKernel i f)
    (h : DescChar i f L 1) : L = 0 := by
  obtain ⟨M,t,rfl,he,h⟩ := h
  have ht : (f.alg.hom.lineMap M).Reg t.val := he ▸ A.alg.X.reg_principalLine t
  let p := pullback.fst f.alg.hom f.alg.hom
  let q := pullback.snd f.alg.hom f.alg.hom
  have eqn : p ≫ f.alg.hom = q ≫ f.alg.hom := pullback.condition
  let x : Sec A (p ≫ A.alg.π) := ⟨p,rfl⟩
  let y : Sec A (p ≫ A.alg.π) := ⟨q,by
    rw [← f.alg.over, ← Category.assoc, ← Category.assoc, eqn]⟩
  obtain ⟨k,hk⟩ := (hi.exact_sec (x-y)).mp
    (by rw [map_sub]; exact sub_eq_zero.mpr (Sec.ext eqn))
  have hxy := h y k
  rw [hk, add_sub_cancel, map_one, map_one, div_eq_one] at hxy
  obtain ⟨u,hu,-⟩ := f.alg.hom.fpqc_frame ht (congrArg Units.val hxy)
  rw [hu.eq_principalLine, Scheme.pic_principalLine]

lemma injective [Flat f.alg.hom] [Surjective f.alg.hom] (hi : IsKernel i f)
    (h : DescChar i f L c) (g : DescChar i f N c) : L = N := by
  apply sub_eq_zero.mp
  apply eq_zero hi
  simpa only [div_self'] using h.sub g

private lemma over_shift (hi : i ≫ f = 0) {s : T ⟶ S} (x : Sec A s) (k : Sec K s) :
    (x + Sec.map i k).hom ≫ f.alg.hom = x.hom ≫ f.alg.hom := by
  rw [← Sec.map_hom, map_add, ← Sec.map_comp, hi, Sec.map_zeroHom, add_zero, Sec.map_hom]

variable [RigidTheory] [IsLocallyNoetherian S]

lemma eq_one (hA : A.AbVar) (hi : i ≫ f = 0) (h : DescChar i f 0 c) : c = 1 := by
  obtain ⟨M,t,hM,ht,h⟩ := h
  obtain ⟨u,rfl⟩ := Scheme.exists_principalLine hM
  obtain ⟨v,hv⟩ := A.alg.π.exists_rawΓ (RigidTheory.appTop hA)
    (u := t / f.alg.hom.rawUnitMap u) (by rw [map_div,Scheme.Hom.principal_rawUnitMap,
      div_eq_one,ht])
  rw [eq_div_iff_mul_eq'] at hv
  subst t
  have e := h 0 (Sec.identity K)
  rw [map_mul,map_mul] at e
  simp only [Scheme.Hom.rawUnitMap_comp, Sec.over, over_shift hi, div_self',
    Sec.identity_hom, Scheme.rawUnitMap_id] at e
  exact K.alg.X.rawΓ_injective (e.symm.trans (map_one _).symm)

lemma unique (hA : A.AbVar) (hi : i ≫ f = 0)
    (h : DescChar i f L c) (g : DescChar i f L d) : c = d := by
  apply div_eq_one.mp
  apply eq_one hA hi
  simpa only [sub_self] using h.sub g

lemma exists_translates (hA : A.AbVar) (hi : i ≫ f = 0) {M : B.alg.X.Line}
    {t : A.alg.X.Rawˣ} (ht : A.alg.X.principalLine t = f.alg.hom.lineMap M) :
    ∃ c, Translates i t c := by
  have := LocallyOfFiniteType.isLocallyNoetherian K.alg.π
  let X := pullback A.alg.π K.alg.π
  let s : X ⟶ S := pullback.snd _ _ ≫ K.alg.π
  let x : Sec A s := ⟨pullback.fst _ _, pullback.condition⟩
  let k : Sec K s := ⟨pullback.snd _ _, rfl⟩
  have hh : Function.Bijective k.hom.appTop := RigidTheory.appTop (hA.baseChange K.alg.π)
  have e : X.principalLine ((x + Sec.map i k).hom.rawUnitMap t / x.hom.rawUnitMap t) = 1 := by
    rw [map_div, div_eq_one, Scheme.Hom.principal_rawUnitMap, Scheme.Hom.principal_rawUnitMap,
      ht, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap,
      ← Scheme.Hom.comp_lineMap, over_shift hi]
  obtain ⟨c,hc⟩ := k.hom.exists_rawΓ hh e
  use c
  intro Y s' y l
  let j := pullback.lift y.hom l.hom (y.over.trans l.over.symm)
  have hj : j ≫ s = s' := by unfold s; rw [pullback.lift_snd_assoc, l.over]
  rw [← show Sec.pull j hj x = y from Sec.ext (pullback.lift_fst ..),
      ← show Sec.pull j hj k = l from Sec.ext (pullback.lift_snd ..)]
  rw [← Sec.pull_map, ← map_add]
  simp only [Sec.pull_hom, ← Scheme.Hom.rawUnitMap_comp]
  rw [hc,map_div]

lemma for_frame (hA : A.AbVar) (hi : i ≫ f = 0)
    {M : B.alg.X.Line} (h : DescChar i f (B.alg.X.pic M) c) {t : A.alg.X.Rawˣ}
    (ht : (f.alg.hom.lineMap M).Reg t.val) :
    Translates i t c := by
  obtain ⟨d,hd⟩ := exists_translates hA hi ht.eq_principalLine.symm
  have eq := h.unique hA hi ⟨M,t,rfl, ht.eq_principalLine.symm, hd⟩
  rwa [eq]

lemma exists_of_pic (hA : A.AbVar) (hi : i ≫ f = 0)
    (h : f.alg.hom.picMap L = 0) :
    ∃ c, DescChar i f L c := by
  obtain ⟨M,rfl⟩ := B.alg.X.pic_surjective L
  rw [Scheme.Hom.picMap_pic] at h
  obtain ⟨t,ht⟩ := Scheme.exists_principalLine h
  obtain ⟨c,hc⟩ := exists_translates hA hi ht
  exact ⟨c,M,t,rfl,ht,hc⟩

end DescChar
end OAI.NumberTheory.Transcendence.AGp
