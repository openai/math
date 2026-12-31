module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Gm
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafStep
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Lisse
import OAI.AlgebraicGeometry.Langlands.KummerRoots
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Pre
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Frob
import OAI.NumberTheory.Langlands.AG.Smooth
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.FieldTheory.Finite.Basic

/-!
# Sheaves from an Artin–Schreier equation
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
open CategoryTheory NumberTheory.Langlands.AG Space Gm Site

set_option autoImplicit false

variable (p : ℕ) [Fact p.Prime]

structure Spell (X : Spc) where
  a : Func X
  zero : (p : Func X) = 0

namespace Spell

variable {K : Type} [Field K] [IsAlgClosed K]
open Polynomial in
private lemma monicAS {R : Type} [CommRing R] [Nontrivial R] (a : R) :
    Monic (Polynomial.X^p - Polynomial.X - C a) ∧
    (Polynomial.X^p - Polynomial.X - C a).degree = (p : WithBot ℕ) := by
  have h : (Polynomial.X + C a).degree < (p : WithBot ℕ) := by
    rw [degree_X_add_C]; exact_mod_cast (Fact.out (p := p.Prime)).one_lt
  rw [sub_sub]
  refine ⟨monic_X_pow_sub h, ?_⟩
  rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
  rwa [degree_X_pow]

open Classical in
def seed (a : K) : K := if h : ∃ y, y^p - y = a then h.choose else 0

open Polynomial in
lemma seed_eq (a : K) : seed p a ^ p - seed p a = a := by
  obtain ⟨y,h⟩ := IsAlgClosed.exists_root (Polynomial.X^p - Polynomial.X - C a)
    (by rw [(monicAS p a).2]; exact_mod_cast (Fact.out (p := p.Prime)).ne_zero)
  have h : ∃ y, y^p - y = a := ⟨y, by simpa [IsRoot, sub_eq_zero] using h⟩
  rw [seed, dite_eq_left h]; exact h.choose_spec

open Classical in
def digit (x : K) : ZMod p :=
  if h : ∃ a : ZMod p, (a.val : K) = x then h.choose else 0


variable {p}

private lemma val_eq {R : Type} [CommRing R] (f : ZMod p →+* R) (a : ZMod p) :
    (a.val : R) = f a := by rw [← map_natCast f, ZMod.natCast_zmod_val]

lemma digit_eq [CharP K p] {a b : K} (h : a^p-a = b^p-b) :
    ((digit p (a-b)).val : K) = a-b := by
  have hab : a-b ∈ GFSubfield K p 1 := by
    rw [memGF',pow_one,sub_pow_char]; exact sub_eq_sub_iff_sub_eq_sub.mp h
  let f := ZMod.castHom (dvd_refl p) (GFSubfield K p 1)
  have := finiteGF K p 1 one_ne_zero
  have hf : Function.Bijective f := by
    let := Fintype.ofFinite (GFSubfield K p 1)
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨f.injective, by rw [ZMod.card, ← Nat.card_eq_fintype_card, cardGF K p _ one_ne_zero, pow_one]⟩
  obtain ⟨c,hc⟩ := hf.2 ⟨_,hab⟩
  have ex : ∃ c : ZMod p, (c.val : K) = a-b :=
    ⟨c, (val_eq ((GFSubfield K p 1).subtype.comp f) c).trans (congrArg Subtype.val hc)⟩
  rw [digit, dite_eq_left ex]; exact ex.choose_spec

variable {X U V : Spc} (s : Spell p X)

include s in
lemma char (x : etale.Pt X) : CharP x.F p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by rw [← map_natCast (Func.geo x), s.zero, map_zero])


open Polynomial in
private lemma ringChart {R : Type} [CommRing R] [Nontrivial R]
    (p : ℕ) [Fact p.Prime] [CharP K p] (a : R) (k : R →+* K) :
    ∃ (S : Type) (_ : CommRing S) (g : R →+* S) (h : S →+* K) (b : S),
      g.Etale ∧ h.comp g = k ∧ b^p-b = g a := by
  let f := Polynomial.X^p-Polynomial.X-C a
  let P : StandardEtalePair R := {
    f := f
    monic_f := (monicAS p a).1
    g := derivative f
    cond := ⟨1,0,1,by simp⟩ }
  let := k.toAlgebra
  let b := seed p (algebraMap R K a)
  have hb : P.HasMap b := by
    simp [P,f,StandardEtalePair.HasMap,derivative_X_pow,
      b,seed_eq]
  refine ⟨_, inferInstance, algebraMap R P.Ring, (P.lift b hb).toRingHom, P.X,
    RingHom.etale_algebraMap.mpr inferInstance,
    RingHom.ext fun r => (P.lift b hb).commutes r, ?_⟩
  have h : aeval P.X f = 0 := P.hasMap_X.1
  simpa [f, sub_eq_zero] using h


def Root (u : U ⟶ X) (b : Func U) : Prop := b^p-b = Func.pull u s.a

omit [Fact p.Prime] in
lemma Root.pull {s : Spell p X} {u : U ⟶ X} {b : Func U} (h : s.Root u b) (v : V ⟶ U) :
    s.Root (v ≫ u) (Func.pull v b) := by
  rw [Root, ← map_pow, ← map_sub, h]; rfl

lemma near_root (u : U ⟶ X) (x : etale.Pt U) :
    x.Near (fun v => ∃ b, s.Root (v ≫ u) b) := by
  let r := Polynomial.eval₂RingHom (Int.castRingHom (Func U)) (Func.pull u s.a)
  let i : U ⟶ spec (Polynomial ℤ) := Func.toSpec r
  have ha : Func.base i Polynomial.X = Func.pull u s.a := by
    rw [Func.base_toSpec]; exact Polynomial.eval₂_X _ _
  have : CharP x.F p := s.char (x.map u)
  obtain ⟨S, _, g,h,b,hg,e,hb⟩ := ringChart (K := x.F) p Polynomial.X (ringOfSpec (x.x ≫ i))
  let j := pb.snd i (sp g)
  let t : spec x.F ⟶ pb i (sp g) := pb.lift x.x (sp h) (by rw [← sp_comp,e,sp_ringOfSpec])
  refine ⟨_, _, etale.fst i (etChart (locally_spec.mpr hg)),
    ⟨Func.base j b, ?_⟩, ⟨_, t⟩, rfl⟩
  rw [Root, ← map_pow, ← map_sub, hb]
  change Func.base (pb.snd i (sp g) ≫ sp g) _ = Func.pull _ (Func.pull u _)
  rw [← pb.condition, ← Func.pull_base, ha]


def phase (u : U ⟶ X) (b : Func U) (x : etale.Pt U) : ZMod p :=
  digit p (Func.geo x b - seed p (Func.geo x (Func.pull u s.a)))

lemma phase_val {u : U ⟶ X} {b : Func U} (h : s.Root u b) (x : etale.Pt U) :
    ((s.phase u b x).val : x.F) = Func.geo x b - seed p (Func.geo x (Func.pull u s.a)) := by
  have : CharP x.F p := s.char (x.map u)
  apply digit_eq
  rw [← map_pow, ← map_sub, h, seed_eq]

lemma phase_local {u : U ⟶ X} {b c : Func U} (hb : s.Root u b) (hc : s.Root u c)
    (x : etale.Pt U) :
    x.Near (fun v => ∀ y, s.phase u b (Pt.map y v) - s.phase u c (y.map v) =
      s.phase u b x - s.phase u c x) := by
  have hd (y : etale.Pt U) (a : ZMod p) :
      Func.geo y (b-c-a.val) = 0 ↔ s.phase u b y - s.phase u c y = a := by
    have : CharP y.F p := s.char (y.map u)
    let f := ZMod.castHom (dvd_refl p) y.F
    rw [← f.injective.eq_iff (b := a), map_sub f]
    simp_rw [← val_eq f, s.phase_val hb, s.phase_val hc]
    rw [map_sub, map_sub, map_natCast, sub_eq_zero]; simp
  let e := fun y => s.phase u b y - s.phase u c y
  have h (a : {a // e x ≠ a}) :
      x.Near (fun v => ∀ y, e (Pt.map y v) ≠ a.val) := by
    refine (near_unit x _ ((hd x a.val).not.mpr a.prop)).mono ?_
    intro _ v hv y
    exact (hd _ _).not.mp (hv.map (Func.geo y)).ne_zero
  refine (Pt.Near.all h (by intro _ _ _ _ e w y; exact e (y.map w))).mono ?_
  intro _ v hv y
  exact of_not_not (fun hbad => hv ⟨_,Ne.symm hbad⟩ y rfl)


structure Band (p : ℕ) where
  M : Ab
  act : ZMod p → M →+ M
  id x : act 0 x = x
  add i j x : act (i+j) x = act i (act j x)

variable (M N : Band p)

omit [Fact p.Prime] in
lemma Band.bij (i) : Function.Bijective (M.act i) := by
  have e (i j) (h : i+j=0) (x : M.M) : M.act i (M.act j x) = x := by
    rw [← M.add, h, M.id]
  exact ⟨Function.LeftInverse.injective (e (-i) i (neg_add_cancel i)),
    fun x => ⟨_, e i (-i) (add_neg_cancel i) x⟩⟩

def signal : Sh.Rule (fun _ : etale.Pt X => M.M) :=
  fun _ u f => ∃ b, s.Root u b ∧ ∃ x, f = fun y => M.act (s.phase u b y) x

lemma stable : (s.signal M).Stable := by
  rintro V W v _ ⟨b,hb,x,rfl⟩ w
  exact ⟨_, hb.pull w, x, rfl⟩


@[instance_reducible]
def sh : Sh etale X where
  pt _ := M.M
  Mem u := (s.signal M).saturate u
  laws.zero_mem u y := by
    refine (s.near_root u y).mono ?_
    rintro V v ⟨b,hb⟩
    exact ⟨b,hb,0,funext (fun _ => (map_zero _).symm)⟩
  laws.sub_mem {U u} f g hf hg y := by
    refine ((hf y).and (hg y) (fun v h w => s.stable M (v ≫ u) h w)
      (fun v h w => s.stable M (v ≫ u) h w)).bind ?_
    rintro V v ⟨⟨b,hb,x,ex⟩,⟨c,hc,z,ez⟩⟩ y rfl
    refine (s.phase_local hc hb y).mono ?_
    intro W w hw
    refine ⟨_, hb.pull w, x - M.act (s.phase (v ≫ u) c y - s.phase (v ≫ u) b y) z, funext fun t => ?_⟩
    rw [map_sub, ← M.add]
    change f ((t.map w).map v) - g ((t.map w).map v) =
      M.act (s.phase (v ≫ u) b (t.map w)) x - M.act (s.phase (v ≫ u) b (t.map w) + _) z
    rw [congrFun ex (t.map w), congrFun ez (t.map w), ← hw t]
    simp
  laws.mem_pull := Sh.Rule.Stable.saturate (s.stable M) _
  laws.mem_local _ := Sh.Rule.multiply
  laws.zero_local hf y e := by
    obtain ⟨V, v, hv, ⟨b,hb,x,ex⟩, y, rfl⟩ := hf y
    have : x = 0 := (M.bij _).1 ((congrFun ex y).symm.trans (e.trans (map_zero _).symm))

    subst x
    exact ⟨_, v, hv, fun z => (congrFun ex z).trans (map_zero _), y, rfl⟩
  laws.repr_pull u P h y x := by
    obtain ⟨V, v, hv, ⟨b,hb⟩, y, rfl⟩ := s.near_root u y
    obtain ⟨x,rfl⟩ := (M.bij (s.phase (v ≫ u) b y)).2 x
    exact h v hv _ ((s.signal M).of ⟨b,hb,x,rfl⟩) y

variable {s} {u : U ⟶ X} {b : Func U}

lemma mem (h : s.Root u b) (x : M.M) :
    (s.sh M).Mem u (fun y => M.act (s.phase u b y) x) :=
  (s.signal M).of ⟨_,h,x,rfl⟩



def trivialize (h : s.Root u b) :
    (Sh.const etale U M.M).Hom ((s.sh M).pull u) :=
  Sh.fromConst (fun y => M.act (s.phase u b y)) (mem _ h)

lemma trivialize_pt (h : s.Root u b) (y) :
    (trivialize M h).pt y = M.act (s.phase u b y) := rfl

variable (s)

lemma lisse [Finite M.M] : (s.sh M).FinLisse := by
  rw [Sh.finLisse_iff]
  intro y
  refine (s.near_root (𝟙 X) y).mono ?_
  rintro U u ⟨b,hb⟩
  exact ⟨M.M, inferInstance, _, mem M (u := u) hb, fun y => M.bij _⟩

def shMap (f : M.M →+ N.M) (he : ∀ i x, f (M.act i x) = N.act i (f x)) :
    (s.sh M).Hom (s.sh N) where
  pt _ := f
  mem h y := by
    refine (h y).mono ?_
    rintro U u ⟨b,hb,x,hx⟩
    exact ⟨_,hb,f x,funext fun z => (congrArg f (congrFun hx z)).trans (he _ _)⟩


lemma step {x y : etale.Pt X} (a : x.Step y) (v : M.M) :
    (s.sh M).step a v =
      M.act (digit p (ringOfSpec a.σ (seed p (Func.geo x s.a)) - seed p (Func.geo y s.a))) v := by
  induction a using Pt.Step.induction with
  | _ y =>
    let z := seed p (Func.geo x s.a)
    let b := Func.base (𝟙 (spec x.F)) z
    have hb : s.Root x.x b := by
      apply (Func.eval_id_bijective (.of ℤ x.F)).1
      rw [map_sub,map_pow]; exact seed_eq ..
    have h0 : s.phase x.x b (Pt.origin _) = 0 := by
      have := s.char x
      let f := ZMod.castHom (dvd_refl p) x.F
      apply f.injective
      rw [map_zero, ← val_eq f]
      have := s.phase_val hb (Pt.origin _)
      exact this.trans (sub_self z)
    have e := (s.sh M).step_into (p := x) y
      ⟨fun y => M.act (s.phase x.x b y) v, mem M hb v⟩
    change (s.sh M).step _ (M.act (s.phase x.x b (Pt.origin _)) v) = _ at e
    rw [h0,M.id] at e
    exact e

end Spell
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
