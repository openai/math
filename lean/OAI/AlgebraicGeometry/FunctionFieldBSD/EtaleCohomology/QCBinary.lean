module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.QCArrow

import OAI.NumberTheory.Transcendence.Geo.Topos.ProductShape
import OAI.NumberTheory.Transcendence.Deep.Et.Slice

/-!
# Binary Zariski detection for additive cohomology

Under vanishing in the preceding degree on affine intersections
(or if that degree is zero, by partial fractions),
a class vanishing on both sets in a principal binary cover vanishes.
-/

namespace OAI.NumberTheory.Transcendence.EtO
open CategoryTheory _root_.AlgebraicGeometry

section
variable {X U V W : Scheme.{0}}
variable {i : U ⟶ X} {j : V ⟶ X} {a : W ⟶ U} {b : W ⟶ V}

lemma covers (i : U ⟶ X) [Etale i] (x : X.GeomPt)
    (h : x.center ∈ Set.range i) : x ∈ Set.range (EtSite.map i) := by
  obtain ⟨t⟩ := (x.nonempty_lift_iff i).mpr h
  exact ⟨_,t.push_up⟩

variable [IsOpenImmersion i] [IsOpenImmersion j] [IsOpenImmersion (a ≫ i)]
    (sq : a ≫ i = b ≫ j)
    (cov : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range j)
    (inter : Set.range i ∩ Set.range j ⊆ Set.range (a ≫ i))
include sq cov inter

lemma excises : Excises (EtSite.map a) (EtSite.map b) (EtSite.map i) (EtSite.map j) := by
  have : IsOpenImmersion (b ≫ j) := sq ▸ inferInstanceAs (IsOpenImmersion (a ≫ i))
  have := IsOpenImmersion.of_comp b j
  have e : EtSite.map (a ≫ i) = (EtSite.map j).comp (EtSite.map b) := by
    rw [sq,EtSite.map_comp]
  refine ⟨(fun w => ?_),EtSite.injective_map i,EtSite.injective_map b,
    (fun u v h => ?_), (fun x hx => ?_)⟩
  · rw [EtSite.map_comp] at e; exact congrArg (·.pt w) e
  · obtain ⟨w,hw⟩ := covers (a ≫ i) (EtSite.map i u) (inter ⟨⟨u.center,rfl⟩,h.symm ▸ ⟨v.center,rfl⟩⟩)
    refine ⟨w, EtSite.injective_map i ?_, EtSite.injective_map j ?_⟩
    · rw [EtSite.map_comp] at hw; exact hw
    · rw [e] at hw; exact hw.trans h
  · obtain ⟨y,rfl⟩ := covers j x ((cov x.center).resolve_left (fun h => hx (covers i x h)))
    exact ⟨y,rfl,fun _ h => EtSite.injective_map j h⟩

omit sq cov inter in
lemma pulls (f : U ⟶ X) [Etale f] : ((arrow f).single 0).IsPull :=
  fun x _ => ⟨Cx.single.map_f_injective _ _ _ (x.bijective_mapO f).1,
    Cx.single.map_f_surjective _ _ _ (x.bijective_mapO f).2⟩

lemma van {m n : ℤ} (e : m+1=n) (x : (ab X).H n)
    (hi : (arrow i).H n x = 0) (hj : (arrow j).H n x = 0)
    (h : ∀ z, ∃ y t, (arrow a).H m y - (arrow b).H m t = z) : x = 0 := by
  have : IsOpenImmersion (b ≫ j) := sq ▸ inferInstanceAs (IsOpenImmersion (a ≫ i))
  have := IsOpenImmersion.of_comp b j
  have s : ((arrow a).single 0).comp ((arrow i).single 0) =
      ((arrow b).single 0).comp ((arrow j).single 0) :=
    congrArg (·.single 0) ((arrow_comp a i).symm.trans
      ((congrArg arrow sq).trans (arrow_comp b j)))
  have c := Cx.IsCart.of_shortExact (CxSh.Arrow.shortExact_rg s
    (excises sq cov inter)
    ((pulls i).dataMap_etale i rfl)
    (fun y _ => (pulls j).dataMap_etale j rfl y)
    ((pulls b).dataMap_etale b rfl))
  obtain ⟨z,rfl⟩ := (c.left_exact e x).mp ⟨hi,hj⟩
  exact (c.right_exact e z).mpr (h z)

end

noncomputable section

variable {R : Type} [CommRing R]

def zeroEq (R : Type) [CommRing R] : R ≃+ (ab (Sp R)).H 0 :=
  (Sp.global.trans (globalEquiv _)).toAddEquiv.trans (AbSh.hZero (ab (Sp R)))

lemma zeroEq_map {S : Type} [CommRing S] (f : R →+* S) (x : R) :
    (arrow (Sp.map f)).H 0 (zeroEq R x) = zeroEq S (f x) := by
  refine ((arrow (Sp.map f)).H_hZero (globalEquiv _ (Sp.global x))).trans ?_
  exact congrArg ((ab (Sp S)).hZero) ((sections_globalEquiv ..).trans
    (congrArg (globalEquiv _) (Sp.appTop_map_global f x)))

open Localization

open IsLocalization.Away

abbrev left (d e : R) : Away d →+* Away (d*e) := awayToAwayRight d e
abbrev right (d e : R) : Away e →+* Away (d*e) := awayToAwayLeft e d

lemma partialFraction {d e : R} (h : IsCoprime d e) (z : Away (d*e)) :
    ∃ x y, left d e x - right d e y = z := by
  obtain ⟨n,a,p⟩ := surj (d*e) z
  obtain ⟨s,r,eq⟩ := h.pow (m := n) (n := n)
  have lift (d c : R) : ∃ x, algebraMap R (Away d) (c*a) =
      algebraMap R (Away d) d ^ n * x := ((algebraMap_isUnit d).pow _).dvd
  obtain ⟨x,hx⟩ := lift d r
  obtain ⟨y,hy⟩ := lift e s
  refine ⟨x,-y,((algebraMap_isUnit (d*e)).pow n).mul_right_cancel ?_⟩
  replace hx := congrArg (left d e) hx
  replace hy := congrArg (right d e) hy
  unfold left right at *
  rw [map_mul _ _ x,map_pow,awayToAwayRight_eq,awayToAwayRight_eq] at hx
  rw [map_mul _ _ y,map_pow,awayToAwayLeft_eq,awayToAwayLeft_eq] at hy
  rw [p,map_neg,sub_neg_eq_add,map_mul,mul_pow,add_mul,
    ← mul_assoc,mul_comm (awayToAwayRight d e x),←hx]
  rw [mul_left_comm (awayToAwayLeft e d y),mul_comm (awayToAwayLeft e d y),←hy,
    ←map_pow, ←map_pow, ←map_mul, ←map_mul, ←map_add]
  exact congrArg _ ((show r*a*e^n + d^n*(s*a) = (s*d^n+r*e^n)*a by ring).trans
    (by rw [eq,one_mul]))

abbrev inc (d : R) := Sp.map (algebraMap R (Away d))

local instance (d : R) : IsOpenImmersion (inc d) :=
  IsOpenImmersion.of_isLocalization d

lemma range_inc (d : R) (p : PrimeSpectrum R) :
    p ∈ Set.range (inc d) ↔ d ∉ p.asIdeal :=
  Set.ext_iff.mp (PrimeSpectrum.localization_away_comap_range _ d) p

lemma binary {d e : R} (h : IsCoprime d e)
    {m n : ℤ} (r : m+1=n)
    (ih : m = 0 ∨ Subsingleton ((ab (Sp (Away (d*e)))).H m))
    (x : (ab (Sp R)).H n)
    (hd : (arrow (inc d)).H n x = 0)
    (he : (arrow (inc e)).H n x = 0) :
    x = 0 := by
  have l : Sp.map (left d e) ≫ inc d = inc (d*e) :=
    (Sp.map_comp ..).symm.trans (congrArg _ (RingHom.ext (awayToAwayRight_eq d e)))
  have e' : Sp.map (right d e) ≫ inc e = inc (d*e) :=
    (Sp.map_comp ..).symm.trans (congrArg _ (RingHom.ext (awayToAwayLeft_eq e d)))
  have : IsOpenImmersion (Sp.map (left d e) ≫ inc d) := by rw [l]; infer_instance
  refine van (l.trans e'.symm) ?_ ?_ r x hd he ?_
  · intro p
    change PrimeSpectrum R at p
    erw [range_inc,range_inc]
    by_contra! bad
    obtain ⟨r,s,eq⟩ := h
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one ..).mpr (eq ▸ p.asIdeal.add_mem
      (p.asIdeal.mul_mem_left _ bad.1) (p.asIdeal.mul_mem_left _ bad.2)))
  · intro p
    change PrimeSpectrum R at p
    erw [l,Set.mem_inter_iff,range_inc,range_inc,range_inc]
    exact fun hp => p.asIdeal.primeCompl.mul_mem hp.1 hp.2
  · intro z
    rcases ih with rfl|ih
    · obtain ⟨z,rfl⟩ := (zeroEq _).surjective z
      obtain ⟨u,v,rfl⟩ := partialFraction h z
      exact ⟨zeroEq _ u,zeroEq _ v, by rw [zeroEq_map,zeroEq_map,map_sub]⟩
    · exact ⟨0,0,ih.elim ..⟩

public lemma empty_H (R : Type) [CommRing R] [Subsingleton R] (n : ℤ) :
    Subsingleton ((ab (Sp R)).H n) := by
  have : IsEmpty (Sp R) := inferInstanceAs (IsEmpty (PrimeSpectrum R))
  have eq : AbSh.Hom.id (ab (Sp R)) = 0 :=
    AbSh.Hom.ext (funext fun x => isEmptyElim (x.center : PrimeSpectrum R))
  have h := congrArg (·.H n) eq
  rw [AbSh.Hom.id_H, AbSh.Hom.zero_H] at h
  exact ⟨fun x y => (DFunLike.congr_fun h x).trans (DFunLike.congr_fun h.symm y)⟩

public lemma detect {m n : ℤ} (r : m+1=n)
    (ih : ∀ (S : Type) [CommRing S], m ≠ 0 → Subsingleton ((ab (Sp S)).H m))
    (x : (ab (Sp R)).H n)
    (h : ∀ p : PrimeSpectrum R, ∃ d ∉ p.asIdeal,
      (arrow (Sp.map (algebraMap R (Localization.Away d)))).H n x = 0) :
    x = 0 := by
  let K (d : R) := ∀ {S : Type} [CommRing S] (g : R →+* S),
    IsUnit (g d) → (arrow (Sp.map g)).H n x = 0
  have add (d e : R) (hd : K d) (he : K e) : K (d+e) := by
    intro S _ g heq
    have hc : IsCoprime (g d) (g e) := by
      rw [map_add] at heq
      obtain ⟨a,eq⟩ := heq.dvd (a := 1)
      exact ⟨a,a, by rw [← mul_add,mul_comm,←eq]⟩
    have van {d} (k : K d) : (arrow (inc (g d))).H n ((arrow (Sp.map g)).H n x) = 0 := by
      have e := k ((algebraMap S (Away (g d))).comp g) (algebraMap_isUnit (g d))
      rw [Sp.map_comp,arrow_comp,AbSh.Arrow.comp_H] at e
      exact e
    exact binary hc r ((em _).imp_right (ih _)) _ (van hd) (van he)
  have zero : K 0 := by
    intro S _ g u
    rw [map_zero] at u
    rcases subsingleton_or_nontrivial S with hs|hs
    · exact (empty_H S n).elim ..
    exact (u.ne_zero rfl).elim
  let I : Ideal R :=
    { carrier := {d | K d}
      zero_mem' := zero
      add_mem' := add _ _
      smul_mem' := fun a d hd _ _ g u =>
        hd g (isUnit_of_dvd_unit (show g d ∣ g (a*d) by rw [map_mul]; exact dvd_mul_left ..) u) }
  have top : I = ⊤ := by
    by_contra hi
    obtain ⟨p,hp,le⟩ := I.exists_le_maximal hi
    obtain ⟨d,ne,v⟩ := h ⟨p,inferInstance⟩
    refine ne (le (show K d from ?_))
    intro S _ g u
    let l : Away d →+* S := IsLocalization.Away.lift d u
    have e : g = l.comp (algebraMap R (Away d)) := RingHom.ext (fun _ =>
      (IsLocalization.Away.lift_eq d u _).symm)
    rw [e, Sp.map_comp, arrow_comp, AbSh.Arrow.comp_H, AddMonoidHom.comp_apply,v,map_zero]
  have k : K 1 := (Ideal.eq_top_iff_one ..).mp top
  have hz := k (RingHom.id R) isUnit_one
  rwa [Sp.map_id,arrow_id,AbSh.Arrow.id_H] at hz

end

end OAI.NumberTheory.Transcendence.EtO
