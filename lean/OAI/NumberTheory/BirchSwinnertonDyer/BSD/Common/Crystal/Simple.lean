module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.DBaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Elementary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.Disk.DiskShift
import Mathlib.FieldTheory.Finite.Basic

/-!
# The simple-group bound

Over a frame, a simple group's D-module has length at most 1.

For a connected simple, test on the universal disk. Invariance under
infinitesimal shifts follows (1) automatically for square-zero shifts in J,
and (2) by additivity *provided* one tiny evaluation vanishes. This is an
evaluation on an input whose coordinate admits a lift z with z^(2p)=0.
The horizontal invariance (1) bounds this evaluation to the span of z^p.
The vertical invariance (2) says this evaluation detects D-elements. Thus
there can be at most one degree of freedom.

For Z/p the evaluation at 1 detects via localization.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.Crystal

variable {p : Nat.Primes} {A X : Test p} {k : Type} [Field k] {F : Frame p k}

private theorem length_one {G : GS k} (a : F.test.Hom X) (z : Pt G a) (w : X.R)
    (det : ∀ d : D F.test G, d.app a z = 0 → d = 0)
    (span : ∀ d : D F.test G, ∃ c, d.app a z = Val.cls p 1 (a.r c * w)) :
    Module.length F.W (D F.test G) ≤ 1 := by
  rcases subsingleton_or_nontrivial (D F.test G) with _|_
  · rw [Module.length_eq_zero]; simp
  apply le_of_eq
  rw [Module.length_eq_one_iff, isSimpleModule_iff]
  constructor
  intro M
  by_cases h : M = ⊥
  · exact .inl h
  obtain ⟨d,md,hd⟩ := (Submodule.ne_bot_iff _).mp h
  obtain ⟨c,hc⟩ := span d
  have unit : IsUnit c := F.unit (by
    intro h
    obtain ⟨v,rfl⟩ := (F.ker _).mp h
    apply hd
    apply det
    rw [hc,Val.cls_zero,pow_one,map_mul,map_natCast,mul_assoc]; exact dvd_mul_right ..)
  refine .inr (top_unique (fun e _ => ?_))
  obtain ⟨b,hb⟩ := span e
  obtain ⟨r,hr⟩ := unit.dvd (a := b)
  have : e = r • d := sub_eq_zero.mp (det _ (by
    rw [D.sub_app,D.smul_app,hb,hc,← Val.cls_mul, ← mul_assoc,← map_mul,mul_comm r, ← hr, sub_self]))
  rw [this]
  exact M.smul_mem _ md

private theorem killed {G : GS A.S} (h : p.val • 𝟙 G = 0) (a : A.Hom X) (z : G.pt a.s) :
    z ∈ Pt G a :=
  ⟨1,by rw [pow_one]; exact congr($(h).app _ z)⟩

private theorem rep {G : GS A.S} (h : p.val • 𝟙 G = 0) (d : D A G)
    (a : A.Hom X) (z : Pt G a) : ∃ f, d.app a z = Val.cls p 1 f := by
  simp_rw [eq_comm (a := d.app a z)]
  exact Val.exists_rep p _ _ (by rw [pow_one, ← D.nsmul_app,D.nsmul_eq_zero h,D.zero_app])

private structure Coord (A : Test p) (G : GS A.S) where
  c {X : Test p} (a : A.Hom X) : G.pt a.s → X.S
  inj {X : Test p} (a : A.Hom X) : Function.Injective (c a)
  range {X : Test p} (a : A.Hom X) (y) : y ∈ Set.range (c a) ↔ y^p.val = 0
  zero {X : Test p} (a : A.Hom X) : c a 0 = 0
  diff {X : Test p} (a : A.Hom X) (x y) : c a x - c a y ∣ c a (x-y)
  map {X Y : Test p} {a : A.Hom X} {b : A.Hom Y} (i : X.Hom Y) (h : a.trans i=b) (x : Pt G a) :
    c b (pt G i h x).val = i.s (c a x.val)

private lemma shift_mem {A B : Test p} (i : A.Hom B) {x y}
    (hx : x^p.val ∈ A.J) (hy : y^p.val ∈ B.J) :
    (i.r x + y)^p.val ∈ B.J := by
  obtain ⟨c,h⟩ := exists_add_pow_prime_eq p.2 (i.r x) y
  rw [h, ← map_pow, mul_assoc,mul_assoc]
  exact add_mem (add_mem (i.map_J hx) hy) (B.J.mul_mem_right _ B.red_p)

private theorem conn {G : GS k}
    (C : Coord F.test G) (h : p.val • 𝟙 G = 0) :
    Module.length F.W (D F.test G) ≤ 1 := by
  obtain ⟨U⟩ := disk_exists F.test
  obtain ⟨x,hx⟩ := (C.range U.a (U.d.red U.x)).mpr (by rw [← map_pow]; exact U.hx)
  let g : Pt G U.a := ⟨x, killed h _ _⟩
  have c {B} {b : F.test.Hom B} (i : U.d.Hom B) (hi : U.a.trans i=b) :
      C.c b (pt G i hi g).val = B.red (i.r U.x) := by rw [C.map,i.comm,hx]
  have lift {B} (b : F.test.Hom B) (z : Pt G b) (r)
      (hr : B.red r = C.c b z.val) :
      ∃ (i : U.d.Hom B) (hi : U.a.trans i=b), i.r U.x=r ∧ pt G i hi g = z := by
    obtain ⟨i,hi,e⟩ := U.lift b r (show B.red _=0 by rw [map_pow,hr]; exact (C.range b _).mp ⟨_,rfl⟩)
    exact ⟨i,hi,e,Subtype.ext (C.inj b (by rw [c,e,hr]))⟩
  obtain ⟨B,i,y,hy,my,inj⟩ := U.d.infinitesimal
  let b := U.a.trans i
  let e := y^p.val
  have sq : e*e=0 := (pow_add ..).symm.trans (pow_eq_zero_of_le
    (by have := p.2.pos; omega : p.val+1 ≤ p.val+p.val) hy)
  obtain ⟨t,ht,hx⟩ := U.lift b (i.r U.x + y) (shift_mem i U.hx my)
  let z : Pt G b := pt G t ht g - pt (a := U.a) (b := b) G i rfl g
  have dvd : B.red y ∣ C.c b z.val := by
    have m := C.diff b (pt G t ht g).val (pt (a := U.a) (b := b) G i rfl g).val
    rw [c,c,hx,map_add,add_sub_cancel_left] at m
    exact m
  obtain ⟨r,hr⟩ := dvd
  obtain ⟨r,rfl⟩ := B.surj r
  have app {d : D F.test G} {f} (hf : d.app U.a g = Val.cls p 1 f)
      {X} {a : F.test.Hom X} (j : U.d.Hom X) (hj : U.a.trans j=a) :
      d.app _ (pt G j hj g) = Val.cls p 1 (j.r f) := by
    rw [D.naturality,hf,Val.map_cls]
  have hor {d : D F.test G} {f} (hf : d.app U.a g = Val.cls p 1 f) :
      U.d.π f ∈ U.P := by
    obtain ⟨j,hj,jx⟩ := U.lift b (i.r U.x + e)
      (shift_mem i U.hx (show B.red _=0 by rw [map_pow, show B.red e=0 from my,zero_pow p.2.ne_zero]))
    apply U.horizontal i j hj.symm e sq inj jx
    rw [Test.m_π,Test.m_π, ← Test.cls_eq, ← app hf j hj, ← app hf i (show _=b from rfl)]
    exact congrArg _ (Subtype.ext (C.inj b (by rw [c,c,jx,map_add,
      show B.red e = 0 from my,add_zero])))
  apply length_one b z ((y*r)^p.val)
  · intro d hd
    obtain ⟨f,hf⟩ := rep h d U.a g
    have hconst : U.d.π f ∈ U.constants := by
      apply U.vertical i t ht.symm y sq inj hx (hor hf)
      rw [Test.m_π,Test.m_π, ← Test.cls_eq, ← app hf t ht, ← app hf i (show _=b from rfl)]
      exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans hd)
    obtain ⟨a,ha⟩ := hconst
    ext X u w
    have all (w : Pt G u) : d.app u w = Val.cls p 1 (u.r a) := by
      obtain ⟨_,h⟩ := X.surj (C.c u w.val)
      obtain ⟨j,hj,_,rfl⟩ := lift u w _ h
      rw [app hf,← hj,Test.cls_eq]
      exact congrArg j.m ha.symm
    rw [all,← all 0,map_zero,D.zero_app]
  · intro d
    obtain ⟨f,hf⟩ := rep h d U.a g
    obtain ⟨a,m,h⟩ := U.tiny (hor hf)
    have eval (w : Pt G b) (v) (hv : B.red v = C.c b w.val) (sq : v^p.val * v^p.val = 0) :
        d.app b w = Val.cls p 1 (b.r a + b.r m * v^p.val) := by
      obtain ⟨j,hj,jx,rfl⟩ := lift b w v hv
      rw [← jx] at sq ⊢
      rw [app hf,← hj,Test.cls_eq]
      exact h j sq
    have zero := eval 0 0 (by simpa using (C.zero b).symm) (by simp [p.2.ne_zero])
    rw [map_zero, zero_pow p.2.ne_zero, mul_zero,add_zero] at zero
    exact ⟨m, by rw [eval z (y*r) (by rw [map_mul,hr])
      (by rw [mul_pow,mul_mul_mul_comm,sq,zero_mul]),map_add,← zero,zero_add]⟩

private def calpha (F : Frame p k) [CharP k p.val] : Coord F.test (GS.alpha p k) where
  c _ x := x.val
  inj _ _ _ := Subtype.ext
  range _ _ := ⟨by rintro ⟨x,rfl⟩; exact x.property, fun h => ⟨⟨_,h⟩,rfl⟩⟩
  zero _ := rfl
  diff _ _ _ := dvd_rfl
  map _ _ _ := rfl

private def cmu (F : Frame p k) : Coord F.test (GS.mu p k) where
  c _ x := x.val.toMul.val - 1
  inj _ _ _ h := Subtype.ext (Units.ext (sub_left_injective h))
  zero _ := sub_self _
  map _ _ _ := by rw [map_sub,map_one]; rfl
  diff {B} _ x y := by
    let v : B.Sˣ := y.val.toMul
    refine ⟨(v⁻¹).val,?_⟩
    rw [sub_sub_sub_cancel_right,sub_mul,Units.mul_inv v]
    rfl
  range {B} a z := by
    have h (x : B.S) : (x+1)^p.val = x^p.val + 1 := by
      obtain ⟨_,e⟩ := exists_add_pow_prime_eq p.2 x 1
      rw [e]; simp [B.p_zero]
    rw [← add_left_inj (1:B.S), ← h, zero_add]
    constructor
    · rintro ⟨x,rfl⟩
      rw [sub_add_cancel]
      exact congrArg (fun u => u.toMul.val) (GS.tors_val_nsmul x)
    · intro hz
      have u : IsUnit (z+1) := (isUnit_pow_iff p.2.ne_zero).mp (by rw [hz]; exact isUnit_one)
      exact ⟨⟨Additive.ofMul u.unit,Units.ext hz⟩, add_sub_cancel_right z 1⟩

private theorem local_ext {G : GS A.S} (d : D A G)
    (h : ∀ {B} (_ : IsLocalRing B.R) (b : A.Hom B) z, d.app b z = 0) : d=0 := by
  ext X a z
  obtain ⟨n,v,e⟩ := Val.exists_cls p (d.app a z)
  rw [← e,D.zero_app,Val.cls_zero, ← Ideal.mem_span_singleton]
  apply Ideal.mem_of_localization_maximal
  intro P hP
  let r := algebraMap X.R (Localization.AtPrime P)
  let B := Test.viaIdeal (X.J.map r) (Regular.flat (R := X.R))
    (by simpa using Ideal.mem_map_of_mem r (show (p:X.R) ∈ X.J from X.red_p)) (X.le_pd_map r le_rfl)
  let i : X.Hom B := Test.ofRing r fun _ h =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem r h)
  rw [Ideal.map_span,Set.image_singleton,map_pow,map_natCast,Ideal.mem_span_singleton]
  change ((p:B.R)^n ∣ i.r v)
  rw [← Val.cls_zero, ← Val.map_cls,e,← D.natural]
  exact h (Localization.AtPrime.isLocalRing P) _ _

open IsLocalRing

variable [CharP k p.val]

private lemma fixed_cast (a : F.test.Hom X) [IsLocalRing X.R] (x : X.S)
    (h : x^p.val = x) : ∃ z : ℤ, x = z := by
  rcases subsingleton_or_nontrivial X.S with _|_
  · exact ⟨0,Subsingleton.elim ..⟩
  have := of_surjective' X.red X.surj
  let r := residue X.S
  let f : k →+* X.S := a.s
  have := (f.charP_iff f.injective p.val).mp inferInstance
  have := ((r.comp f).charP_iff (r.comp f).injective p.val).mp inferInstance
  have := (Subfield.mem_bot_iff_pow_eq_self _ p.val (x := r x)).mpr (by rw [← map_pow,h])
  obtain ⟨z,hz⟩ := (mem_bot_iff_intCast p.val _).mp this
  let y := x - z
  have ry : r y = 0 := by simp [y,hz]
  have hy : y^p.val = y := by
    change frobenius _ p.val (x-z)=_
    rw [map_sub,map_intCast,frobenius_def,h]
  have u : IsUnit (1-y^(p.val-1)) := by
    apply isUnit_of_mem_nonunits_one_sub_self
    apply (residue_eq_zero_iff _).mp
    rw [sub_sub_cancel,map_pow,ry,zero_pow (by have := p.2.one_lt; omega)]
  exact ⟨z,sub_eq_zero.mp (u.mul_left_cancel (by
    change _ * y = _
    rw [mul_zero,sub_mul,one_mul, ← pow_succ,Nat.sub_add_cancel p.2.pos,hy,sub_self]))⟩

/-- The simple-group bound. See module doc. -/
theorem length_simple (F : Frame p k) {G : GS k} (h : GS.Simple p G) :
    Module.length F.W (D F.test G) ≤ 1 := by
  have hh := h.killed
  rcases h with e|e|e
  · subst G; exact conn (calpha F) hh
  · subst G
    let G := GS.zmod p k
    let u : G.pt F.test.id.s := ⟨(1:k), show (1:k)^p.val - 1 = 0 by simp⟩
    let g : Pt G F.test.id := ⟨u,killed hh _ _⟩
    apply length_one _ g 1
    · intro d hd
      apply local_ext
      intro B _ b x
      obtain ⟨z,hz⟩ := fixed_cast b x.val.val (sub_eq_zero.mp x.val.property)
      have : x = z • pt G b (b := b) rfl g := by
        apply Subtype.ext; apply Subtype.ext
        exact hz.trans (by change _ = z • b.s 1; rw [zsmul_eq_mul,map_one,mul_one])
      rw [this,map_zsmul,D.naturality,hd,map_zero,smul_zero]
    · intro d
      obtain ⟨r,h⟩ := rep hh d _ g
      exact ⟨r, by rw [h,mul_one]; rfl⟩
  · subst G; exact conn (cmu F) hh

end BSD.Common.Crystal

end OAI.NumberTheory.BirchSwinnertonDyer
