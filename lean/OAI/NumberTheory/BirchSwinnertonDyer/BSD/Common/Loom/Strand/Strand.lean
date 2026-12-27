module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Loom.Scissors

/-! Linearization of a triple of sections with one relation. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.Loom.Strand

abbrev Two (A : Type*) := A × A
abbrev Three (A : Type*) := A × A × A

def bi {A B : Type*} (f : A → B) (x : Two A) : Two B := (f x.1, f x.2)
def tri {A B : Type*} (f : A → B) (x : Three A) : Three B :=
  (f x.1, f x.2.1, f x.2.2)

-- Exponent n+1 throughout.
variable (n : ℕ)

def claim {A : Type*} [CommMonoid A] (x : Two A) : Three A :=
  (x.1^(n+1), x.2^(n+1), x.1*x.2)

section Pure
variable {A : Type*} [CommRing A]

def fee (y : Three A) : A := y.1*y.2.1 - y.2.2^(n+1)

lemma free (x : Two A) : fee n (claim n x) = 0 := by simp [fee,claim,mul_pow]

def df (y z : Three A) : A :=
  y.2.1*z.1 + y.1*z.2.1 - (((n+1:ℕ):A)) * y.2.2^n * z.2.2

def dg (x u : Two A) : Three A :=
  ( ((n+1:ℕ):A) * x.1^n * u.1,
    ((n+1:ℕ):A) * x.2^n * u.2,
    x.2*u.1 + x.1*u.2 )

lemma chain (x u : Two A) : df n (claim n x) (dg n x u) = 0 := by
  simp only [df,dg,claim,mul_pow,pow_succ]
  ring

lemma df_sub (y x z : Three A) : df n y (x-z) = df n y x - df n y z := by
  simp [df,mul_sub]; ring

lemma dg_sub (x u v : Two A) : dg n x (u-v) = dg n x u - dg n x v := by
  ext <;> simp [dg,mul_sub]; ring

variable {B : Type*} [CommRing B]
variable {F : Type*} [FunLike F A B] [RingHomClass F A B]

lemma map_claim (f : F) (x : Two A) : tri f (claim n x) = claim n (bi f x) := by
  simp [tri,bi,claim]

lemma map_fee (f : F) (y : Three A) : f (fee n y) = fee n (tri f y) :=
  by simp [fee,tri]

lemma map_df (f : F) (y z : Three A) : f (df n y z) = df n (tri f y) (tri f z) := by
  simp [df,tri]

lemma map_dg (f : F) (x u : Two A) : tri f (dg n x u) = dg n (bi f x) (bi f u) := by
  simp [dg,tri,bi]

lemma tri_sub (f : F) (x y : Three A) : tri f (x-y) = tri f x - tri f y := by
  ext <;> simp [tri]

/-- Bézout-scaled homotopy (for the left half of the complex). -/
def stitch (x : Two A) (a b : A) (y : Three A) : Two A :=
  (a*(x.1*y.1) + b*(↑(n+1:ℕ)*x.2^n*y.2.2 - x.1*y.2.1),
   b*(x.2*y.2.1) + a*(↑(n+1:ℕ)*x.1^n*y.2.2 - x.2*y.1))


variable {n}

lemma unpick {x : Two A} {a b : A}
    (e : ↑(n+1:ℕ) * (x.1^(n+1)*a + x.2^(n+1)*b) = 1) (u) :
    stitch n x a b (dg n x u) = u := by
  simp only [stitch,dg]
  simp only [pow_succ] at e
  ext
  · linear_combination u.1*e
  · linear_combination u.2*e

lemma sew {x : Two A} {a b : A}
    (e : ↑(n+1:ℕ) * (x.1^(n+1)*a + x.2^(n+1)*b) = 1) {y}
    (h : df n (claim n x) y = 0) :
    dg n x (stitch n x a b y) = y := by
  simp only [dg,stitch]
  simp only [df,claim,mul_pow,pow_succ] at h
  simp only [pow_succ] at e
  ext
  · linear_combination y.1*e - ↑(n+1:ℕ)*b*h
  · linear_combination y.2.1*e - ↑(n+1:ℕ)*a*h
  · linear_combination y.2.2*e

end Pure

open Ctx
variable {n}
variable {R : Type} [CommRing R] {X Y : Sch R} {C : Ctx X}

structure Pair (U : Two C.Code) (x : Two C.Palette) : Prop where
  left : Tone U.1 x.1
  right : Tone U.2 x.2

structure Triple (V : Three C.Code) (y : Three C.Palette) : Prop where
  left : Tone V.1 y.1
  right : Tone V.2.1 y.2.1
  cross : Tone V.2.2 y.2.2

variable {U : Two C.Code} {x : Two C.Palette} {V : Three C.Code} {y z : Three C.Palette}

lemma Pair.claim (h : Pair U x) (n : ℕ) : Triple (claim n U) (claim n x) :=
  ⟨h.left.pow _,h.right.pow _,h.left.mul h.right⟩

lemma Triple.sub (h : Triple V y) (g : Triple V z) : Triple V (y-z) :=
  ⟨h.left.sub g.left,h.right.sub g.right,h.cross.sub g.cross⟩

lemma Pair.rinse (h : Pair U x) (i : Y ⟶ X) :
    Pair (bi (Code.pull i) U) (bi (C.rinse i) x) := ⟨h.left.rinse i,h.right.rinse i⟩

lemma Triple.rinse (h : Triple V y) (i : Y ⟶ X) :
    Triple (tri (Code.pull i) V) (tri (C.rinse i) y) :=
  ⟨h.left.rinse i,h.right.rinse i,h.cross.rinse i⟩

lemma Triple.slash (h : Triple (claim n U) y) (i : Y ⟶ X) :
    Triple (claim n (bi (Code.pull i) U)) (tri (C.rinse i) y) :=
  by simpa [claim,tri,bi] using h.rinse i

lemma type_df (h : Triple V y) (g : Triple V z) (e : V.1*V.2.1 = V.2.2^(n+1)) :
    Tone (V.1*V.2.1) (df n y z) :=
  (((h.right.mul g.left).change (mul_comm ..)).add (h.left.mul g.right)).sub
    ((((Tone.natCast ..).scale (h.cross.pow n)).mul g.cross).change ((pow_succ ..).symm.trans e.symm))

lemma type_dg (h : Pair U x) {u} (k : Pair U u) (n : ℕ) :
    Triple (claim n U) (dg n x u) :=
  ⟨(((Tone.natCast ..).scale (h.left.pow n)).mul k.left).change (pow_succ ..).symm,
   (((Tone.natCast ..).scale (h.right.pow n)).mul k.right).change (pow_succ ..).symm,
   ((h.right.mul k.left).change (mul_comm ..)).add (h.left.mul k.right)⟩

def target (n : ℕ) (U : Two C.Code) : C.Code := U.1^(n+1)*U.2^(n+1)

lemma target_rinse (i : Y ⟶ X) {y : C.Palette} (hy : Tone (target n U) y) :
    Tone (target n (bi (Code.pull i) U)) (C.rinse i y) := by
  simpa [target,bi] using hy.rinse i

lemma type_stitch (h : Pair U x) (g : Triple (claim n U) y) {a b}
    (ha : Tone (U.1^(n+1))⁻¹ a) (hb : Tone (U.2^(n+1))⁻¹ b) :
    Pair U (stitch n x a b y) := by
  have l : Tone (U.1^(n+1)) _ := g.left
  have r : Tone (U.2^(n+1)) _ := g.right
  have c : Tone (U.1*U.2) _ := g.cross
  refine ⟨?_,?_⟩
  · refine ((ha.mul (h.left.mul l)).change (by rw [mul_comm U.1,inv_mul_cancel_left])).add
      ((hb.mul ((((Tone.natCast ..).scale (h.right.pow n)).mul c).sub
       ((h.left.mul r).change ?_))).change ?_)
    · simp only [pow_succ]; ac_rfl
    · rw [mul_comm U.1, ← mul_assoc _ U.2, ← pow_succ, inv_mul_cancel_left]
  · refine ((hb.mul (h.right.mul r)).change (by rw [mul_comm U.2,inv_mul_cancel_left])).add
      ((ha.mul ((((Tone.natCast ..).scale (h.left.pow n)).mul c).sub
       ((h.right.mul l).change ?_))).change ?_)
    · simp only [pow_succ]; ac_rfl
    · rw [← mul_assoc _ U.1, ← pow_succ, inv_mul_cancel_left]

lemma cut_claim (h : Cuts x.1 x.2) (n : ℕ) :
    Cuts (claim n x).1 (claim n x).2.1 :=
  fun a => (h a).imp (fun k => by simpa [claim] using k) (fun k => by simpa [claim] using k)

section
variable [X.Aff]

lemma aff_exact (h : Pair U x) (hc : Cuts x.1 x.2) (hm : IsUnit (↑(n+1:ℕ) : R)) :
    Function.Injective (dg n x) ∧
    ∀ y, Triple (claim n U) y → df n (claim n x) y = 0 →
      ∃ u, Pair U u ∧ dg n x u = y := by
  obtain ⟨a,b,ha,hb,e⟩ := (cut_claim hc n).bezout ((h.claim n).left) ((h.claim n).right)
  let r : R := ↑(hm.unit⁻¹)
  have E : (↑(n+1:ℕ):C.Palette) *
      (x.1^(n+1)*(r • a) + x.2^(n+1)*(r • b)) = 1 := by
    rw [mul_smul_comm,mul_smul_comm _ _ b, ← smul_add]
    change _ * (r • ((claim n x).1 * a + (claim n x).2.1 * b)) = 1
    rw [e,Algebra.smul_def,mul_one,← map_natCast (algebraMap R C.Palette), ← map_mul,
      hm.mul_val_inv,map_one]
  exact ⟨(show Function.LeftInverse _ (dg n x) from unpick E).injective,
      fun y g p => ⟨_,type_stitch h g (ha.smul r) (hb.smul r), sew E p⟩⟩

lemma aff_pay (h : Pair U x) (hc : Cuts x.1 x.2) {z} (k : Tone (target n U) z) :
    ∃ y, Triple (claim n U) y ∧ df n (claim n x) y = z := by
  obtain ⟨a,b,ha,hb,e⟩ := (cut_claim hc n).bezout ((h.claim n).left) ((h.claim n).right)
  change Tone ((claim n U).1 * (claim n U).2.1) z at k
  refine ⟨(b*z,a*z,0),⟨(hb.mul k).change (by rw [mul_comm (claim n U).1, inv_mul_cancel_left]),
    (ha.mul k).change (inv_mul_cancel_left ..),.zero _⟩,?_⟩
  dsimp only [df]
  rw [mul_zero,sub_zero, ← mul_assoc, ← mul_assoc, ← add_mul,add_comm,e,one_mul]

end

variable (G : Gate X)

lemma gluePair
    (a : (i : Bool) → Two (C.pull (G.arm i).ι).Palette)
    (h : ∀ i, Pair (bi (Code.pull (G.arm i).ι) U) (a i))
    (e : bi (G.edge false) (a false) = bi (G.edge true) (a true)) :
    ∃ x, Pair U x ∧ ∀ i, bi (C.rinse (G.arm i).ι) x = a i := by
  obtain ⟨x,hx,u,v⟩ := G.glue (w := U.1) (h false).left (h true).left (congrArg Prod.fst e)
  obtain ⟨y,hy,r,s⟩ := G.glue (w := U.2) (h false).right (h true).right (congrArg Prod.snd e)
  exact ⟨(x,y),⟨hx,hy⟩, fun | false => Prod.ext u r | true => Prod.ext v s⟩

lemma glueTriple
    (a : (i : Bool) → Three (C.pull (G.arm i).ι).Palette)
    (h : ∀ i, Triple (tri (Code.pull (G.arm i).ι) V) (a i))
    (e : tri (G.edge false) (a false) = tri (G.edge true) (a true)) :
    ∃ y, Triple V y ∧ ∀ i, tri (C.rinse (G.arm i).ι) y = a i := by
  obtain ⟨x,hx,u,v⟩ := G.glue (w := V.1) (h false).left (h true).left (congrArg Prod.fst e)
  obtain ⟨y,hy,r,s⟩ := G.glue (w := V.2.1) (h false).right (h true).right (congrArg (·.2.1) e)
  obtain ⟨z,hz,p,q⟩ := G.glue (w := V.2.2) (h false).cross (h true).cross (congrArg (·.2.2) e)
  exact ⟨(x,y,z),⟨hx,hy,hz⟩, fun | false => Prod.ext u (Prod.ext r p)
                                 | true => Prod.ext v (Prod.ext s q)⟩

lemma jointTriple (e : ∀ i, tri (C.rinse (G.arm i).ι) y = tri (C.rinse (G.arm i).ι) z) :
    y = z :=
  Prod.ext (G.joint fun i => congrArg Prod.fst (e i)) (Prod.ext
    (G.joint fun i => congrArg (·.2.1) (e i))
    (G.joint fun i => congrArg (·.2.2) (e i)))

include G in
lemma exactness (h : Pair U x) (hc : Cuts x.1 x.2) (hm : IsUnit (↑(n+1:ℕ) : R))
    (k : Triple (claim n U) y) (e : df n (claim n x) y = 0) :
    ∃ u, Pair U u ∧ dg n x u = y := by
  choose a ha ea using fun i =>
    (aff_exact (h.rinse (G.arm i).ι) (hc.rinse _) hm).2 _ (k.slash _) (by
      rw [← map_claim, ← map_df,e,map_zero])
  have leg i : dg n (bi (C.rinse G.heart.ι) x) (bi (G.edge i) (a i)) =
      tri (C.rinse G.heart.ι) y :=
    (map_dg n (G.edge i) (bi (C.rinse (G.arm i).ι) x) _).symm.trans (by rw [ea]; rfl)
  obtain ⟨u,hu,eu⟩ := gluePair G a ha
    ((aff_exact (h.rinse G.heart.ι) (hc.rinse _) hm).1 (by rw [leg,leg]))
  exact ⟨u,hu,jointTriple G fun i => by rw [map_dg,eu,ea]⟩

lemma map_case (i : Y ⟶ X) :
    tri (Code.pull i) (claim n U) = claim n (bi (Code.pull i) U) :=
  by simp [tri,claim,bi]

lemma bisect (al : G.Acyclic U.1) (ar : G.Acyclic U.2) (u)
    (hu : Pair (bi (Code.pull G.heart.ι) U) u) :
    ∃ a : (i : Bool) → Two (C.pull (G.arm i).ι).Palette,
      (∀ i, Pair (bi (Code.pull (G.arm i).ι) U) (a i)) ∧
        bi (G.edge false) (a false) - bi (G.edge true) (a true) = u := by
  obtain ⟨p,q,hp,hq,e⟩ := G.split al hu.left
  obtain ⟨r,s,hr,hs,w⟩ := G.split ar hu.right
  let a : (i : Bool) → Two (C.pull (G.arm i).ι).Palette
    | false => (p,r)
    | true => (q,s)
  exact ⟨a,fun | false => ⟨hp,hr⟩ | true => ⟨hq,hs⟩,Prod.ext e w⟩

lemma pay (h : Pair U x) (hc : Cuts x.1 x.2) (hm : IsUnit (↑(n+1:ℕ) : R))
    (al : G.Acyclic U.1) (ar : G.Acyclic U.2) {z} (k : Tone (target n U) z) :
    ∃ y, Triple (claim n U) y ∧ df n (claim n x) y = z := by
  let tail i := bi (C.rinse (G.arm i).ι) x
  let hub := bi (C.rinse G.heart.ι) x
  choose a ha ea using fun i => aff_pay (h.rinse (G.arm i).ι) (hc.rinse _) (target_rinse _ k)
  let leg i := tri (G.edge i) (a i)
  have t i : Triple (claim n (bi (Code.pull G.heart.ι) U)) (leg i) :=
    (ha i).slash (G.link i)
  have s i : df n (claim n hub) (leg i) = C.rinse G.heart.ι z := by
    change df n (claim n (bi (G.edge i) (tail i))) (tri (G.edge i) _) = _
    rw [← map_claim, ← map_df,ea]
    rfl

  obtain ⟨u,hu,eu⟩ := (aff_exact (h.rinse G.heart.ι) (hc.rinse _) hm).2 _
    ((t false).sub (t true)) (by rw [df_sub,s,s,sub_self])
  obtain ⟨v,hv,ev⟩ := bisect G al ar u hu

  have glue : tri (G.edge false) (a false - dg n (tail false) (v false)) =
      tri (G.edge true) (a true - dg n (tail true) (v true)) := by
    rw [tri_sub,tri_sub,map_dg,map_dg,← sub_eq_zero,sub_sub_sub_comm,sub_eq_zero]
    change leg false - leg true = dg n hub _ - dg n hub _
    rw [← dg_sub, ev]; exact eu.symm
  obtain ⟨y,hy,ey⟩ := glueTriple G (V := claim n U) (fun i => a i - dg n (tail i) (v i))
    (fun i => by rw [map_case]; exact (ha i).sub (type_dg (h.rinse _) (hv i) n)) glue
  exact ⟨y,hy,G.joint fun i => by rw [map_df,map_claim,ey,df_sub,chain,sub_zero,ea]⟩

/-- If the linearized fee is onto and the output weight generated, there is no
simultaneous zero of the first two members of a claim. -/
lemma cut_of_pays (hn : n ≠ 0) (gen : Generated (target n U))
    (h : ∀ z, Tone (target n U) z → ∃ y, df n (claim n x) y = z) :
    Cuts (claim n x).1 (claim n x).2.1 := by
  intro a
  obtain ⟨z,t,d⟩ := gen a
  obtain ⟨y,rfl⟩ := h z t
  simp [claim]
  by_contra! e
  exact d (by simp [df,claim,e.1,e.2,hn])

end BSD.Common.Loom.Strand

end OAI.NumberTheory.BirchSwinnertonDyer
