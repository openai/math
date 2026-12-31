module

public import OAI.NumberTheory.Langlands.UFrame.SpaceUltra
public import OAI.NumberTheory.Langlands.AG.Eval
import OAI.NumberTheory.Langlands.AG.VLine.LyricRatio
import OAI.NumberTheory.Langlands.AG.VLine.LyricUltra

/-!
# Insensitivity of vertical evaluations to infinitesimal changes

If two ultrafamilies agree over a quotient domain of an ultrapower valuation ring,
where the vertical parameter survives, their vertical evaluations eventually agree
(in the ultrafilter). Use nearby rational presentations of vertical frame ratios.
-/

namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory Filter

variable {I : Type} {U : UFrame I}
  {k : Type} [CommRing k] {X : Space k} {G : GD X} {t : Parameter G}
  (V : ValEnv k)
  {S : CommAlgCat.{0} k} [IsDomain S] (f : U.up V.R ⟶ S)
  [IsLocalRing S] [IsLocalHom f.hom]

private lemma reflect {R S : Type} [CommRing R] [PreValuationRing R]
    [CommRing S] [IsDomain S] {F : Type} [FunLike F R S] [RingHomClass F R S] (g : F) [IsLocalHom g]
    {a b} (h : Associated (g a) (g b)) (ha : g a ≠ 0) (hb : g b ≠ 0) :
    Associated a b := by
  have p {a b} (h : Associated (g a) (g b)) (ha : g a ≠ 0) (d : a ∣ b) :
      Associated a b := by
    obtain ⟨z,rfl⟩ := d
    rw [map_mul] at h
    obtain ⟨u,h⟩ := h
    have uz : IsUnit (g z) := ⟨u,mul_left_cancel₀ ha h⟩
    exact ⟨((isUnit_map_iff g _).mp uz).unit, rfl⟩
  exact (ValuationRing.dvd_total a b).elim (p h ha) (fun d => (p h.symm hb d).symm)

private lemma unit {a : I → V.R} (h : IsUnit (U.cls a)) :
    ∀ᶠ i in U.f, IsUnit (a i) := by
  obtain ⟨x,h⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨x,rfl⟩ := U.cls_surjective x
  have : ∀ᶠ i in U.f, a i * x i = 1 := by rw [← U.cls_eq]; exact h
  exact this.mono fun _ hi => isUnit_iff_exists_inv.mpr ⟨_,hi⟩

attribute [local instance] UFrame.externalAlg

omit [IsLocalRing S] in
private lemma equal_val {a b : I → V.R}
    (h : Associated (f (U.cls a)) (f (U.cls b)))
    (ha : f (U.cls a) ≠ 0) (hb : f (U.cls b) ≠ 0) :
    ∀ᶠ i in U.f, V.ι (a i) ≠ 0 → V.val (V.ι (a i)) = V.val (V.ι (b i)) := by
  obtain ⟨x,hx⟩ := reflect f.hom h ha hb
  obtain ⟨d,hd⟩ := U.cls_surjective x.val
  rw [← hd] at hx
  have un := unit V (hd.symm ▸ x.isUnit : IsUnit (U.cls d))
  have : ∀ᶠ i in U.f, a i * d i = b i := by rw [← U.cls_eq]; exact hx
  filter_upwards [un,this] with i u e hi
  rw [← e,V.ι_mul,V.val_mul hi (u.map V.ι.hom).ne_zero,V.val_isUnit u,add_zero]

section
variable {K : CommAlgCat.{0} k} [IsDomain K] (j : S ⟶ K)

omit [IsDomain S] in
private lemma nearby (L : VLine t) {x : I → X V.R} {y z} (h : U.Rep y x)
    (hz : X.map f y = z) (e : L.line.val.Frame z) (ht : IsUnit (t.val (X.map j z))) :
    ∃ a b : I → V.R, f (U.cls a) ≠ 0 ∧ f (U.cls b) ≠ 0 ∧
      (∃ u, IsUnit u ∧ (e.map j rfl).coeff (L.frame _ ht).vec * j (f (U.cls b)) =
        j u * j (f (U.cls a))) ∧
      ∀ᶠ i in U.f, ∀ hx, V.ι (a i) ≠ 0 ∧ V.ι (b i) ≠ 0 ∧
        L.height V (x i) hx = V.val (V.ι (a i)) - V.val (V.ι (b i)) := by
  obtain ⟨p,rfl,h⟩ := h
  let g := U.ult V.R ≫ f
  rw [← X.map_comp] at hz
  let J := Ideal.comap g.hom (IsLocalRing.maximalIdeal _)
  obtain ⟨d,hd,b,a,r⟩ := L.lyric_ratio p J (Ideal.IsPrime.ne_top inferInstance)
  have du : IsUnit (g d) := IsLocalRing.notMem_maximalIdeal.mp hd
  obtain ⟨ua,ub,H⟩ := r g du hz j rfl e ht
  have ne {w} (u : IsUnit (j w)) : w ≠ 0 :=
    fun h => u.ne_zero ((congrArg j.hom h).trans j.hom.map_zero)
  refine ⟨a,b,ne ua,ne ub,H,?_⟩
  have ud : IsUnit (U.cls d) := (isUnit_map_iff f.hom _).mp du
  filter_upwards [h,unit V ud] with i hi di hx
  obtain ⟨q⟩ := QC.Line.Frame.nonempty L.line.val (x i)
  obtain ⟨ua,ub,u,hu,h⟩ := r (UFrame.proj _ i) di hi V.ι rfl q (t.unit V rfl hx)
  rw [L.height_eq V hx q rfl]
  exact ⟨ua.ne_zero,ub.ne_zero,VLine.lyric_val V ub ua hu h⟩

omit [IsDomain S] [IsLocalRing S] [IsDomain K] in
private lemma cross (inj : Function.Injective j)
    {a b a' b' u u' : S} {r : K}
    (hu : IsUnit u) (hu' : IsUnit u')
    (h : r * j b = j u * j a) (h' : r * j b' = j u' * j a') :
    Associated (a * b') (a' * b) := by
  have e : (a * b') * u = (a' * b) * u' := by
    apply inj
    rw [mul_comm _ u, mul_comm _ u']
    change j.hom _ = j.hom _
    change _ = j.hom _ * j.hom _ at h h'
    rw [map_mul,map_mul,map_mul,map_mul,
      ← mul_assoc, ← mul_assoc, ← h, ← h',mul_right_comm]
  have s : Associated (a * b') ((a * b') * u) := ⟨hu.unit,rfl⟩
  rw [e] at s
  exact s.trans (Associated.symm ⟨hu'.unit,rfl⟩)

private lemma crystalHeight (inj : Function.Injective j)
    {x x' : I → X V.R} {y y' z}
    (h : U.Rep y x) (h' : U.Rep y' x')
    (e : X.map f y = z) (e' : X.map f y' = z) (ht : IsUnit (t.val (X.map j z)))
    (L : VLine t) :
    ∀ᶠ i in U.f, ∀ hx hx', L.height V (x i) hx = L.height V (x' i) hx' := by
  obtain ⟨q⟩ := QC.Line.Frame.nonempty L.line.val z
  obtain ⟨a,b,ha,hb,⟨u,hu,r⟩,p⟩ := nearby V f j L h e q ht
  obtain ⟨a',b',ha',hb',⟨u',hu',r'⟩,p'⟩ := nearby V f j L h' e' q ht
  have mul (v w : I → V.R) : f (U.cls (fun i => v i * w i)) = f (U.cls v) * f (U.cls w) :=
    f.hom.map_mul (U.cls v) (U.cls w)
  have g := equal_val V f (a := fun i => a i * b' i) (b := fun i => a' i * b i)
    (by rw [mul,mul]; exact cross j inj hu hu' r r')
    (by rw [mul]; exact mul_ne_zero ha hb')
    (by rw [mul]; exact mul_ne_zero ha' hb)
  filter_upwards [p,p',g] with i hi hi' gi hx hx'
  obtain ⟨va,vb,eq⟩ := hi hx
  obtain ⟨va',vb',eq'⟩ := hi' hx'
  rw [eq,eq',sub_eq_sub_iff_add_eq_add]
  rw [V.ι_mul,V.ι_mul,V.val_mul va vb',V.val_mul va' vb] at gi
  exact gi (mul_ne_zero va vb')

end

public lemma VDivR.crystal {x x' : I → X V.R} {y y'}
    (h : U.Rep y x) (h' : U.Rep y' x')
    (e : X.map f y = X.map f y') (ht : t.val (X.map f y) ≠ 0)
    (d : VDivR t) :
    ∀ᶠ i in U.f, ∀ hx hx', eval V (x i) hx d = eval V (x' i) hx' d := by
  induction d using RealCoeff.inductionOn
  case add a b u v =>
    filter_upwards [u,v] with i ua ub hx hx'
    rw [map_add,map_add,ua hx hx',ub hx hx']
  case smul r a u =>
    filter_upwards [u] with i hi hx hx'
    rw [map_smul,map_smul,hi hx hx']
  case of' a =>
    simp only [eval_of]
    induction a with | div L =>
      let j : S ⟶ CommAlgCat.of k (FractionRing S) := CommAlgCat.ofHom
        (IsScalarTower.toAlgHom k S (FractionRing S))
      have inj : Function.Injective j := IsFractionRing.injective S (FractionRing S)
      exact crystalHeight V f j inj h h' rfl e.symm
        (by
          rw [← t.map]
          exact isUnit_iff_ne_zero.mpr (fun g => ht (inj (g.trans j.hom.map_zero.symm)))) L

end OAI.NumberTheory.Langlands.AG
