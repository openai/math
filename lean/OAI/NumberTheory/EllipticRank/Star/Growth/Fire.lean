module

public import OAI.NumberTheory.EllipticRank.Star.Capacity.Dual
public import OAI.NumberTheory.RankCircuits.ModGeo.Basic

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Growth
open OAI.NumberTheory.RankCircuits.Modular OAI.NumberTheory.ExtendedRiemannHypothesis

open Capacity

abbrev Duo (P Q : Type) := WithLp 2 (P × Q)

def duo {P Q : Type} (x : P) (y : Q) : Duo P Q := WithLp.toLp _ (x,y)

def Rich (P : Type) [MetricSpace P] :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∃ p : MPrice (Duo P E), ∀ x y, p.d x y = dist x y

/-- Any pair and zero lie on a common flat. -/
def Flats (P : Type) [MetricSpace P] (o : P) :=
  ∀ x y : P, ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (g : E → P), (∀ x y, dist (g x) (g y) = dist x y) ∧ g 0 = o ∧
      x ∈ Set.range g ∧ y ∈ Set.range g

variable {P Q E : Type} [MetricSpace P] [MetricSpace Q]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma duo_dist (x y : Duo P Q) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  have h : dist x y = Real.sqrt (dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) := by
    rw [WithLp.prod_dist_eq_add (by simp), Real.sqrt_eq_rpow]
    norm_num
  rw [h, Real.sq_sqrt (by positivity)]

lemma duo_sq (x x' : P) (y y' : Q) :
    dist (duo x y) (duo x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 :=
  duo_dist ..

@[simp] lemma duo_const_left (x : P) (y y' : Q) :
    dist (duo x y) (duo x y') = dist y y' :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by simp [duo_sq])

@[simp] lemma duo_const_right (x x' : P) (y : Q) :
    dist (duo x y) (duo x' y) = dist x x' :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by simp [duo_sq])

lemma Rich.ahead [FiniteDimensional ℝ E] (h : Rich P) : Rich (Duo P E) := by
  intro F _ _ _
  obtain ⟨p,hp⟩ := h (Duo E F)
  refine ⟨p.pull (fun x => duo x.fst.fst (duo x.fst.snd x.snd)), fun x y => ?_⟩
  rw [MPrice.pull_d,hp]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [duo_sq,duo_sq,duo_dist x,duo_dist x.fst,add_assoc]

lemma Rich.sub (h : Rich P) (e : Q → P) (iso : ∀ x y, dist (e x) (e y) = dist x y) :
    Rich Q := by
  intro V _ _ _
  obtain ⟨p,hp⟩ := h V
  refine ⟨p.pull (fun x => duo (e x.fst) x.snd), fun x y => ?_⟩
  rw [MPrice.pull_d,hp]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by rw [duo_sq,iso,duo_dist x])

lemma flats_inner : Flats E 0 :=
  fun _ _ => ⟨E, inferInstance, inferInstance, id, fun _ _ => rfl, rfl, ⟨_,rfl⟩, ⟨_,rfl⟩⟩

variable {o : P}

lemma Flats.mul {i : Q} (h : Flats P o) (k : Flats Q i) : Flats (Duo P Q) (duo o i) := by
  intro x y
  obtain ⟨V,_,_,e,de,e0,⟨u,eu⟩,v,ev⟩ := h x.fst y.fst
  obtain ⟨V',_,_,e',de',e0',⟨u',eu'⟩,v',ev'⟩ := k x.snd y.snd
  refine ⟨Duo V V',inferInstance,inferInstance,fun z => duo (e z.fst) (e' z.snd), ?_,
    congrArg₂ duo e0 e0', ⟨duo u u',congrArg₂ duo eu eu'⟩, duo v v',congrArg₂ duo ev ev'⟩
  exact fun a b => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by rw [duo_sq,de,de',duo_dist a])

variable {I : Type} [Fintype I] [Nonempty I]

theorem Rich.fire [Price.Geometry] (rich : Rich P) (fl : Flats P o)
    (w : I → P) (t z : P) {A D : ℝ} (hA : 0 < A)
    (hw : ∀ i, dist z (w i) ∈ Set.Ioc 0 A) (far : D + A < dist t z) :
    ∃ p : MPrice P, (∀ x y, p.d x y = dist x y) ∧ ∀ N, Hit p.price w t D N := by
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between ((one_lt_div hA).mpr (show A < dist t z - D by linarith))
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Fintype.card I : ℝ) hρ
  obtain ⟨q,hq⟩ := rich (Screen.Loft (Fin n))
  let lift (x : P) : Duo P (Screen.Loft (Fin n)) := duo x 0
  refine ⟨q.pull lift, by simp [hq,lift], fun N =>
    (hit_pull (p := q.price) lift w t).mpr
      (screen hρ ?_ (duo z) ?_ hA.le ?_ ?_ N)⟩
  · rw [Fintype.card_fin]
    exact hn.le.trans (pow_le_pow_right₀ hρ.le (Nat.le_succ n))
  · exact fun x y => (hq ..).trans (duo_const_left ..)
  · intro i
    obtain ⟨V,_,_,g,dg,-,⟨a,ga⟩,b,gb⟩ := fl z (w i)
    refine ⟨_,hw i,fun x r => duo (g (AffineMap.lineMap a b r)) x,
      by simp [ga], by simp [gb,lift], ?_⟩
    intro x r y s
    change q.d _ _ ^ 2 = _
    rw [hq,duo_sq,dg,dist_lineMap_lineMap,Real.dist_eq,mul_pow,sq_abs,← dg a b,ga,gb,add_comm]
  · change _ < q.d (duo t 0) (duo z 0)
    rw [hq,duo_const_right]
    rw [lt_div_iff₀ hA] at hρ'
    linarith

end Growth
end OAI.NumberTheory.EllipticRank.Star
