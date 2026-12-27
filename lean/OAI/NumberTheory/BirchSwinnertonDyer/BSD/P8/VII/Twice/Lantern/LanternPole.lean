module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Lantern.LanternEven
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Lantern.Sweep

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Lantern

open Common BSDSpec.P8.VII



variable {R T : Type} [CommRing R] [CommRing T]

namespace Card

def wt (c : Card) : ℕ := 2 * (c.i + c.j + c.k) + 3 * c.h.val
def deg (c : Card) : ℕ := c.i + c.j + c.k + 2 * c.h.val
def expn (c : Card) : ℕ := 2 * c.k + c.j

theorem parity {c b : Card} (h : c.wt = b.wt) : c.h = b.h := by
  unfold wt at h
  omega

theorem separate {c b : Card} (h : c.wt = b.wt) (e : c.expn = b.expn) : c = b := by
  unfold wt at h
  unfold expn at e
  ext <;> omega

theorem map (c : Card) (i : R →+* T) (s t r d : R) :
    i (c.val s t r d) = c.val (i s) (i t) (i r) (i d) := by simp [val]

theorem scale (c : Card) (z s t r d : R) :
    c.val (z^2*s) (z^2*t) (z^2*r) (z^3*d) = z ^ c.wt * c.val s t r d := by
  unfold val wt
  ring

theorem lead (c : Card) (x d : R) :
    c.val 1 x (x^2) d = x ^ c.expn * d ^ c.h.val := by unfold val expn; ring

end Card

variable [Algebra ℚ R] [Algebra ℚ T]

def brim (f : Card →₀ ℚ) (w : ℕ) (z s t r d : R) :=
  ∑ c ∈ f.support, algebraMap ℚ R (f c) * z ^ (w - c.wt) * c.val s t r d

theorem qcast (i : R →+* T) (q : ℚ) : i (algebraMap ℚ R q) = algebraMap ℚ T q :=
  DFunLike.congr_fun (Subsingleton.elim (i.comp (algebraMap ℚ R)) (algebraMap ℚ T)) q

theorem brim_map (i : R →+* T) (f : Card →₀ ℚ) (w : ℕ) (z s t r d : R) :
    i (brim f w z s t r d) = brim f w (i z) (i s) (i t) (i r) (i d) := by
  simp [brim,Card.map]

theorem brim_scale (f : Card →₀ ℚ) (w : ℕ) (h : ∀ c ∈ f.support, c.wt ≤ w)
    (z : R) (p : PairPt R) :
    brim f w z (z^2*p.s) (z^2*p.t) (z^2*fourth p) (z^3*bend p) =
    z ^ w * spread f p := by
  rw [brim,spread, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Card.scale,← mul_assoc, mul_assoc _ (z ^ (w - c.wt)), ← pow_add, Nat.sub_add_cancel (h c hc)]
  exact (congrArg (· * _) (mul_comm _ _)).trans (mul_assoc ..)

variable {K : Type} [Field K] [CharZero K]
open Polynomial

theorem brim_ne (f : Card →₀ ℚ) (b : Card) (hb : b ∈ f.support)
    (h : ∀ c ∈ f.support, c.wt ≤ b.wt)
    (i : ℚ[X] →+* K) (hi : Function.Injective i) (d : K) (hd : d ≠ 0) :
    brim f b.wt 0 1 (i X) ((i X)^2) d ≠ 0 := by
  let v : ℚ[X] := ∑ c ∈ f.support, if c.wt = b.wt then C (f c) * X ^ c.expn else 0
  have hv : v.coeff b.expn = f b := by
    unfold v
    rw [finsetSum_coeff, Finset.sum_eq_single_of_mem b hb]
    · simp
    intro c _ e
    split_ifs with he
    · simp [coeff_X_pow, show b.expn ≠ c.expn from fun w => e (Card.separate he w.symm)]
    · simp
  have hn : v ≠ 0 := fun e => Finsupp.mem_support_iff.mp hb (by rw [← hv,e,coeff_zero])
  convert mul_ne_zero (show i v ≠ 0 from fun e => hn (hi (by rw [e,map_zero])))
    (pow_ne_zero b.h.val hd) using 1
  rw [brim]
  unfold v
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  split_ifs with he
  · rw [Card.lead, Card.parity he, he]
    have e := DFunLike.congr_fun
      (Subsingleton.elim (algebraMap ℚ K) (i.comp C)) (f c)
    simp only [RingHom.comp_apply] at e
    simp only [e,Nat.sub_self,pow_zero,mul_one,map_mul,map_pow,mul_assoc]
  · have := h c hc
    rw [zero_pow (by omega),mul_zero,zero_mul,map_zero,zero_mul]

theorem test_generic {A : Prop} (run : ∀ {k : Type} [Field k] [CharZero k]
    (i : ℚ[X] →+* k), Function.Injective i →
    ∀ q : Cpt k, q.x = i X → q.x ≠ 0 → q.y ≠ 0 → A) : A := by
  let F := FractionRing ℚ[X]
  let k := AlgebraicClosure F
  let i := (algebraMap F k).comp (algebraMap ℚ[X] F)
  have hi : Function.Injective i := (algebraMap F k).injective.comp (IsFractionRing.injective ℚ[X] F)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (i (quintic ℚ)) (by decide : 0 < 2)
  let q : Cpt k := ⟨i X, y, by simp [hy, quintic]⟩
  refine run i hi q rfl (fun e => X_ne_zero (hi (by rw [map_zero]; exact e))) fun e => ?_
  exact (quintic_monic ℚ).ne_zero (hi (by rw [map_zero,← hy, show y = 0 from e]; simp))

theorem Burn.pole {N : LineBundle J.space} {u t : N.Section} {m : ℕ}
    (ht : Burn (2*m) t) (hu : Safe u) :
    ∃ f : Card →₀ ℚ, (∀ c ∈ f.support, c.deg ≤ m) ∧
      ∀ {k : Type} [Field k] [CharZero k] (p : PairPt k), ht.ratio u p = spread f p := by
  obtain ⟨f,hf⟩ := ht.exists_spread hu
  refine ⟨f, ?_, hf⟩
  intro c hc
  obtain ⟨b,hb,top⟩ := f.support.exists_max_image Card.wt ⟨c,hc⟩
  suffices b.wt ≤ 2*m by have := (top c hc).trans this; unfold Card.deg; unfold Card.wt at *; omega
  by_contra! high
  apply test_generic
  intro k _ _ j hj q hq hx hy
  apply light q hx hy
  intro R K _ _ _ _ _ i e x p z _ hi h ThinX ThinY hz s t r d hs hT hr hd es et er ed
  obtain ⟨a,ha⟩ := ht.ratio_bounded u x z ThinX ThinY p i _ h
  have v : brim f b.wt z s t r d = z ^ (b.wt - 2*m) * a := hi (by
    rw [brim_map,hs,hT,hr,hd,← bend, brim_scale f b.wt top, map_mul,map_pow,ha,hf,← mul_assoc,
      ← pow_add,Nat.sub_add_cancel high.le])
  have t := congrArg e v
  rw [brim_map,map_mul,map_pow,hz,es,et,er,hq,zero_pow (by omega),zero_mul] at t
  exact brim_ne f b hb top j hj _ ed t

theorem spread_mem (p : PairPt R) (f : Card →₀ ℚ) (m : ℕ) (hf : ∀ c ∈ f.support, c.deg ≤ m)
    (V : Submodule ℚ R)
    (basis : ∀ l : List (Fin 4), l.length = m → l.Pairwise (· ≤ ·) →
      (l.map (mainVec p)).prod ∈ V) :
    spread f p ∈ V := by
  have term (i j k : ℕ) (h : i+j+k ≤ m) : p.s^i * p.t^j * fourth p ^ k ∈ V := by
    let l : List (Fin 4) := List.replicate (m-(i+j+k)) 0 ++ List.replicate i 1 ++
      List.replicate j 2 ++ List.replicate k 3
    have sort : l.Pairwise (· ≤ ·) := by
      simp [l,List.pairwise_append,List.pairwise_replicate]
      intro _ b; omega
    simpa [l,mainVec,mul_assoc] using basis l (by simp [l]; omega) sort
  refine V.sum_mem fun c hc => ?_
  rw [← Algebra.smul_def]
  refine V.smul_mem _ ?_
  have h := hf c hc
  unfold Card.deg at h
  unfold card Card.val bend
  rcases show c.h.val = 0 ∨ c.h.val = 1 by omega with h0|h1
  · convert term c.i c.j c.k (by omega) using 1
    rw [h0]; ring
  · convert sub_mem (term (c.i+1) c.j (c.k+1) (by omega))
      (term c.i (c.j.val+2) c.k (by omega)) using 1
    rw [h1]; ring

open PairSpace in
theorem Burn.poly {N : LineBundle J.space} {u t : N.Section} {m : ℕ}
    (ht : Burn (2*m) t) (hu : Safe u) {ι : Type} [Fintype ι]
    (mon : ∀ {R : Type} [CommRing R], (Fin 4 → R) → ι → R)
    (map : ∀ {R T : Type} [CommRing R] [CommRing T] (i : R →+* T) x a,
      i (mon x a) = mon (i ∘ x) a)
    (spans : ∀ {R : Type} [CommRing R] [Algebra ℚ R] (p : PairPt R) (l : List (Fin 4)),
      l.length = m → l.Pairwise (· ≤ ·) →
      (l.map (mainVec p)).prod ∈ Submodule.span ℚ (Set.range (mon (mainVec p)))) :
    ∃ c : ι → ℚ, ∀ {k : Type} [Field k] [CharZero k] (p : PairPt k),
      ht.ratio u p = ∑ a, algebraMap ℚ k (c a) * mon (mainVec p) a := by
  obtain ⟨f,hf,h⟩ := ht.pole hu
  obtain ⟨c,e⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp
    (spread_mem (universal ℚ) f m hf _ (spans _))
  refine ⟨c, ?_⟩
  intro k _ _ p
  obtain ⟨i,rfl⟩ := (bijective (algebraMap ℚ k)).surjective p
  rw [h,spread_map,← e,map_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [Algebra.smul_def,map_mul,map,qcast,mainVec_map]


theorem candle_linear {u : L.Section} (hu : Safe u) :
    ∃ c : Fin 4 → ℚ, ∀ {k : Type} [Field k] [CharZero k] (p : PairPt k),
      candle_burn.ratio u p = ∑ a, algebraMap ℚ k (c a) * mainVec p a := by
  refine Burn.poly (m := 1) candle_burn hu (fun x => x) (by intros; rfl) ?_
  intro R _ _ p l hl _
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hl
  simp
  exact Submodule.subset_span ⟨a,rfl⟩

theorem sweep_zero {M : LineBundle J.space} {s : M.Section}
    (h : ∀ {k : Type} [Field k] [CharZero k] (p : PairPt k), s.app (rep p) = 0)
    (x : J.pts K) : s.app x = 0 := by
  refine sweep (fun x => s.app x = 0) h ?_ x
  intro R K k _ _ _ _ _ _ _ i e hi x y z hy hz _ _ _ _ h
  obtain ⟨a⟩ : Nonempty (M.fiber x).Frame := inferInstance
  have hx : a.coord (s.app x) = 0 :=
    hi (by rw [(M.map i _ hy).coord,s.naturality,h,map_zero,map_zero])
  simpa only [s.naturality,map_zero] using
    congrArg (M.map e _ hz) ((map_eq_zero_iff _ a.coord.injective).mp hx)

theorem sweep_cross {M : LineBundle J.space} (s : Fin 4 → M.Section)
    (a b : Fin 4)
    (h : ∀ {k : Type} [Field k] [CharZero k] (p : PairPt k),
      κ (rep p) a • (s b).app (rep p) = κ (rep p) b • (s a).app (rep p))
    (x : J.pts K) : κ x a • (s b).app x = κ x b • (s a).app x := by
  refine sweep (fun x => κ x a • (s b).app x = κ x b • (s a).app x) h ?_ x
  intro R K k _ _ _ _ _ _ _ i e hi x y z hy hz v c iv ev h'
  have hx : v a • (s b).app x = v b • (s a).app x := by
    obtain ⟨w⟩ : Nonempty (M.fiber x).Frame := inferInstance
    apply w.coord.injective
    apply hi
    rw [(M.map i _ hy).coord, (M.map i _ hy).coord]
    congr 1
    have iv' (a) : i (v a) = c * κ y a := congrFun iv a
    simp [iv', mul_smul, h']
  have ev' (a) : e (v a) = κ z a := congrFun ev a
  simpa [ev'] using congrArg (M.map e _ hz) hx

structure Shine (s : Fin 4 → L.Section) : Prop where
  safe (i) : Safe (s i)
  bpf {K : Type} [Field K] [CharZero K] (x : J.pts K) : ∃ i, (s i).app x ≠ 0
  pair {K : Type} [Field K] [CharZero K] (p : PairPt K) (i) :
    candle_burn.ratio (s i) p = mainVec p i

variable {s : Fin 4 → L.Section}

theorem Shine.generated (hs : Shine s) : LineBundle.Generated s := by
  refine LineBundle.Generated.of_field _ ?_
  intro k _ f
  have := qchar f
  obtain rfl : f = algebraMap ℚ k := Subsingleton.elim _ _
  exact hs.bpf

theorem Shine.frame (hs : Shine s) (x : J.pts K) :
    ∃ e : (L.fiber x).Frame, ∀ i, e.coord ((s i).app x) = κ x i := by
  obtain ⟨a,ha⟩ := κ_exists_one x
  have h (i) : (s i).app x = κ x i • (s a).app x := by
    conv_lhs => rw [← one_smul K ((s i).app x),← ha]
    apply sweep_cross
    intro k _ _ p
    rw [κ_rep, (candle_burn.ratio_eq ..).mp (hs.pair p i),
      (candle_burn.ratio_eq ..).mp (hs.pair p a),smul_comm]
  have hz : (s a).SpansAt x := by
    obtain ⟨i,hi⟩ := hs.bpf x
    rw [(s a).spansAt_field]
    exact fun e => hi (by rw [h,e,smul_zero])
  exact ⟨hz.frame, fun i => ((hz.frame.eq_coord_iff ..).mpr (h i).symm).symm⟩

theorem ratio_sum (d : Fin 4 → ℚ) (p : PairPt K) :
    candle_burn.ratio (∑ i, d i • s i) p =
      ∑ i, algebraMap ℚ K (d i) * candle_burn.ratio (s i) p := by
  simp [Burn.ratio,section_sum]

theorem shine_of (n : Fin 4 → L.Section) (safe : ∀ i, Safe (n i))
    (bpf : ∀ {k : Type} [Field k] [CharZero k] (x : J.pts k), ∃ i, (n i).app x ≠ 0)
    (indep : ∀ d : Fin 4 → ℚ,
      (∀ {k : Type} [Field k] [CharZero k] (x : J.pts k), (∑ i, d i • n i).app x = 0) →
      d = 0) :
    ∃ s, Shine s := by
  choose c eq using fun i => candle_linear (safe i)
  let A : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) :=
    { toFun := fun d j => ∑ i, d i * c i j
      map_add' := by intros; ext; simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [mul_assoc,Finset.mul_sum] }
  have v (d : Fin 4 → ℚ) {k : Type} [Field k] [CharZero k] (p : PairPt k) :
      candle_burn.ratio (∑ i, d i • n i) p =
      ∑ j, algebraMap ℚ k (A d j) * mainVec p j := by
    rw [ratio_sum]
    simp only [eq,A, LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum,map_sum,map_mul,
      Finset.sum_mul,mul_assoc]
    exact Finset.sum_comm
  have surj : Function.Surjective A := by
    apply LinearMap.surjective_of_injective
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro d hd
    apply indep
    intro k _ _ x
    apply sweep_zero
    intro k _ _ p
    rw [(candle_burn.ratio_eq ..).mp (v d p),hd]
    simp
  choose d hd using fun i => surj (Pi.single i 1)
  let s i := ∑ j, d i j • n j
  have pair {k : Type} [Field k] [CharZero k] (p : PairPt k) (i) :
      candle_burn.ratio (s i) p = mainVec p i := by
    simp [s,v,hd,Pi.single_apply]
  refine ⟨s, fun _ => Safe.sum _ _ safe, ?_, pair⟩
  intro k _ _ x
  obtain ⟨i,h⟩ := bpf x
  have z : (n i - ∑ j, c i j • s j).app x = 0 := by
    apply sweep_zero
    intro k _ _ p
    rw [LineBundle.Section.sub_app,sub_eq_zero]
    apply (candle_burn.spans p).frame.coord.injective
    change candle_burn.ratio (n i) p = candle_burn.ratio _ p
    simp [eq,ratio_sum,pair]
  by_contra! bad
  exact h (by simpa [section_sum,bad] using z)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Twice.Lantern
