module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Tape.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface.Height

/-!
# Adelic bookkeeping
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard

open P2 Geo Tape Real Filter Common

variable {O : Type} [CommRing O] {n g : ℕ} {M : Sketch O n}

namespace Tape
open Pole.VectorGrowth

variable {K : Level} {ι : Type} [Fintype ι]


def bag (a : ι → K) : Tariff K :=
  (Pole.vecGrowth (algebraMap K Qbar ∘ a)).downFinsupp K

lemma bag_total (a : ι → K) :
    (bag a).total = (Pole.vecGrowth (algebraMap K Qbar ∘ a)).width := by
  have h : (bag a).pin = Pole.vecGrowth (algebraMap K Qbar ∘ a) :=
    (vecGrowth_atLevel a).pin_eq_ofPlaces.symm.trans (isPin_vecGrowth _).pin_eq
  rw [← Tariff.pin_width,h]

lemma le_bag (a : ι → K) (v : Place K) (j : ι) :
    v.abs (a j) ≤ exp (bag a v) := by
  have h := vecGrowth_fits (algebraMap K Qbar ∘ a) j (K.above v)
  change (K.above v).abs ↑(a j) ≤ _ at h
  rw [AbsPlace.abs_coe, Level.res_above] at h
  simpa only [bag,Pole.downFinsupp_apply,Pole.down_eq] using! h


lemma bag_nn (a : ι → K) (ha : ∃ j, a j = 1) : 0 ≤ bag a := by
  intro v
  obtain ⟨j,hj⟩ := ha
  have := le_bag a v j
  rw [hj,map_one,one_le_exp_iff] at this
  exact this


lemma bag_padded_nn (a b : Fin n → K) (ha : b ⬝ᵥ a = 1)
    (hb : ∀ (v : Place K) j, v.abs (b j) ≤ 1) :
    0 ≤ bag a + Tariff.infinity K n := by
  intro v
  have h := (gauge_dot (g := 0) (r := 0) (fun j => Gauge.const (le_bag a v j))
    (q := 0) (L := b) (by simpa using hb v)).bound_tip
  rw [tip_dot, show tip ∘ (fun j => ink (g := 0) (a j)) = a by ext; simp,
    ha,map_one,one_le_exp_iff,zero_add] at h
  cases v <;> simpa [cap] using h



lemma Cover.mono {S : Set O} {i : O →+* K} {v : Place K} {r s : ℝ}
    (h : Cover S i v r) (le : r ≤ s) : Cover S i v s :=
  ⟨h.cap_le.trans le,fun z hz => (h.le z hz).trans (exp_le_exp.mpr le)⟩


end Tape


namespace Bridge

variable {X : Surface} {M : Sketch O X.n} (B : Bridge X M) (P : M.Pins X.g)


lemma overhead :
    ∃ (S : Set O) (_ : Subring.closure S = ⊤) (C : ℝ), 0 ≤ C ∧
      ∀ (K : Level) (i : O →+* K), B.Compatible i →
        ∃ d : Tariff K, 0 ≤ d ∧ d.total ≤ C ∧ ∀ v, Cover S i v (d v) := by
  have := B.finite
  obtain ⟨S,fin,gen⟩ := Subalgebra.fg_def.mp (Algebra.FiniteType.out (R := ℤ) (A := O))
  rw [Algebra.adjoin_int] at gen
  let := fin.fintype
  let a : Option S → O := Option.elim' 1 Subtype.val
  let m := (Pole.vecGrowth (B.base ∘ a)).width
  refine ⟨S,congrArg Subalgebra.toSubring gen, |m| + 1,by positivity, ?_⟩
  intro K i hi
  have h : 0 ≤ bag (i ∘ a) := bag_nn _ ⟨none,map_one _⟩
  have hn := Tariff.infinity_nonneg K zero_le_one
  refine ⟨bag (i ∘ a) + _, add_nonneg h hn,?_,fun v => ⟨?_,?_⟩⟩
  · rw [Tariff.total_add,Tariff.total_infinity,bag_total,
      show algebraMap K Qbar ∘ i ∘ a = B.base ∘ a from funext fun _ => RingHom.congr_fun hi _]
    gcongr
    exact le_abs_self _
  · rw [← infinity_one]
    exact le_add_of_nonneg_left (h v)
  · intro z hz
    exact (le_bag (i ∘ a) v (some ⟨z,hz⟩)).trans
      (exp_le_exp.mpr (le_add_of_nonneg_right (hn v)))


variable {K : Level} {i : O →+* K}


def Fee (hi : B.Compatible i) (C : ℝ) : Prop :=
  ∀ (x : M.G.pt i) (a), M.Coords x a →
    (bag a).total ≤ X.ht (B.image hi x) + C


lemma fee : ∃ C, 0 ≤ C ∧ ∀ (K : Level) (i : O →+* K) (hi : B.Compatible i), B.Fee hi C := by
  obtain ⟨C,h⟩ := X.ht_cmp
  refine ⟨|C|, abs_nonneg _,?_⟩
  intro K i hi x a ha
  rw [bag_total]
  have := (abs_le.mp (h _ _ (B.coords_image hi ha))).1
  linarith [le_abs_self C]


variable {B} {hi : B.Compatible i} {C : ℝ}


lemma Fee.fund (fee : B.Fee hi C) (x : M.G.pt i) :
    ∃ d : Tariff K, 0 ≤ d ∧ d.total ≤ X.ht (B.image hi x) + C ∧ funded d x := by
  obtain ⟨a,ha⟩ := M.exists_coords x
  obtain ⟨j,hj⟩ := ha.exists_unit
  let a' := (a j)⁻¹ • a
  have ha' := ha.smul (isUnit_iff_ne_zero.mpr (inv_ne_zero hj.ne_zero))
  have h : ∃ j, a' j = 1 := ⟨j,inv_mul_cancel₀ hj.ne_zero⟩
  exact ⟨_,bag_nn _ h,fee _ _ ha',_,ha',h,le_bag _⟩


lemma Fee.frugal (fee : B.Fee hi C) (hc : 0 ≤ C)
    (x : M.G.pt i) (b : Fin X.n → K) (hb : ∀ (v : Place K) j, v.abs (b j) ≤ 1) :
    ∃ d : Tariff K, 0 ≤ d ∧ d.total ≤ X.ht (B.image hi x) + C + X.n ∧
      (M.Frame b x → ∀ v, Frugal M v b x (d v)) := by
  by_cases h : M.Frame b x
  · obtain ⟨a,ha,e⟩ := coords_frame h
    refine ⟨_,bag_padded_nn a b e hb,?_, fun _ v => frugal_of_coords ha e ?_⟩
    · rw [Tariff.total_add,Tariff.total_infinity]
      gcongr
      exact fee _ _ ha
    · intro j
      exact (le_bag a v j).trans (exp_le_exp.mpr (le_add_of_nonneg_right
        (Tariff.infinity_nonneg K (by positivity) v)))
  · refine ⟨0,le_rfl,?_,fun e => (h e).elim⟩
    rw [Tariff.total_zero]
    have := X.ht_nonneg (B.image hi x)
    positivity


def allowance (B : Bridge X M) (P : M.Pins X.g) (C : ℝ) :=
  ∑ j, (2 * (X.ht (B.pin P j) + 1) + C + X.n)


lemma allowance_nn (hc : 0 ≤ C) : 0 ≤ B.allowance P C := by
  refine Finset.sum_nonneg fun j _ => ?_
  have := X.ht_nonneg (B.pin P j)
  positivity


lemma frames (fee : B.Fee hi C) (hc : 0 ≤ C) {s : ℕ} {I menu : Type}
    {H : Grid M i s I menu} {T : Set (FPlace K)} (sound : H.Sound P T)
    (z : M.G.pt i) (m : menu) (hz : z = H.z m)
    (t : ℝ) (ht : 1 ≤ t) (hz' : (stride s:ℝ)^2 * X.ht (B.image hi z) ≤ t) :
    ∃ d : Tariff K, 0 ≤ d ∧ d.total ≤ B.allowance P C * t ∧
      ∀ j v, Frugal M v H.b (stride s • (H.site j + z)) (d v) := by
  choose a ha c h using fun j => fee.frugal hc (P.atPt i j + stride s • z) H.b H.norm
  refine ⟨∑ j, a j, Finset.sum_nonneg (fun j _ => ha j),?_,?_⟩
  · rw [Tariff.total_sum,allowance,Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => (c j).trans ?_
    rw [map_add,image_pin,map_nsmul]
    have u := X.ht_add_le (B.pin P j) (stride s • B.image hi z)
    rw [X.ht_nsmul] at u
    have := X.ht_nonneg (B.pin P j)
    nlinarith [Nat.cast_nonneg (α:=ℝ) X.n]
  · intro k v
    have hf := H.frame k m
    obtain ⟨j,e⟩ := sound.over k
    rw [← hz] at hf
    rw [smul_add,e] at hf ⊢
    have le : a j ≤ ∑ j, a j :=
      Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ j)
    exact (h j hf v).mono (le v)


variable (B)


lemma ride :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Level) (i : O →+* K) (hi : B.Compatible i)
      (w : M.G.pt i) (u : Visit M i), P.Cheap w u →
      ∀ (s : ℕ) (t : ℝ), 1+s ≤ t → X.ht (B.image hi w) ≤ t →
      ∃ d : Tariff K, 0 ≤ d ∧ d.total ≤ C*t ∧
        (∀ x v, Holds M v (d v) (run P u x)) ∧
        ∀ v, ∃ c, Premium M X.g i v c ∧ c ≤ d v ∧ s*c ≤ d v := by
  obtain ⟨S,gen,a,ha,cov⟩ := B.overhead
  obtain ⟨b,hb,fee⟩ := B.fee
  have := B.finite
  have := Algebra.FiniteType.isNoetherianRing ℤ O
  obtain ⟨r,hr,pr⟩ := uniform_premium M X.g S gen
  obtain ⟨l,hl,mot⟩ := uniform_motion P S gen
  refine ⟨l*(a+1+b+b)+r*a, by positivity,?_⟩
  intro K i hi w u cheap s t ht hw
  obtain ⟨d,hd,dc,D⟩ := cov K i hi
  obtain ⟨e,he,ec,E⟩ := (fee K i hi).fund w
  obtain ⟨f,hf,fc,F⟩ := (fee K i hi).fund 0
  rw [map_zero,X.ht_zero,zero_add] at fc
  have dd : d ≤ d+e+f := (le_add_of_nonneg_right he).trans (le_add_of_nonneg_right hf)
  obtain ⟨p,hp,pc,H⟩ := mot K i (d+e+f) (fun v => (D v).mono (dd v)) w u cheap
    (funded_mono E ((le_add_of_nonneg_left hd).trans (le_add_of_nonneg_right hf)))
    (funded_mono F (le_add_of_nonneg_left (add_nonneg hd he)))
  have ht' : 1 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  have rd (v) : 0 ≤ r * d v := mul_nonneg hr.le (hd v)
  have sd (v) : 0 ≤ s * (r * d v) := mul_nonneg (Nat.cast_nonneg _) (rd v)
  have prem v := pr K i v _ (D v)
  refine ⟨p + ((1+s)*r) • d, add_nonneg hp
    (fun v => mul_nonneg (by positivity) (hd v)), ?_,?_,?_⟩
  · rw [Tariff.total_add,Tariff.total_smul,add_mul _ (r*a), mul_assoc l,
      show r*a*t = t*r*a by ring]
    refine add_le_add (pc.trans (mul_le_mul_of_nonneg_left ?_ hl.le)) ?_
    · rw [Tariff.total_add,Tariff.total_add]
      linarith [mul_nonneg ha (sub_nonneg.mpr ht'), mul_nonneg hb (sub_nonneg.mpr ht')]
    · have := Tariff.total_nonneg hd
      gcongr
  · intro x v
    refine (H v _ (prem v) x).shrink ?_
    rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    linarith [sd v]
  · intro v
    rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    have : 0 ≤ p v := hp v
    exact ⟨_,prem v, by linarith [sd v], by linarith [rd v]⟩

lemma estimates_impl :
    ∃ D : ℝ, 0 < D ∧
      ∀ (K : Level) (i : O →+* K) (hi : B.Compatible i),
        P.Estimates i (fun z => X.ht (B.image hi z)) D := by
  obtain ⟨c,hc,fee⟩ := B.fee
  obtain ⟨a,ha,R⟩ := B.ride P
  have hn := allowance_nn (B := B) P hc
  let G : ℝ := X.n + 10
  have gn : 1 ≤ G := by unfold G; linarith
  refine ⟨16*(a+B.allowance P c+G+1), ?_,?_⟩
  · unfold G; positivity
  intro K i hi s I menu _ H T sound u w cheap m eu δ dp ds k F fin
  let t := 1+s+(-Real.log δ)+(stride s:ℝ)^2 * X.ht (B.image hi u.center) + X.ht (B.image hi w)
  have := Real.log_nonpos dp.le ds
  have := X.ht_nonneg (B.image hi w)
  have := mul_nonneg (sq_nonneg (stride s:ℝ)) (X.ht_nonneg (B.image hi u.center))
  have ht : 1 ≤ t := by unfold t; linarith
  obtain ⟨d,hd,dc,D,dprem⟩ := R K i hi w u cheap s t (by unfold t; linarith)
    (by unfold t; linarith)
  obtain ⟨f,hf,fc,F'⟩ := frames P (fee K i hi) hc sound u.center m eu t ht
    (by unfold t; linarith)
  have gg : G ≤ G*t := le_mul_of_one_le_right (by linarith) ht
  have tg : t ≤ G*t := le_mul_of_one_le_left (by linarith) gn
  let e := Tariff.infinity K (G*t)
  have he := Tariff.infinity_nonneg K (show 0 ≤ G*t by linarith)
  have ld : d ≤ d+f+e := (le_add_of_nonneg_right hf).trans (le_add_of_nonneg_right he)
  have lf : f ≤ d+f+e := (le_add_of_nonneg_left hd).trans (le_add_of_nonneg_right he)
  have le : e ≤ d+f+e := le_add_of_nonneg_left (add_nonneg hd hf)
  have bill : Receipt P H u δ (d+f+e) :=
    { large v := by
        refine le_trans ?_ (le v)
        cases v
        · simp [cap,e]
        · simpa [cap,e,G] using gg
      arch v := by
        refine le_trans ?_ (le _)
        simp only [e,Tariff.infinity_infinite]
        exact le_trans (by unfold t; linarith) tg
      holds j v := (D _ _).shrink (ld v)
      frugal j v := (F' j v).mono (lf v)
      prem v := by
        obtain ⟨y,p,hy,hy'⟩ := dprem v
        exact ⟨y,p,hy.trans (ld v),hy'.trans (ld v)⟩ }
  obtain ⟨r,hr,rc,h⟩ := bill.charge dp k F fin
  refine ⟨r,hr,rc.trans ?_,h⟩
  change _ ≤ _ * t
  simp only [e,Tariff.total_add,Tariff.total_infinity]
  linarith only [dc,fc,ht]

end Bridge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
