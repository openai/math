module

public import OAI.NumberTheory.BSD.C04.D.Finish.Leaf
import OAI.NumberTheory.BSD.C04.B.Complete.Field
import OAI.NumberTheory.BSD.C04.Assembly.TapeMeasure
import OAI.NumberTheory.BSD.C04.Indep
import OAI.NumberTheory.BSD.Central.Arith.Down

/-!
# Independence for point packets

Given finitely many distinct labels on one column, and nonnegative depths summing to at
most its span, the corresponding packets are independent. This also
holds on specializations under the distinctness and unramified
conditions. Also mixed point and (dominated-by-)wall packets.

We pass through three stages: tape at arbitrarily large widths;
slot at fixed width, pulling back via radices; packet limit. We
use radices other than the current prime: they are bijective on
specializations there and commute exactly with specializing cuts.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR OrderDual Function
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen Topology

namespace OAI.NumberTheory.BSD.C04.Finish

section
variable {A : AC} [A.Tensor]

/-- Reduction of a bundle morphism, viewed in the corresponding local category. -/
abbrev rmap (v : A.Place) (t : ℝ) {B D : A.Bundle} (f : B ⟶ᵦ D) :
    v.RL t B ⟶ₒ v.RL t D :=
  (v.redL t).map f.obj

lemma rmap_dspec (v : A.Place) (t : ℝ) {B D : A.Bundle} (f : B ⟶ᵦ D)
    (hf : Injective (rmap v t f).dapply) (x : D.DCut) :
    (rmap v t f).dmap (v.dspec t D x) = v.dspec t B (f.fiber.dmap x) := by
  apply eq_of_len (v.dmap_dspec_le t f le_rfl)
  rw [Hom.len_dmap_of_injective hf, v.len_dspec, v.len_dspec]
  exact mul_le_mul_of_nonneg_left (Hom.len_dmap_le ..) (le_max_right ..)

lemma rmap_inj {v : A.Place} {t : ℝ} {B D : A.Bundle} (f : B ⟶ᵦ D)
    (hf : Surjective (f.red v t)) :
    Injective (rmap v t f).dapply :=
  Hom.injective_dapply.mpr hf

end

private lemma sector_inj {S : ArithSys} {B D : S.A.Bundle} (f : B ⟶ᵦ D)
    (s : Sector) (t : ℝ) (h : Surjective (f.red (S.place s.p) t)) :
    Injective (rmap (S.sector s) t f).dapply := by
  have e := (S.branch s.v).each
  apply rmap_inj
  have he : Surjective ((S.place s.p).down (S.sector s) t _ ∘ₒ
      ((S.place s.p).red t).map f.obj) := (e.down_surjective t D.obj).comp h
  rw [e.down_natural] at he
  exact Surjective.of_comp he

namespace Leaf

variable {S : ArithSys} {E : Geo} {ι : Type} [Finite ι]
  (L : Leaf S E ι)

variable {B D : Box}

section

variable [SlotAPI] (s : Sector) (hs : s.p ∈ goodPrimes E)
include hs

lemma rad_inj (B : Box) {a b : ℝ} (h : a ≤ b)
    {q : goodPrimes E} (hq : q ≠ ⟨s.p, hs⟩) (t : ℝ) :
    Injective (rmap (S.sector s) t (L.X.srad B q h)).dapply :=
  sector_inj _ _ _ (L.pre.srad_red_bijective B hq h t).surjective

lemma res_inj (h : B ≤ D) (w t : ℝ) :
    Injective (rmap (S.sector s) t (L.X.res h w)).dapply :=
  sector_inj _ _ _ (L.pre.res_red_surjective ⟨_,hs⟩ h w t)

lemma ev_inj {w : ℝ} (hw : B.h * Real.log s.p.val ≤ w) (t : ℝ) :
    Injective (rmap (S.sector s) t (L.X.eval B w)).dapply :=
  sector_inj _ _ _ (L.pre.eval_red_surjective ⟨_,hs⟩ hw t)

end

variable {α : Type} [Fintype α]

private lemma indep_limit {M : Type*} [RankLat M] {f : ℕ → α → M} {g : α → M}
    (h : ∀ n, iSupIndep (f n))
    (ht : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (g i))) :
    iSupIndep g := by
  classical
  have ht' (s : Finset α) : Tendsto (fun n => s.sup (f n)) atTop (𝓝 (s.sup g)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s _ ih =>
      simp only [Finset.sup_insert]
      exact (ht i).sup_nhds ih
  have hs : Tendsto (fun n => ⨆ i, f n i) atTop (𝓝 (⨆ i, g i)) := by
    simpa [Finset.sup_eq_iSup] using ht' Finset.univ
  exact iSupIndep_iff_len_iSup.mpr (tendsto_nhds_unique_of_eventuallyEq hs.len
    (tendsto_finsetSum _ fun i _ => (ht i).len) (.of_forall fun n => (h n).len_iSup))

private lemma indep_dmap {C : Stage} [C.Full] {X Y : C.Obj} {f : X ⟶ₒ Y}
    (hf : Injective f.dapply) (x : α → Y.DCut) :
    iSupIndep (fun i => f.dmap (x i)) ↔ iSupIndep x := by
  rw [iSupIndep_iff_len_iSup, iSupIndep_iff_len_iSup, ← f.dgc.l_iSup]
  simp only [Hom.len_dmap_of_injective hf]

section

variable (x : α → L.X.SlotCuts B)
    (hf : ∀ i, L.X.DFollows B (x i))
    (y : ∀ w, α → (L.X.tape w).DCut)
    (he : ∀ᶠ w in atTop, ∀ i, (L.X.eval B w).fiber.dmap (x i w) ≤ y w i)

include hf he

private lemma indep (hy : ∀ᶠ w in atTop, iSupIndep (y w)) (a : ℝ) :
    iSupIndep (fun i => x i a) := by
  obtain ⟨w,h1,h2,ha,hb⟩ := (hy.and (he.and
    ((eventually_ge_atTop a).and (eventually_ge_atTop B.m)))).exists
  obtain ⟨p⟩ := (env S E).exists_prime
  have h3 := (indep_dmap (L.eval_inj hb) (fun i => x i w)).mp (h1.mono h2)
  have h4 := (indep_dmap (Hom.injective_dapply.mpr
    (L.pre.sharp B p ha).bijective.surjective) _).mpr h3
  simpa only [fun i => hf i p ha] using h4

private lemma loc_indep [SlotAPI] (s : Sector) (hs : s.p ∈ goodPrimes E)
    (hy : ∀ᶠ w in atTop, TapeIndep (S.tapeOverlap (L.X.tape w)) s (y w))
    {t : ℝ} (ht : 0 < t) (a : ℝ) :
    iSupIndep (fun i => (S.sector s).dspec t _ (x i a)) := by
  obtain ⟨w,h1,h2,ha,hb⟩ := (hy.and (he.and
    ((eventually_ge_atTop a).and (eventually_ge_atTop (B.h * Real.log s.p.val))))).exists
  have h1' : iSupIndep (fun i => (S.sector s).dspec t _ (y w i)) :=
    (iSupIndep_image_iff ((S.sector s).dspec_mono t _)
      (le_max_right t 0) ((S.sector s).len_dspec t _)).mpr fun i => by
        rw [disjoint_iff, ← len_eq_zero, ← S.tapeOverlap_eq_len]
        exact h1 t ht i
  obtain ⟨q,hq⟩ := (env S E).exists_ne ⟨_,hs⟩
  have h3 := (indep_dmap (L.ev_inj s hs hb t)
    (fun i => (S.sector s).dspec t _ (x i w))).mp
    (h1'.mono fun i => (S.sector s).dmap_dspec_le t _ (h2 i))
  have e := L.rad_inj s hs B ha hq t
  have h4 := (indep_dmap e _).mpr h3
  simpa only [rmap_dspec _ _ _ e, fun i => hf i q ha] using h4

end

/-- Independence generically and on all allowed specializations. -/
structure StrongIndep (E : Geo) (loc : Nat.Primes → Prop) {α : Type} {S : ArithSys}
    (D : S.A.Bundle) (x : α → D.DCut) : Prop where
  gen : iSupIndep x
  spec (s : Sector) : s.p ∈ goodPrimes E → loc s.p → ∀ {t}, 0 < t →
    iSupIndep (fun i => (S.sector s).dspec t _ (x i))

private lemma strong_limit {loc : Nat.Primes → Prop} {U : S.A.Bundle}
    {f : ℕ → α → U.DCut} {g : α → U.DCut}
    (h : ∀ n, StrongIndep E loc U (f n))
    (ht : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (g i))) :
    StrongIndep E loc U g :=
  ⟨indep_limit (fun n => (h n).gen) ht, fun s hs hp _ hd =>
    indep_limit (fun n => (h n).spec s hs hp hd)
      (fun i => (((S.sector s).continuous_dspec _ _).tendsto _).comp (ht i))⟩

section Mixed

variable {v : Col ι} (hv : v.Allowed)
    (P : α → Pt) (hP : ∀ i, P i ∈ ShaFiniteness.Algebraic E) (hpi : Injective P)

section

variable {κ : Type} [Fintype κ]
    (j : κ → ℤ) (hj : Injective j)
    (r : κ → ℚ) (hr : ∀ i, 0 ≤ r i)
    (W : κ → L.X.SlotCuts B)
    (hf : ∀ i, L.X.DFollows B (W i))
    (he : ∀ᶠ w in atTop, ∀ i, (L.X.eval B w).fiber.dmap (W i w) ≤
      L.g w (.wall (v.wall (j i)) (r i)))

include hv hP hpi hj hr hf he

private lemma prof_indep [SlotAPI] {β : ℝ} (hβ : 0 < β)
    (t : α → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hs : (∑ i, t i / β) + (∑ i, (r i : ℝ)) ≤ L.span v) (a : ℝ) :
    StrongIndep E (fun p => TapeSplit E p P) (L.X.slot B a)
      (Sum.elim (fun i => L.prof B a v (P i) β (t i)) (fun i => W i a)) := by
  obtain ⟨z,hz⟩ := (Set.finite_range t).bddAbove
  let D : Box := ⟨B.band, max z B.h, lt_max_of_lt_right B.pos⟩
  have hu (i) : t i ∈ Set.Icc 0 D.h :=
    ⟨ht i, (hz (Set.mem_range_self _)).trans (le_max_left ..)⟩
  let y (w) i := L.g w (.mixed B.band v P β t j r i)
  let x : α ⊕ κ → L.X.SlotCuts B :=
    Sum.elim (fun i w => L.prof B w v (P i) β (t i)) W
  have xf : ∀ i, L.X.DFollows B (x i)
    | .inl i => L.prof_follows hv (hP i) hβ _ _
    | .inr i => hf i
  have xe : ∀ᶠ w in atTop, ∀ i, (L.X.eval B w).fiber.dmap (x i w) ≤ y w i := by
    filter_upwards [he, eventually_ge_atTop B.m, eventually_ge_atTop D.m]
      with w hw hb hd
    rintro (i|i)
    · exact Hom.dmap_le_iff_le_dcomap.mpr (L.prof_eq hv (hP i) hβ hb
        ((mul_le_mul_of_nonneg_right (hu i).2 B.band.ell_pos.le).trans hd)).le
    · exact hw i
  have mix (w) (hw : D.m ≤ w) :=
    (L.law (D.m_pos.trans_le hw)).mixed_indep D hw hv P hP hpi hβ t hu j hj r hr hs
  rw [show Sum.elim _ _ = fun i => x i a from funext fun i => by cases i <;> rfl]
  constructor
  · exact L.indep x xf y xe ((eventually_ge_atTop D.m).mono fun w hw => (mix w hw).1) a
  · intro s hs hp d hd
    refine L.loc_indep x xf y xe s hs ?_ hd a
    filter_upwards [eventually_ge_atTop D.m, eventually_ge_atTop (D.h * Real.log s.p.val)]
      with w hw hk
    exact (mix w hw).2 s hs hk hp

lemma mixed_indep [SlotAPI] (d : α → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hs : (∑ i, d i) + (∑ i, (r i : ℝ)) ≤ L.span v) (a : ℝ) :
    StrongIndep E (fun p => TapeSplit E p P) (L.X.slot B a)
      (Sum.elim (fun i => L.packet B a v (P i) (d i)) (fun i => W i a)) := by
  have hn (n : ℕ) : (0 : ℝ) < n + 1 := by positivity
  refine strong_limit (fun n =>
    L.prof_indep hv P hP hpi j hj r hr W hf he (hn n)
      (fun i => (n+1)*d i) (fun i => mul_nonneg (hn n).le (hd i)) ?_ a) ?_
  · simpa only [mul_div_cancel_left₀ _ (hn n).ne'] using hs
  · rintro (i|i)
    · exact L.tendsto_prof hv (hP i) ..
    · exact tendsto_const_nhds

end

include hv hP hpi

lemma pkt_indep [SlotAPI] (B : Box) (w : ℝ) (d : α → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hs : ∑ i, d i ≤ L.span v) :
    StrongIndep E (fun p => TapeSplit E p P) (L.X.slot B w)
      (fun i => L.packet B w v (P i) (d i)) := by
  have h := L.mixed_indep (B := B) hv P hP hpi Empty.elim (fun i => i.elim)
    Empty.elim (fun i => i.elim) Empty.elim (fun i => i.elim)
    (.of_forall fun _ i => i.elim) d hd (by simpa) w
  exact ⟨h.gen.comp Sum.inl_injective, fun s hs p _ hd =>
    (h.spec s hs p hd).comp Sum.inl_injective⟩

end Mixed

variable {v : Col ι} (hv : v.Allowed)
    (P : α → Pt) (hP : ∀ i, P i ∈ ShaFiniteness.Algebraic E) (hpi : Injective P)

include hv

lemma pkt_max {q : Pt} (hq : q ∈ ShaFiniteness.Algebraic E) (B : Box) (w d : ℝ) :
    L.packet B w v q (max d 0) = L.packet B w v q d := by
  rcases le_total 0 d with h|h
  · rw [max_eq_left h]
  · rw [max_eq_right h, L.pkt_empty hv hq _ _ le_rfl, L.pkt_empty hv hq _ _ h]

lemma len_pkt {q : Pt} (hq : q ∈ ShaFiniteness.Algebraic E) (B : Box) (w : ℝ) {d : ℝ}
    (hd : 0 ≤ d) (hs : d ≤ L.span v) :
    len (L.packet B w v q d) = len (⊤ : (L.X.slot B w).DCut) * (d / L.span v) := by
  rw [L.len_packet hv hq, max_eq_left hd, min_eq_right ((div_le_one (L.span_pos v)).mpr hs)]
  simp [AC.Bundle.rank]

include hP

private lemma sum_len (B : Box) (w : ℝ) (d : α → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hs : ∑ i, d i ≤ L.span v) :
    ∑ i, len (L.packet B w v (P i) (d i)) =
      len (⊤ : (L.X.slot B w).DCut) * ((∑ i, d i) / L.span v) := by
  rw [Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => L.len_pkt hv (hP i) B w (hd i)
    ((Finset.single_le_sum (fun j _ => hd j) hi).trans hs)

include hpi
variable [SlotAPI]

lemma pkt_law (B : Box) (w : ℝ) (d : α → ℝ) :
    len (⨆ i, L.packet B w v (P i) (d i)) =
      len (⊤ : (L.X.slot B w).DCut) * min 1 ((∑ i, max (d i) 0) / L.span v) := by
  suffices ∀ e : α → ℝ, (∀ i, 0 ≤ e i) →
      len (⨆ i, L.packet B w v (P i) (e i)) =
      len (⊤ : (L.X.slot B w).DCut) * min 1 ((∑ i, e i) / L.span v) by
    simpa only [fun i => L.pkt_max hv (hP i)] using this _ fun i => le_max_right (d i) 0
  intro e he
  have ha := L.span_pos v
  rcases le_total (∑ i, e i) (L.span v) with h|h
  · rw [(L.pkt_indep hv P hP hpi B w e he h).gen.len_iSup, L.sum_len hv P hP B w e he h,
      min_eq_right ((div_le_one ha).mpr h)]
  · obtain ⟨k,hk,hk1,hks⟩ : ∃ k : ℝ, 0 ≤ k ∧ k ≤ 1 ∧ ∑ i, k * e i = L.span v := by
      have hu := ha.trans_le h
      exact ⟨_, div_nonneg ha.le hu.le, (div_le_one hu).mpr h,
        by rw [← Finset.mul_sum, div_mul_cancel₀ _ hu.ne']⟩
    rw [min_eq_left ((one_le_div ha).mpr h), mul_one]
    refine le_antisymm (len_mono le_top) (le_of_eq_of_le ?_ (len_mono (iSup_mono fun i =>
      L.pkt_mono hv (hP i) B w (mul_le_of_le_one_left (he i) hk1))))
    have hk' (i) := mul_nonneg hk (he i)
    rw [(L.pkt_indep hv P hP hpi B w _ hk' hks.le).gen.len_iSup,
      L.sum_len hv P hP B w _ hk' hks.le, hks, div_self ha.ne', mul_one]

lemma pkt_spread (B : Box) (w : ℝ) (d : α → ℝ) (hsum : ∑ i, max (d i) 0 = L.span v)
    (s : Sector) (hs : s.p ∈ goodPrimes E) (hp : TapeSplit E s.p P)
    {t : ℝ} (ht : 0 < t) :
    (⨆ i, (S.sector s).dspec t _ (L.packet B w v (P i) (d i))) = ⊤ := by
  have hd (i) := le_max_right (d i) 0
  have hi := (L.pkt_indep hv P hP hpi B w _ hd hsum.le).spec s hs hp ht
  simp only [fun i => L.pkt_max hv (hP i)] at hi
  rw [← hi.image_iSup ((S.sector s).dspec_mono t _) (le_max_right t 0)
    ((S.sector s).len_dspec t _), ← (S.sector s).dspec_top t (L.X.slot B w)]
  congr 1
  apply eq_of_len_eq le_top
  rw [L.pkt_law hv P hP hpi, hsum, div_self (L.span_pos v).ne', min_self, mul_one]

end Leaf

/-! ## Split labels and prefix exactness -/

section

/-- A label defined over some unramified Galois field. -/
def ClearLabel (E : Geo) (p : Nat.Primes) (P : Pt) : Prop :=
  ∃ (F : Amb) (_ : NumberField F) (_ : IsGalois ℚ F),
    Unram F p ∧ P ∈ Defined E F

variable {E : Geo} {p : Nat.Primes} {P : Pt}

lemma ClearLabel.alg (h : ClearLabel E p P) : P ∈ ShaFiniteness.Algebraic E := by
  obtain ⟨F,_,_,_,hp⟩ := h
  exact Defined.algebraic F hp

lemma split_dyad (hp : p ∈ goodPrimes E) {α : Type} [Finite α] (Q : α → Dyad) :
    TapeSplit E p (fun i => Q i) := by
  obtain ⟨n, hn⟩ := (eventually_all.mpr fun i => Dyad.eventually_mem_grid (Q i)).exists
  have hv : ¬ p.val ∣ 2 ^ n := by
    have hp' : 5 ≤ p.val := hp.1
    exact fun h => (not_le_of_gt (by omega : 2 < p.val))
      (Nat.le_of_dvd (by decide) (p.prop.dvd_of_dvd_pow h))
  exact ⟨⟨gridField E (2 ^ n), inferInstance, inferInstance, unram_gridField hp hv,
    fun i => grid_defined _ _ (hn i)⟩,
    fun e i j => contact_grid e hp hv (hn i) (hn j)⟩

lemma clearLabel_dyad (hp : p ∈ goodPrimes E) (Q : Dyad) : ClearLabel E p Q := by
  obtain ⟨F,_,_,hun,h⟩ := (split_dyad hp (fun _ : Unit => Q)).1
  exact ⟨F, inferInstance, inferInstance, hun, h ()⟩

private lemma two_labels (hp : p ∈ goodPrimes E) (h : ClearLabel E p P) :
    ∃ q : Bool → Pt, q false = P ∧ Injective q ∧ TapeSplit E p q ∧
      ∀ i, q i ∈ ShaFiniteness.Algebraic E := by
  obtain ⟨F,_,_,hun,hP⟩ := h
  obtain ⟨g,hg⟩ := exists_ne (0 : Dyad)
  let Q (i : Bool) : Dyad := if i then g else 0
  obtain ⟨⟨K,_,_,hun',hQ⟩,hc⟩ := split_dyad hp Q
  have halg (i) : P + (Q i : Pt) ∈ Defined E (F ⊔ K) :=
    add_mem (Defined.mono le_sup_left hP) (Defined.mono le_sup_right (hQ i))
  refine ⟨_, ?_, ?_, ⟨⟨F ⊔ K, inferInstance, isGalois_sup .., unram_sup hun hun', halg⟩, ?_⟩,
    fun i => Defined.algebraic _ (halg i)⟩
  · simp [Q]
  · intro i j hij
    have he : Q i = Q j := Subtype.ext (add_left_cancel hij)
    cases i <;> cases j
    · rfl
    · exact (hg he.symm).elim
    · exact (hg he).elim
    · rfl
  · intro e i j
    simpa [contact] using hc e i j

end

namespace Leaf

variable {S : ArithSys} {E : Geo} {ι : Type} [Finite ι]
  (L : Leaf S E ι)

variable [SlotAPI] {v : Col ι} (hv : v.Allowed)
    (s : Sector) (hs : s.p ∈ goodPrimes E) {P : Pt} (hp : ClearLabel E s.p P)

include hv hs hp

lemma spec_age_pkt (B : Box) (w t u d : ℝ) :
    (S.sector s).dspec t _ (L.u B w u ⊓ L.packet B w v P d) =
      (S.sector s).dspec t _ (L.u B w u) ⊓
        (S.sector s).dspec t _ (L.packet B w v P d) := by
  obtain ⟨q,rfl,hi,hq,ha⟩ := two_labels hs hp
  refine (L.single hv hp.alg B w).reduce_age_inf_pkt (L.single hv (ha true) B w) ()
    ((S.sector s).dspec_mono ..) ((S.sector s).len_dspec t _) ?_ u d
  intro a h
  rcases le_or_gt t 0 with ht|ht
  · rw [disjoint_iff_inf_le]
    refine inf_le_left.trans (le_of_eq (len_eq_zero.mp ?_))
    rw [AC.Place.len_dspec, max_eq_right ht, zero_mul]
  · let x (i : Bool) := if i then L.span v - a else a
    have hx : ∀ i, 0 ≤ x i
      | false => h.1
      | true => sub_nonneg.mpr h.2
    have hs' : ∑ i, x i ≤ L.span v := by simp [x]
    exact ((L.pkt_indep hv q ha hi B w x hx hs').spec s hs hq ht).pairwiseDisjoint
      (show false ≠ true by decide)

variable {β : ℝ} (hβ : 0 < β)
include hβ

private lemma spec_age_prof (B : Box) (w t u d : ℝ) :
    (S.sector s).dspec t _ (L.u B w u ⊓ L.prof B w v P β d) =
      (S.sector s).dspec t _ (L.u B w u) ⊓
        (S.sector s).dspec t _ (L.prof B w v P β d) :=
  (L.single hv hp.alg B w).reduce_age_inf_prof () ((S.sector s).dspec_mono t _)
    ((S.sector s).len_dspec t _) u (L.spec_age_pkt hv s hs hp B w t u) hβ d

variable {B : Box} {w d : ℝ}

omit [SlotAPI] hs in
private lemma full_prof (hw : B.m ≤ w) (hd : d ≤ B.h) :
    (L.X.eval B w).fiber.dmap (L.prof B w v P β d) = L.g w (.pt B.band v P β d) := by
  rw [L.prof_eq hv hp.alg hβ hw
      ((mul_le_mul_of_nonneg_right hd B.band.ell_pos.le).trans hw),
    Hom.dmap_dcomap, L.eval hw]
  apply inf_eq_right.mpr
  refine (L.law (B.m_pos.trans_le hw)).frame_le B hw (v := fun _ : Unit => v)
    (ValidFrame.single hv) (fun _ => P) (fun _ => hp.alg)
    (.gen (.pt () β d)) (.gen (.age B.h))
    ⟨hβ,hd⟩ ⟨trivial, le_rfl⟩ (fun x hx _ => ?_)
  simpa using hx.1.2

private lemma tape_exact (hw : B.m ≤ w) (hw' : B.h * Real.log s.p.val ≤ w)
    {u : ℝ} (hu : u ≤ B.h) (hd : d ≤ B.h) (t : ℝ) :
    (S.sector s).dspec t _ (L.g w (.age B.band u) ⊓ L.g w (.pt B.band v P β d)) =
      (S.sector s).dspec t _ (L.g w (.age B.band u)) ⊓
      (S.sector s).dspec t _ (L.g w (.pt B.band v P β d)) := by
  have hi := L.ev_inj s hs hw' t
  rw [← L.full_prof hv s hp hβ hw hd, ← L.eval_u hw hu,
    ← Hom.dmap_inf_of_injective (L.eval_inj hw)]
  simp only [← rmap_dspec _ _ _ hi]
  rw [L.spec_age_prof hv s hs hp hβ, Hom.dmap_inf_of_injective hi]

/-- At all sufficiently large widths we may read the reduction of a
slot profile on the tape by intersecting the evaluated slot directly
with the reduction of the corresponding uncut profile on the tape.
The exactness is proved by working at larger thickness. -/
lemma spec_prof_eventually (B : Box) (t d : ℝ) :
    ∀ᶠ w in atTop,
      (rmap (S.sector s) t (L.X.eval B w)).dmap
        ((S.sector s).dspec t _ (L.prof B w v P β d)) =
      (rmap (S.sector s) t (L.X.eval B w)).drange ⊓
        (S.sector s).dspec t _ (L.g w (.pt B.band v P β d)) := by
  let D : Box := ⟨B.band, max B.h d, lt_max_of_lt_left B.pos⟩
  filter_upwards [eventually_ge_atTop B.m, eventually_ge_atTop D.m,
    eventually_ge_atTop (B.h * Real.log s.p.val), eventually_ge_atTop
      (D.h * Real.log s.p.val), eventually_ge_atTop (d * B.band.ell)]
    with w hw hd hw' hd' ht
  have hi := L.ev_inj s hs hw' t
  rw [rmap_dspec _ _ _ hi, ← Hom.dmap_top, ← (S.sector s).dspec_top t (L.X.slot B w),
    rmap_dspec _ _ _ hi, Hom.dmap_top, L.prof_eq hv hp.alg hβ hw ht,
    Hom.dmap_dcomap, L.eval hw]
  exact L.tape_exact hv s hs hp hβ hd hd' (le_max_left ..) (le_max_right ..) t

end Leaf

end OAI.NumberTheory.BSD.C04.Finish
