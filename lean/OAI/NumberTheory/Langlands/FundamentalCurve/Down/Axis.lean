module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.ReelAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Balanced.Tricolor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Split

/-! Width increments for the invariant flats. Applying the single-column lemma. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Spindle Var RankUpper Matrix
open scoped Ac

variable [Division] {M : ModeAlg} {w : Tree}
    {G : Ac.{0}} [Abel G] [Measured G]
    {S : Atelier G (Ticket M w)} {A : Diagram w.channel G}


omit [Division] in
/-- Matrix for a channel mixer. -/
private theorem mixer (a b c d : ℚ) : ∃ T : Matrix w.channel w.channel GaussRat,
    ∀ u v : w.pos → GaussRat, bothRow u v ᵥ* T = bothRow (a • u + b • v) (c • u + d • v) := by
  classical
  let f : (w.channel → GaussRat) →ₗ[GaussRat] (w.channel → GaussRat) :=
    { toFun := fun x i =>
        (if i.2=0 then a else c) • x (i.1,0) + (if i.2=0 then b else d) • x (i.1,1)
      map_add' := by
        intros; funext i
        simp only [Pi.add_apply,smul_add]; abel
      map_smul' := by
        intros; funext i
        simp [Rat.smul_def]; split <;> ring }
  refine ⟨(LinearMap.toMatrix' f)ᵀ, fun u v => ?_⟩
  rw [vecMul_transpose,LinearMap.toMatrix'_mulVec]
  funext i
  by_cases h : i.2 = 0 <;> simp [bothRow,f,h]

omit [Division] in
theorem duo (x : w.channel → GaussRat) :
    ∃ u v, x = bothRow u v := by
  refine ⟨fun i => x (i,0),fun i => x (i,1),?_⟩
  apply funext
  rintro ⟨i,j⟩
  fin_cases j <;> simp [bothRow]

namespace Cloth

variable (F : Cloth S A) [F.Still] [S.Tame]

/-- Additional conditions from the Runway and marker geometry. -/
class Spinning : Prop where
  weft : Weft F
  ready : S.Runway (F.m 0)

variable [F.Spinning]

def slip {P} (p : Invariant A P) : Price M w :=
  fun t =>
    let g : Width w.channel →+ ℝ :=
      { toFun := F.delta t P
        map_add' := F.delta_add t p
        map_zero' := F.delta_zero t P }
    { g with map_smul' := map_rat_smul g }

include F in
omit [Measured G] [S.Tame] [F.Spinning] in
private theorem full : Invariant A ⊤ :=
  (⊤ : F.Pool).flat.toInvariant

omit [F.Still] [F.Spinning] in
private theorem twice_delta {P} (p : Invariant A P) (t) (u) :
    F.delta t P (twice u) = 2 * F.slip p t (Width.sq u) := by
  rw [twice,two_smul,F.delta_add _ p,two_mul]
  rfl

omit [F.Still] [S.Tame] in
theorem val_legal (W U) : Currency.Legal (fun t => F.val t W U) :=
  (Spinning.ready (F := F)).currency ..

theorem balanced {P} (p : Invariant A P) : Balanced (F.slip p) where
  legal W := (F.val_legal ..).sub (F.val_legal ..)
  across t n h := by
    set u := (fun i => (n i : GaussRat))
    have k := F.delta_nonneg_twice t p u
    have l := F.delta_le_twice t p (full F) le_top u
    rw [show F.delta t ⊤ (twice u) = 0 from
      sub_eq_zero.mpr ((Spinning.weft (F := F)).across t n h)] at l
    rw [twice_delta F p] at k l
    linarith
  pos b r s u := by
    have k := F.delta_nonneg_twice (b.shot r s) p u
    rw [twice_delta F p] at k
    linarith

def coin (P : F.Pool) : Price M w := F.slip P.flat.toInvariant

omit [F.Still] [F.Spinning] in
theorem coin_bank (P : F.Pool) (t W) :
    F.coin P t W = F.bank t W P := (F.bank_delta ..).symm

theorem coin_balanced (P : F.Pool) : Balanced (F.coin P) := F.balanced P.flat.toInvariant

variable {b : Grip M w} (hb : b.Wide)
include hb

omit [F.Still] [S.Tame] in
private theorem skew (r : ℝ) (n) :
    S.PowerDuet b.x b.y (b.shot 1 r) n (F.m 0) :=
  (Spinning.ready (F := F)).duet _ _ _ _ (Rich.axes hb) (slide_rods _ r (by ring) (by ring)) n

omit [S.Tame] in
private theorem axis : F.Axis b.x b.y where
  left := ⟨b.z, F.skew hb _, (Spinning.weft (F := F)).left b⟩
  right := ⟨b.z, (Spinning.ready (F := F)).duet _ _ _ _ (Rich.axes hb).swap
    (slide_rods _ 1 (by ring) (by ring)), (Spinning.weft (F := F)).right b⟩
  detects U hx hy t := by
    let a := fun t => F.val t 0 U
    have ha : Currency.Legal (-a) := Submodule.neg_mem _ (F.val_legal ..)
    have h : -a b.total = 0 := by
      unfold a; rw [(F.val_legal 0 U).total b, hx,hy]; simp
    simpa [a] using ha.dies (fun _ => neg_nonneg.mpr (Still.nonpos ..)) (Rich.axes hb) h t

theorem sharp_x (W) : F.Sharp b.x W := by
  obtain ⟨T,hT⟩ := mixer (w := w) 1 0 0 0
  obtain ⟨U,hU⟩ := mixer (w := w) 0 0 1 0
  simp only [zero_smul,one_smul,add_zero] at hT hU
  have c := (F.balanced (full F)).chromatic b
  intro K L
  refine single inferInstance (F.axis hb) T U ?_ ?_ ?_ ?_ W
  · intro x; obtain ⟨u,v,rfl⟩ := duo x
    rw [hT, show bothRow u v - bothRow u 0 = bothRow 0 v by
      funext i; simp [bothRow]; split <;> simp]
    exact c.first v
  · intro x; obtain ⟨u,v,rfl⟩ := duo x
    rw [hT]
    exact c.second u
  · intro x; obtain ⟨u,v,rfl⟩ := duo x
    rw [hU]
    exact c.first u
  · intro P p x; obtain ⟨u,v,rfl⟩ := duo x
    rw [hT,hU]
    exact ((F.balanced p).chromatic b).same u |>.symm

theorem sharp_y (W) : F.Sharp b.y W := by
  have a := F.axis hb
  have a' : F.Axis b.y b.x := ⟨a.right,a.left,fun U h k => a.detects U k h⟩
  obtain ⟨T,hT⟩ := mixer (w := w) 0 0 0 1
  obtain ⟨U,hU⟩ := mixer (w := w) 0 1 0 0
  simp only [zero_smul,one_smul,zero_add] at hT hU
  have c := (F.balanced (full F)).chromatic b
  intro K L
  refine single inferInstance a' T U ?_ ?_ ?_ ?_ W
  · intro x; obtain ⟨u,v,rfl⟩ := duo x
    rw [hT, show bothRow u v - bothRow 0 v = bothRow u 0 by
      funext i; simp [bothRow]; split <;> simp]
    exact c.second u
  · intro x; obtain ⟨u,v,rfl⟩ := duo x
    rw [hT]
    exact c.first v
  · intro x; obtain ⟨u,v,rfl⟩ := duo x
    rw [hU]
    exact c.second v
  · intro P p x; obtain ⟨u,v,rfl⟩ := duo x
    rw [hT,hU]
    exact ((F.balanced p).chromatic b).same v

theorem sharp_drift (q : ℚ) (W) : F.Sharp (b.shot 1 q) W := by
  obtain ⟨T,hT⟩ := mixer (w := w) 1 q 0 0
  simp only [zero_smul,one_smul,zero_add] at hT
  have c := F.balanced (full F)
  intro K L
  refine drift (T := T) inferInstance (F.sharp_x hb) (F.skew hb q) ?_ ?_ W
  · intro x; obtain ⟨u,v,rfl⟩ := duo x
    rw [hT, show bothRow u v - bothRow (u + q • v) 0 = bothRow (-(q • v)) v by
      funext i; simp [bothRow]; split <;> simp]
    have z : bothRow 0 0 = (0 : w.channel → GaussRat) := by funext i; simp [bothRow]
    change F.slip (full F) _ _ = 0
    simpa [z] using c.contract b 1 q (-(q • v)) v
  · intro x; obtain ⟨u,v,rfl⟩ := duo x
    rw [hT]
    exact (c.chromatic b).second _

/-- A width free on all flats at both diagonals. -/
private theorem rotate (W : Width w.channel)
    (h : ∀ (P : F.Pool) (r : ℝ), r^2 = 1 → F.coin P (b.shot 1 r) W = 0)
    (x) : F.val (b.mix 1) W x ≤ 0 := by
  have k (q : ℚ) (hq : (q : ℝ)^2 = 1) : F.val (b.shot 1 q) W x ≤ 0 := by
    obtain ⟨P,hP,z⟩ := F.sharp_drift hb q W
      (⊥ : F.Pool).flat (⊤ : F.Pool).flat bot_le 0
    have hz : F.val (b.shot 1 q) W (P W) = 0 :=
      (F.coin_bank ⟨P,hP⟩ ..).symm.trans (h _ q hq)
    have tariff : Tariff (F.val (b.shot 1 q) W) := S.tariff ..
    have hx := z.max (y := x) tariff bot_le le_top
    simpa [net,hz] using hx
  have k₁ : F.val b.z W x ≤ 0 := by simpa using k 1 (by norm_num)
  have k₂ : F.val (b.shot 1 (-1)) W x ≤ 0 := by simpa using k (-1) (by norm_num)
  rw [b.mix_one]
  linarith [(F.val_legal W x).total_twice b]

theorem match_of_wide (u) : F.Match b.x b.y b.mix (bothRow u 0) (bothRow 0 u) := by
  have c P := (F.coin_balanced P).chromatic b
  have eq (P : F.Pool) (r : ℝ) (hr : r^2 = 1) :
      F.coin P (b.shot 1 r) (twice (bothRow u 0)) =
        F.coin P (b.shot 1 r) (twice (bothRow 0 u)) := by
    have z : bothRow 0 0 = (0 : w.channel → GaussRat) := by funext i; simp [bothRow]
    simp [twice,two_smul,(F.coin_balanced P).formula b 1 r,hr,z]
  refine ⟨F.sharp_x hb,F.sharp_y hb,?_,?_,?_,F.rotate hb _ ?_,F.rotate hb _ ?_,
    fun ht W x => (F.val_legal W x).mix b ht,?_⟩
  · intro P; simp [← coin_bank,twice,two_smul,(c P).same]
  · intro P; simp [← coin_bank,twice,two_smul,(c P).first]
  · intro P; simp [← coin_bank,twice,two_smul,(c P).second]
  · intro P r hr; simp [eq P r hr]
  · intro P r hr; simp [eq P r hr]
  · rw [b.mix_one]
    exact (Spinning.ready (F := F)).pay _ _ (Rich.axes hb)
      (.plus (.plus .one .one) (.plus .one .one)) _ _

end Cloth
end OAI.NumberTheory.Langlands.FundamentalCurve.Down

/-! Density for flat-call domination.

For the width interval and strike in question, compare any target cut
to flat candidates. Candidate fees are bounded on both sides; take the
compact closure in price space; optimize without estimating tails. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED Spindle Var Set
open scoped Ac Topology

variable {M : ModeAlg} {w : Tree}

theorem Rich.scale {ι : Type} {xs : List (ι → ℝ)}
    (h : Rich xs) {r : ℝ} (hr : r ≠ 0) :
    Rich (xs.map (r • ·)) := by
  apply top_unique
  rw [← h]
  refine Submodule.span_le.mpr (fun x hx => ?_)
  rw [← inv_smul_smul₀ hr x]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_map_of_mem hx))

section Density

variable {K : Set ((Ticket M w → ℝ) × ℝ)}
    (h : IsCompact K) (leg : ∀ x : K, Currency.Legal x.val.1)
include h leg

omit leg in
private theorem via (J : ℝ → Ticket M w)
    (c : Continuous (fun z : ℝ × K => z.2.val.1 (J z.1))) :
    IsClosed {r | ∃ x : K, x.val.2 ≤ x.val.1 (J r)} := by
  have := isCompact_iff_compactSpace.mp h
  simpa [Set.image, Prod.exists] using isClosedMap_fst_of_compactSpace _
    (isClosed_le (show Continuous (fun z : ℝ × K => z.2.val.2) by fun_prop) c)

private theorem thin (r s : ℝ)
    (p : ∀ b : Grip M w, b.Wide → ∃ x : K, x.val.2 ≤ x.val.1 (b.shot r s))
    (b : Grip M w) : ∃ x : K, x.val.2 ≤ x.val.1 (b.shot r s) := by
  obtain ⟨xs,hx⟩ := exists_rich w.pos
  let g (t : ℝ) : Grip M w := ⟨b.p,b.xs ++ xs.map (t • ·)⟩
  let j : Ticket M w := ⟨b.p,rods xs r s⟩
  have eq (x : K) t : x.val.1 ((g t).shot r s) =
      x.val.1 (b.shot r s) + t^2 * x.val.1 j := by
    rw [show (g t).shot r s = ⟨b.p,(b.shot r s).probes ++ j.probes.map (t • ·)⟩ by
      simp [g,j,Grip.shot,rods,Function.comp_def]]
    rw [(leg x).append,(leg x).smul_list]
  have ex : ∃ x : K, x.val.2 ≤ x.val.1 ((g 0).shot r s) := by
    apply closure_minimal (s := Ioi 0)
      (fun t ht => p (g t) ((hx.scale (ne_of_gt ht)).right _))
      (via h (fun t => (g t).shot r s) (by simp only [eq]; fun_prop))
    simp
  simpa [eq] using ex

private theorem spread
    (x : ∀ (q : ℚ) (b : Grip M w), b.Wide →
      ∃ x : K, x.val.2 ≤ x.val.1 (b.shot 1 q))
    (y : ∀ b : Grip M w, b.Wide → ∃ x : K, x.val.2 ≤ x.val.1 b.y)
    (b : Grip M w) (r s : ℝ) : ∃ x : K, x.val.2 ≤ x.val.1 (b.shot r s) := by
  let g (t : ℝ) : Grip M w := ⟨b.p,b.xs.map (t • ·)⟩
  have eq t u v : (g t).shot u v = b.shot (t*u) (t*v) := by
    simp only [Grip.shot,g,rods,List.map_map]
    congr 2
    funext w i
    simp [castRay_apply]; split <;> ring
  by_cases hr : r = 0
  · simpa [hr,eq] using thin h leg 0 1 y (g s)
  have ex (t : ℝ) : ∃ x : K, x.val.2 ≤ x.val.1 ((g r).shot 1 t) := by
    refine Rat.denseRange_cast.induction_on t (via h _ ?_)
      (fun q => thin h leg 1 q (x q) _)
    conv => arg 1; ext z; rw [(leg z.2).shot (g r) 1 z.1]
    fun_prop
  simpa [eq,mul_div_cancel₀ _ hr] using ex (s/r)

end Density

namespace Cloth

variable [Division] {G : Ac.{0}} [Abel G] [Measured G]
    {S : Atelier G (Ticket M w)} {A : Diagram w.channel G}
    (F : Cloth S A) [F.Still] [S.Tame] [F.Spinning]

theorem win_shot (b : Grip M w) (r s : ℝ) (W) {L H : F.Pool}
    (lh : L ≤ H) (t : ℝ) :
    win (F.val (b.shot r s) W) (L W) (H W) t ≤ win (F.bank (b.shot r s) W) L H t := by
  refine win_le (lh W) (fun U l u => ?_)
  let gap (P : F.Pool) : (Ticket M w → ℝ) × ℝ :=
    (fun j => F.bank j W P - F.val j W U, t * rk (P W) - t * rk U)
  let K := closure (gap '' Icc L H)
  have leg : ∀ x : K, Currency.Legal x.val.1 := by
    have : FiniteDimensional ℝ (Currency M w) := by unfold Currency; infer_instance
    have c := ((Currency M w).closed_of_finiteDimensional).preimage
      (continuous_fst (Y := ℝ))
    refine fun x => closure_minimal ?_ c x.property
    rintro _ ⟨P,_,rfl⟩
    exact (F.val_legal ..).sub (F.val_legal ..)
  have hit (j : Ticket M w) (hj : F.Sharp j W) :
      ∃ x : K, x.val.2 ≤ x.val.1 j := by
    obtain ⟨P,p⟩ := hj.exists_tip_bank lh t
    refine ⟨⟨_,subset_closure ⟨P,⟨p.lo,p.hi⟩,rfl⟩⟩,?_⟩
    change _ - _ ≤ F.val j W (P W) - _
    have k := ((hj.tip_bank lh p).max (by exact S.tariff ..) l u)
    unfold net at k
    linarith only [k]
  have c : IsCompact K := by
    -- Tychonoff box
    choose f hf using fun j W => (F.bank_tariff j W).bdd
    let box (j : Ticket M w) :=
      Icc (-f j (-W) - F.val j W U) (f j W - F.val j W U)
    let seg := (fun z => t * z - t * rk U) '' Icc (rk (L W)) (rk (H W))
    have c : IsCompact (univ.pi box ×ˢ seg) :=
      (isCompact_univ_pi (fun _ => isCompact_Icc)).prod
        (isCompact_Icc.image (by fun_prop))
    apply c.closure_of_subset
    rintro _ ⟨P,⟨lo,hi⟩,rfl⟩
    refine ⟨fun j _ => ⟨sub_le_sub_right ?_ _,sub_le_sub_right (hf ..) _⟩,
      _,⟨rk_mono (lo _),rk_mono (hi _)⟩,rfl⟩
    rw [neg_le,← F.bank_neg]
    exact hf ..
  obtain ⟨x,hx⟩ := spread c leg
    (fun q g h => hit _ (F.sharp_drift h q W))
    (fun g h => hit _ (F.sharp_y h W)) b r s
  set j := b.shot r s
  have le (y) (hy : y ∈ K) : gain (F.val j W) t (L W) U + (y.1 j - y.2) ≤
      win (F.bank j W) L H t := by
    have c : IsClosed {y : (Ticket M w → ℝ) × ℝ |
        gain (F.val j W) t (L W) U + (y.1 j - y.2) ≤ win (F.bank j W) L H t} :=
      isClosed_le (by fun_prop) continuous_const
    refine closure_minimal ?_ c hy
    rintro _ ⟨P,⟨lo,hi⟩,rfl⟩
    apply le_trans _ ((F.bank_tariff j W).le_win lo hi t)
    rw [gain,gain,F.net_bank,F.net_bank]
    change (_ - _) - _ + ((F.val j W (P W) - _) - (_ - _)) ≤ (_ - _) - _
    exact le_of_eq (by ring)
  exact (le_add_of_nonneg_right (sub_nonneg.mpr hx)).trans (le x.val x.property)

end Cloth
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
