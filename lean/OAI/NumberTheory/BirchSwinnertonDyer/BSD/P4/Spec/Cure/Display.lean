module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Grain

/-!
# Completion and display lemma
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Spec.Cure

open CategoryTheory Limits BSDSpec Laurent Ports

/-!
Countable intersections and single-valued relation descent.
-/

open scoped ENNReal

variable {S : TestSite} {U : S.T}

lemma common (s : ℕ → Sieve U) (hs : ∀ n, s n ∈ S.J U) :
    ∃ t ∈ S.J U, ∀ n, t ≤ s n := by
  refine ⟨⟨fun _ a => ∀ n, s n a, fun ha b n => (s n).downward_closed (ha n) b⟩,
    (S.cover _).2 ⟨fun _ f hf n => ((S.cover _).1 (hs n)).1 _ f hf, ?_⟩,
    fun n _ _ h => h n⟩
  intro V f
  refine nonpos_iff_eq_zero.mp (le_of_forall_gt_imp_ge_of_dense (fun ε hε => ?_))
  obtain ⟨δ,pos,sum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  let X := Σ W, W ⟶ V
  have h (n) (x : X) :
      ∃ W, ∃ b : W ⟶ x.1, s n (b ≫ x.2 ≫ f) ∧ S.loss b < δ n := by
    simpa only [iInf_lt_iff, exists_prop] using
      ((((S.cover _).1 (hs n)).2 _ (x.2 ≫ f)).trans_lt (pos n))
  choose W b hb using h
  let x : ℕ → X := Nat.rec ⟨_,𝟙 V⟩ (fun n y => ⟨_,b n y ≫ y.2⟩)
  have hl (n) : S.loss (x n).2 ≤ ∑ i ∈ Finset.range n, δ i := by
    induction n with
    | zero => rw [Finset.sum_range_zero]; exact (S.loss_iso (Iso.refl V)).le
    | succ n ih =>
      rw [Finset.sum_range_succ, add_comm _ (δ n)]
      exact (S.loss_comp _ _).trans (add_le_add (hb n (x n)).2.le ih)
  obtain ⟨A,p,hp,lo⟩ := S.cone (fun n => b n (x n)) (fun n => (x n).2) (fun _ => rfl)
    (fun n => (hl n).trans (ENNReal.sum_le_tsum _))
  refine iInf_le_of_le A (iInf_le_of_le (p 0 ≫ (x 0).2)
    (iInf_le_of_le ?_ (lo.trans sum.le)))
  have he (n : ℕ) : p 0 ≫ (x 0).2 = p n ≫ (x n).2 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ih, ← hp, Category.assoc]
  intro n
  rw [he n, ← hp, Category.assoc, Category.assoc]
  exact (s n).downward_closed (hb n (x n)).1 _

variable {P : Plaza} {L : Alphabet P} {X Y : P.Δ}

lemma res_res {U V W : L.S.T} (a : V ⟶ U) (b : W ⟶ V) (x : Sec L X U) :
    res L b (res L a x) = res L (b ≫ a) x := by
  unfold res
  rw [op_comp, Functor.map_comp]
  rfl

lemma descend (R : ∀ U, Sec L X U → Sec L Y U → Prop)
    (restrict : ∀ {U V} (a : V ⟶ U) {x y}, R U x y → R V (res L a x) (res L a y))
    (uniq : ∀ {V x y y'}, R V x y → R V x y' → y = y')
    {U} (x : Sec L X U) (s : Sieve U) (hs : s ∈ L.S.J U)
    (hex : ∀ V (a : V ⟶ U), s a → ∃ y, R V (res L a x) y) :
    ∃ y, ∀ V (a : V ⟶ U), s a → R V (res L a x) (res L a y) := by
  have h := ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{0})).mp
    (L.F.obj Y).property).isSheafFor s hs
  choose y hy using hex
  obtain ⟨z,hz,_⟩ := h (fun _ a ha => y _ a ha) (by
    intro V V' W b b' a a' ha ha' eq
    refine uniq (restrict b (hy _ _ ha)) ?_
    rw [res_res,eq, ← res_res]
    exact restrict b' (hy _ _ ha'))
  exact ⟨z, fun _ a ha => (show res L a z = _ from hz a ha).symm ▸ hy _ a ha⟩

lemma res_read {U V : L.S.T} (a : V ⟶ U) (f : X ⟶ Y) (x : Sec L X U) :
    res L a (readout L f x) = readout L f (res L a x) :=
  (ConcreteCategory.congr_hom ((L.F.map f).hom.naturality a.op) x).symm

lemma read_comp {Z : P.Δ} (f : X ⟶ Y) (g : Y ⟶ Z) {U} (x : Sec L X U) :
    readout L (f ≫ g) x = readout L g (readout L f x) := by
  unfold readout
  rw [Functor.map_comp]
  rfl

attribute [local instance] Alphabet.full Alphabet.faithful

lemma read_ext (f g : X ⟶ Y) (h : ∀ U (x : Sec L X U), readout L f x = readout L g x) :
    f = g := by
  apply L.F.map_injective
  ext U x
  exact h _ x

lemma read_full (f : ∀ U, Sec L X U →+ Sec L Y U)
    (hf : ∀ U V (a : V ⟶ U) x, res L a (f U x) = f V (res L a x)) :
    ∃ g : X ⟶ Y, ∀ U (x : Sec L X U), readout L g x = f U x := by
  let g : L.F.obj X ⟶ L.F.obj Y := ⟨{
    app := fun U => AddCommGrpCat.ofHom (f U.unop)
    naturality := fun _ _ a => by ext; exact (hf _ _ a.unop _).symm
    }⟩
  refine ⟨L.F.preimage g, fun _ _ => ?_⟩
  unfold readout
  rw [Functor.map_preimage]
  rfl

lemma read_add {U} (f g : X ⟶ Y) (x : Sec L X U) :
    readout L (f + g) x = readout L f x + readout L g x := by
  have := L.lim
  have := L.F.additive_of_preserves_binary_products
  unfold readout
  rw [Functor.map_add]
  rfl

end BSD.P4.Spec.Cure

namespace BSD.P4.Spec.Cure

open CategoryTheory Limits BSDSpec Laurent Ports

variable {P : Plaza} {L : Alphabet P} {V W : P.Δ}
    (G : BanGauge L ℝ V) (H : BanGauge L ℝ W) {U : L.S.T}

/-! Basic ball calculus and automatic linearity. -/

def scale (c : ℝ) : Sec L V U →+ Sec L V U :=
  ((L.F.map (G.scalar c)).hom.app _).hom

lemma scale_add (c d : ℝ) (x : Sec L V U) :
    scale G (c + d) x = scale G c x + scale G d x := by
  unfold scale
  rw [map_add]
  exact read_add _ _ _

lemma scale_one (x : Sec L V U) : scale G 1 x = x := by
  unfold scale
  rw [map_one, End.one_def, L.F.map_id V]
  rfl

lemma scale_mul (c d : ℝ) (x : Sec L V U) :
    scale G (c * d) x = scale G c (scale G d x) := by
  unfold scale
  rw [map_mul]
  exact read_comp _ _ _

def spin (x : Sec L V U) : ℝ →+ Sec L V U :=
  AddMonoidHom.mk' (fun c => scale G c x) (fun _ _ => scale_add _ _ _ _)

lemma scale_sub (c d : ℝ) (x : Sec L V U) :
    scale G (c - d) x = scale G c x - scale G d x :=
  map_sub (spin G x) c d

lemma scale_nat (n : ℕ) (x : Sec L V U) :
    scale G n x = n • x := by
  change spin G x ↑n = _
  rw [← nsmul_one, map_nsmul, show spin G x 1 = x from scale_one _ _]

lemma scale_int (m : ℤ) (x : Sec L V U) :
    scale G m x = m • x := by
  change spin G x ↑m = _
  rw [← zsmul_one, map_zsmul, show spin G x 1 = x from scale_one _ _]

variable {x y : Sec L V U} {r s : ℝ}

lemma mono (hx : G.ball r x) (le : r ≤ s) : G.ball s x :=
  (G.closed _ _).2 (fun t ht => (G.closed _ _).1 hx t (le.trans_lt ht))

lemma sub_ball (hr : 0 ≤ r) (hs : 0 ≤ s) (hx : G.ball r x) (hy : G.ball s y) :
    G.ball (r+s) (x-y) := by
  rw [sub_eq_add_neg]
  exact G.add hr hs hx (G.neg hy)

lemma scale_ball (hx : G.ball r x) (c : ℝ) :
    G.ball (|c| * r) (scale G c x) :=
  G.scale c hx

abbrev pow2 (n : ℕ) : ℕ := 2^n
abbrev dy (n : ℕ) : ℝ := (2:ℝ)^n

lemma dy_pos (n) : 0 < dy n := pow_pos (by norm_num) _

lemma scale_dy (n : ℕ) (x : Sec L V U) :
    scale G (dy n) x = pow2 n • x := by
  simpa only [pow2, Nat.cast_pow, Nat.cast_ofNat] using scale_nat G (pow2 n) x

lemma pow2_ball (n : ℕ) (hx : G.ball r x) :
    G.ball (dy n * r) (pow2 n • x) := by
  simpa only [scale_dy, abs_of_pos (dy_pos n)] using scale_ball G hx (dy n)

lemma crisp (K : ℝ)
    (hx : ∀ n, G.ball (dy n * r + K) (pow2 n • x)) :
    G.ball r x := by
  refine (G.closed _ _).2 (fun s hs => ?_)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (K / (s-r)) (by norm_num : (1:ℝ) < 2)
  have he := scale_ball G (hx n) (dy n)⁻¹
  rw [← scale_dy, ← scale_mul, inv_mul_cancel₀ (dy_pos n).ne', scale_one,
    abs_of_pos (inv_pos.mpr (dy_pos n))] at he
  refine mono _ he ((inv_mul_le_iff₀ (dy_pos n)).mpr ?_)
  have : K < dy n * (s-r) := (div_lt_iff₀ (by linarith : 0 < s-r)).mp hn
  linarith

lemma linear_ball (f : Sec L V U →+ Sec L W U)
    (hf : ∀ r, 0 ≤ r → ∀ x, G.ball r x → H.ball r (f x))
    (c : ℝ) (hr : 0 ≤ r) (hx : G.ball r x) :
    f (scale G c x) = scale H c (f x) := by
  let d (u : ℝ) := f (scale G u x) - scale H u (f x)
  apply sub_eq_zero.mp
  refine H.nonpos _ (le_refl (0:ℝ)) (crisp H (r+r) (fun n => ?_))
  rw [mul_zero, zero_add, smul_sub, ←map_nsmul, ←scale_dy, ←scale_mul,
    ←scale_dy, ←scale_mul]
  let u := dy n * c
  change H.ball (r+r) (d u)
  let m := ⌊u⌋
  have he : d u = d (u-m) := by
    simp only [d, scale_sub, scale_int, map_sub, map_zsmul]
    abel
  have hm : |u-m| * r ≤ r := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact mul_le_of_le_one_left hr (by linarith [Int.lt_floor_add_one u])
  rw [he]
  exact sub_ball H hr hr
    (hf _ hr _ (mono _ (scale_ball G hx _) hm))
    (mono _ (scale_ball _ (hf _ hr _ hx) _) hm)

abbrev rd (f : V ⟶ W) : Sec L V U →+ Sec L W U :=
  ((L.F.map f).hom.app _).hom

abbrev re {U' : L.S.T} (a : U' ⟶ U) : Sec L V U →+ Sec L V U' :=
  ((L.F.obj V).obj.map a.op).hom

lemma linear (f : V ⟶ W)
    (hf : ∀ U r, 0 ≤ r → ∀ x : Sec L V U, G.ball r x → H.ball r (rd f x))
    (c : ℝ) : G.scalar c ≫ f = f ≫ H.scalar c := by
  refine read_ext (L := L) _ _ (fun U x => sub_eq_zero.mp ?_)
  obtain ⟨s,hs,hx⟩ := G.exhaust x
  refine H.nonpos _ (le_refl 0) (H.local_ _ _ s hs ?_)
  intro T a ha
  obtain ⟨r,hr⟩ := hx T a ha
  have eq := linear_ball G H (rd f) (hf _) c (le_max_left 0 r) (mono _ hr (le_max_right ..))
  change readout _ f (readout _ _ _) = readout _ _ (readout _ f _) at eq
  have sub (x y : Sec L W U) : res L a (x-y) = res L a x - res L a y := map_sub (re a) _ _
  rw [sub, res_read, res_read, read_comp, read_comp, eq, sub_self]
  exact H.zero ..

end BSD.P4.Spec.Cure

namespace BSD.P4.Spec.Cure

open CategoryTheory Limits BSDSpec Laurent Ports

variable {P : Plaza} {L : Alphabet P} {V W : P.Δ}
    (G : BanGauge L ℝ V) (H : BanGauge L ℝ W) {U : L.S.T}

/-! Completion by rounding. -/

variable {D : P.Δ} (i : D ⟶ V) (j : D ⟶ W)

structure Round : Prop where
  moves {U : L.S.T} (r : ℝ) (hr : 0 ≤ r) (z : Sec L D U) :
    G.ball r (rd i z) → H.ball r (rd j z)
  fill {U : L.S.T} (x : Sec L V U) :
    ∃ s ∈ L.S.J U, ∀ T (a : T ⟶ U), s a → ∃ z, G.ball 1 (re a x - rd i z)

def Twin (x : Sec L V U) (y : Sec L W U) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∃ z,
    G.ball C (pow2 n • x - rd i z) ∧ H.ball C (pow2 n • y - rd j z)

lemma twin_disc (z : Sec L D U) : Twin G H i j (rd i z) (rd j z) := by
  refine ⟨0,le_rfl,fun n => ⟨pow2 n • z, ?_⟩⟩
  simp only [map_nsmul, sub_self]
  exact ⟨G.zero .., H.zero ..⟩

variable {G H i j} {x x' : Sec L V U} {y y' : Sec L W U}

lemma Twin.sub (h : Twin G H i j x y) (h' : Twin G H i j x' y') :
    Twin G H i j (x-x') (y-y') := by
  obtain ⟨r,hr,h⟩ := h
  obtain ⟨s,hs,h'⟩ := h'
  refine ⟨_, add_nonneg hr hs, fun n => ?_⟩
  obtain ⟨z,a,b⟩ := h n
  obtain ⟨w,c,d⟩ := h' n
  refine ⟨z-w, ?_, ?_⟩ <;> rw [smul_sub, map_sub, sub_sub_sub_comm]
  · exact sub_ball _ hr hs a c
  · exact sub_ball _ hr hs b d

lemma Twin.res {T} (h : Twin G H i j x y) (a : T ⟶ U) :
    Twin G H i j (re a x) (re a y) := by
  obtain ⟨r,hr,h⟩ := h
  refine ⟨r,hr,fun n => ?_⟩
  obtain ⟨z,u,v⟩ := h n
  refine ⟨re a z, ?_, ?_⟩
  · rw [←map_nsmul, show rd i (re a z) = re a (rd i z) from (res_read ..).symm, ←map_sub]
    exact G.restrict _ u
  · rw [←map_nsmul, show rd j (re a z) = re a (rd j z) from (res_read ..).symm, ←map_sub]
    exact H.restrict _ v

variable (h : Round G H i j)
include h

lemma Twin.ball (t : Twin G H i j x y) {r} (hr : 0 ≤ r) (hx : G.ball r x) :
    H.ball r y := by
  obtain ⟨C,hC,t⟩ := t
  refine crisp H (C+C) (fun n => ?_)
  obtain ⟨z,a,b⟩ := t n
  have nn := mul_nonneg (dy_pos n).le hr
  have u := sub_ball G nn hC (pow2_ball _ _ hx) a
  rw [sub_sub_cancel] at u
  have le := add_nonneg nn hC
  have v := H.add hC le b (h.moves _ le _ u)
  rwa [sub_add_cancel, ← add_assoc, add_comm C _, add_assoc] at v

lemma Twin.eq (t : Twin G H i j x y) (t' : Twin G H i j x y') : y = y' := by
  apply sub_eq_zero.mp
  exact H.nonpos _ le_rfl ((t.sub t').ball h le_rfl (by rw [sub_self]; exact G.zero ..))

lemma twin_of_trace (z : ℕ → Sec L D U)
    (hz : ∀ n, G.ball 1 (pow2 n • x - rd i (z n))) :
    ∃ y, Twin G H i j x y := by
  let y n := scale H (dy n)⁻¹ (rd j (z n))
  have inv (n) : pow2 n • y n = rd j (z n) := by
    unfold y
    rw [←scale_dy, ←scale_mul, mul_inv_cancel₀ (dy_pos n).ne', scale_one]
  have step (n) : H.ball (3 * ((2:ℝ)⁻¹)^n) (y (n+1) - y n) := by
    have u := sub_ball G (by norm_num : (0:ℝ) ≤ 1+1) zero_le_one
      (G.add zero_le_one zero_le_one (hz n) (hz n)) (hz (n+1))
    have pw : pow2 (n+1) = pow2 n + pow2 n := by simp [pow2,pow_succ,mul_two]
    have u' : G.ball 3 (rd i (z (n+1) - (z n + z n))) := by
      rw [pw, add_smul] at u
      rw [map_sub, map_add]
      convert u using 1
      · norm_num
      · abel
    have v := h.moves 3 (by norm_num) _ u'
    have v' : H.ball 3 (pow2 (n+1) • (y (n+1) - y n)) := by
      rw [smul_sub, inv, pw, add_smul, inv]
      rwa [map_sub, map_add] at v
    have w := scale_ball H v' (dy (n+1))⁻¹
    rw [abs_of_pos (inv_pos.mpr (dy_pos _)), ←scale_dy, ←scale_mul,
      inv_mul_cancel₀ (dy_pos _).ne', scale_one] at w
    refine mono _ w ?_
    unfold dy
    rw [←inv_pow, pow_succ]
    linarith [show (0:ℝ) ≤ (2⁻¹)^n by positivity]
  have a : (0:ℝ) ≤ 2⁻¹ := by norm_num
  have b : (2:ℝ)⁻¹ < 1 := by norm_num
  obtain ⟨v,hv⟩ := H.complete y _ (fun _ => by positivity)
    ((summable_geometric_of_lt_one a b).mul_left _) step
  refine ⟨v,6,by norm_num,fun n => ⟨z n, mono _ (hz n) (by norm_num), ?_⟩⟩
  have u := pow2_ball H n ((H.closed _ _).mpr (hv n))
  rw [smul_sub, inv] at u
  simp_rw [pow_add, tsum_mul_left] at u
  rw [tsum_geometric_of_lt_one a b, inv_pow] at u
  convert u using 1
  unfold dy
  field_simp
  ring

omit h

variable (G H i j)

def Match (x : Sec L V U) (y : Sec L W U) : Prop :=
  ∃ s ∈ L.S.J U, ∀ T (a : T ⟶ U), s a → Twin G H i j (re a x) (re a y)

lemma match_disc (z : Sec L D U) : Match G H i j (rd i z) (rd j z) :=
  ⟨_, L.S.J.top_mem _, fun _ a _ => (twin_disc G H i j z).res a⟩

variable {G H i j}

lemma Match.sub (t : Match G H i j x y) (t' : Match G H i j x' y') :
    Match G H i j (x-x') (y-y') := by
  obtain ⟨s,hs,u⟩ := t
  obtain ⟨s',hs',v⟩ := t'
  refine ⟨_, L.S.J.intersection_covering hs hs', fun _ a ha => ?_⟩
  rw [map_sub, map_sub]
  exact (u _ a ha.1).sub (v _ a ha.2)

lemma Match.restrict {T} (t : Match G H i j x y) (a : T ⟶ U) :
    Match G H i j (re a x) (re a y) := by
  obtain ⟨s,hs,u⟩ := t
  refine ⟨_, L.S.J.pullback_stable a hs, fun _ b hb => ?_⟩
  change Twin _ _ _ _ (res L b (res L a x)) (res L b (res L a y))
  rw [res_res, res_res]
  exact u _ _ hb

include h

lemma Match.ball (t : Match G H i j x y) {r} (hr : 0 ≤ r) (hx : G.ball r x) :
    H.ball r y := by
  obtain ⟨s,hs,u⟩ := t
  exact H.local_ _ _ _ hs (fun _ a ha => (u _ a ha).ball h hr (G.restrict a hx))

lemma Match.eq (t : Match G H i j x y) (t' : Match G H i j x y') : y = y' := by
  apply sub_eq_zero.mp
  exact H.nonpos _ le_rfl ((t.sub t').ball h le_rfl (by rw [sub_self]; exact G.zero ..))

lemma match_exists (x : Sec L V U) : ∃ y, Match G H i j x y := by
  choose s hs tr using fun n => h.fill (pow2 n • x)
  obtain ⟨t,ht,hts⟩ := common s hs
  have hex (T) (a : T ⟶ U) (ha : t a) : ∃ y, Twin G H i j (re a x) y := by
    choose z hz using fun n => tr n T a (hts n _ ha)
    simp_rw [map_nsmul] at hz
    exact twin_of_trace h z hz
  obtain ⟨y,hy⟩ := descend (fun _ => Twin G H i j)
    (fun a _ _ u => u.res a) (fun u v => u.eq h v) x t ht hex
  exact ⟨y,t,ht,hy⟩

/-- Extend a map sending lattice to lattice, contractive on it.
Needs rounding on the source. -/
lemma Round.extend :
    ∃ f : V ⟶ W, i ≫ f = j ∧
    (∀ c, G.scalar c ≫ f = f ≫ H.scalar c) ∧
    (∀ U r, 0 ≤ r → ∀ x : Sec L V U, G.ball r x → H.ball r (rd f x)) := by
  choose g hg using fun U (x : Sec L V U) => match_exists h x
  obtain ⟨f,hf⟩ := read_full
    (fun U => AddMonoidHom.ofMapSub (g U) (fun x y => (hg _ _).eq h ((hg _ x).sub (hg _ y))))
    (fun _ _ a x => ((hg _ x).restrict a).eq h (hg _ _))
  have hb (U r) (hr : 0 ≤ r) (x : Sec L V U) (hx : G.ball r x) : H.ball r (readout L f x) := by
    rw [hf]
    exact (hg _ x).ball h hr hx
  refine ⟨f,read_ext (L := L) _ _ (fun _ z => ?_),linear G H f hb,hb⟩
  rw [read_comp,hf]
  exact (hg _ _).eq h (match_disc G H i j z)

end BSD.P4.Spec.Cure

namespace BSD.P4.Spec.Cure

open CategoryTheory Limits BSDSpec Laurent Ports

variable {P : Plaza} {L : Alphabet P} {B : Board L ℝ}
  {X Y : Grain B}

open Preadditive

lemma map_of_square (d : X.disc ⟶ Y.disc) (f : X.arch ⟶ Y.arch)
    (sq : d ≫ Y.incl = X.incl ≫ B.draw.map f) :
    ∃ g : X.Map Y, g.disc = d ∧ g.arch = f := by
  have h (p n) : ∃ g, X.reduce p n ≫ g = d ≫ Y.reduce p n := by
    have hy := (Y.modulus p n _).mpr ⟨𝟙 _,Category.comp_id _⟩
    rw [←X.modulus, ← comp_nsmul, hy, comp_zero]
  choose g hg using h
  exact ⟨⟨f,d,g,sq,fun p n => (hg p n).symm⟩, rfl, rfl⟩

/-- Identifying displayed lattice completions. Extends as a
contraction; for the lattice isomorphism the same applies
in reverse. -/
lemma display {p : L.S.Signal} {i j}
    (hi : X.Displays p i) (hj : Y.Displays p j)
    (d : X.disc ⟶ Y.disc) (hd : d ≫ j = i) :
    ∃ g : X.Map Y, g.disc = d ∧
      ∀ U r, 0 ≤ r → ∀ x : Sec L (B.draw.obj X.arch) U,
        B.ball X.arch r x → B.ball Y.arch r (readout L (B.draw.map g.arch) x) := by
  have h : Round (B.gauge X.arch) (B.gauge Y.arch) X.incl (d ≫ Y.incl) := by
    refine ⟨?_, hi.rounds⟩
    intro U r hr z
    change B.ball _ _ (readout _ _ _) → B.ball _ _ (readout _ _ _)
    rw [read_comp, hi.ball r hr, hj.ball r hr, ←hd, read_comp]
    exact id
  obtain ⟨f,sq,lin,ball⟩ := h.extend
  obtain ⟨f,rfl⟩ := B.lift _ _ _ lin
  obtain ⟨g,hg,rfl⟩ := map_of_square d f sq.symm
  exact ⟨g,hg,ball⟩

end BSD.P4.Spec.Cure

end OAI.NumberTheory.BirchSwinnertonDyer
