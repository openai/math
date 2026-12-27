module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex.Crop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex.Body
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Apex.Actions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Eventually
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity

/-!
The exceptional cut modifications, leaf transport, and local oscillation.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

/-!
The two modified bodies and their capacity costs.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Motion.Apex
open Filter _root_.CategoryTheory CategoryTheory P3.Vol Ban Probe RAb P3.Precision BanSlice
open scoped ENNReal Topology

variable {P : Probe} [P.Saturated] {W X Y : Ban ℝ P}
variable {U : P.C}

/-! ## Small parts -/

private lemma orb_shrink {x y δ n : ℝ} (hn : 1 ≤ n) (hd : 0 ≤ δ)
    (hr : X.rank ≤ ENNReal.ofReal δ) (hxy : x-y+1 ≤ 5*n) (hle : y ≤ x) :
    h (orb X x) (orb X y) ≤ ENNReal.ofReal (δ * (5*n)) := by
  have fx : X.Finite := finite_iff.mpr (hr.trans_lt ENNReal.ofReal_lt_top).ne
  have dn' : X.dim ≤ δ := by
    simpa only [toReal_rank, ENNReal.toReal_ofReal hd] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hr
  let B := Body.ball X y
  have e : (B.swell (x-y)).part = orb X x := by
    change X.dilate _ (orb X y) = _
    rw [orb_swell,sub_add_cancel]
  rw [← e]
  change h _ B.part ≤ _
  rw [← Body.of_tax _ _ fx]
  refine ENNReal.ofReal_le_ofReal ((B.tax_swell fx (sub_nonneg.mpr hle)).trans ?_)
  apply mul_le_mul_of_nonneg_left ?_ (dn X) |>.trans
    (mul_le_mul_of_nonneg_right dn' (by linarith))
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private lemma pull_le (S : X.Space) {x y} (hxy : x < y) :
    (orb S.quot x).preimage S.π.hom ≤ S.part + orb X y := by
  refine (Part.preimage_mono _ (S.quot_le_image (Real.exp_lt_exp.mpr hxy))).trans ?_
  rw [Part.preimage_image,← Part.bot_eq_zero, ← part_ker,S.ker_π,add_comm]

omit [P.Saturated] in
private lemma rearrange (S A N : X.obj.Part) (h : -N ≤ A) :
    A ⊓ (S + N) ≤ (S ⊓ (A+A)) + N := by
  intro U x hx
  refine (Part.add_apply ..).mpr (((Part.add_apply ..).mp hx.2).mono ?_)
  rintro V b ⟨s,t,hs,ht,e⟩
  refine ⟨s,t,⟨hs,?_⟩,ht,e⟩
  have ht' : (-N) (-t) := by rw [Part.neg_apply,neg_neg]; exact ht
  rw [eq_sub_of_add_eq e,sub_eq_add_neg]
  exact Part.mem_add (A.res b hx.1) (h ht')

namespace Equation

/-! ## Bodies -/

variable (E : Equation W) (n : ℕ) (S : E.X.Space) (T : E.Y.Space)

def see (A : E.X.obj.Part) := A.image E.observe.hom + orb W (-n)

omit [P.Saturated] in
lemma see_bounds (A : E.X.obj.Part) (h : A ≤ E.X.ball 1) :
    orb W (-n) ≤ E.see n A ∧ E.see n A ≤ W.ball 2 := by
  refine ⟨Part.le_add_r .., (add_le_add ((Part.image_mono _ h).trans E.contract)
    ((orb_le (show -(n:ℝ) ≤ 0 by linarith)).trans orb_zero.le)).trans ?_⟩
  simpa only [one_add_one_eq_two] using W.gauge.add_ball zero_le_one zero_le_one

def viewed (A : E.X.obj.Part) (disk : E.X.IsDisk A) (h : A ≤ E.X.ball 1) : Body W where
  part := E.see n A
  disk := (disk.image _).add (W.isDisk_ball _)
  lower := ⟨_, Real.exp_pos _, (E.see_bounds n A h).1⟩
  upper := ⟨2, by norm_num, (E.see_bounds n A h).2⟩

def wit := E.X.ball 1 ⊓ (orb E.Y (-n)).preimage E.f.hom
def strict := S.part ⊓ E.wit n
def lenient := E.X.ball 1 ⊓
  (orb T.quot (-n)).preimage (E.f ≫ T.π).hom

omit [P.Saturated] in
lemma wit_disk : E.X.IsDisk (E.wit n) :=
  (E.X.isDisk_ball _).inf ((E.Y.isDisk_ball _).preimage _)

def plain := E.viewed n (E.wit n) (E.wit_disk n) inf_le_left

def minus := E.viewed n (E.strict n S) (S.isDisk.inf (E.wit_disk n))
  (inf_le_right.trans inf_le_left)

def plus := E.viewed n (E.lenient n T)
  ((E.X.isDisk_ball _).inf ((T.quot.isDisk_ball _).preimage _)) inf_le_left

omit [P.Saturated] in
lemma viewed_size (A : E.X.obj.Part) (disk : E.X.IsDisk A) (h : A ≤ E.X.ball 1) :
    (E.viewed n A disk h).Size n :=
  ⟨(E.see_bounds n _ h).1, (E.see_bounds n _ h).2⟩

omit [P.Saturated] in
lemma plain_size : (E.plain n).Size n := viewed_size ..

omit [P.Saturated] in
lemma minus_size : (E.minus n S).Size n := viewed_size ..

lemma plus_size : (E.plus n T).Size n := viewed_size ..

private lemma compare (fw : W.Finite) (P Q : Body W)
    (A C J : E.X.obj.Part) (eP : P.part = E.see n A) (eQ : Q.part = E.see n C)
    {w : ℝ} (hw : 0 ≤ w) (pay : h A J ≤ ENNReal.ofReal w)
    (good : E.see n J ≤
      (E.X.dilate (Real.exp 2) C).image E.observe.hom + orb W (2 + -n)) :
    P.tax Q ≤ w + W.dim * (2+Real.log 2) := by
  refine (P.tri (Q.swell 2) fw Q).trans (add_le_add ?_ (Q.tax_swell fw (by norm_num)))
  rw [← ENNReal.ofReal_le_ofReal_iff hw, Body.of_tax _ _ fw, Body.swell_part,
    eP,eQ, see,see,dilate_add,dilate_image,orb_swell]
  refine (h_anti_right _ good).trans ((h_add_add_le ..).trans ?_)
  rw [h_self,add_zero]
  exact (h_image_le ..).trans pay

/-! ## Cost of imposing the input cut -/

lemma minus_cost (fw : W.Finite) (hn : 1 ≤ (n:ℝ)) (hf : ocost E.f n ≤ 1)
    {δ : ℝ} (hd : 0 ≤ δ) (hr : S.quot.rank ≤ ENNReal.ofReal δ) :
    (E.plain n).tax (E.minus n S) ≤ (δ * (5*n) + 1) + W.dim * (2+Real.log 2) := by
  let M := orb E.X (-2*n)
  let N := M ⊓ (orb E.Y (-n)).preimage E.f.hom
  let A := E.wit n
  let J := A ⊓ (S.part + N)
  have r : h A (S.part + M) ≤ ENNReal.ofReal (δ * (5*n)) := by
    refine (h_mono_left (show A ≤ E.X.ball 1 from inf_le_left) _).trans ((h_anti_right _
      (pull_le S (show -2*(n:ℝ)-1 < -2*n by linarith))).trans ?_)
    rw [← h_image]
    refine (h_mono_left (S.image_le_quot _) _).trans ?_
    rw [← orb_zero]
    exact orb_shrink hn hd hr (by linarith) (by linarith)
  have t : h M N ≤ 1 := by
    rw [ocost_scaled_preimage E.f _ (Real.exp_pos (-2*n)), ← Real.exp_add,
        show (n:ℝ) + -2*n = -n by ring] at hf
    simpa only [N,h_inf_of_le le_rfl] using hf
  refine E.compare n fw _ _ A (E.strict n S) J rfl rfl (by positivity) ?_ ?_
  · rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_one]
    unfold J
    rw [h_inf_of_le le_rfl]
    exact (h_triangle ..).trans (add_le_add r ((h_add_add_le ..).trans (by simpa)))
  -- Splitting the good witness into its strict and error terms
  have nt : N ≤ orb E.X (-n) :=
    inf_le_left.trans (orb_le (by linarith))
  have neg : -N ≤ A := by
    rw [show -N = N from
      ((E.X.isDisk_ball _).inf ((E.Y.isDisk_ball _).preimage _)).neg]
    exact le_inf (nt.trans ((orb_le (by linarith)).trans orb_zero.le)) inf_le_right
  have j : J ≤ E.X.dilate (Real.exp 2) (E.strict n S) + N := by
    rw [strict,dilate_inf,S.dilate_part (Real.exp_pos _).ne']
    refine (rearrange _ _ _ neg).trans (add_le_add (inf_le_inf le_rfl ?_) le_rfl)
    rw [← (E.wit_disk n).dilate_two]
    exact (E.wit_disk n).dilate_mono (by norm_num) (by linarith [Real.add_one_le_exp 2])
  have err : N.image E.observe.hom ≤ orb W (-n) := by
    refine (Part.image_mono _ nt).trans ?_
    have k := W.dilate_mono (Real.exp (-n : ℝ)) E.contract
    rwa [dilate_image,E.X.dilate_ball (Real.exp_pos _).le,
         W.dilate_ball (Real.exp_pos _).le,mul_one] at k
  refine (add_le_add (Part.image_mono _ j) le_rfl).trans ?_
  rw [Part.image_add,add_assoc]
  exact add_le_add le_rfl ((add_le_add err le_rfl).trans (orb_add (by linarith) (by linarith)))

/-! ## Cost of lifting the quotient residual -/

lemma plus_cost (fw : W.Finite) (hn : 1 ≤ (n:ℝ)) (hf : ocost E.f n ≤ 1)
    {δ : ℝ} (hd : 0 ≤ δ) (hr : T.rank ≤ ENNReal.ofReal δ) :
    (E.plus n T).tax (E.plain n) ≤ (δ * (5*n) + 1) + W.dim * (2+Real.log 2) := by
  let A := E.lenient n T
  let F := A.image E.f.hom
  let R := orb E.Y n
  let M := orb E.Y (-n+1)
  let D := orb E.Y (2 + -n)
  have big : h F (F ⊓ R) ≤ 1 := by
    rw [h_inf_of_le le_rfl]
    rw [show F = A.image E.f.hom from rfl,h_image]
    rw [ocost_preimage] at hf
    exact (h_mono_left inf_le_left _).trans hf
  have split : F ⊓ R ≤ (T.part ⊓ orb E.Y (n+1)) + M := by
    have a : F ≤ (orb T.quot (-n)).preimage T.π.hom :=
      Part.image_le_iff_le_preimage.mpr inf_le_right
    have b : -M ≤ R := ((E.Y.isDisk_ball _).neg).le.trans (orb_le (by linarith))
    refine (le_inf inf_le_right
      ((inf_le_left.trans a).trans (pull_le T (y := -n+1) (by linarith)))).trans ?_
    exact (rearrange _ _ _ b).trans
      (add_le_add (inf_le_inf le_rfl (orb_add le_rfl le_rfl)) le_rfl)
  have shrink : h (F ⊓ R) D ≤ ENNReal.ofReal (δ * (5*n)) := by
    have le : M + M ≤ D := orb_add (by linarith) (by linarith)
    refine (h_mono_left split _).trans
      ((h_anti_right _ le).trans ((h_add_add_le ..).trans ?_))
    rw [h_self,add_zero]
    refine (h_anti_right _ (show T.part ⊓ M ≤ M from inf_le_right)).trans ?_
    rw [← T.image_ball,← T.image_ball]
    exact (h_image_le ..).trans (orb_shrink hn hd hr (by linarith) (by linarith))
  refine E.compare n fw _ _ A (E.wit n) (A ⊓ D.preimage E.f.hom)
    rfl rfl (by positivity) ?_ ?_
  · rw [h_inf_of_le le_rfl,← h_image,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_one,
      add_comm _ (1 : ℝ≥0∞)]
    exact (h_triangle ..).trans (add_le_add big shrink)
  · refine add_le_add (Part.image_mono _ ?_) (orb_le (by linarith))
    rw [wit,dilate_inf,E.Y.dilate_preimage _ (Real.exp_pos _).ne' E.f,orb_swell,
      E.X.dilate_ball (Real.exp_pos _).le,mul_one]
    exact inf_le_inf (inf_le_left.trans (E.X.gauge.ball_mono (Real.one_le_exp (by norm_num)))) le_rfl

end Equation

end BSD.P6.Motion.Apex

/-!
The leaf transport estimate. Stage data, identity edges and local oscillation.
-/

namespace BSD.P6.Motion.Apex
open Filter _root_.CategoryTheory CategoryTheory P3.Vol Ban Probe RAb P3.Precision BanSlice _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped ENNReal Topology

variable {P : Probe} [P.Saturated] {W X Y : Ban ℝ P}
variable {U : P.C} {d : ℕ}

/-! ## Fees -/

lemma fee_image (a : X ⟶ Y) (b : Y.over U ⟶ W.over U)
    (A : X.obj.Part) (B : W.obj.Part) :
    fee b (A.image a.hom) B ≤ fee (a.over U ≫ b) A B := by
  refine fee_le_iff.mpr (fun V i y hy => Part.cost_le_loc ?_)
  refine ((Part.image_apply ..).mp hy).mono ?_
  rintro V' j ⟨x,hx,e⟩
  rw [b.hom.natural,← e]
  exact cost_le_fee (a.over U ≫ b) B (j ≫ i) hx

lemma fee_out (a : X.over U ⟶ Y.over U) (b : Y ⟶ W)
    (A : X.obj.Part) (B : W.obj.Part) :
    fee a A (B.preimage b.hom) = fee (a ≫ b.over U) A B := by
  apply eq_of_forall_ge_iff
  simp only [fee_le_iff,Part.cost_preimage]
  exact fun _ => Iff.rfl

lemma fee_in (a : X ⟶ Y) (b : Y.over U ⟶ W.over U)
    (A : Y.obj.Part) (B : W.obj.Part) :
    fee (a.over U ≫ b) (A.preimage a.hom) B ≤ fee b A B :=
  fee_le_iff.mpr fun _ i _ hx => cost_le_fee b B i hx

omit [P.Saturated] in
lemma fee_inf (a : X.over U ⟶ Y.over U)
    (A : X.obj.Part) (B C : Y.obj.Part) :
    fee a A (B ⊓ C) ≤ fee a A B + fee a A C := by
  simpa only [inf_idem] using fee_inf_inf a A B A C

lemma fee_post (a : X.over U ⟶ Y.over U) (b : Y ⟶ W)
    (A : X.obj.Part) (B : Y.obj.Part) (C : W.obj.Part) (h : B.image b.hom ≤ C) :
    fee (a ≫ b.over U) A C ≤ fee a A B := by
  rw [← fee_out]
  exact fee_mono _ le_rfl (Part.image_le_iff_le_preimage.mp h)

lemma fee_orb (a : X.over U ⟶ Y.over U) (x z : ℝ) :
    fee a (orb X x) (orb Y (z+x)) ≤ ocost a z := by
  rw [orb,orb,Real.exp_add]
  exact fee_bound _ _ (Real.exp_pos _)

lemma fee_unit (a : X.over U ⟶ Y.over U) (z : ℝ) :
    fee a (X.ball 1) (orb Y z) ≤ ocost a z := by
  simpa only [add_zero,orb_zero] using fee_orb a 0 z

/-! ## Bridge estimate -/

lemma transport {n : ℕ} (E F : Equation W)
    (S : E.X.Space) (T : F.Y.Space) (m : W.over U ⟶ W.over U)
    {G : Growth} {u : ℝ} (b : Bridge G u n E F S T m)
    {z s : ℝ} (hs : 1 ≤ s) (hz : G (u+s) ≤ z) (hm : ocost m z ≤ rate s) :
    fee m (E.minus n S).part ((F.plus n T).swell (z+1)).part ≤ 4*rate s := by
  obtain ⟨p,q,hp,hq,see,hd⟩ := b
  let A := E.strict n S
  let R := p ≫ F.f.over U - E.f.over U ≫ q
  let w := orb T.quot (z + -n)
  -- residual in quotient = defect after cut + transported old residual
  have defect : fee (R ≫ T.π.over U) A w ≤ rate s := by
    have le : A ≤ (S.obj.ball 1).image S.ι.hom := by
      rw [Space.image_ball]
      exact inf_le_inf le_rfl inf_le_left
    refine (fee_mono _ le le_rfl).trans ((fee_image ..).trans ((fee_unit ..).trans ?_))
    exact (ocost_mono _ (by linarith)).trans (hd s hs)
  have old : fee ((E.f.over U ≫ q) ≫ T.π.over U) A w ≤ rate s := by
    refine (fee_post _ T.π _ _ _ (T.image_le_quot _)).trans ?_
    have le : A ≤ (orb E.Y (-n)).preimage E.f.hom := inf_le_right.trans inf_le_right
    refine (fee_mono _ le le_rfl).trans ((fee_in ..).trans ((fee_orb ..).trans ?_))
    exact (ocost_mono _ (by linarith)).trans (hq s hs)
  have res :
      fee (p ≫ (F.f ≫ T.π).over U) A (orb T.quot (z+1 + -n)) ≤ rate s + rate s := by
    have e : p ≫ (F.f ≫ T.π).over U =
        (R ≫ T.π.over U) + ((E.f.over U ≫ q) ≫ T.π.over U) := by
      dsimp [R]
      rw [← Preadditive.add_comp,sub_add_cancel, Category.assoc]
    rw [e]
    have le : w+w ≤ orb T.quot (z+1 + -n) := orb_add (by linarith) (by linarith)
    exact (fee_mono _ le_rfl le).trans ((fee_add ..).trans (add_le_add defect old))
  -- use p for the new witness
  have land : fee p A (F.X.dilate (Real.exp (z+1)) (F.lenient n T)) ≤
      rate s + (rate s + rate s) := by
    rw [Equation.lenient, dilate_inf, dilate_ball _ (Real.exp_pos _).le,mul_one,
      T.quot.dilate_preimage _ (Real.exp_pos _).ne' (F.f ≫ T.π), orb_swell]
    refine (fee_inf ..).trans (add_le_add ?_ ?_)
    · have le : A ≤ E.X.ball 1 := inf_le_right.trans inf_le_left
      exact (fee_mono _ le le_rfl).trans ((fee_unit ..).trans
        ((ocost_mono _ (by linarith)).trans (hp s hs)))
    · rwa [fee_out]
  -- include padding
  rw [show 4*rate s = (rate s + (rate s + rate s)) + rate s by ring, Body.swell_part]
  change fee m (E.see n A)
    (W.dilate _ (F.see n (F.lenient n T))) ≤ _
  rw [Equation.see, Equation.see, dilate_add, orb_swell, dilate_image]
  refine (fee_add_add ..).trans (add_le_add ?_ ?_)
  · refine (fee_image ..).trans ?_
    rw [← see]
    exact (fee_post _ _ _ _ _ le_rfl).trans land
  · exact (fee_orb ..).trans ((ocost_mono _ (by linarith)).trans hm)

/-! ## Stage data

The bodies minus/plus need not be chosen until an error tolerance ε is fixed.
All our pointwise approximation claims use the plain bodies.
-/

lemma logs_small {a} (h : Logs a) {ε} (he : 0 < ε) :
    ∀ᶠ n in atTop, a n ≤ ε*n :=
  (Poly.eventually_lt_mul h tendsto_natCast_atTop_atTop he).mono fun _ ha =>
    (le_abs_self _).trans ha.le

lemma Levels.size_logs {j} (hj : Levels j) : Logs (fun n => size n (j n)) :=
  (Poly.refl _).add hj.2

def charge (G : Growth) (n J : ℕ) (s : ℝ) := G (size n J + s) + 1

lemma charge_nn (G : Growth) (n J : ℕ) (s : ℝ) : 0 ≤ charge G n J s :=
  add_nonneg (G.nonneg _) zero_le_one

lemma charge_logs (G : Growth) {j} (hj : Levels j) {s} (hs : Logs s) :
    Logs (fun n => charge G n (j n) (s n)) :=
  ((hj.size_logs.add hs).growth G).add (Poly.const ..)

variable {D : Set (Zone d)}

structure Stage (B : Ballet W d) (G : Growth) (n J : ℕ) (A : D → Body W) (ε : ℝ) where
  minus : D → Body W
  plus : D → Body W
  small : ∀ x, (minus x).Size n
  big : ∀ x, (plus x).Size n
  cut : ∀ x, (A x).tax (minus x) ≤ ε*n
  relax : ∀ x, (plus x).tax (A x) ≤ ε*n
  base : ∀ s, 1 ≤ s → ∀ {U} {m : W.over U ⟶ W.over U} {g},
    B.step J m g → ocost m (charge G n J s) ≤ rate s
  move : ∀ s, 1 ≤ s → ∀ {U} {m : W.over U ⟶ W.over U} {g},
    B.step J m g → ∀ x y : D, Edge J g x y →
      fee m (minus x).part ((plus y).swell (charge G n J s)).part ≤ 4*rate s

structure Book (B : Ballet W d) (K : Zone d → W.Space) (D : Set (Zone d)) where
  A : Row → D → Body W
  models : ∀ x : D, ModelsBody (K x) (fun r => A r x)
  size_ok : ∀ r x, (A r x).Size r.2
  fineness : ℕ → ℕ → ℕ
  stages : ∀ᶠ k in atTop, let j := fineness k; ∃ G : Growth, Levels j ∧
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      Nonempty (Stage B G n (j n) (A (k,n)) ε)

variable {B : Ballet W d} {K : Zone d → W.Space}

private lemma rate_one : rate 1 ≤ 1 := by
  rw [rate,ENNReal.ofReal_le_one, Real.exp_le_one_iff]
  norm_num

private lemma pick {α : Type} [Nonempty α] {p : ℕ → α → Prop}
    (h : ∀ᶠ k in atTop, ∃ a, p k a) : ∃ a : ℕ → α, ∀ᶠ k in atTop, p k (a k) :=
  ⟨fun k => Classical.epsilon (p k), h.mono (fun _ => Classical.epsilon_spec)⟩

lemma Valid.book (fw : W.Finite) (v : Valid B K)
    (hd : D ⊆ B.region) (hc : IsCompact D) :
    Nonempty (Book B K D) := by
  obtain ⟨E,e,hE⟩ := v D hd hc
  obtain ⟨G₀,h₀⟩ := B.tame
  obtain ⟨jj,hE⟩ := pick hE
  refine ⟨⟨fun r x => (E r.1 r.2 x).plain r.2, fun x => models _ _ (e x),
    fun _ _ => Equation.plain_size .., jj, ?_⟩⟩
  filter_upwards [hE] with k hk
  let j := jj k
  obtain ⟨F,hj,hF⟩ := hk
  let G := G₀+F
  refine ⟨G,hj,?_⟩
  intro ε he
  let δ := ε/10
  have hδ : 0 < δ := by unfold δ; positivity
  have u : Logs (fun n => F (size n (j n) + 1)) :=
    (hj.size_logs.add (Poly.const ..)).growth F
  let c := 1 + W.dim * (2+Real.log 2)
  filter_upwards [hF δ hδ, eventually_ge_atTop 1, logs_small u zero_lt_one,
    logs_small (Poly.const _ c) (half_pos he)] with n tr hn hn' hn''
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have le : δ*(5*n)+1 + W.dim * (2+Real.log 2) ≤ ε*n := by
    unfold δ; unfold c at hn''; linarith only [hn'']
  have z (x : D) : ocost (E k n x).f n ≤ 1 :=
    (ocost_mono _ (by linarith only [hn'])).trans ((tr.1 x 1 le_rfl).trans rate_one)
  obtain ⟨_,S,T,hs,ht,h⟩ := tr
  have base s (hs : 1 ≤ s) {U} {m : W.over U ⟶ W.over U} {g}
      (b : B.step (j n) m g) : ocost m (G (size n (j n)+s)) ≤ rate s := by
    refine (ocost_mono _ ?_).trans (h₀ b s hs)
    rw [zero_add,Growth.add_apply]
    exact (G₀.mono (add_le_add (le_add_of_nonneg_left (ell_nonneg _)) le_rfl)).trans
      (le_add_of_nonneg_right (F.nonneg _))
  refine ⟨⟨fun x => (E k n x).minus n (S x), fun x => (E k n x).plus n (T x),
    fun _ => Equation.minus_size .., fun _ => Equation.plus_size ..,
    fun x => ((E k n x).minus_cost _ _ fw hn (z x) hδ.le (hs x)).trans le,
    fun x => ((E k n x).plus_cost _ _ fw hn (z x) hδ.le (ht x)).trans le, ?_, ?_⟩⟩
  · intro s hs U m g b
    exact (ocost_mono _ (le_add_of_nonneg_right zero_le_one)).trans (base s hs b)
  · intro s hs U m g b x y edge
    exact transport _ _ _ _ _ (h b x y edge) hs (by
      rw [Growth.add_apply]; exact le_add_of_nonneg_left (G₀.nonneg _)) (base s hs b)

/-- Oscillation at a fixed resolution (that of the identity edges),
uniform throughout D. -/
lemma Book.osc (fw : W.Finite) (b : Book B K D) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ r in season, ∀ x y : D,
      dist x y ≤ Real.exp (-(b.fineness r.1 r.2 : ℝ)) → (b.A r x).tax (b.A r y) / r.2 ≤ ε := by
  rw [eventually_curry_iff]
  filter_upwards [b.stages] with k hk
  let j := b.fineness k
  obtain ⟨G,hj,stages⟩ := hk
  have u : Logs (fun n => 4 + W.dim * (charge G n (j n) 1 + Real.log 2)) :=
    (Poly.const ..).add ((Poly.const ..).mul
      ((charge_logs G hj (Poly.const ..)).add (Poly.const ..)))
  have hp : 0 < ε/3 := by positivity
  filter_upwards [stages _ hp, logs_small u hp, eventually_gt_atTop 0] with n st c hn
  obtain ⟨s⟩ := st
  intro x y xy
  let Q := (s.plus y).swell (charge G n (j n) 1)
  have hop : (s.minus x).tax Q ≤ 4 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 4),
      Body.of_tax _ _ fw, ENNReal.ofReal_ofNat]
    have edge : Edge (j n) id x.val y.val := (dist_comm ..).le.trans xy
    have r4 : 4 * rate 1 ≤ 4 := by simpa using mul_le_mul' (le_refl 4) rate_one
    refine h_le (fun U a ha => ?_)
    exact fee_le_iff.mp ((s.move 1 le_rfl (B.ident _ U) x y edge).trans r4) (𝟙 U) ha
  let A := b.A (k,n)
  change (A x).tax (A y) / n ≤ ε
  rw [div_le_iff₀ (by positivity)]
  linarith only [c,hop,s.cut x,s.relax y,
    (s.plus y).tax_swell fw (charge_nn G n (j n) 1),
    (A x).tri (s.minus x) fw (A y), (s.minus x).tri Q fw (A y),
    Q.tri (s.plus y) fw (A y)]

end BSD.P6.Motion.Apex

end OAI.NumberTheory.BirchSwinnertonDyer
