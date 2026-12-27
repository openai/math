module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.PathBand.Voyage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Blades
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Painting
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.GBridgeAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Bridge labels for the Lie proof

Take one bridge, displacement the endpoint of x at level m=p^k.
For division points at level l=p^(n²), use labels λ corresponding
to m times these points; thus at level m|l, the difference of final
and initial λ is x mod m. Via grid labels we also obtain long
labels on sectors, transforming from λ at level l.

We can use a patch size q polynomial in D. Subtracting an integral
vector per tag we obtain short labels.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.RoutesImpl

open Common Common.OneMotive P4.Columns P4.Interp PathBand P4.Hol

local notation "Ω" => AlgebraicClosure ℚ

open Filter Real

def q (n : ℕ) : ℕ := N n ^ (8*55)

lemma q_pos (n : ℕ) : 0 < q n := pow_pos (N_pos _) _

def lossBudget (C : ℝ) (n : ℕ) : Prop :=
  C * (1 + (duration n + 1)/(wD n : ℝ)) * (q n : ℝ)^(-(1/8:ℝ)) ≤ (D n ^ 3)⁻¹


lemma lossBudget_eventually (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n in atTop, lossBudget C n := by
  filter_upwards [tendsto_D.eventually (eventually_ge_atTop (22*C))] with n hn
  have hD := D_le_N n
  have hN := (one_le_D _).trans hD
  have hN' : 0 < (N n : ℝ) := (D_pos _).trans_le hD
  have hq : (q n : ℝ)^(-(1/8:ℝ)) = ((N n : ℝ)^55)⁻¹ := by
    rw [q, Nat.cast_pow, rpow_neg (by positivity), ← rpow_natCast_mul hN'.le]
    norm_num
  have hdur : 1 + (duration n + 1)/(wD n : ℝ) ≤ 22 * (N n : ℝ)^51 := by
    rw [wD, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast,
      one_div, div_inv_eq_mul]
    calc
      _ ≤ (N n : ℝ)^51 + 21 * N n * (N n : ℝ)^50 := by
        gcongr
        · exact one_le_pow₀ hN
        · unfold duration; linarith
      _ = _ := by ring
  unfold lossBudget
  apply le_trans _ (inv_anti₀ (pow_pos (D_pos _) _) (pow_le_pow_left₀ (D_pos _).le hD 3))
  rw [hq, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ C * (22 * (N n : ℝ)^51) * _ := by gcongr
    _ = 22*C * (N n : ℝ)^54 := by ring
    _ ≤ (N n : ℝ) * (N n : ℝ)^54 := by gcongr; exact hn.trans hD
    _ = _ := (pow_succ' _ 54).symm


variable (p : Nat.Primes)

lemma tendsto_mord : Tendsto (mord p) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt p.prop.one_lt).comp (tendsto_pow_atTop (by decide))

lemma short_bound (C : ℝ) (m : ℕ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, C + m * (q n : ℝ) ≤ stencil n := by
  let k := 8*55
  filter_upwards [tendsto_D.eventually (eventually_ge_atTop (C + m * 2^k))] with n hn
  change _ ≤ D n ^ (k+1)
  rw [pow_succ']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (pow_nonneg (D_pos _).le k))
  rw [q, Nat.cast_pow, add_mul, mul_assoc, ← mul_pow]
  exact add_le_add (le_mul_of_one_le_right hC (one_le_pow₀ (one_le_D _)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (N_le n) k) (by positivity))

lemma size_bound (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (mord p n : ℝ)^k ≤ exp ((n:ℝ)^3) := by

  have hm (n) : (mord p n : ℝ) = exp (log p.val * (n : ℝ)^2) := by
    rw [mul_comm, ← Nat.cast_pow, exp_nat_mul, Real.exp_log (show (0:ℝ) < p.val by exact_mod_cast p.prop.pos),
      mord, Nat.cast_pow]
  simp_rw [hm]
  refine exp_pow_bound ?_ ((tendsto_pow_atTop (by decide)).comp tendsto_natCast_atTop_atTop) C k
  exact ((Asymptotics.isLittleO_pow_pow_atTop_of_lt (by decide : 2 < 3)).comp_tendsto
    tendsto_natCast_atTop_atTop).const_mul_left _

abbrev level (n : ℕ) : ℕ+ := ⟨mord p n, mord_pos ..⟩


variable {Y : GS ℚ} [Y.IsSemiAV] {y : Y.pts Ω}
  (A : GBridge Y y) {a : Shape} (M : OneMotive Y a)

local instance {T : Tower} (U : DivTable T) : Fintype U.I := Fintype.ofFinite _

lemma card (e : Entry) (l : ℕ+) :
    Fintype.card (A.B.Index e l) ≤ Fintype.card (A.B.table e).I *
      (l : ℕ)^Fintype.card Y.bettiShape := by
  let γ : ArchSector := 1
  let g := (Arc.canonical y).grid A e l γ
  let f (i : A.B.Index e l) : (A.B.table e).I × (Y.bettiShape → Fin l) :=
    (i.base, fun k => ⟨g.label i k,g.lt i k⟩)
  have hf : Function.Injective f := by
    intro i j h
    have h₁ : i.base = j.base := congrArg Prod.fst h
    have h₂ : g.label i = g.label j :=
      funext fun k => congrArg Fin.val (congrFun (congrArg Prod.snd h) k)
    have h₃ : Y.mapPts γ.emb (A.div.divPoint i) = Y.mapPts γ.emb (A.div.divPoint j) := by
      rw [← g.label_spec, ← g.label_spec, h₁, h₂]
    rw [pts_emb, pts_emb] at h₃
    have h₄ := HasEndpoints.injective h₃
    change (1 : GalAbs ℚ) • _ = (1 : GalAbs ℚ) • _ at h₄
    rw [one_smul, one_smul] at h₄
    apply A.div.divEquiv.injective
    rcases i with ⟨b,_,_⟩
    rcases j with ⟨b',_,_⟩
    change b = b' at h₁; subst b'
    exact congrArg (Sigma.mk b) (Subtype.ext h₄)
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

lemma sizes : ∀ᶠ n in atTop, ∀ e,
    (Fintype.card (A.B.Index e (level p n)) : ℝ) ≤ exp ((n:ℝ)^3) := by
  refine eventually_all.mpr (fun e => ?_)
  filter_upwards [size_bound p (Fintype.card (A.B.table e).I)
    (Fintype.card Y.bettiShape)] with n h
  refine le_trans ?_ h
  exact_mod_cast card A e (level p n)

abbrev bridge (n : ℕ) := A.B.bridge (level p n) (wD n) (wD_pos n)

abbrev Tag (Y : GS ℚ) (n : ℕ) := Y.bettiShape → Fin (mord p n)

def makeTag (n : ℕ) (x : Y.bettiShape → ℕ) : Tag p Y n :=
  fun i => ⟨(q n * x i) % mord p n,Nat.mod_lt _ (mord_pos ..)⟩

def tag (n : ℕ) (x : Y.bettiShape → ℕ) : Tag p Y n :=
  makeTag p n (fun i => x i / q n)

def placeVec (n : ℕ) (t : Tag p Y n) : M.shape → ℤ :=
  gridVec M (fun i => t i)

def offset (m n : ℕ) (t : Tag p Y n) : M.shape → ℤ :=
  m • placeVec p M n t

omit [Y.IsSemiAV] in
lemma tag_bound (n : ℕ) (x : Y.bettiShape → ℕ) (hx : ∀ i, x i < mord p n) (k) :
    |(gridVec M x k : ℝ) - placeVec p M n (tag p n x) k| ≤ q n := by
  rcases k with k|k
  · change |(((x k : ℤ)):ℝ) - (((q n * (x k / q n) % mord p n : ℕ) : ℤ) : ℝ)| ≤ q n
    rw [Nat.mod_eq_of_lt ((Nat.mul_div_le _ _).trans_lt (hx k))]
    rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_mul]
    have h : (x k : ℝ) - q n * ((x k / q n : ℕ) : ℝ) = (x k % q n : ℕ) := by
      rw [sub_eq_iff_eq_add]; exact_mod_cast (Nat.mod_add_div ..).symm
    rw [h, abs_of_nonneg (by positivity)]
    exact_mod_cast (Nat.mod_lt _ (q_pos n)).le
  · change |((0:ℤ):ℝ) - ((0:ℤ):ℝ)| ≤ _; simp


omit [Y.IsSemiAV] in
lemma offsets (m : ℕ) :
    ∀ᶠ n in atTop, ∀ t k, 0 ≤ offset p M m n t k ∧
      offset p M m n t k < (mord p n : ℤ)^2 := by
  filter_upwards [(tendsto_mord p).eventually (eventually_ge_atTop m)] with n h t k
  rw [offset, Pi.smul_apply, nsmul_eq_mul, sq]
  rcases k with k|k
  · change 0 ≤ (m : ℤ) * (t k).val ∧ (m : ℤ) * (t k).val < _
    exact_mod_cast And.intro (Nat.zero_le _) (Nat.mul_lt_mul_of_le_of_lt h (t k).isLt (mord_pos ..))
  · change 0 ≤ (m : ℤ) * 0 ∧ (m : ℤ) * 0 < _
    have := mord_pos p n
    rw [mul_zero]; constructor <;> positivity

lemma coloring (L : Arc Y y) {m : ℕ} {z} (O : Origin M m z) :
    ∀ᶠ n in atTop, ∀ {e} (i : A.B.Index e (level p n)) γ k,
      |(O.coloring (L.index M A i) γ k : ℝ) -
        offset p M m n (tag p n (L.label A i γ)) k| ≤ stencil n := by
  obtain ⟨C,hC,h⟩ := O.bounded
  have hc := zero_le_one.trans hC
  filter_upwards [short_bound C m hc] with n h₂ e i γ k
  rw [Origin.coloring_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Arc.index_apply]
  change |(_ : ℝ) - ((m • placeVec p M n _ k : ℤ) : ℝ)| ≤ _
  rw [nsmul_eq_mul]
  push_cast
  rw [add_sub_assoc, ← mul_sub]
  refine le_trans (abs_add_le _ _) (le_trans ?_ h₂)
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ m)]
  exact add_le_add (h _ _) (mul_le_mul_of_nonneg_left
    (tag_bound p M n _ (L.label_lt A i γ) _) (by positivity))


open P2

lemma arch {v γ} (h : Over v γ) : v.IsArch := by
  by_contra hn
  have h₁ : v.abs (2 : ℕ) ≤ 1 := AbsPlace.abs_natCast_le_one hn 2
  rw [h, map_natCast] at h₁
  norm_num at h₁

def cloud (L : Arc Y y) (n : ℕ) (s : Bool) (h : lossBudget (L.coupling A s) n) :
    (bridge p A n).Cloud n s where
  tag := .of (Tag p Y n)
  tagA i := (L.label A (e := .first s) (n := level p n) i).map (tag p n)
  tagB j := (L.label A (e := .last) (n := level p n) j).map (tag p n)
  loss := by
    have hd := D_pos n
    refine ⟨(D n ^ 3)⁻¹ • Pole.H,
      smul_nonneg (by positivity) (Pole.atBase_nonneg _), by simp, ?_⟩
    intro v γ hv t
    rw [Pole.smul_apply, Pole.H_inl, _root_.ite_eq_left (arch hv), mul_one]
    exact (L.coupling_spec A s).coupled (wD_pos n)
      (by unfold duration; positivity) zero_le_one _ _ (fun x => (hv x).symm)
      (q_pos n) (makeTag p n ⁻¹' t) h


lemma coarse (x a b : M.shape → ℤ) (m l : ℕ+) (hd : (m : ℕ) ∣ l)
    (ha : M.proj a = 0) (hb : M.proj b = M.proj x)
    (z : Y.pts Ω) (hz : (l : ℕ) • z = M.endpoint m x)
    (h : M.endpoint l b - M.endpoint l a = (m : ℕ) • z) :
    ∃ w : M.shape → ℤ, b - a = x + (m : ℕ) • w := by
  have he : M.endpoint m (b - a) = M.endpoint m x := by
    obtain ⟨c,hc⟩ := hd
    have hc' : c ≠ 0 := right_ne_zero_of_mul (by rw [← hc]; exact l.ne_zero)
    rw [← M.smul_endpoint_mul _ hc', ← hc, endpoint_sub, h, smul_comm, ← mul_smul,
      ← hc, hz]
  obtain ⟨u,hu⟩ := (endpoint_eq_iff m.ne_zero (by rw [map_sub, ha, hb, sub_zero])).mp he
  exact ⟨_,sub_eq_iff_eq_add'.mp hu⟩

lemma budget (L : Arc Y y) : ∀ᶠ n in atTop, ∀ s, lossBudget (L.coupling A s) n :=
  eventually_all.mpr fun s => lossBudget_eventually _
    (zero_le_one.trans (L.coupling_spec A s).one_le)

omit [Y.IsSemiAV] in
lemma fee : ∃ F, ∀ᶠ n in atTop, (bridge p A n).fee ≤ gate F := by
  obtain ⟨F,h⟩ := A.B.fee_le_gate ⟨p.val,p.prop.pos⟩
  refine ⟨F,?_⟩
  filter_upwards [h] with n hn
  exact hn.trans (smul_le_of_le_one_left (gate_nonneg _)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_D _))))


abbrev levelK (k : ℕ) : ℕ+ := ⟨p.val^k, pow_pos p.prop.pos _⟩

include A in
lemma build (x : M.shape → ℤ) (k : ℕ) (hy : y = M.endpoint (levelK p k) x)
    (O : Origin M (levelK p k) y) (ho : O.h = M.proj x) :
    ∃ F, ∀ᶠ n in atTop, ∃ v : Voyage M.shape n, v.Good M.labelRules p x k F := by
  let m := levelK p k
  let Z := Origin.zero M m
  let L := O.arc
  obtain ⟨F,hf⟩ := fee p A
  refine ⟨F, ?_⟩
  filter_upwards [sizes p A, budget A L, hf, offsets p M m,
    coloring p A M L Z, coloring p A M L O,
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).eventually (eventually_ge_atTop k)]
    with n size budget hfee hoff ha hb hn
  let l := level p n
  let v : Voyage M.shape n := {
    B := bridge p A n
    c := fun s => cloud p A L n s (budget s)
    lamA := fun _ i => Z.vector l (A.div.divPoint i.val)
    lamB := fun _ j => O.vector l (A.div.divPoint j)
    longA := fun _ i => Z.coloring (L.index M A i.val)
    longB := fun _ j => O.coloring (L.index M A j)
    offset := fun _ => offset p M m n }
  have ta (s) (i : v.B.E s) : Tracks M Z.arc l (A.div.divPoint i.val)
      (L.index M A i.val) :=
    L.tracks_first M A i.val i.property
  have tb (j : v.B.J) : Tracks M L l (A.div.divPoint j) (L.index M A j) :=
    L.tracks_last M A j

  have left (s i) : M.proj (v.lamA s i) = 0 :=
    (Z.vector_spec (ta s i).mul).1
  have right (s j) : M.proj (v.lamB s j) = M.proj x :=
    (O.vector_spec (tb j).mul).1.trans ho
  refine ⟨v, {
    fee := hfee
    sizeA := ?_
    sizeB := size .last
    left := left
    right := right
    translateA := fun s i => Z.transform (ta s i)
    translateB := fun _ j => O.transform (tb j)
    coarse := ?_
    offset := fun _ => hoff
    shortA := fun _ i γ k => ha i.val γ k
    shortB := fun _ j γ k => hb j γ k }⟩
  · intro s
    refine le_trans ?_ (size (.first s))
    exact_mod_cast Fintype.card_le_of_injective (fun i : v.B.E s => i.val) Subtype.val_injective
  · intro s i j
    have tab := (tb j).sub (ta s i)
    refine coarse M _ _ _ m l (pow_dvd_pow _ hn) (left s i) (right s j) _ (tab.mul.trans hy) ?_
    rw [smul_sub]
    exact congrArg₂ _ (O.vector_spec (tb j).mul).2 (Z.vector_spec (ta s i).mul).2


public theorem routes {Y : GS ℚ} [Y.IsSplitSemiAV] {a : Shape} (M : OneMotive Y a) :
    Routes M.labelRules := by
  intro p x
  refine Eventually.of_forall fun k => ?_
  let m := levelK p k
  obtain ⟨A⟩ := exists_gBridge Y (M.endpoint m x)
  exact build p A M x k rfl
    ⟨Arc.canonical _,_,M.smul_endpoint m.ne_zero x⟩ rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.RoutesImpl
