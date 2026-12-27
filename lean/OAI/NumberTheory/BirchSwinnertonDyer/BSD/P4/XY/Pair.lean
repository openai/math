module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.Begins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Drape
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.PaceSum

/-!
# Supplying integral packets

Interpret Lift with dyadic enlargement, extending y at seeds,
so seed summands needn't be separately tame.

Both x (from launch) and y are thus integral with inscriptions through g;
use the Drape bounds and discrepancy by precomposition.

The flare lemma adapts the beta-slot variant. See `Drape.lean` for the
response used here.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
set_option autoImplicit false
open _root_.CategoryTheory CategoryTheory Log P2 P5.Lie Bead Y _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

section
variable {C : Context} {B : Bead C} {I : Type} {r : B.Rail 1} {n : I → ℕ}

namespace Flare

variable {P Q : Width} {g h : ℝ} {V : Primary} {k : ℕ} {b : Pole}
  {pred : (V.obj.ι → ℤ) → Prop} {f : V.obj.ι → B.Blend}
  {m : B.steadyRing}

lemma ride_sum (s : Finset I) {f : I → B.Move} (hf : ∀ i ∈ s, B.Pays (f i) P Q) :
    B.Pays (∑ i ∈ s, f i) P Q ∧ B.ride (∑ i ∈ s, f i) P Q = ∑ i ∈ s, B.ride (f i) P Q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨.zero, B.ride_zero ..⟩
  | insert a s has ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hf
    obtain ⟨p,e⟩ := ih hf.2
    simp only [Finset.sum_insert has]
    exact ⟨hf.1.add p, by rw [B.ride_add hf.1 p,e]⟩

lemma flow_daub (φ) (m : B.steadyRing) :
    B.flow (daub φ m) = B.tint φ * current m.val := by
  ext
  simp [flow_apply, daub_apply, tint, current, zsmul_eq_mul]

lemma written (hf : Flare V k b pred f m) (hp : P infinity = g) (hq : Q infinity ≤ h)
    (pay : b ≤ fee P Q) :
    B.Pays m.val P Q ∧ (∀ j, B.Skims (h-g) (B.flow (f j))) ∧
    Inscribed B V Q h k pred (B.ride m.val P Q)
      (fun j => B.expandS P g k ≫ B.skim g h k (B.flow (f j))) := by
  induction hf with
  | single m hm v hv φ code =>
    have hm : B.Pays m.val P Q := hm.mono pay
    have qm := hm.enlarge le_rfl (le_atHeight Q h)
    have sk := B.pays_skims hp (atHeight_inf hq) qm
    simp_rw [flow_daub]
    refine ⟨hm,fun j => ?_, ?_⟩
    · simpa only [zero_add] using (B.skims_tint (φ j)).mul sk
    convert Inscribed.single (B := B) (V := V) (h := h) (L := pred)
      (B.ride m.val P Q) v hv φ code using 1
    funext j
    rw [B.skim_mul (B.skims_tint_self h (φ j)) sk, skim_tint, ← Category.assoc,
      B.expand_skim hp (atHeight_inf hq) qm, wireRead]
    simp only [← Category.assoc,B.ride_more hm]
  | @sum I _ f m _ ih =>
    have sk (j) (i) (_ : i ∈ Finset.univ) := (ih i).2.1 j
    obtain ⟨hm,e⟩ := ride_sum Finset.univ fun i _ => (ih i).1
    simp only [AddSubmonoidClass.coe_finsetSum, e, map_sum,
      B.skim_sum _ (sk _), Preadditive.comp_sum]
    exact ⟨hm, fun j => .sum _ (sk j), .sum (fun i => (ih i).2.2)⟩

lemma ride_one (le : P ≤ Q) : B.ride 1 P Q = B.moreWire le := by
  rw [← B.ride_more (B.pays_one P) le, B.ride_one, Category.id_comp]

end Flare

lemma affordable {P Q F : Width} (le : P + F ≤ Q) : Pole.uniform F ≤ fee P Q := by
  rw [fee,totalPole,le_sub_iff_add_le,add_comm,← Pole.uniform_add]
  exact Pole.uniform_le.mpr le

namespace Lift
open P3 SharedCat

def startPole (h : ℝ) (i : ℕ) : Width :=
  Finsupp.single infinity h + Finsupp.single atTwo (-h+i)

lemma startPole_inf (h : ℝ) (i : ℕ) : startPole h i infinity = h := by
  simp [startPole,show infinity ≠ atTwo by intro E; cases E]

-- tautological pane τ
lemma pole_start (h : ℝ) (i : ℕ) : (pane h i).τ = totalPole (startPole h i) := by
  simp only [pane,Pane.band_τ,totalPole,startPole,Pole.uniform_add,Pole.uniform_single,neg_neg]
  rw [max_eq_right (le_add_of_nonneg_right (Nat.cast_nonneg i))]
  rfl

-- Last lines adapted from Bead/Shoal.hike_lift.
lemma hike_start (B : Bead C) (h : ℝ) (i j : ℕ) :
    ∃ f : B.paneObj h i ⟶ B.wireSec (startPole h i),
      B.hike h i j = f ≫ B.expandS (startPole h i) h j := by
  refine ⟨(B.wire.go (pole_start h i).le).raw, ?_⟩
  exact congrArg Proj.Hom.raw
    (Pane.go_read (C.R.binary_sWire B.axis)
      (pole_below (startPole_inf h i) j).fits (pole_start h i).le).symm

lemma y_room {n : ℕ} (hn : 2 ≤ n) :
    (t n : ℝ) + (g n : ℝ) / d n ^ 2 ≤ (g n : ℝ) / d n := by
  have hd : (2:ℝ) ≤ d n := by exact_mod_cast hn.trans (le_d n)
  have ht : (2:ℝ) * d n ≤ t n := by
    have : 2 * d n ≤ t n := by
      have := le_d (Hol.N n)
      unfold t d at *
      omega
    exact_mod_cast this
  unfold g
  push_cast
  generalize (d n : ℝ) = a at *
  generalize (t n : ℝ) = b at *
  have : 0 < a := by linarith
  calc
    _ ≤ b ^ 2 / (2*a) + b ^ 2 / (2*a) := by
      apply add_le_add
      · rw [sq, le_div_iff₀ (by positivity)]
        gcongr
        linarith
      · rw [sq a]
        gcongr
    _ = _ := by ring

lemma width_seed (r : B.Rail 1) {s : ℕ} (hs : s+1 ≤ 10)
    {F : Width} (hf : F infinity ≤ 1) :
    ∃ U : Width, U infinity = r.height 10 ∧ ∀ n, 2 ≤ n →
      startPole (r.height s) (t n) + dropFee F n ≤ U + yFee n := by
  let W := startPole (r.height s) 0 + F
  have hs : (1:ℝ) ≤ r.height 10 - r.height s := by simpa using r.diff hs
  have hw : W infinity ≤ r.height 10 := by
    rw [show W infinity = _ by exact Finsupp.add_apply .., startPole_inf]
    linarith
  refine ⟨atHeight W _, atHeight_inf hw, fun n hn => ?_⟩
  apply le_trans _ (add_le_add (le_atHeight _ _) le_rfl)
  have e : startPole (r.height s) (t n) =
      startPole (r.height s) 0 + Finsupp.single atTwo (t n : ℝ) := by
    unfold startPole
    rw [add_assoc, ← Finsupp.single_add, Nat.cast_zero, add_zero]
  rw [e,dropFee,add_add_add_comm]
  apply add_le_add le_rfl
  rw [← Finsupp.single_add]
  exact Finsupp.single_le_single.mpr (y_room hn)

abbrev dc (n : I → ℕ) := fun i => (d (n i) : ℝ)

lemma dt (n : I → ℕ) : Moderate (dc n) (fun i => t (n i)) :=
  (moderate_t.mono d_poly_pc).comp n

lemma dg (n : I → ℕ) : Moderate (dc n) (fun i => g (n i)) :=
  (moderate_g.mono d_poly_pc).comp n

lemma tame_slip {q : ℕ} {w : I → B.Blend}
    (hw : (r.spine dyad).Base (d ∘ n) q w)
    {s l : ℕ} (le : s+q ≤ l)
    {j : I → ℕ} (hj : Moderate (dc n) (fun i => j i)) :
    (C.R.lie dyad).Tame (dc n) (fun i => am (r.slip s l (j i) (w i))) :=
  ((hw.tame _ _ le).reindex (fun i => (i,j i))).mono
    ((Poly.refl _).abs.add hj)

lemma sk {q : ℕ} {w : I → B.Blend}
    (hw : (r.spine dyad).Base (d ∘ n) q w)
    {s l : ℕ} (le : s+q ≤ l)
    (i : I) :
    B.Skims (r.height l - r.height s) (B.flow (w i)) :=
  (show r.Allowed dyad q (w i) from hw.mem i).skims le

private lemma am_sum {R : Realization} {X Y : Raw R.A} (s : Finset I) (f : I → (X ⟶ Y)) :
    am (∑ i ∈ s, f i) = ∑ i ∈ s, am (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, am_zero]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, am_add, ih]

/-- Integral y expression produced from lift: the **input**
length is only t, but output through g. -/
theorem realize {q : ℕ} {f : I → letter.obj.ι → B.Blend}
    (hf : Lift r n q f) {s : ℕ} (le : s+q ≤ 10) :
    ∃ (U : Width) (y : ∀ i, letter.obj.ι →
      (B.paneObj (r.height s) (t (n i)) ⟶ B.paneObj (r.height 10) (g (n i)))),
      U infinity = r.height 10 ∧
      (∀ j, (C.R.lie dyad).Tame (dc n) (fun i => am (y i j))) ∧
      (∀ i j, y i j ≫ B.paneCrop _ _ (t (n i)) = r.slip s 10 (t (n i)) (f i j)) ∧
      ∀ i, 2 ≤ n i → ∀ W : Width, W infinity = r.height 10 →
        U + yFee (n i) ≤ W → Recorded B letter W _ _ (y i) := by
  induction hf generalizing s with
  | @start I n f F hF flare base =>
    obtain ⟨U,hU,cost⟩ := width_seed r le hF
    refine ⟨U, fun i j => B.hike _ _ _ ≫ r.slip s 10 _ (f i j), hU,
      fun j => ?_, fun i j => ?_, fun i hn W hw move => ?_⟩
    · simp only [am_comp]
      refine (tame_slip (base j) le (dg n)).tmul ?_
      exact Nice.am _ (B.nice_hike ((dt n).scaled _) ((dg n).scaled _))
    · rw [Category.assoc, Rail.slip, B.skim_crop (sk (base j) le i) (t_le_g _),
        ← Category.assoc, B.hike_crop _ _ (t_le_g _), hike_self, Category.id_comp]
    · obtain ⟨m,hm⟩ := flare i
      have written := (hm.written (startPole_inf _ _) hw.le
        (affordable ((cost _ hn).trans move))).2.2
      obtain ⟨a,e⟩ := hike_start B (r.height s) (t (n i)) (g (n i))
      simp_rw [e, Category.assoc]
      exact written.recorded.pre a
  | @mul I n q k f w hf hw ih =>
    have hs : s+k+q ≤ 10 := by omega
    obtain ⟨U,y,hU,tame,e,width⟩ := ih hs
    refine ⟨U, fun i j => r.slip s (s+k) _ (w i) ≫ y i j, hU,
      fun j => ?_, fun i j => ?_, fun i hn W hW h => (width i hn W hW h).pre _⟩
    · simp only [am_comp]
      exact (tame j).tmul (tame_slip hw le_rfl (dt n))
    · rw [Category.assoc, e]
      simp only [Rail.slip, map_mul,
        B.skim_mul (sk (hf.base j) hs i) (sk hw (s := s) le_rfl i)]
  | @sum_sigma I n q A _ f hc hf ih =>
    obtain ⟨U,y,hU,tame,e,width⟩ := ih le
    refine ⟨U, fun i j => ∑ a, y ⟨i,a⟩ j, hU, fun j => ?_, fun i j => ?_,
      fun i hn W hW h => Recorded.sum (fun a => width ⟨i,a⟩ hn W hW h)⟩
    · simp only [am_sum]
      apply Ops.Weight.sum_sigma hc
      exact tame j
    · simp only [Rail.slip, map_sum, Preadditive.sum_comp, e]
      symm
      exact B.skim_sum _ (fun a _ => sk (hf.base j) le ⟨i,a⟩) _
  | zero =>
    refine ⟨startPole (r.height 10) 0, fun _ _ => 0, startPole_inf _ _,
      fun j => ?_, fun _ _ => ?_, fun _ _ _ _ _ => Recorded.zero⟩
    · simp only [am_zero]
      exact .zero
    · simp [Rail.slip, skim_zero]
  | add h hk ih ih' =>
    obtain ⟨U,y,hU,tame,e,width⟩ := ih le
    obtain ⟨U',y',hU',tame',e',width'⟩ := ih' le
    refine ⟨U ⊔ U', fun i j => y i j + y' i j, by simp [hU,hU'],
      fun j => ?_, fun i j => ?_, fun i hn W hW hop => ?_⟩
    · simp only [am_add]
      exact (tame j).add (tame' j)
    · simp only [Preadditive.add_comp, e, e', Rail.slip, map_add,
        B.skim_add (sk (h.base j) le i) (sk (hk.base j) le i)]
    · exact (width i hn W hW ((add_le_add le_sup_left le_rfl).trans hop)).add
        (width' i hn W hW ((add_le_add le_sup_right le_rfl).trans hop))

end Lift

end

namespace Pair

open Hol Filter
open scoped _root_.Matrix
set_option autoImplicit false

variable {C : Context} (B : Bead C) {F : Finset (Place ℚ)}
  {V : Primary} {P : Plan (.of V.obj.ι)} {K : ℕ} {R : V.obj.ι → ℂ}
  {v : V.obj.ι → ℤ}

def kit (F : Finset (Place ℚ)) : Width := (6 : ℝ) • tollWidth F

lemma kit_nn (F : Finset (Place ℚ)) : 0 ≤ kit F :=
  smul_nonneg (by norm_num) (tollWidth_nn _)

abbrev delta (F : Finset (Place ℚ)) (n : ℕ) : Width :=
  (d n : ℝ)⁻¹ • kit F

lemma delta_inf (F : Finset (Place ℚ)) (n : ℕ) : delta F n infinity ≤ 6 := by
  rw [delta,kit, Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul]
  calc
    _ ≤ (1:ℝ) * (6 * 1) := by
      have : 0 ≤ tollWidth F infinity := tollWidth_nn F infinity
      gcongr
      · exact inv_le_one_of_one_le₀ (by exact_mod_cast d_pos n)
      · exact tollWidth_le ..
    _ = _ := by ring

section

variable {n : ℕ} (c : P.Column (t n)) (h : Funded n F c.B)

def term (σ : Bool) (i : c.B.E σ) (j : c.B.J) : B.steadyRing :=
  let e := (h.torch B).pair σ
  e.b.at' j * e.eligible.at' i * e.c

lemma sum_term : ∑ σ, ∑ i, ∑ j, term B c h σ i j = 1 := by
  apply (show Function.Injective B.steadyRing.subtype from Subtype.val_injective)
  simp only [map_sum,map_one]
  exact (h.torch B).pl.sum_b_a_c

lemma admits (σ i j) : (term B c h σ i j).val.Admits (Pole.uniform (delta F n)) := by
  let p := (h.torch B).pl
  have hb := C.R.mask_admits B.axis p.slot p.fit c.B.admB {j}
  have ha := C.R.mask_admits B.axis p.slot p.fit (c.B.admA σ) {i.val}
  have hc := C.R.mask_admits B.axis p.slot p.fit c.B.admC {k | c.B.select k = σ}
  apply ((hb.mul ha).mul hc).mono
  have le := h.le_scale
  apply le_trans (add_le_add (add_le_add le le) le)
  rw [delta, kit, Pole.uniform_smul, Pole.uniform_smul, ← add_smul, ← add_smul, smul_smul,
    show (d n : ℝ)⁻¹ * 6 = 2 / d n + 2 / d n + 2 / d n by ring, gate_eq]

lemma daub_mul {R : Type*} [Ring R] (x) (m a : R) :
    daub x m * .const _ a = daub x (m*a) := by
  ext γ; rw [LocallyConstant.mul_apply,daub_apply,daub_apply,smul_mul_assoc]; rfl

lemma codes {k : ℕ} {G} (he : Emboss V k G)
    {u : V.obj.ι} {φ : Sec ℤ}
    (hc : ∀ γ, φ γ ≡ (G γ *ᵥ v) u [ZMOD 2 ^ k]) :
    V.Codes dyad k v u φ := by
  intro γ
  have mark : V.stamp dyad k γ.gal = (G γ).castInt _ := (he γ).symm
  have congr : (φ γ : ZMod (dyad.val ^ k)) = ((G γ *ᵥ v) u : ZMod (dyad.val ^ k)) := by
    rw [ZMod.intCast_eq_intCast_iff, Nat.cast_pow, show dyad.val = 2 from rfl, Nat.cast_ofNat]
    exact hc γ
  rw [congr, mark, Matrix.mulVec, dotProduct, Int.cast_sum]
  simp only [zsmul_eq_mul, Matrix.castInt_apply, Int.cast_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma flare {G} (he : Emboss V (g n) G) (hc : c.Frames K R F G)
    (hv : ∀ σ i j u, c.lam σ i j u ≡ v u [ZMOD 2]) :
    Flare V (g n) (Pole.uniform (delta F n)) (fun w => ∀ u, w u ≡ v u [ZMOD 2])
      (launch B c h) 1 := by
  rw [← sum_term B c h]
  unfold launch
  simp only [Curtains.long, Finset.sum_mul, Dyad.last, daub_mul]
  refine .sum (fun σ => .sum (fun i => .sum (fun j =>
    .single _ (admits B c h σ i j) _ (hv σ i j) _ (fun v => ?_))))
  exact codes he fun γ => (hc.good σ γ).congr i j v

end

variable {B}
variable {I : Type} {n : I → ℕ} {r : B.Rail 1} {W : Width}

lemma crop_comp (h : ℝ) (m : ℕ) {k l : ℕ} (le : k ≤ l) :
    B.paneCrop h m l ≫ B.paneCrop h l k = B.paneCrop h m k :=
  congrArg Proj.Hom.raw (P3.Pane.crop_comp infinity (C.R.binary_sWire B.axis)
    (Set.inter_subset_right.trans (Set.Ico_subset_Ico_right (by gcongr))))

lemma crop (hp : W infinity = r.height 0)
    {f : B.Blend} (sk : B.Skims (r.height 10 - r.height 0) (B.flow f))
    {k l : ℕ} (le : k ≤ l) :
    (B.expandS W _ _ ≫ r.slip 0 10 l f) ≫ B.paneCrop _ _ k =
      B.expandS W _ _ ≫ r.slip 0 10 k f := by
  rw [Category.assoc, Rail.slip, B.skim_crop sk le, ← Category.assoc, B.expandS_crop hp le]

lemma cheap (hp : W infinity = r.height 0)
    {k : ℕ → ℕ} (hk : Moderate pc (fun i => k i)) (n : I → ℕ) :
    (C.R.lie dyad).Cheap n (fun i => am (B.expandS W (r.height 0) (k (n i)))) :=
  ((B.nice_expandS hp ((hk.comp n).scaled _)).am dyad).cheap n (.refl _)

lemma realize (hp : W infinity = r.height 0)
    {X : I → V.obj.ι → B.Blend} {Y : I → letter.obj.ι → B.Blend}
    (hx : ∀ i, Flare V (g (n i)) (Pole.uniform (delta F (n i)))
      (fun w => ∀ u, w u ≡ v u [ZMOD 2]) (X i) 1)
    (hy : Lift r n 10 Y)
    (xc : ∀ u, (C.R.lie dyad).Cheap n (fun i => am (r.slip 0 10 (g (n i)) (X i u))))
    (yc : ∀ j, (C.R.lie dyad).Cheap n (fun i =>
      (scale (n i))⁻¹ • am (r.slip 0 10 (t (n i)) (Y i j))))
    (disc : ∀ j, (C.R.lie dyad).Ultra n (fun i =>
      (∑ u, (period.symm (R u) j) • am (r.slip 0 10 (d (n i)) (X i u))) -
        (scale (n i))⁻¹ • am (r.slip 0 10 (d (n i)) (Y i j)))) :
    Nonempty (Packet B V R v W (r.height 10) n) := by
  have skX (i) : ∀ u, B.Skims (r.height 10 - r.height 0) (B.flow (X i u)) := by
    have hq : (W + delta F (n i)) infinity ≤ r.height 10 := by
      rw [Finsupp.add_apply, hp, Rail.height, Rail.height]
      rw [Nat.cast_zero,Nat.cast_ofNat]
      linarith [delta_inf F (n i)]
    exact ((hx i).written hp hq (affordable le_rfl)).2.1
  have le : 0 + 10 ≤ 10 := by decide
  obtain ⟨U,y,hU,tame,read,width⟩ := hy.realize le
  let y' i j := B.expandS W _ _ ≫ y i j
  have cy (i j) : y' i j ≫ B.paneCrop _ _ (t (n i)) =
      B.expandS W _ _ ≫ r.slip 0 10 _ (Y i j) := by
    rw [← read, ← Category.assoc]
  refine ⟨⟨fun i u => B.expandS W _ _ ≫ r.slip 0 10 _ (X i u), y',
    kit F, kit_nn F, U, hU, ?_, ?_, fun u => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩⟩
  · refine Eventually.of_forall fun i Q le hq pay => ?_
    have w := ((hx i).written hp hq (affordable pay)).2.2
    rw [OneMemClass.coe_one, Flare.ride_one le] at w
    exact w
  · filter_upwards [tendsto_comap (f := n) (eventually_ge_atTop 2)] with i hi W hW h
    exact (width i hi W hW h).pre _
  · simp only [am_comp]
    exact (xc u).mul (cheap hp moderate_g n)
  · simp only [y',am_comp]
    exact (tame j).tmul ((B.nice_expandS hp ((Lift.dt n).scaled _)).am dyad)
  · simp only [cy, am_comp, ← Matrix.smul_mul]
    exact (yc j).mul (cheap hp moderate_t n)
  · refine ((disc j).mul_heavy (cheap hp moderate_d n).heavy).eqn fun i => ?_
    simp only [crop hp (skX i _) (d_le_g (n i))]
    rw [← crop_comp _ _ (d_le_t (n i)), ← Category.assoc, cy,
        crop hp (Lift.sk (hy.base j) le i) (d_le_t _)]
    simp only [Matrix.sub_mul, Matrix.sum_mul, Matrix.smul_mul, am_comp]

end Pair

open Filter Hol

variable {C : Context}

public theorem supply (B : Bead C) (V : Primary) (R : V.obj.ι → ℂ)
    (v : V.obj.ι → ℤ) (ht : Tune V R v)
    (r : B.Rail 1) (P : Width) (hp : P infinity = r.height 0) :
    ∃ k : ℕ, Nonempty (Packet B V R v P (r.height 10)
      (Subtype.val : {n : ℕ // k ≤ n} → ℕ)) := by
  obtain ⟨_, _, F, ht⟩ := ht
  obtain ⟨n₀,hd⟩ := drape r
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((eventually_ge_atTop n₀).and ht)
  let I := {n : ℕ // k ≤ n}
  let n : I → ℕ := Subtype.val
  choose G he c hc hv using fun i : I => (hk (n i) i.property).2
  obtain ⟨Y,hy,xc,yc,disc⟩ := hd n (fun i => (hk (n i) i.property).1) c hc
  exact ⟨k,Pair.realize hp (fun i => Pair.flare B _ _ (he i) (hc i) (hv i)) hy xc yc disc⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY
