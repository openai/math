module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Product
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.BigOperators.Fin

/-!
# Prime cyclic normal form for objects in the counting category, and
a range-covering lemma for arrows.

For full rank inversion we only need the case with injective
representatives. We replace probabilistic translate covering by
Ruzsa covering (translates of differences). We formulate this
relatively to a second range; this will also let us see directly
that a full-rank column in the image spans it on every test set.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open CategoryTheory Limits Filter Topology _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
open scoped ENNReal

namespace CountCat.Proof

open Reduced

variable {σ : Scale} {X Y Z : CountCat σ}

def mass (u : X ⟶ Y) : ℝ≥0∞ := charge (app X.index u X.universal)

lemma charge_app_le_mass (u : X ⟶ Y) {I : Index} (x : X.Test I) :
    charge (app I u x) ≤ mass u := by
  obtain ⟨x,rfl⟩ := mk_surj x
  change charge (app I u (reindex x X.universal)) ≤ _
  rw [← naturality]
  exact charge_reindex_le ..

lemma mass_le_target (u : X ⟶ Y) : mass u ≤ Y.weight :=
  charge_le_weight _

lemma mass_pre_le (u : X ⟶ Y) (v : Y ⟶ Z) : mass (u ≫ v) ≤ mass v :=
  charge_app_le_mass v (app X.index u X.universal)

lemma mass_post_le (u : X ⟶ Y) (v : Y ⟶ Z) : mass (u ≫ v) ≤ mass u :=
  charge_app_le v (app X.index u X.universal)

lemma mass_id (X : CountCat σ) : mass (𝟙 X) = X.weight := charge_universal X

lemma mass_zero : mass (0 : X ⟶ Y) = 0 := charge_zero

lemma mass_rep {u : X ⟶ Y} {f} (hf : Rep u f) : mass u = cost σ f :=
  congrArg charge hf

section Cover

open scoped Pointwise

private theorem pack {G : Type} [AddCommGroup G] [Finite G] (A B : Set G)
    (h : B.Nonempty) :
    ∃ P : Set G, P.ncard * B.ncard ≤ (A+B).ncard ∧ A ⊆ P + (B-B) := by
  have hb : (0:ℝ) < B.ncard := by exact_mod_cast (Set.ncard_pos B.toFinite).mpr h
  obtain ⟨P,-,hP,hcov,-⟩ := Set.ruzsa_covering_add
    (K := (A+B).ncard / (B.ncard:ℝ)) A.toFinite B.toFinite h
    (by rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,div_mul_cancel₀ _ hb.ne'])
  rw [Nat.card_coe_set_eq, le_div_iff₀ hb] at hP
  exact ⟨P,by exact_mod_cast hP,hcov⟩

private theorem app_cover (u : X ⟶ Y) (v : Z ⟶ Y)
    (h : ∀ (I : Index) x z, charge (app I u x + app I v z) ≤ mass v)
    (I : Index) (x : X.Test I) : ∃ z, app I v z = app I u x := by
  obtain ⟨f,hf⟩ := exists_rep u
  obtain ⟨g,hg⟩ := exists_rep v
  let A (n) := Set.range (f n)
  let B (n) := Set.range (g n)
  choose P hP hc using fun n => pack (A n) (B n) (Set.range_nonempty _)
  have hc' n (a : X n) : ∃ z w, f n a - (g n z - g n w) ∈ P n := by
    obtain ⟨p,hp,y,hy,e⟩ := Set.mem_add.mp (hc n (show f n a ∈ A n from ⟨a,rfl⟩))
    obtain ⟨-,⟨z,rfl⟩,-,⟨w,rfl⟩,rfl⟩ := Set.mem_sub.mp hy
    exact ⟨z,w,by rw [←e,add_sub_cancel_right]; exact hp⟩
  have hr : rate σ (fun n => (P n).ncard) ≤ 0 := by
    have hb : mass v = rate σ (fun n => (B n).ncard) := mass_rep hg
    apply (ENNReal.add_le_add_iff_right (show mass v ≠ ∞ from charge_ne_top _)).mp
    rw [zero_add]
    conv_lhs => rw [hb]
    rw [← rate_mul]
    · apply (rate_mono (Eventually.of_forall hP)).trans
      let J := (X.prod Z).index
      have hh := h J (X.test J (fun _ => Prod.fst)) (Z.test J (fun _ => Prod.snd))
      rw [hf.app_test, hg.app_test, ← map_add] at hh
      refine le_trans (rate_mono (Eventually.of_forall fun n => ?_)) hh
      refine Set.ncard_le_ncard ?_
      intro b hb
      obtain ⟨-,⟨a,rfl⟩,-,⟨z,rfl⟩,rfl⟩ := Set.mem_add.mp hb
      exact ⟨(a,z), rfl⟩
    · exact Eventually.of_forall fun n => by
        obtain ⟨_,_,he⟩ := hc' n 0
        exact (Set.ncard_pos (P n).toFinite).mpr ⟨_,he⟩
    · exact Eventually.of_forall fun n =>
        (Set.ncard_pos (B n).toFinite).mpr (Set.range_nonempty _)
  obtain ⟨x,rfl⟩ := mk_surj x
  choose z w hw using fun n i => hc' n (x n i)
  use Z.test I z - Z.test I w
  symm
  rw [map_sub,hg.app_test,hg.app_test,hf.app_test,← map_sub,mk_eq_mk]
  refine le_antisymm ((rate_mono (Eventually.of_forall fun n => ?_)).trans hr) zero_le
  exact Set.ncard_le_ncard (Set.range_subset_iff.mpr (hw n))

end Cover

theorem span_column (u : X ⟶ Y) (t : Z ⟶ X) (h : mass u ≤ mass (t ≫ u))
    (I : Index) (x : X.Test I) :
    ∃ z, app I (t ≫ u) z = app I u x :=
  app_cover u (t ≫ u) (fun _ _ _ => by
    rw [app_comp, ← map_add]
    exact (charge_app_le_mass ..).trans h) I x

section

variable {u : X ⟶ Y} {f} (hf : Rep u f) (hi : ∀ n, Function.Injective (f n))

include hf hi

theorem charge_eq_of_inj {I : Index} (x : X.Test I) :
    charge (app I u x) = charge x := by
  obtain ⟨x,rfl⟩ := mk_surj x
  rw [hf.app_test]
  apply rate_congr
  exact Eventually.of_forall fun n => by
    dsimp only
    rw [Set.range_comp',Set.ncard_image_of_injective _ (hi n)]

theorem mass_of_inj : mass u = X.weight := by
  rw [mass,charge_eq_of_inj hf hi,charge_universal]

theorem iso_of_inj (h : Y.weight ≤ X.weight) : IsIso u := by
  have inj I : Function.Injective (app I u) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    rw [← charge_eq_zero,← charge_eq_of_inj hf hi a,ha,charge_zero]
  have surj I : Function.Surjective (app I u) :=
    app_cover (𝟙 Y) u (fun _ _ _ =>
      (charge_le_weight _).trans (h.trans_eq (mass_of_inj hf hi).symm)) I
  let R (I) (y : Y.Test I) (x : X.Test I) := app I u x = y
  have hR : GoodRule R := {
    total := surj
    unique := fun h k => inj _ (h.trans k.symm)
    add := by intros; unfold R at *; rw [map_add]; congr 1
    nat := fun p h => (naturality u p _).symm.trans (congrArg _ h)
  }
  refine ⟨byRule R, hom_ext (fun _ _ => hR.spec rfl), hom_ext fun I y => ?_⟩
  obtain ⟨x,rfl⟩ := surj I y
  exact congrArg (app I u) (hR.spec rfl)

end

/-- Sequence of cyclic orders. -/
structure Orders (σ : Scale) where
  val : ℕ → ℕ
  pos (n : ℕ) : 0 < val n
  bounded : rate σ val ≠ ∞

instance : CoeFun (Orders σ) (fun _ => ℕ → ℕ) := ⟨Orders.val⟩
instance (p : Orders σ) (n) : NeZero (p n) := ⟨(p.pos n).ne'⟩

lemma card_zmod (p : ℕ) [NeZero p] : Nat.card (ZMod p) = p := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

@[instance_reducible]
def Orders.obj (p : Orders σ) : CountCat σ where
  val n := ZMod (p n)
  thin := by
    let I : Index := ⟨fun _ => Unit⟩
    refine ⟨I,fun n _ => p n, ?_, fun _ _ => (p.pos _).ne',fun n =>
      ⟨(AddEquiv.piUnique (fun _ : Unit => ZMod (p n))).symm⟩⟩
    simp only [Index.card,I,Fintype.card_unit,Nat.cast_one]
    exact tendsto_const_nhds.div_atTop σ.s_top
  bounded := by simpa only [card_zmod] using p.bounded

lemma Orders.weight_obj (p : Orders σ) : p.obj.weight = rate σ p := by
  simp only [weight,obj,card_zmod]

section Mixed

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def defect (f : G → H) (xy : G × G) : H :=
  f (xy.1 + xy.2) - (f xy.1 + f xy.2)

lemma carry {n : ℕ} [NeZero n] (a b : ZMod n) :
    ∃ e : Fin 2, (a+b).val + e.val * n = a.val + b.val := by
  rcases lt_or_ge (a.val + b.val) n with h|h
  · exact ⟨0, by simp [ZMod.val_add_of_lt h]⟩
  · exact ⟨1, by simp [ZMod.val_add_of_le h, Nat.sub_add_cancel h]⟩

private theorem mixed_fin {m : ℕ} {d : Fin m → ℕ} [∀ i, NeZero (d i)]
    (e : G ≃+ (∀ i, ZMod (d i))) (p : ℕ) (hp : Nat.card G ≤ p) :
    ∃ f : G → ZMod p, Function.Injective f ∧
      (Set.range (defect f)).ncard ≤ 2 ^ m := by
  have hcard : Nat.card G = ∏ i, d i := by
    rw [Nat.card_congr e.toEquiv,Nat.card_pi]; simp
  let digits x i : Fin (d i) := ⟨(e x i).val,ZMod.val_lt _⟩
  let code x := finPiFinEquiv (digits x)
  let w (i : Fin m) := ∏ j, d (Fin.castLE i.is_lt.le j)
  have hcode x : (code x).val = ∑ i, (e x i).val * w i := finPiFinEquiv_apply _
  have hlt x : (code x).val < p :=
    (code x).isLt.trans_le (hcard ▸ hp)
  refine ⟨fun x => ((code x).val : ZMod p), ?_, ?_⟩
  · intro x y h
    have hh := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (hlt _),ZMod.val_natCast_of_lt (hlt _)] at hh
    have hd : digits x = digits y := finPiFinEquiv.injective (Fin.ext hh)
    exact e.injective (funext fun i =>
      ZMod.val_injective _ (congrArg Fin.val (congrFun hd i)))
  let D (c : Fin m → Fin 2) := ∑ i, (c i).val * d i * w i
  let E c : ZMod p := -(D c : ZMod p)
  refine (Set.ncard_le_ncard (t := Set.range E) ?_ (Set.finite_range _)).trans ?_
  · rintro _ ⟨⟨x,y⟩,rfl⟩
    choose c hc using fun i => carry (e x i) (e y i)
    have heq : (code (x+y)).val + D c = (code x).val + (code y).val := by
      unfold D
      rw [hcode,hcode,hcode,map_add,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply,← add_mul,hc,add_mul]
    use c
    dsimp only [E,defect]
    rw [← Nat.cast_add,← heq,Nat.cast_add]
    abel
  · simpa [Nat.card_eq_fintype_card] using
      (Set.ncard_image_le (f := E) (Set.finite_univ))

private theorem mixed {ι : Type} [Fintype ι] {d : ι → ℕ} [∀ i, NeZero (d i)]
    (e : G ≃+ (∀ i, ZMod (d i))) (p : ℕ) (hp : Nat.card G ≤ p) :
    ∃ f : G → ZMod p, Function.Injective f ∧
      (Set.range (defect f)).ncard ≤ 2 ^ Fintype.card ι := by
  let r := (Fintype.equivFin ι).symm
  let e' : (∀ i, ZMod (d i)) ≃+ (∀ j, ZMod (d (r j))) := {
    toEquiv := (r.piCongrLeft (fun i => ZMod (d i))).symm
    map_add' := fun _ _ => rfl
  }
  exact mixed_fin (e.trans e') p hp

end Mixed

/-- Normalize to single prime cyclic orders (above any fixed threshold). -/
theorem exists_prime (X : CountCat σ) (r : ℕ) :
    ∃ p : Orders σ, (∀ n, (p n).Prime) ∧ (∀ n, r < p n) ∧ Nonempty (X ≅ p.obj) := by
  let c n := Nat.card (X n)
  have cpos n : 0 < c n := Nat.card_pos
  choose m hm hlt hle using fun n =>
    Nat.bertrand (max (c n) r) ((cpos n).trans_le (le_max_left ..)).ne'
  have hw : rate σ m ≤ X.weight := by
    apply (rate_mono (Eventually.of_forall hle)).trans
    apply (rate_mul_le σ (fun _ => 2) _).trans
    rw [rate_const,zero_add,rate_max σ c (fun _ => r),rate_const]
    exact max_le le_rfl zero_le
  let p : Orders σ := ⟨m,fun n => (hm n).pos, ne_top_of_le_ne_top X.bounded hw⟩
  refine ⟨p,hm,fun n => lt_of_le_of_lt (le_max_right ..) (hlt n),?_⟩
  obtain ⟨I,d,hI,hd,he⟩ := X.thin
  have : ∀ n i, NeZero (d n i) := fun n i => ⟨hd n i⟩
  choose f hi hf using fun n =>
    mixed (he n).some (p n) ((le_max_left ..).trans (hlt n).le)
  have hc : rate σ (fun n => 2 ^ I.card n) = 0 := by
    rw [rate_of_tendsto (t:=0), ENNReal.ofReal_zero]
    have h := hI.mul_const (Real.log 2)
    rw [zero_mul] at h
    exact h.congr fun n => by rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,div_mul_eq_mul_div]
  have ha : AlmostAdd σ f :=
    le_antisymm ((rate_mono (Eventually.of_forall hf)).trans hc.le) zero_le
  obtain ⟨u,hu⟩ := (almostAdd_iff (X:=X) (Y:=p.obj)).mp ha
  have : IsIso u := iso_of_inj hu hi (by rw [p.weight_obj]; exact hw)
  exact ⟨asIso u⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Proof
