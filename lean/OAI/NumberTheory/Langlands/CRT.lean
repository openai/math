module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FirstTape
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.UltraBasic
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Disjoint radices on first tapes

Radices along disjoint primes, with total shift the width, are jointly
invertible. We can check at convenient modulus choices, namely an
internal CRT decomposition. See P1, `fixed:digits`.
-/

namespace OAI.NumberTheory.Langlands.ALab.Plan.Wire
open scoped Ac

variable {K : LabelKit} {P : Plan K} {A B C : ALab K}
  (a : P.Wire A) (b : P.Wire B) (c : P.Wire C)

public theorem iso_dual_of_bijective_add (f : Approx P.N A B)
    (hf : Function.Bijective f) (h : ∀ x y, f (x+y) = f x + f y) :
    (a.dual b f).IsIso := by
  let e : A ≃+ B := { Equiv.ofBijective f hf with map_add' := h }
  have he : A.lab.IsMap B.lab e.toEquiv := f.isMap
  let g : Approx P.N B A := .exact P.N ⟨e.symm, he.symm⟩
  refine ⟨b.dual a g, ?_, ?_⟩
  · rw [← dual_comp, ← b.dual_id]
    exact congrArg _ (Approx.ext e.apply_symm_apply)
  · rw [← dual_comp, ← a.dual_id]
    exact congrArg _ (Approx.ext e.symm_apply_apply)

public theorem iso_dual_pair_of_bijective_add (f : Approx P.N A C) (g : Approx P.N B C)
    (hf : Function.Bijective (fun x : A × B => f x.1 + g x.2))
    (h : ∀ x y, f (x+y) = f x + f y)
    (k : ∀ x y, g (x+y) = g x + g y) :
    (bip.lift (a.dual c f) (b.dual c g)).IsIso := by
  have hp : ((a.prod b).dual c (f.comp (.exact P.N (.fst A B)) +
      g.comp (.exact P.N (.snd A B)))).IsIso := by
    refine iso_dual_of_bijective_add _ _ _ hf (fun x y => ?_)
    change f (x.1 + y.1) + g (x.2 + y.2) = (f x.1 + g x.2) + (f y.1 + g y.2)
    rw [h, k, add_add_add_comm]
  have h1 := dual_comp (a.prod b) a c f (.exact P.N (.fst A B))
  have h2 := dual_comp (a.prod b) b c g (.exact P.N (.snd A B))
  rw [map_add, h1, h2] at hp
  change (a.dual c f ≫ₐ (a.prod b).exact a (.fst A B) +
      b.dual c g ≫ₐ (a.prod b).exact b (.snd A B)).IsIso at hp
  rw [exact_fst, exact_snd] at hp
  exact hp

end OAI.NumberTheory.Langlands.ALab.Plan.Wire

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open OrdFrame Mixed NumberField
open scoped Ac

variable {o : OrdFrame} {K : Type} [Field K] [NumberField K] {m : o.Axes}
  {A B C : o.Width} {n : ℕ}

local notation "scale[" W "]" => scaleOp (fun t => Width.L W t)

private theorem scale_print (h : (C.L n : ℕ) = (A.L n : ℕ) * (B.L n : ℕ))
    (x : sheet K m n) :
    operate B C scale[A] n (printSheet B n x) =
      (A.L n : ℕ) • printSheet C n x := by
  rw [operate, scaleOp_apply, ← map_nsmul]
  funext j
  apply OKMod.mk_eq_mk.mpr
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, nsmul_eq_mul, h, Nat.cast_mul]
  refine mul_dvd_mul_left _ (OKMod.mk_eq_mk.mp ?_)
  exact congrFun (print_write _ (printSheet B n x)) j

private theorem scale_add (h : (C.L n : ℕ) = (A.L n : ℕ) * (B.L n : ℕ))
    (x y : vec K m B n) :
    operate B C scale[A] n (x + y) =
    operate B C scale[A] n x + operate B C scale[A] n y := by
  rw [← print_write _ x, ← print_write _ y,
    ← map_add (printSheet B n), scale_print h, scale_print h, scale_print h,
    map_add, smul_add]

private theorem scale_pair (h : (C.L n : ℕ) = (A.L n : ℕ) * (B.L n : ℕ))
    (hcop : Nat.Coprime (A.L n) (B.L n)) :
    Function.Bijective (fun x : vec K m B n × vec K m A n =>
      operate B C scale[A] n x.1 + operate A C scale[B] n x.2) := by
  have h' : (C.L n : ℕ) = (B.L n : ℕ) * (A.L n : ℕ) := h.trans (mul_comm ..)
  rw [Nat.bijective_iff_surjective_and_card]
  constructor
  · intro y
    refine ⟨(printSheet B n (Nat.gcdA (A.L n) (B.L n) • writeSheet n y),
      printSheet A n (Nat.gcdB (A.L n) (B.L n) • writeSheet n y)), ?_⟩
    dsimp only
    rw [scale_print h, scale_print h', map_zsmul, map_zsmul, print_write,
      ← natCast_zsmul, ← natCast_zsmul, ← mul_smul, ← mul_smul, ← add_smul,
      ← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one, Nat.cast_one, one_smul]
  · rw [Nat.card_prod, vec_card, vec_card, vec_card, h', mul_pow]

private theorem step_scale_add (h : ∀ n, (C.L n : ℕ) = (A.L n : ℕ) * (B.L n : ℕ))
    (x y : vecLab K m B) :
    step B C scale[A] (x+y) = step B C scale[A] x + step B C scale[A] y := by
  obtain ⟨x, rfl⟩ := o.U.cls_surjective x
  obtain ⟨y, rfl⟩ := o.U.cls_surjective y
  exact o.U.cls_eq.mpr (Filter.Eventually.of_forall fun n => scale_add (h n) (x n) (y n))

variable (K m)

private theorem arrow_scale_pair (h : ∀ n, (C.L n : ℕ) = (A.L n : ℕ) * (B.L n : ℕ))
    (hcop : ∀ n, Nat.Coprime (A.L n) (B.L n)) :
    (bip.lift (arrow (K := K) (m := m) B C scale[A]) (arrow A C scale[B])).IsIso := by
  rw [arrow_dual, arrow_dual]
  refine ALab.Plan.Wire.iso_dual_pair_of_bijective_add _ _ _ _ _ ?_
    (step_scale_add h) (step_scale_add (fun n => (h n).trans (mul_comm ..)))
  have hp : ((vecLab K m B).lab.prod (vecLab K m A).lab).Reps (vecLab K m C).lab
      (fun x => step B C scale[A] x.1 + step A C scale[B] x.2)
      (fun n x => operate B C scale[A] n x.1 + operate A C scale[B] n x.2) :=
    fun _ => rfl
  exact hp.bijective_iff.mpr (Filter.Eventually.of_forall fun n => scale_pair (h n) (hcop n))

private theorem change_join {D : Ac} {X X' Y Y' Z Z' : D}
    (e : IsoA X X') (u : IsoA Y Y') (v : IsoA Z Z')
    {f : Mor X Y} {g : Mor X Z} {f' : Mor X' Y'} {g' : Mor X' Z'}
    (hf : f ≫ₐ u.hom = e.hom ≫ₐ f') (hg : g ≫ₐ v.hom = e.hom ≫ₐ g')
    (h : (bip.lift f' g').IsIso) :
    (bip.lift f g).IsIso := by
  have he : bip.lift f g ≫ₐ bip.map u.hom v.hom = e.hom ≫ₐ bip.lift f' g' := by
    simp [bip.map, bip.seq_lift, hf, hg]
  exact Mor.IsIso.of_seq_left (he.symm ▸ e.hom_isIso.seq h) (bip.iso u v).hom_isIso

/-- Joint radices for disjoint shifts with total shift the width. -/
public theorem rad_pair {U V W : o.Width} {i j : Ix}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hd : Disjoint i.support j.support)
    (hu : U.w = i.degree + j.degree)
    (hv : V.w = j.degree) (hw : W.w = i.degree) :
    (bip.lift (rad K m U V i) (rad K m U W j)).IsIso := by
  let A := widthOf o i hi
  let B := widthOf o j hj
  let C := A.mul B
  have hc : U.w = C.w := hu
  have hb : V.w = B.w := hv
  have ha : W.w = A.w := hw
  refine change_join _ _ _ (rad_swap K m hc hb hi (by rw [hu,hv,add_comm]))
    (rad_swap K m hc ha hj (by rw [hu,hw])) ?_
  exact arrow_scale_pair K m (A := A) (B := B) (C := C)
    (fun _ => rfl) (factor_coprime hd)

public theorem rad_split {U V : o.Width} {i : Ix}
    (h : Hop U.w V.w i) :
    ∃ g, g ≫ₐ rad K m U V i = aid _ := by
  obtain ⟨p, hp⟩ := i.support.exists_notMem
  let j : Ix := Finsupp.single p V.w
  have hj : 0 ≤ j := Finsupp.single_nonneg.mpr V.nonneg
  have hd : Disjoint i.support j.support :=
    Disjoint.mono_right Finsupp.support_single_subset
      (Finset.disjoint_singleton_right.mpr hp)
  have hv : V.w = j.degree := (Finsupp.degree_single _ _).symm
  have hu : U.w = i.degree + j.degree := by rw [←hv, ← h.sub_degree]; ring
  have hpair := rad_pair K m h.nn hj hd hu hv (W := widthOf o i h.nn) rfl
  refine ⟨bip.inl ≫ₐ hpair.iso.inv, ?_⟩
  have e : rad K m U V i = hpair.iso.hom ≫ₐ bip.fst :=
    (bip.lift_fst _ _).symm
  conv_lhs => rhs; rw [e]
  rw [Mor.seq_assoc, IsoA.inv_hom_seq, bip.inl_fst]

public theorem tape_zero {U : o.Width} (h : U.w = 0 ∨ m.ρ = 0) :
    IsZeroA (tape K m U) := by
  have h0 : o.labScale.rate (vecLab K m U).lab = 0 := by
    rw [vec_rate]
    rcases h with h|h <;> simp [h]
  unfold IsZeroA
  rw [← (wire K m U).dual_id, ← map_zero ((wire K m U).dual (wire K m U))]
  exact ((wire K m U).dual_eq _).mpr
    ⟨vecLab K m U, h0, .id _, .id _, fun x => sub_zero x⟩

private lemma pair_iso_left {D : Ac} {X Y Z : D} {f : Mor X Y} {g : Mor X Z}
    (h : (bip.lift f g).IsIso) (hz : IsZeroA Z) : f.IsIso := by
  rw [← bip.lift_fst f g]
  exact h.seq ⟨bip.inl, by
    rw [← bip.total]; simp [hz.eq_to bip.snd], bip.inl_fst _ _⟩

public theorem scalar_isIso {r : ℕ} (hr : 0 < r) (U : o.Width) :
    (arrow (K := K) (m := m) U U (scaleOp (fun _ => r))).IsIso := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (r+1)
  have hcop : r.Coprime p :=
    (hprime.coprime_iff_not_dvd.mpr (fun hd => (Nat.not_lt_of_ge (Nat.le_of_dvd hr hd)) hp)).symm
  let A : o.Width := ⟨fun _ => ⟨r,hr⟩, 0, tendsto_const_nhds.div_atTop o.tends⟩
  let B := o.ppow ⟨p,hprime⟩ U.w
  let C := A.mul B
  have hb : U.w = B.w := (ppow_w _ U.nonneg).symm
  have hc : C.w = U.w := (zero_add _).trans hb.symm
  have h1 : (arrow (K := K) (m := m) B C scale[A]).IsIso :=
    pair_iso_left (arrow_scale_pair K m (fun _ => rfl) (fun _ => hcop.pow_right _))
      (tape_zero K m (.inl rfl))
  have h2 : (arrow (K := K) (m := m) U C scale[A]).IsIso := by
    have e := h1.seq (swap K m B U hb.symm).hom_isIso
    change (_ ≫ₐ arrow _ _ _).IsIso at e
    rw [arrow_comp _ _ _ _ _ (Fits.id hb.le)] at e
    exact e
  have e := (swap K m U C hc.symm).hom_isIso.seq h2
  change (arrow _ _ _ ≫ₐ _).IsIso at e
  rw [arrow_comp _ _ _ _ _ (scale_fits A ((add_zero _).le.trans hc.ge))] at e
  exact e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
