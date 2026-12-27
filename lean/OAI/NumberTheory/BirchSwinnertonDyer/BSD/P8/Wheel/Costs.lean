module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Contact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.LocalDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.GridMap

/-!
# Existence of frames for evaluating the cyclic symbol. The split case.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8

open Common _root_.CategoryTheory CategoryTheory

namespace Wheel

open GS.NatHom
local notation "Ω" => AlgebraicClosure ℚ

variable {E : AV ℚ} {n m : ℕ} [NeZero n] [NeZero m] (W : Wheel E n)

/-! ### Frames -/

section

open scoped Classical

private lemma action_section {G X Y : Type} [Group G] [MulAction G X] [MulAction G Y]
    (f : Y → X) (hf : ∀ g : G, ∀ y, f (g • y) = g • f y)
    (h : ∀ x, ∃ y, f y = x ∧ ∀ g : G, g • x = x → g • y = y) :
    ∃ s : X → Y, (∀ x, f (s x) = x) ∧ ∀ g : G, ∀ x, g • s x = s (g • x) := by
  choose y hy hs using h
  let O (x : X) := Quotient.mk (MulAction.orbitRel G X) x
  have : ∀ x, ∃ g : G, g • (O x).out = x := fun x => Quotient.exact (Quotient.out_eq (O x)).symm
  choose a ha using this
  refine ⟨fun x => a x • y (O x).out, fun x => by rw [hf, hy, ha], fun g x => ?_⟩
  have e : O (g • x) = O x := Quotient.sound ⟨g,rfl⟩
  dsimp only
  rw [e, ← mul_smul, ← inv_smul_eq_iff, ← mul_smul]
  apply hs
  rw [mul_smul, mul_smul, ha, inv_smul_eq_iff, ← e, ha]

variable {K : Type} [Field K] {G D : GS K} (P : Biext G D)
local notation "K'" => AlgebraicClosure K

private lemma fixed_section (H : Subgroup (GalAbs K)) (x : G.pts K')
    (h : ∀ σ ∈ H, σ • x = x) :
    ∃ y, G.extend (IntermediateField.fixedField H) K' y = x := by
  refine G.space.exists_extend_eq_of_fixed x fun z hz => ?_
  refine ⟨⟨z, (IntermediateField.mem_fixedField_iff ..).mpr fun σ hσ => ?_⟩, rfl⟩
  exact hz (.ofRingEquiv (f := σ.toRingEquiv)
    (fun a => (IntermediateField.mem_fixedField_iff ..).mp a.property σ hσ)) (h σ hσ)

private lemma map_congr {S T : Type} [CommRing S] [CommRing T]
    {f : K →+* S} {g : K →+* T} {i j : S →+* T}
    {hi : i.comp f = g} {hj : j.comp f = g} (e : i = j) :
    P.map i hi = P.map j hj := by cases e; rfl

/-- Frame at each geometric point, chosen Galois equivariantly. -/
lemma frame_section :
    ∃ s : G.pts K' × D.pts K' → P.geom.E,
      (∀ x, (P.geom.fst (s x), P.geom.snd (s x)) = x) ∧
      ∀ σ x, P.act σ (s x) = s (σ • x) := by
  let : MulAction (GalAbs K) P.geom.E := {
    smul := P.act
    one_smul := P.map_id
    mul_smul := fun σ τ x => (P.map_map _ τ.toAlgHom.comp_algebraMap _ σ.toAlgHom.comp_algebraMap x).symm }
  refine action_section (G := GalAbs K) (fun x => (P.geom.fst x, P.geom.snd x))
    (fun σ x => Prod.ext (P.fst_map _ σ.toAlgHom.comp_algebraMap x)
      (P.snd_map _ σ.toAlgHom.comp_algebraMap x)) fun x => ?_
  let H := MulAction.stabilizer (GalAbs K) x
  let M := IntermediateField.fixedField H
  obtain ⟨a,ha⟩ := fixed_section H x.1 (fun _ hσ => congrArg Prod.fst hσ)
  obtain ⟨b,hb⟩ := fixed_section H x.2 (fun _ hσ => congrArg Prod.snd hσ)
  obtain ⟨p,rfl,rfl⟩ := P.exists_pair a b
  let i := IsScalarTower.toAlgHom K M K'
  refine ⟨P.map _ i.comp_algebraMap p,
    Prod.ext ((P.fst_map ..).trans ha) ((P.snd_map ..).trans hb), fun σ hσ => ?_⟩
  apply (P.map_map ..).trans
  exact congrFun (map_congr P (RingHom.ext (fun t =>
    (IntermediateField.mem_fixedField_iff ..).mp t.property σ hσ))) p

end

variable (P : Biext E.toGS E.toGS)

lemma tuple_frames {K : Type} [Field K] [Algebra ℚ K] (j : Ω →ₐ[ℚ] AlgebraicClosure K)
    (x : W.X.pts K) (z : E.pts ℚ) :
    ∃ s : ZMod n → (P.over K).geom.E,
      (∀ i, (P.over K).geom.fst (s i) = W.tuple j i x) ∧
      (∀ i, (P.over K).geom.snd (s i) = E.extend ℚ (AlgebraicClosure K) z) ∧
      ∀ σ i, (P.over K).act σ (s i) = s (i + W.χj j σ) := by
  obtain ⟨s,hs,hg⟩ := frame_section (P.over K)
  refine ⟨fun i => s (W.tuple j i x, E.extend ℚ (AlgebraicClosure K) z),
    fun _ => congrArg Prod.fst (hs _), fun _ => congrArg Prod.snd (hs _), fun σ i => ?_⟩
  exact (hg σ _).trans (congrArg s (Prod.ext (W.tuple_res j σ i x).symm
    (E.smul_extend (σ.restrictScalars ℚ) z)))

namespace Window

variable {W P} {y z : E.pts ℚ} {h : (P.obj (algebraMap ℚ ℚ)).E}
    (F : W.Window P y z h)

/-- Vanishing charge at a split place, e.g. at infinity for even character. -/
lemma cost_split' (hy : W.absolute.IsLocal y) (hz : W.absolute.IsLocal z)
    (v : Place ℚ) (j : Ω →ₐ[ℚ] AlgebraicClosure v.Completion) (h : ∀ σ, W.χj j σ = 0) :
    F.cost v = 0 := by
  obtain ⟨x,hx⟩ := hy v
  obtain ⟨s,hf,hs,hg⟩ := W.tuple_frames P j x z
  obtain ⟨a,_,e⟩ := F.cost_tuple v hy hz j x hx s hf hs hg
  rw [e, Br.Char.symbol_trivial, map_zero]
  intro σ
  change QModZ.ofZMod n (W.χj j σ) = 0
  rw [h,map_zero]

end Window

/-! ### Symbol API -/

def symbol (v : Place ℚ) (a : v.Completionˣ) : QModZ :=
  Br.bhn.inv v.Completion ((W.weight.restrict v.prolong).symbol a)

section
variable (v : Place ℚ)

lemma symbol_mul (a b : v.Completionˣ) :
    W.symbol v (a * b) = W.symbol v a + W.symbol v b := by
  rw [symbol,Br.Char.symbol_mul,map_add]; rfl

lemma symbol_div (a b : v.Completionˣ) :
    W.symbol v (a / b) = W.symbol v a - W.symbol v b := by
  rw [symbol,Br.Char.symbol_div,map_sub]; rfl

lemma symbol_pow (a : v.Completionˣ) (k : ℕ) :
    W.symbol v (a ^ k) = k • W.symbol v a := by
  rw [symbol,Br.Char.symbol_pow,map_nsmul]; rfl

lemma nsmul_symbol (a : v.Completionˣ) :
    n • W.symbol v a = 0 := by
  let p (k : ℕ) : Br.Char ℚ := {
    hom := ((powMonoidHom k).comp (QModZ.ofZMod n).toMultiplicative).comp W.χ.toMonoidHom
    open_ker := (isOpen_discrete (((powMonoidHom k).comp (QModZ.ofZMod n).toMultiplicative).ker
      : Set (Multiplicative (ZMod n)))).preimage W.χ.continuous }
  have hp (k σ) : (p k).val σ = k • W.weight.val σ := rfl
  have e (k) :
      ((p k).restrict v.prolong).symbol a = k • (W.weight.restrict v.prolong).symbol a := by
    induction k with
    | zero =>
      rw [Br.Char.symbol_trivial, zero_smul]
      intro g; rw [Br.Char.val_restrict,hp,zero_smul]
    | succ k ih =>
      rw [succ_nsmul, ← ih]
      exact Br.Char.add_symbol _ _ _ (fun g => by simp [Br.Char.val_restrict,hp,succ_nsmul]) _
  rw [symbol, ← map_nsmul, ← e, Br.Char.symbol_trivial, map_zero]
  intro g
  rw [Br.Char.val_restrict,hp,weight_val, ← map_nsmul, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul, map_zero]

lemma symbol_split (hs : W.Split v) (a : v.Completionˣ) :
    W.symbol v a = 0 := by
  rw [symbol, Br.Char.symbol_trivial, map_zero]
  intro g; exact (congrArg (QModZ.ofZMod n) (hs g)).trans (map_zero _)

end

private lemma symbol_rational (a : ℚˣ) (v : Place ℚ) :
    W.symbol v (Units.map (algebraMap ℚ v.Completion).toMonoidHom a) =
      Br.bhn.inv v.Completion (Br.res v.prolong (W.weight.symbol a)) := by
  rw [symbol, ← Br.Char.res_symbol]

lemma symbol_support (a : ℚˣ) :
    {v : Place ℚ | W.symbol v (Units.map (algebraMap ℚ v.Completion).toMonoidHom a) ≠ 0}.Finite := by
  refine (Br.bhn.finite_support Place.prolong (W.weight.symbol a)).subset (fun v hv h => hv ?_)
  rw [symbol_rational,h,map_zero]

lemma symbol_sum (a : ℚˣ) :
    ∑ᶠ v : Place ℚ, W.symbol v (Units.map (algebraMap ℚ v.Completion).toMonoidHom a) = 0 := by
  simp_rw [symbol_rational]
  exact (Br.bhn.exact_global Place.prolong _ (Br.bhn.finite_support ..)).mp ⟨_,fun _ => rfl⟩

namespace Window

variable {W P} {y z : E.pts ℚ} {h : (P.obj (algebraMap ℚ ℚ)).E}
    (F : W.Window P y z h)

lemma cost_split (hy : W.absolute.IsLocal y) (hz : W.absolute.IsLocal z)
    {v : Place ℚ} (hv : W.Split v) :
    F.cost v = 0 :=
  F.cost_split' hy hz v v.prolong hv

variable (v : Place ℚ)
local notation "K" => v.Completion
local notation "L" => AlgebraicClosure K

lemma cost_diag (hy : W.absolute.IsLocal y) (hz : W.absolute.IsLocal z)
    (t : E.pts K) (ht : n • t = E.extend ℚ K y)
    (s : (P.obj (algebraMap ℚ K)).E)
    (hf : (P.obj (algebraMap ℚ K)).fst s = t)
    (hs : (P.obj (algebraMap ℚ K)).snd s = E.extend ℚ K z)
    (a : Kˣ) (ha : (P.obj (algebraMap ℚ K)).h.mul n s = a • P.map (algebraMap ℚ K) rfl h) :
    F.cost v = W.symbol v a := by
  have hx : W.aug.onPts K (W.diag.onPts K t) = E.extend ℚ K y :=
    (congrArg (fun f => f.onPts K t) W.diag_aug).trans ht
  let i := IsScalarTower.toAlgHom ℚ K L
  let u := P.map i.toRingHom i.comp_algebraMap s
  let S := P.obj (algebraMap ℚ L)
  have hf' (j) : S.fst u = W.tuple v.prolong j (W.diag.onPts K t) := by
    rw [tuple_diag, ← hf]
    exact P.fst_map ..
  have hs' : S.snd u = E.extend ℚ L z := (P.snd_map ..).trans
    ((congrArg (E.mapPts i) hs).trans (E.mapPts_extend i z))
  have hg (σ) : (P.over K).act σ u = u := by
    apply (P.map_map _ _ σ.toRingEquiv.toRingHom _ s).trans
    exact congrFun (map_congr P σ.toAlgHom.comp_algebraMap) s
  obtain ⟨b,he,hc⟩ := F.cost_tuple v hy hz v.prolong _ hx (fun _ => u) hf' (fun _ => hs')
    (fun σ _ => hg σ)
  have ha' : S.h.mul n u = Units.map i.toMonoidHom a • P.map (algebraMap ℚ L) rfl h := by
    unfold S u
    rw [← P.map_h_mul,ha,P.map_smul,P.map_map]
    exact congrArg _ (congrFun (map_congr P i.comp_algebraMap) h)
  change S.h.sum _ _ = _ at he
  rw [← hs', FrameGrid.Side.sum, Finset.sum_const, Finset.card_univ, ZMod.card] at he
  rw [FrameGrid.Side.mul, natCast_zsmul] at ha'
  have hab : a = b := Units.map_injective (f := i.toMonoidHom) i.injective
    ((S.eq_ratio _ ha'.symm).trans (S.eq_ratio _ he.symm).symm)
  subst b; exact hc

end Window
end Wheel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8
