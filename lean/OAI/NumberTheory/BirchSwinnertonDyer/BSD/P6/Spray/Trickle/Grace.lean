module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.FlagPeriod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Flag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.ReadingLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.Integrate

/-! # From pointwise to the period identity by summing in fibers -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle

open CategoryTheory Common Plate Filter
open scoped Analytic

set_option autoImplicit false

open Cross Pin AlgebraicGeometry _root_.Topology Topology Hodge Function Drop

lemma over_cofinite {A B : Type} {P : A → Prop} (f : A → B)
    (h : ∀ᶠ x in cofinite, P x) :
    ∀ᶠ b in cofinite, ∀ x, f x = b → P x :=
  ((show Set.Finite {x | P x}ᶜ from h).image f).subset fun _ hb =>
    by_contra fun e => hb (fun x hx => by_contra fun h => e ⟨x,h,hx⟩)

structure SmoothOne {X : Type} [TopologicalSpace X] (M : Stage X) (a : M.Form) : Prop where
  deg : M.Deg 1 a
  good : ∀ x, M.Good a x
  closed : M.d a = 0

lemma SmoothOne.twist {X : Type} [TopologicalSpace X] {M : Stage X}
    {a : M.Form} (h : SmoothOne M a) {w : X → ℂ} (lc : IsLocallyConstant w) :
    SmoothOne M (w • a) := by
  have e (x) : M.Agree x (w • a) (w x • a) := by
    filter_upwards [lc.eventually_eq x] with y hy
    exact congrArg (· • a y) hy
  refine ⟨h.deg.smul_fn _,fun x => ((h.good x).smul _).congr (e x).symm,?_⟩
  funext x
  rw [(e x).d.eq,map_smul,h.closed,smul_zero]

lemma SmoothOne.const {X : Type} [TopologicalSpace X] {M : Stage X}
    {a : M.Form} (h : SmoothOne M a) (z : ℂ) : SmoothOne M (z • a) :=
  h.twist (w := fun _ => z) (.const _)

section
variable {K : Type} [Field K]
def ruler (E : EC ℚ) (i : ℚ →+* K) : Module.Dual K (E.toGS.bc i).Lie :=
  (E.lieBasisBC i E.readingBasis).coord 0

end

variable {p : Nat.Primes} {B : Vista ℚ} {Y : QP ℚ}
  {s : Intake B (noK p)} {r : RatForm Y} {z : Gp p → Stack p B.emb Y}

local notation "K" => PadicAlgCl p
local notation "C" => Cp p

variable {E : EC ℚ}
  {m : Stack p B.emb Y} {w : B.pt Y → ℤ_[p]} {f : Y ⟶ E.qp}

abbrev leaf {L : Type} [Field L] {i : ℚ →+* L} (E : EC ℚ)
    (x : E.pt i) (t : E.space.Tangent x) :=
  ruler E i (E.tangentLie x t)

def Voices (s : Intake B (noK p)) (z : Gp p → Stack p B.emb Y)
    (f : Y ⟶ E.qp) (m : Stack p B.emb Y) (c : K) : Prop :=
  ∃ a : Gp p → Stack p B.emb E.qp,
    (∀ᶠ g in 𝓝 1, s.Bank f (0 : E.pt B.emb) ((z g).cup m) (a g)) ∧
    ∀ (o : E.pt (iceK p)) u,
      Strain (fun g => s.drip (a g) o u) (c * leaf E o u)

variable {c : PadicAlgCl p}

lemma Contains.sum
    (h : Contains s z r) (dz : ∀ g, Flows (z g)) (dy : Y.Dim 1)
    (hw : Dye m w) (hc : Voices s z f m c)
    {I : Type} [Fintype I] (o : E.pt (iceK p)) (u)
    (x : I → Y.space.pt (iceK p))
    (e : ∀ i, f.hom.app _ (x i) = o)
    (v : ∀ i, Y.space.Tangent (x i))
    (hu : ∀ i, f.hom.tangentTo (e i) (v i) = u)
    (ne : s.ice (X := E.qp) o ≠ (0 : E.pt B.emb))
    (lt : Light f (s.ice o))
    (l : Vet.Labels B f (s.ice o) (s.ice ∘ x))
    (good : ∀ i, Bijective (r.j.hom.tangent (x i)) ∧ val r.b (x i) ≠ 0) :
    ∑ i, algebraMap ℚ_[p] K (w (s.ice (x i))) * r.eval (x i) (v i) =
      c * leaf E o u := by
  obtain ⟨a,bank,speak⟩ := hc
  refine ((Strain.sum fun i =>
    (h _ (good i).1 (good i).2 (v i)).mul _).congr ?_).unique (speak o u)
  filter_upwards [bank] with g hg
  simpa only [finsum_eq_sum_of_fintype, s.drip_cup dy (dz g) hw,
    ← IsScalarTower.algebraMap_apply] using hg.drip o ne lt u x l e v hu

section
variable (τ : ℂ →+* PadicAlgCl p)
  (t : τ.comp B.emb = iceK p)

private lemma labels (R : Route B f (0 : E.pt _))
    (x : B.pt E.qp) (y : B.pt E.qp)
    (nx : x ≠ glow B (0 : E.pt _)) (lx : Light f x)
    (ny : y ≠ glow B (0 : E.pt _)) (ly : Light f y)
    (a : {u // B.map f u = x} → B.pt Y) (inj : Injective a)
    (ea : ∀ i, B.map f (a i) = y) :
    Vet.Labels B f y a := by
  let m (i) : {u // B.map f u = y} := ⟨a i,ea i⟩
  have := ly.finite_type
  have sur : Surjective m :=
    (Nat.bijective_iff_injective_and_card m).mpr
      ⟨fun _ _ h => inj (congrArg Subtype.val h),R.card_eq nx lx ny ly⟩ |>.2
  exact ⟨inj,fun u => ⟨fun h =>
    let ⟨i,hi⟩ := sur ⟨u,h⟩; ⟨i,congrArg Subtype.val hi⟩,
    by rintro ⟨i,rfl⟩; exact ea i⟩⟩

lemma leaf_map (E : EC ℚ) (x : E.pt B.emb) (u : E.space.Tangent x) :
    leaf E _ (E.space.tangentMap τ t rfl u) = τ (leaf E x u) := by
  rw [leaf,leaf]
  erw [E.tangentLie_map x τ t rfl]
  exact E.lieBasisBC_repr_lieMap ..

lemma Contains.sums
    (h : Contains s z r) (dz : ∀ g, Flows (z g))
    (dy : Y.Dim 1) (fin : IsFinite r.j.hom.scheme.left)
    (b : ∀ᶠ x : B.pt Y in cofinite, val r.b x ≠ 0)
    (hf : Feed B f (0 : E.pt B.emb))
    (hw : Dye m w)
    {d : ℂ} (hd : Voices s z f m (τ d))
    (w' : B.pt Y → ℂ)
    (wt : ∀ x, τ (w' x) =
      algebraMap ℚ_[p] K (w (s.ice (Y.space.map τ t x)))) :
    ∀ᶠ o : B.pt E.qp in cofinite,
      Sums f o (fun x t => w' x * r.eval x t) (fun u => d * leaf E o u) := by
  have e : glow B (Y := E.qp) (0 : E.pt _) = (0 : E.pt B.emb) := map_zero (E.map _ _)
  obtain ⟨R⟩ := exists_route dy E.qp_dim e hf
  have inj {X : QP ℚ} : Injective (s.ice (X := X) ∘ X.space.map τ t) :=
    (Trickle.map_inj ..).comp (Trickle.map_inj ..)
  have ev : ∀ᶠ o : B.pt E.qp in cofinite, o ≠ glow B (0 : E.pt _) ∧ Light f o :=
    (eventually_cofinite_ne _).and (eventually_light f dy E.qp_dim hf.connected)
  filter_upwards [ev,inj.tendsto_cofinite.eventually ev,
    over_cofinite (f.hom.app _) ((eventually_bijective_ga _ dy fin _).and b)]
    with o ho ho' hg u v hu
  have := ho.2.finite_type
  let : Fintype {x // f.hom.app _ x = o} := Fintype.ofFinite _
  apply τ.injective
  rw [finsum_eq_sum_of_fintype,map_sum,map_mul, ← leaf_map τ t]
  calc
    _ = _ := Finset.sum_congr rfl (fun x _ =>
      (map_mul _ _ _).trans (congrArg₂ _ (wt _) (read_eval_map r τ t _ _).symm))
    _ = _ := h.sum (I := {x // f.hom.app _ x = o}) dz dy hw hd _ _ _
      (fun x => (f.hom.naturality τ t x.val).trans (congrArg _ x.prop)) _
      ?_ (e ▸ ho'.1) ho'.2 ?_ ?_
  · intro x
    rw [f.hom.tangentTo_map x.prop _ _ _ _ rfl, hu]
    rfl
  · refine labels R o _ ho.1 ho.2 ho'.1 ho'.2 _ (inj.comp Subtype.val_injective) (fun x => ?_)
    exact (f.hom.naturality ..).trans (congrArg _ ((f.hom.naturality ..).trans (congrArg _ x.prop)))
  · intro x
    rw [bij_tan_map_iff,val_map,map_ne_zero]
    exact hg _ x.prop

end

lemma pair_of_sums {ω : (Y.space.scene B.emb).Form}
    (dy : Y.Dim 1) (hf : Feed B f (0 : E.pt B.emb))
    (smooth : SmoothOne _ ω)
    (match_ : ∀ᶠ x : B.pt Y in cofinite, ∀ t, Blade.read (ω x) t = r.eval x t)
    {W : B.pt Y → ℂ} (lc : IsLocallyConstant W)
    {d : ℂ} (h : ∀ᶠ o : B.pt E.qp in cofinite,
      Sums f o (fun x t => W x * r.eval x t) (fun u => d * leaf E o u))
    (y : E.cofShape → ℤ) :
    (Y.space.scene B.emb).integral
      ((W • ω) * (Y.space.scene B.emb).pull (E.space.scene B.emb).toStage
        (f.hom.app B.emb) (E.flageta B.emb y)) = d * E.readingPeriod y := by
  let m := ruler E B.emb
  let β : (E.space.scene B.emb).Form := (E.bc B.emb).ensign m
  have smooth' : SmoothOne _ β :=
    ⟨(E.bc B.emb).deg_ensign m, (E.bc B.emb).good_ensign m, (E.bc B.emb).d_ensign m⟩
  have inv (z : E.pt B.emb) (t) : Blade.read (β z) t = leaf E z t := by
    unfold β
    erw [(E.bc B.emb).ensign_apply, Blade.read_of]
    rfl
  have per : (E.space.scene B.emb).integral (β * E.flageta B.emb y) = E.readingPeriod y := by
    unfold β m ruler EC.readingPeriod EC.readingOver GS.lieBasisOver
    rw [E.lieBasisBC_coord,E.lieBasisBC_coord]
    exact E.integral_ensign_flageta B.emb y _
  rw [← per, ← smul_eq_mul d, ← map_smul _ d, ← smul_mul_assoc]
  have A := smooth.twist lc
  have Z := smooth'.const d
  refine integral_of_sums f (0 : E.pt B.emb) dy E.qp_dim
    hf.connected hf.compact hf.tends _ _ _
    A.deg Z.deg (E.deg_flageta ..) A.good Z.good (E.good_flageta _ _)
    A.closed Z.closed (E.d_flageta ..) (E.van_flageta ..) ?_
  filter_upwards [h,over_cofinite (f.hom.app _) match_] with b hb hm
  intro t u hu
  simp only [Pi.smul_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  refine Eq.trans (finsum_congr fun x => ?_)
    ((hb t u hu).trans (congrArg (d * ·) (inv b t).symm))
  change Blade.read (W x.val • ω x.val) (u x) = _
  rw [map_smul,LinearMap.smul_apply,hm _ x.property]; rfl

lemma Contains.pair
    (h : Contains s z r) (dz : ∀ g, Flows (z g))
    (plain : ∀ x, s.snow ((ratPlace p).prolong x) = qbarComplex x)
    (dy : Y.Dim 1) (fin : IsFinite r.j.hom.scheme.left)
    (b : ∀ᶠ x : B.pt Y in cofinite, val r.b x ≠ 0)
    {ω : (Y.space.scene B.emb).Form} (smooth : SmoothOne _ ω)
    (match_ : ∀ᶠ x : B.pt Y in cofinite, ∀ t, Blade.read (ω x) t = r.eval x t)
    (hf : Feed B f (0 : E.pt B.emb))
    (hw : Dye m w)
    (hc : Voices s z f m c)
    (inv : ∀ g : ℂ →+* ℂ, (∀ x, g (qbarComplex x) = qbarComplex x) →
      ∀ x, w (Y.space.map g (Subsingleton.elim ..) x) = w x)
    (j : Warp p) (σ : ℂ ≃+* ℂ)
    {W : B.pt Y → ℂ} (lc : IsLocallyConstant W)
    (compat : ∀ x, W (Y.space.map σ.toRingHom (Subsingleton.elim ..) x) =
      σ (j.base (w x)))
    (y : E.cofShape → ℤ) :
    (Y.space.scene B.emb).integral
      ((W • ω) * (Y.space.scene B.emb).pull (E.space.scene B.emb).toStage
        (f.hom.app B.emb) (E.flageta B.emb y)) = σ (j.iso c) * E.readingPeriod y := by
  let τ := j.iso.symm.toRingHom.comp σ.symm.toRingHom
  refine pair_of_sums dy hf smooth match_ lc
    (h.sums τ (Subsingleton.elim ..) dz dy fin b hf hw ?_ W ?_) y
  · simpa [τ]
  · intro x
    let x' := Y.space.map (g := B.emb) σ.symm.toRingHom (Subsingleton.elim ..) x
    let g := s.snow.comp j.iso.symm.toRingHom
    have gg i : g (qbarComplex i) = qbarComplex i := by
      change s.snow (j.iso.symm _) = _
      rw [← j.compat, RingEquiv.symm_apply_apply, plain, j.compat]
    have e : W x = σ (j.base (w x')) := by
      rw [← compat]
      exact congrArg W ((Y.space.map_map_eq
        (RingHom.ext fun z => σ.apply_symm_apply z) x).trans (Y.space.map_id x)).symm
    have ex : Y.space.map (g := B.emb) g (Subsingleton.elim ..) x' =
        s.ice (Y.space.map τ (Subsingleton.elim ..) x) :=
      (Y.space.map_map ..).trans (Y.space.map_map τ (Subsingleton.elim ..) s.snow s.foam_over x).symm
    rw [← ex,inv _ gg,e]
    simp [τ,Warp.base]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle
