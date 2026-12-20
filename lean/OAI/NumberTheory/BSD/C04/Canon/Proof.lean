module
public import OAI.NumberTheory.BSD.C04.Canon.Gateway
import OAI.NumberTheory.HeckeWeil.G.Cylinder
import OAI.NumberTheory.HeckeWeil.G.Spike
import OAI.NumberTheory.HeckeWeil.G.WebConvolution

noncomputable section
namespace OAI.NumberTheory.BSD.C04

open HeckeWeil AR G Ent ShaFiniteness C02 ProbabilityTheory

namespace CanonProof

section Convolution

variable {F : Frame} {W : Web F} {A : F} {r : ℕ}

/-- As `row` in HeckeWeil.G.Needle; local copy to keep dependencies down. -/
def tensorVec : {r : ℕ} → (Fin r → W A) → W (powReg A r)
| 0, _ => 0
| _ + 1, x => x 0 ⊗ᵍ tensorVec (fun i => x i.succ)

lemma tensorVec_diag (a : W A) :
    tensorVec (fun _ : Fin r => a) = powPt a r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [tensorVec, powPt_succ, ih]

lemma dist_sq_tensorVec [CompleteCat W] (x y : Fin r → W A)
    (hx : ∀ i, Center (x i)) (hy : ∀ i, Center (y i)) :
    dist (tensorVec x) (tensorVec y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  induction r with
  | zero => simp [tensorVec]
  | succ r ih =>
    rw [Fin.sum_univ_succ, tensorVec, tensorVec, (hx 0).dist_sq_ten (hy 0),
      ih _ _ (fun _ => hx _) (fun _ => hy _)]

lemma displ_tensorVec [Lat W] [Conic W] [AllTight W] [TrivialCenter W]
    (x : Fin r → W A) (hx : ∀ i, HeckeWeil.G.Normal (x i)) :
    displ 0 (tensorVec x) = gaussianReal 0 (∑ i, size (x i) ^ 2).toNNReal := by
  induction r with
  | zero => simp [tensorVec, displ_self, Lat.rate_one]
  | succ r ih =>
    rw [Fin.sum_univ_succ, tensorVec, displ_ten, (hx 0).displ_eq,
      ih _ (fun _ => hx _), gauss, gaussianReal_conv_gaussianReal, add_zero,
      Real.toNNReal_add (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

end Convolution

variable {K : NF} {s : Ent.Scale} {M : Sys s K.wt} {S : Stage K.wt}
variable (L : GaussianLift M S) {A : Reg s}

lemma normal_prox (x : M.G A) (t) (ht : 0 < t) :
    HeckeWeil.G.Normal (Spike.prox S.h (L.gen x) t) := by
  rw [Spike.prox_eq S.arith.btCost ht]
  have ho := L.optim ∅ 0 (dil t⁻¹ x)
  rw [aug_pair, aug_empty, L.dil_eq] at ho
  rw [← ho, ← L.dil_eq]
  exact L.normal _

lemma height_cut_native (x : M.G A) (hx : 0 < size (L.gen x)) (t) :
    S.h (ind (cut (L.gen x) (t * size (L.gen x)))) =
      ↑(gaussianPDFReal 0 1 t / size (L.gen x)) * M.h x := by
  rw [Spike.spike S.arith.btCost S.arith.nonneg (L.normal _) (normal_prox L x) hx,
    L.height_eq]
  rfl

variable [SysAPI] {J : Type 1} [RankLat J] (e : ShaFiniteness.RIso J (M.arith A).L)

local notation "CA₁" => AR.Arith.canon (M.arith A) e
local notation "CA₂" => S.ca (L.r A)
local notation "ρ" => AR.Arith.view (S.nativeArith (L.r A)) (ShaFiniteness.RIso.refl _)

include e in
lemma total_left (hr : A.rate = 1) : total J = 1 := by
  unfold total
  rw [← e.len_eq, map_top]
  exact total_obj.trans (Em.rate_eq.trans hr)

omit [SysAPI] in
lemma total_right : total (CA₂).L = 1 :=
  total_obj.trans (Lat.rate_one _)

omit [SysAPI] in
lemma cut_rho (x : F (CA₂).L) (t) : cut (ρ x) t = cut x t :=
  (S.nativeArith _).view_cut (ShaFiniteness.RIso.refl _) x t

def emit (x : F J) : Em M.G A := (M.arith A).view e x

def lift (x : F J) : S.X (L.r A) := L.gen (emit e x).val

lemma lift_zero : lift L e 0 = 0 := by
  have he : emit e 0 = 0 := (M.arith A).view_zero e
  rw [lift, he, Em.val_zero, L.gen.zero]

lemma dist_lift (x y) : dist (lift L e x) (lift L e y) = dist x y := by
  rw [lift, lift, L.gen.dist, Em.dist_val]
  exact (M.arith A).dist_view ..

lemma size_lift (x) : size (lift L e x) = size x := by
  rw [size, ← lift_zero L e, dist_lift]; rfl

variable {G : F J → F (S.ca (L.r A)).L}
  (hG : ∀ f, (S.nativeArith (L.r A)).view (ShaFiniteness.RIso.refl _) (G f) = lift L e f)
include hG

lemma G_zero : G 0 = 0 := by
  apply ((S.nativeArith _).view_isometry (ShaFiniteness.RIso.refl _)).injective
  rw [hG, lift_zero, AR.Arith.view_zero]

lemma dist_R (v x y) : dist ((CA₂).R v (G x)) ((CA₂).R v (G y)) =
    dist ((CA₁).R v x) ((CA₁).R v y) := by
  change dist (S.R v (ρ (G x))) (S.R v (ρ (G y))) = _
  rw [hG, hG, lift, lift, ← L.solar, ← L.solar, (L.loc v).dist]
  exact Em.dist_val (M.emR v (emit e x)) (M.emR v (emit e y))

lemma height (x) : (CA₂).h (G x) = (CA₁).h x := by
  change S.h (ρ (G x)) = _
  rw [hG]
  exact L.height_eq _

lemma height_cut (x) (hx : 0 < size x) (t) :
    (CA₂).ht (cut (X := F (CA₂).L) (G x) (t * size x)) =
      ↑(gaussianPDFReal 0 1 t / size x) * (CA₁).h x := by
  rw [Stage.ca_ht, ← cut_rho, hG, ← size_lift L e]
  have hx' : 0 < size (lift L e x) := by rwa [size_lift]
  exact height_cut_native L _ hx' _

lemma optim (V x z) : G ((CA₁).opt V x z) = (CA₂).opt V (G x) (G z) := by
  apply ((S.nativeArith _).view_isometry (ShaFiniteness.RIso.refl _)).injective
  have he : emit e ((CA₁).opt V x z) =
      M.emHN V (fun v => M.emR v (emit e z)) (emit e x) :=
    (M.arith A).canon_opt ..
  have he' : (emit e ((CA₁).opt V x z)).val =
      M.hn V (fun v => M.R v (emit e z).val) (emit e x).val := by
    rw [he]
    exact Sys.val_emHN ..
  have ho : ρ ((CA₂).opt V (G x) (G z)) =
      hn (aug K.wt S.R S.h V (fun v => S.R v (ρ (G z))) (ρ (G x))) :=
    (S.nativeArith _).canon_opt ..
  rw [ho, hG, lift, he', L.optim, hG, hG]
  simp only [L.solar, lift]

lemma tuple (r : ℕ) (hr : 0 < r) :
    ∃ T : (Fin r → F J) → F (CA₂).L,
      (∀ x, T (fun _ => x) = G x) ∧ BSD.C04.G.IsoGaussPi T := by
  have hr' : (r : ℝ) ≠ 0 := by positivity
  obtain ⟨B, g, hg⟩ := L.roots A r hr
  choose y yc yn yp using (show ∀ x, ∃ y, Center y ∧ HeckeWeil.G.Normal y ∧
    g ▷ᵍ powPt y r = lift L e x from fun x => hg _)
  have yd (x z) : dist (y x) (y z) ^ 2 = dist x z ^ 2 / r := by
    rw [eq_div_iff hr', mul_comm, ← (yc x).dist_sq_pow (yc z),
      ← S.X.dist_act g, yp, yp, dist_lift]
  have ys (x) : size (y x) ^ 2 = size x ^ 2 / r := by
    rw [eq_div_iff hr', mul_comm, ← (yc x).size_sq_pow,
      ← S.X.size_act g, yp, size_lift]
  choose T hT using (show ∀ x : Fin r → F J, ∃ w, ρ w = g ▷ᵍ tensorVec (y ∘ x) from
    fun x => (S.nativeArith _).view_surjective ..)
  have td (x) : T (fun _ => x) = G x := by
    apply ((S.nativeArith _).view_isometry (ShaFiniteness.RIso.refl _)).injective
    rw [hT, hG, Function.comp_def, tensorVec_diag, yp]
  refine ⟨T, td, (td 0).trans (G_zero L e hG), ?_, total_right L, ?_⟩
  · intro x z
    rw [← (S.nativeArith _).dist_view (ShaFiniteness.RIso.refl _), hT, hT, Web.dist_act,
      dist_sq_tensorVec (y ∘ x) (y ∘ z) (fun _ => yc _) (fun _ => yc _)]
    simp only [Function.comp_apply, yd, ← Finset.sum_div]
  · intro x t
    rw [← cut_rho, ← tail_displ, hT, ← S.X.act_zero g, act_displ,
      displ_tensorVec (y ∘ x) (fun _ => yn _)]
    simp only [Function.comp_apply, ys, ← Finset.sum_div]

omit hG in
lemma paired (hr : A.rate = 1) : Nonempty (Pair CA₁ CA₂) := by
  choose G hG using (show ∀ f, ∃ w, ρ w = lift L e f from
    fun f => (S.nativeArith _).view_surjective ..)
  choose T td tt using tuple L e hG
  exact ⟨{
    rank_left := total_left e hr
    G := G
    isoGauss := by rw [← funext (td 1 one_pos)]; exact (tt 1 one_pos).diag one_pos
    dist_R := dist_R L e hG
    height := height L e hG
    height_cut := height_cut L e hG
    optim := optim L e hG
    tuple := T
    tuple_diag := td
    isoGaussPi := tt
  }⟩

end CanonProof

public theorem canonGateway : CanonGateway where
  paired L _ hr _ _ e := CanonProof.paired L e hr

end OAI.NumberTheory.BSD.C04
