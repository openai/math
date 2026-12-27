module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.GridDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Fire
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.NodeFacts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Triad
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.SM
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.TangentPath
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.Lip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Energy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.IIDW
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Energy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Api
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.ApiGL
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Roll.Peek

/-!
# Tangency along an edge

A parabolic viewed on finite bands has small tangent pseudo-distance
cost, by the tangent path estimate from small energy and Lipschitz.
Together with the bounded action on a doubled wire this gives small
tangent pseudo-distance between the two nodes themselves, by swapping
them in a triple.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.World.Pad

open Boost Triad _root_.Matrix Matrix RS Modular Twin
open scoped UpperHalfPlane MatrixGroups

variable {W : World} {I : Span} (t : ℝ) (b : Band)

section

variable {α β : Type} [Finite α] [Finite β]

/-- Tangent pseudo-distance on a common band. -/
def fog (x y : W.Pad I α) :=
  Sky.td t (x.view (fun _ => b)) (y.view (fun _ => b))

variable (x y : W.Pad I α)

lemma fog_nonneg : 0 ≤ fog t b x y := Sky.td_nonneg ..

lemma fog_comm : fog t b x y = fog t b y x := Sky.td_comm ..

lemma fog_triangle (z : W.Pad I α) :
    fog t b x z ≤ fog t b x y + fog t b y z :=
  Sky.td_triangle ..

lemma fog_le : fog t b x y ≤ dist x y :=
  (Sky.td_le ..).trans ((lipschitz_view _).dist_le_mul _ _ |>.trans_eq (by simp))

lemma fog_perm (e : α ≃ β) : fog t b (x.perm e) (y.perm e) = fog t b x y := by
  rw [fog, view_perm, view_perm, Sky.td_perm]
  rfl

lemma fog_sq_ten (p q : W.Pad I β) :
    fog t b (x.ten p) (y.ten q)^2 = fog t b x y ^ 2 + fog t b p q ^ 2 := by
  rw [fog, view_ten, view_ten, Sky.pairBand, Sky.pairBand, Sky.td_perm]
  exact Sky.td_sq_ten ..

lemma fog_ten (p q : W.Pad I β) :
    fog t b (x.ten p) (x.ten q) = fog t b p q := by
  rw [fog, view_ten, view_ten, Sky.pairBand, Sky.pairBand, Sky.td_perm]
  exact Sky.td_ten_left ..

end

section

variable {α : Type} [Fintype α] [DecidableEq α]

lemma fog_act (x y : W.Pad I α) {g} (u : GridIso g 0 0) :
    fog t b (x.act g) (y.act g) = fog t b x y := by
  rw [fog, view_act (u.fits b), view_act (u.fits b), Sky.td_perm]
  rfl

lemma fog_mul (x : W.Pad I α) {g h} (u : GridIso g 0 0) (d : h.det ≠ 0) :
    fog t b x (x.act (g*h)) ≤ fog t b x (x.act g) + fog t b x (x.act h) := by
  apply (fog_triangle _ _ _ (x.act g) _).trans_eq
  rw [act_mul u.det d, fog_act _ _ _ _ u]

lemma fog_trick (x : W.Pad I α) {g p q s}
    (ug : GridIso g 0 0) (up : GridIso p 0 0) (uq : GridIso q 0 0) (ds : s.det ≠ 0)
    (eq : p*(g*q)=g*q*s) :
    fog t b x (x.act s) ≤
      fog t b x (x.act p) + 2*(fog t b x (x.act g) + fog t b x (x.act q)) := by
  have v := ug.mul uq
  rw [← fog_act t b _ _ v, ← act_mul v.det ds, ← eq]
  apply (fog_triangle _ _ _ x _).trans
  rw [fog_comm _ _ (x.act _) x]
  exact (add_le_add (fog_mul _ _ _ ug uq.det)
    ((fog_mul _ _ _ up v.det).trans
      (add_le_add le_rfl (fog_mul _ _ _ ug uq.det)))).trans_eq (by ring)

end

private lemma swap_mat : S = (1 : Matrix Q Q ℝ).submatrix id swap := by
  ext i j
  simp [S, one_apply, Equiv.symm_apply_eq]

private lemma swap_det : S.det ≠ 0 := by
  rw [swap_mat, det_permute', det_one, mul_one]
  exact_mod_cast (Equiv.Perm.sign _).ne_zero

section

variable (x y : W.Pad I (Fin 2))

private lemma swap_ten : ((x.ten x).ten y).act S = (y.ten x).ten x := by
  have e : swap = ((((Equiv.sumComm ..).sumCongr (Equiv.refl _)).trans
    (Equiv.sumComm ..)).trans (Equiv.sumAssoc ..).symm) := Equiv.ext (by
      rintro ((_|_)|_) <;> rfl)
  rw [swap_mat, act_perm, e, perm_trans, perm_trans, perm_sumCongr, perm_refl,
    ten_swap, ten_swap, ← ten_assoc, perm_symm_perm]

private lemma fog_left {g} (u : IsUnit g) :
    fog t b ((x.ten x).ten y) (((x.ten x).ten y).act (left (lab g))) ≤
      dist ((x.ten x).whirl g) (x.ten x) := by
  apply (fog_le ..).trans_eq
  rw [left, act_blockSum (lab_det u) (by simp), act_one, dist_ten_right,
    whirl, dist_comm]

private lemma fog_right {g : Matrix P P ℝ} (u : g.det ≠ 0) :
    fog t b ((x.ten x).ten y) (((x.ten x).ten y).act (right g)) =
      fog t b (x.ten y) ((x.ten y).act g) := by
  have eq : (x.ten x).ten y = (x.ten (x.ten y)).perm (Equiv.sumAssoc ..).symm := by
    rw [← ten_assoc, perm_symm_perm]
  rw [eq, right, act_reindex, fog_perm, act_blockSum (by simp) u,
    act_one, fog_ten]

private lemma fog_swap :
    fog t b x y ≤ fog t b ((x.ten x).ten y) (((x.ten x).ten y).act S) := by
  rw [swap_ten]
  apply le_of_sq_le_sq _ (fog_nonneg ..)
  rw [fog_sq_ten, fog_sq_ten]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)

end

lemma triad_bound :
    ∃ C : ℝ, ∀ (t : ℝ) (b : Band) {W : World} {I : Span} (x y : W.Pad I (Fin 2)),
      x.Node → x.Local →
      fog t b x y ≤ C + 2*fog t b (x.ten y) ((x.ten y).act γ) := by
  obtain ⟨p,q,up,uq,ip,iq,e⟩ := trick
  obtain ⟨A,ha⟩ := elementary_bound p up
  obtain ⟨B,hb⟩ := elementary_bound q uq
  refine ⟨(A+2*B)*(32*(2+1)), ?_⟩
  intro t b W I x y n l
  have cost := whirlCost n n l l (n.spd l).pair
  have i : GridIso γ 0 0 := iso_shrunk _
  apply (fog_swap ..).trans
  apply (fog_trick _ _ _ (iso_right i) (iso_left ip) (iso_left iq) swap_det e).trans
  rw [fog_right _ _ _ _ i.det]
  exact (add_le_add ((fog_left _ _ _ _ up).trans (ha _ _ cost))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ((fog_left _ _ _ _ uq).trans (hb _ _ cost)))
      (by norm_num))).trans_eq (by ring)

/-- Tangent path estimate on any common band via regularity there. -/
lemma fog_path (z w : ℍ) :
    ∃ C > 0, ∀ (t : ℝ) (b : Band) {W : World} {I : Span}
      {α : Type} [Fintype α] [DecidableEq α]
      {f : ℍ → W.Pad I α} {ρ : Modular.group → _} {K},
      Mon ρ f → LipschitzWith K f → ∀ L : ℝ, 0 ≤ L →
      fog t b (f z) (f w)^2 ≤ C*(1+L)*(J arena f + Real.exp (-L)*(K:ℝ)^2) := by
  obtain ⟨C,c,p⟩ := Sky.tangent_path.{1} arena z w
  refine ⟨C,c,?_⟩
  intro t b W I α _ _ f ρ K m lip L l
  let F := view (fun _ => b) ∘ f
  have val := m.valid lip
  have eq (g : Modular.group) : ∃ e, ∀ x, F (g • x) = (F x).perm e := by
    refine ⟨((m.integral g).fits b).map.toEquiv, fun x => ?_⟩
    exact (congrArg (view _) (m.equivariant g x)).trans (view_act ((m.integral g).fits b) _)
  have inv (g : Modular.group) (x y) : dist (F (g • x)) (F (g • y)) = dist (F x) (F y) := by
    obtain ⟨_,e⟩ := eq g
    rw [e, e, Sky.dist_perm]
  have bound : LipschitzWith K F := by simpa using (lipschitz_view _).comp lip
  apply (p (val.reg_view b) bound inv (P:=id)
    (Sky.preserves_neb.contracts Sky.isometry_neb) eq t l).trans
  gcongr
  exact val.J_view_le b

/-- Cost bound for the parabolic. Use conjugation of Γ(6) by an
element acting by τ ↦ τ/3; this puts a small enough elementary
coefficient in the monodromy while keeping it integral. -/
lemma fog_parabolic :
    ∃ C > 0, ∀ (t : ℝ) (b : Band) {W : World} {I : Span} (x y : W.Pad I (Fin 2)),
      x.Node → y.Node → ∀ K, LipschitzWith K (sky x y) → ∀ L : ℝ, 0 ≤ L →
      fog t b (x.ten y) ((x.ten y).act γ)^2 ≤
        C*(1+L)*(skyArea * H (x,y) + Real.exp (-L)*(K:ℝ)^2) := by
  let z := shrink⁻¹ • UpperHalfPlane.I
  obtain ⟨C,c,p⟩ := fog_path z (parabolic • z)
  refine ⟨C,c,?_⟩
  intro t b W I x y hx hy K lip L l
  let f := sky x y ∘ (shrink • ·)
  have m : Mon (fun g => lab (rep (shrunk g))) f := by
    refine ⟨iso_shrunk, fun g w => ?_⟩
    rw [show f (g • w) = sky x y (shrunk g • shrink • w) by rw [← shrunk_smul]; rfl]
    exact sky_smul hx hy _ _
  have e : f = act (lab (rep shrink)) ∘ sky x y := funext (sky_smul hx hy shrink)
  have h : LipschitzWith K f := by
    rw [e]
    simpa using (isometry_act _).lipschitzWith.comp lip
  have a : f z = x.ten y := by simp [f,z]
  have k := p t b m h L l
  rw [m.equivariant, a, e, J_act, J_sky_eq (x,y)] at k
  exact k

end BSD.Ad.World.Pad

namespace BSD.Ad.Macro.TangentProof

open World.Pad _root_.Filter Filter

variable {ι : Type} {e : Macro ι} {I : Span}
variable {x y : e.Roll I (Fin 2)}

def bill (t : ℝ) (b : Band) {W : World} (x y : W.Pad I (Fin 2)) :=
  fog t b (x.ten y) ((x.ten y).act Triad.γ)

lemma bill_zero (h : x.Edge y) (t : ℝ) (b : ι × ℕ → Band) :
    e.full.scale (fun j => bill t (b j) (x.p j.1) (y.p j.1)^2) = 0 := by
  obtain ⟨A,a,tame⟩ := h.tame
  obtain ⟨C,c,p⟩ := fog_parabolic
  have lip : ∀ᶠ i in e.filter,
      LipschitzWith ⟨Real.exp ((A+1)*(e.s i).k), (Real.exp_pos _).le⟩
        (sky (x.p i) (y.p i)) := by
    filter_upwards [tame,e.boost_rate 512 (lt_add_one A)] with i s k
    refine (sky_lip (h.left i) (h.right i) (x.loc i) (y.loc i) s).weaken ?_
    change 256*(Real.exp _+1) ≤ _
    apply le_trans _ k
    linarith [Real.one_le_exp (show 0 ≤ A*(e.s i).k by positivity)]
  have low : e.full.scale (fun j => H (x.p j.1,y.p j.1) * (e.full.s j).k) = 0 :=
    e.dense_eq_zero.mpr h.low
  let g (j : ι × ℕ) := skyArea * H (x.p j.1,y.p j.1)
  have low' : e.full.scale (fun j => g j * (e.full.s j).k) = 0 := by
    simp_rw [g, mul_assoc]
    rw [scale_smul, low, smul_zero]
  apply e.full.boost_log_scale (show 0 ≤ A+1 by linarith) c.le low'
  filter_upwards [e.eventually_fst.mpr lip] with j l
  exact ⟨mul_nonneg skyArea_nonneg (Fire.nonneg _), sq_nonneg _,
    p _ _ _ _ (h.left _) (h.right _) _ l⟩

lemma fog_zero (h : x.Edge y) (t : ℝ) (b : ι × ℕ → Band) :
    e.full.scale (fun j => fog t (b j) (x.p j.1) (y.p j.1)^2) = 0 := by
  obtain ⟨C,p⟩ := triad_bound
  refine le_antisymm ?_ (e.full.scale_nonneg (.of_forall fun _ => sq_nonneg _))
  calc
    _ ≤ e.full.scale (fun j => 2*C^2 + 8*bill t (b j) (x.p j.1) (y.p j.1)^2) := by
      apply e.full.scale_mono
      apply Eventually.of_forall
      intro j
      apply (pow_le_pow_left₀ (fog_nonneg ..)
        (p _ _ _ _ (h.left _) (x.loc _)) 2).trans
      change (C + 2*bill _ _ _ _)^2 ≤ _
      nlinarith [sq_nonneg (C-2*bill t (b j) (x.p j.1) (y.p j.1))]
    _ = 0 := by rw [scale_add, scale_const, scale_smul, bill_zero h, smul_zero, add_zero]

public theorem tangency (h : x.Edge y)
    (A : Strip (ι × ℕ) (Fin 2)) (same : ∀ i m n, A i m = A i n)
    (t : ℝ)
    (small :
      ((x.peek A).d2 (e.full.anchor _ t)).Small ∨
      ((y.peek A).d2 (e.full.anchor _ t)).Small) :
    (x.peek A).d2 (e.full.anchor _ t) = (y.peek A).d2 (e.full.anchor _ t) := by
  obtain ⟨b,rfl⟩ : ∃ b, A = fun j _ => b j :=
    ⟨fun j => A j 0, funext fun j => funext fun i => same j i 0⟩
  rw [(x.rep_peek _).d2 (Obj.rep_anchor ..), (y.rep_peek _).d2 (Obj.rep_anchor ..)] at small ⊢
  let f (x : e.Roll I (Fin 2)) (j : ι × ℕ) :=
    dist ((x.p j.1).view (fun _ => b j)) ((e.s j.1).beacon _ t)
  have zero : e.full.scale (fun j => (f x j - f y j)^2) = 0 := by
    refine le_antisymm ?_ (e.full.scale_nonneg (.of_forall fun _ => sq_nonneg _))
    apply le_trans _ (fog_zero h t b).le
    refine e.full.scale_mono (.of_forall fun j => ?_)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (World.Sky.beacon_le_td ..) _
  rcases small with sx|sy
  · symm
    apply e.full.scale_sq_congr (f := f y) (g := f x) sx
    refine (congrArg _ (funext fun j => ?_)).trans zero
    ring
  · exact e.full.scale_sq_congr (f := f x) (g := f y) sy zero

end BSD.Ad.Macro.TangentProof

end OAI.NumberTheory.BirchSwinnertonDyer
