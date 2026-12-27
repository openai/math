module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Whole.Force
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeoTensor

/-!
# Path weight estimate via length products
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
open Common TruncPath Plate CategoryTheory
open scoped Common.Analytic TensorProduct

namespace Whole

open Function Cord Module

variable {X Y U : Cord meshQ}

/-!
In this file work abstractly with the length filtrations on paths.
If length one modulo length two of loops lifts in W(-1) ∩ F(-1),
and length zero modulo length one of paths lifts in W(0) ∩ F(0),
we prove that all the path space has the expected weight bounds:
length i is in W(-i); depth d has weights ≥ -2d.

Indeed modulo longer lengths we can lift factors and take products.
-/

private theorem pair_bc {X Y Z : Cord meshQ}
    {u : X.space →ₗ[ℚ] Y.space →ₗ[ℚ] Z.space}
    {L : Submodule ℚ X.space} {M : Submodule ℚ Y.space} {N : Submodule ℚ Z.space}
    (h : ∀ x ∈ L, ∀ y ∈ M, u x y ∈ N) :
    ∀ x ∈ L.baseChange ℂ, ∀ y ∈ M.baseChange ℂ, ExtQ.ext₂ ℂ u x y ∈ N.baseChange ℂ := by
  intro x hx y hy
  suffices L.baseChange ℂ ≤ (N.baseChange ℂ).comap ((ExtQ.ext₂ ℂ u).flip y) from this hx
  rw [BC.bc_le]
  intro a ha
  suffices M.baseChange ℂ ≤ (N.baseChange ℂ).comap (ExtQ.ext₂ ℂ u (ExtQ.emb ℂ a)) from this hy
  rw [BC.bc_le]
  intro b hb
  change ExtQ.ext₂ ℂ u (ExtQ.emb ℂ a) (ExtQ.emb ℂ b) ∈ N.baseChange ℂ
  rw [ExtQ.ext₂_emb,ExtQ.emb_mem]
  exact h _ ha _ hb

/-- Bounds allowing later-length error. -/
def Floats (L : ℕ → Submodule ℚ X.space) (i : ℕ) : Prop :=
  (L i).baseChange ℂ ≤ X.hodge.W (-i) ⊓ X.hodge.F (-i) ⊔ (L (i+1)).baseChange ℂ

theorem float (hx : X.Honest) (hy : Y.Honest)
    {L : ℕ → Submodule ℚ X.space} {M : ℕ → Submodule ℚ Y.space}
    (al : Antitone L)
    {u} (hu : X.PairQ Y Y u)
    (mul : ∀ i j, ∀ x ∈ L i, ∀ y ∈ M j, u x y ∈ M (i+j))
    (gen : ∀ n (B : Submodule ℚ Y.space),
      (∀ x ∈ L 1, ∀ y ∈ M n, u x y ∈ B) → M (n+1) ≤ B)
    (base : Floats (X:=Y) M 0) (one : Floats (X:=X) L 1)
    (n : ℕ) :
    Floats (X:=Y) M n := by
  induction n with
  | zero => exact base
  | succ n ih =>
    rw [Floats, BC.bc_le]
    let B := Y.hodge.W (-(n+1:ℕ)) ⊓ Y.hodge.F (-(n+1:ℕ)) ⊔ (M (n+1+1)).baseChange ℂ
    suffices M (n+1) ≤ Submodule.comap (ExtQ.emb ℂ) (B.restrictScalars ℚ) from fun _ => @this _
    apply gen
    intro x xl y ym
    change ExtQ.emb ℂ (u x y) ∈ B
    rw [← ExtQ.ext₂_emb]
    have px := (ExtQ.emb_mem ℂ).mpr xl
    have py := (ExtQ.emb_mem ℂ).mpr ym
    obtain ⟨a,ha,a',ha',ea⟩ := Submodule.mem_sup.mp (one px)
    obtain ⟨b,hb,b',hb',eb⟩ := Submodule.mem_sup.mp (ih py)
    have qa : a ∈ (L 1).baseChange ℂ := by
      rw [eq_sub_iff_add_eq.mpr ea]
      exact sub_mem px ((Submodule.baseChange_mono _ (al (by omega : 1 ≤ 1+1))) ha')
    rw [← ea,map_add,LinearMap.add_apply]
    apply add_mem
    · rw [← eb,map_add]
      apply add_mem
      · apply Submodule.mem_sup_left
        rw [show (-(n+1:ℕ):ℤ) = -(1:ℕ) + -(n:ℤ) by omega]
        have h := hu.productQ hx hy hy
        exact ⟨h.w _ _ _ ha.1 _ hb.1,h.f _ _ _ ha.2 _ hb.2⟩
      · apply Submodule.mem_sup_right
        rw [show n+1+1 = 1+(n+1) by omega]
        exact pair_bc (X:=X) (Y:=Y) (Z:=Y) (mul _ _) _ qa _ hb'
    · apply Submodule.mem_sup_right
      rw [show n+1+1 = (1+1)+n by omega]
      exact pair_bc (X:=X) (Y:=Y) (Z:=Y) (mul _ _) _ ha' _ py

theorem floats_via (hx : X.Honest) (hy : Y.Honest)
    (L : ℕ → Submodule ℚ X.space) (i : ℕ) (s : X.StableQ (L i))
    {f} (hf : X.HomQ Y f) (full : Y.hodge.W (-i) = ⊤)
    (full' : Y.hodge.F (-i) = ⊤)
    (detect : ∀ x ∈ L i, f x = 0 → x ∈ L (i+1)) :
    Floats (X:=X) L i := by
  let Z := X.subQ _ s
  have hz : Z.Honest := hx.sub s
  have inc : Z.HomQ X (L i).subtype := s.subtype
  let v := f ∘ₗ (L i).subtype
  have vf : Z.HomQ Y v := hf.comp inc
  rw [Floats,BC.bc_le]
  intro x xe
  let z : L i := ⟨x,xe⟩
  obtain ⟨w,hw,e⟩ := ((vf.filteredQ hz hy).strong hz.good hy.good).lifts_wf (-i) (-i)
    (ExtQ.emb ℂ z) (by rw [full, full', top_inf_eq]; trivial)
  let j := (L i).subtype.baseChange ℂ
  rw [Submodule.mem_sup]
  refine ⟨j w,(inc.filteredQ hz hx).wf _ _ hw,j (ExtQ.emb ℂ z - w), ?_, ?_⟩
  · have load : v.ker ≤ (L (i+1)).comap (L i).subtype := fun a va => detect _ a.property va
    have big := Submodule.baseChange_mono ℂ load
    rw [BC.bc_ker,BC.bc_comap] at big
    apply big
    rw [LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr e.symm
  rw [map_sub,add_sub_cancel]
  exact ExtQ.baseChange_emb ..

theorem weight_of_floats (hx : X.Honest)
    (L : ℕ → Submodule ℚ X.space) (d : ℕ)
    (last : ∀ n, d < n → L n = ⊥)
    (h : ∀ i, Floats (X:=X) L i) (n : ℕ) :
    (L n).baseChange ℂ ≤ X.hodge.W (-n) ⊓ X.hodge.F (-d) := by
  induction n using WellFounded.induction (measure (d+1-·)).wf with
  | h n ih =>
    by_cases e : d < n
    · rw [last n e,Submodule.baseChange_bot]; exact bot_le
    apply (h n).trans
    rw [sup_le_iff]
    refine ⟨inf_le_inf le_rfl (hx.good.f_anti (by omega)),
      (ih (n+1) ?_).trans (inf_le_inf (hx.good.w_mono (by omega)) le_rfl)⟩
    show d+1-(n+1) < d+1-n
    omega

theorem lower (hx : X.Honest) (p : ℤ) (full : X.hodge.F p = ⊤)
    (i : ℤ) (hi : i < 2*p) :
    X.hodge.W i = ⊥ := by
  have deep : X.hodge.G p = ⊤ := by
    apply top_unique
    rintro v -
    induction v using ExtQ.induction_emb with
    | emb x =>
      rw [← ExtQ.changeV_emb (starRingEnd ℂ)]
      exact hx.bar.f p (by rw [full]; trivial)
    | add _ _ a b => exact add_mem a b
    | smul _ _ a => exact Submodule.smul_mem _ _ a
  obtain ⟨b,hb⟩ := hx.good.w_bot
  induction i using WellFounded.induction (measure (fun (i:ℤ) => (i-b).toNat)).wf with
  | h i ih =>
    apply bot_unique
    by_cases e : i ≤ b
    · exact (hx.good.w_mono e).trans_eq hb
    have step : (i - 1 - b).toNat < (i - b).toNat := by omega
    rw [← ih (i-1) step (by omega)]
    apply le_trans _ (hx.good.sep i p)
    have g : X.hodge.G (i+1-p) = ⊤ :=
      top_unique (deep ▸ hx.good.g_anti (by omega : i+1-p ≤ p))
    rw [g,full,sup_top_eq,top_inf_eq,top_inf_eq]

theorem seq_weight (hx : X.Honest) (hy : Y.Honest) (hu : U.Honest)
    {i p} (seq : X.SeqQ U Y i p) {w : ℤ}
    (wx : X.hodge.W w = ⊥) (wy : Y.hodge.W w = ⊥) :
    U.hodge.W w = ⊥ := by
  apply bot_unique
  intro u wu
  have := (seq.right.filteredQ hu hy).w _ wu
  rw [wy,Submodule.mem_bot] at this
  obtain ⟨x,rfl⟩ := (seq.bc_ex ℂ () u).mp this
  obtain ⟨z,wz,e⟩ := ((seq.left.filteredQ hx hu).strict hx.good hu.good).lifts_w _ _ wu
  rw [wx,Submodule.mem_bot] at wz
  rw [← e,wz,map_zero]
  exact zero_mem _

theorem killed (hx : X.Honest) (hy : Y.Honest)
    {L : Submodule ℚ X.space} {w}
    (wx : L.baseChange ℂ ≤ X.hodge.W w)
    (wy : Y.hodge.W w = ⊥)
    {f} (hf : X.HomQ Y f) :
    L ≤ f.ker := by
  intro x e
  have := (hf.filteredQ hx hy).w _ (wx ((ExtQ.emb_mem ℂ).mpr e))
  rw [ExtQ.baseChange_emb,wy,Submodule.mem_bot] at this
  exact ExtQ.emb_injective ℂ (this.trans (map_zero _).symm)

end Whole


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark
