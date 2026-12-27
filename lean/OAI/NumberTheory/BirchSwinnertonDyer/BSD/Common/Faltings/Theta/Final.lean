module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Integrality
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeComplex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap

/-!
Assembly of theta argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta

open Set Filter
local notation "J" => Fin 3

def Claim (A : AV ℚ) (i : Ω →ₐ[ℚ] ℂ) :=
  ∀ᶠ p : Nat.Primes in cofinite, ∀ L : AddSubgroup (A.pts Ω),
    (∀ x ∈ L, p.val • x = 0) →
    (∀ σ : Aut, ∀ x ∈ L, σ • x ∈ L) →
    ∃ f : (J → A.LieOver ℂ) →ₗ[ℂ] A.LieOver ℂ,
      (∀ X, (∀ j, A.expOver ℂ (X j) = 0) → A.expOver ℂ (f X) = 0) ∧
      (fun X => A.expOver ℂ (f X)) '' {X | ∀ j, p.val • A.expOver ℂ (X j) = 0} =
        A.mapPts i '' (L : Set _)

namespace Param

variable {R : Type} [CommRing R]

structure Space (W : Param R) where
  i : Ω →ₐ[ℚ] ℂ
  G : Gauge (A := W.A) W.Q
  E : Type
  [norm : NormedAddCommGroup E]
  [inn : InnerProductSpace ℂ E]
  l : E ≃ₗ[ℂ] (J → W.A.LieOver ℂ)
  h (x y : E) : inner ℂ y x = ∑ j, G.H (l x j) (l y j)

namespace Space

attribute [instance] norm inn

lemma exists_space (W : Param R) (i : Ω →ₐ[ℚ] ℂ) : ∃ S : Space W, S.i = i := by
  obtain ⟨G⟩ := exists_gauge (A := W.A) W.Q
  obtain ⟨E,n,u,l,h⟩ := G.model W.ample W.sym
  exact ⟨{ i := i, G := G, E := E, l := l, h := h }, rfl⟩

variable {W : Param R} (S : Space W)

instance : FiniteDimensional ℂ S.E := FiniteDimensional.of_injective S.l.toLinearMap S.l.injective

lemma chi (x y : S.E) : χ x y = ∏ j, (S.G.c (S.l x j) (S.l y j) : ℂ) := by
  simp [χ,Gauge.c,S.G.herm W.sym,S.h,← Complex.exp_sum,Finset.sum_sub_distrib]

local notation "e" => W.A.expOver ℂ
local notation "C" => J → W.A.pts ℂ
local notation "B" => J → W.A.pts Ω

def exp : S.E →+ (C) where
  toFun x := e ∘ (S.l x)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

lemma cov : ∃ r, 0 < r ∧ cover S.exp.ker r := by
  obtain ⟨a,ha⟩ := bmod (A := W.A) continuous_norm
  let L := S.l.symm.toLinearMap.toContinuousLinearMap
  refine ⟨‖L‖ * max a 0 + 1, by positivity, fun x ↦ ?_⟩
  choose y hy byn using fun j ↦ ha (S.l x j)
  refine ⟨x - S.l.symm y, ?_, ?_⟩
  · rw [AddMonoidHom.mem_ker,map_sub,sub_eq_zero]
    change e ∘ _ = e ∘ _
    rw [LinearEquiv.apply_symm_apply]
    exact funext fun j ↦ (hy j).symm
  rw [sub_sub_cancel]
  exact (L.le_opNorm_of_le (pi_norm_le_iff_of_nonneg (le_max_right a 0) |>.mpr
    fun j ↦ (byn j).trans (le_max_left ..))).trans (le_add_of_nonneg_right zero_le_one)

lemma fin (n : ℕ) (hn : 0 < n) (A : AV ℚ) :
    {x : A.pts Ω | n • x = 0}.Finite := by
  have : NeZero n := ⟨hn.ne'⟩
  exact finite_coe_iff.mp (A.finite_ntors (algebraMap ℚ Ω) n)

lemma inj : Function.Injective (W.A.mapPts S.i) :=
  W.A.map_injective_sep S.i.injective _

def f (x : S.E) := ∏ j, S.G.theta W.t (S.l x j)

lemma theta : IsTheta S.f := by
  constructor
  · have eq (x : S.E) : (↑‖x‖ : ℂ)^2 = inner ℂ x x := by rw [inner_self_eq_norm_sq_to_K]; rfl
    simp only [Complex.ofReal_exp,Complex.ofReal_pow,eq,S.h,Complex.exp_sum,f,
      ← Finset.prod_mul_distrib]
    simp only [Fin.prod_univ_three]
    have d (j : J) := (S.G.gaussian W.t).comp
      (((LinearMap.proj j).comp S.l.toLinearMap).toContinuousLinearMap.differentiable)
    exact ((d 0).mul (d 1)).mul (d 2)
  · obtain ⟨r,hr⟩ := S.G.bdd_theta W.t
    exact ⟨∏ _j : J, r, fun x ↦ by
      rw [f,norm_prod]; exact Finset.prod_le_prod₀ (by intros; positivity) (fun _ _ ↦ hr _)⟩

def base : Base S.E (B) (C) where
  exp := S.exp
  emb :=
    { toFun := fun x ↦ W.A.mapPts S.i ∘ x
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  surj x := by
    choose y hy using fun j ↦ W.A.surjective_expOver_complex (x j)
    refine ⟨S.l.symm y,?_⟩
    change e ∘ _ = x
    rw [LinearEquiv.apply_symm_apply]
    exact funext hy
  inj _ _ h := funext fun j ↦ S.inj (congrFun h j)
  tors n hn x hx := by
    have : NeZero n := ⟨hn.ne'⟩
    choose y hy using fun j ↦ (W.A.bijective_ntors_map S.i.toRingHom
      S.i.comp_algebraMap n).2 ⟨x j,congrFun hx j⟩
    exact ⟨fun j ↦ (y j).val, funext fun j ↦ congrArg Subtype.val (hy j)⟩
  fin n hn := (Set.Finite.pi' (fun _ ↦ fin n hn W.A)).subset (fun _ h j ↦ congrFun h j)
  i := S.i
  act := DistribMulAction.toAddEquiv _
  one x := one_smul Aut x
  cov := S.cov
  int x hx y hy := by
    rw [S.chi]
    exact Finset.prod_eq_one fun j _ ↦
      congrArg Units.val (S.G.integral _ _ (congrFun hx j) (congrFun hy j))
  f := S.f
  theta := S.theta
  per d hd := by
    funext x
    rw [T,S.chi,f,f,add_comm,map_add,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Pi.add_apply,S.G.period _ _ _ (congrFun hd j),← mul_assoc,← Units.val_mul,
      mul_inv_cancel,Units.val_one,one_mul]
  nz := Finset.prod_ne_zero_iff.mpr (fun j _ ↦ by simpa using W.theta_ne S.G)

variable {p : Nat.Primes} (d : W.Input p)

def Z (z : d.L) := (W.A.surjective_expOver_complex (W.A.mapPts S.i z.val)).choose

lemma rep (z) : e (S.Z d z) = W.A.mapPts S.i z.val :=
  (W.A.surjective_expOver_complex _).choose_spec

lemma kill (z) : p.val • e (S.Z d z) = 0 := by rw [S.rep]; exact map_kill (d.kill _) _

def t (z : d.L) := S.l.symm (fun j ↦ d.a j • S.Z d z)

lemma iso (z w) : χ (S.t d z) (S.t d w) = 1 := by
  have dbl (n : ℕ) (x y) :
      (S.G.c (n • x) (n • y) : ℂ) = (S.G.c x y : ℂ) ^ (n^2) := by
    rw [S.G.c_smul,← mul_smul,← sq,S.G.c_smul_right,Units.val_pow_eq_pow_val]
  rw [S.chi,t,t,S.l.apply_symm_apply,S.l.apply_symm_apply]
  simp only [dbl, Finset.prod_pow_eq_pow_sum]
  obtain ⟨n,hn⟩ := d.size
  rw [← Recipe.size,hn,pow_mul,← dbl,S.G.integral _ _
    (by rw [map_nsmul,S.kill]) (by rw [map_nsmul,S.kill]),Units.val_one,one_pow]

def δ : d.L →+ (C) where
  toFun z j := d.a j • W.A.mapPts S.i z.val
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [smul_add]

lemma fst (z) : S.δ d z 0 = W.A.mapPts S.i z.val := by
  change d.a 0 • W.A.mapPts S.i z.val = _
  rw [d.a0,one_smul]

def shift : Shift S.base p where
  Z := d.L
  t := S.t d
  δ := S.δ d
  inj z w h := Subtype.ext (S.inj (by rw [← S.fst, ← S.fst,h]))
  lift z := by
    change e ∘ S.l (S.t d z) = _
    rw [t,S.l.apply_symm_apply]
    funext j
    rw [Function.comp_apply,map_nsmul,S.rep]
    rfl
  kill z := by
    rw [← map_nsmul,show p.val • z = 0 from Subtype.ext (d.kill z),map_zero]
  iso := S.iso d

lemma eval_num {m : ℕ} {y : (B)} (hy : m^2 • y = 0) {Y : S.E}
    (h : e ∘ S.l Y = W.A.mapPts S.i ∘ y) :
    S.i (d.num m y) = (S.shift d).g ((p.val*m) • Y)^2 := by
  rw [Input.num,map_div₀,map_pow,map_natCast, d.map_total hy, (S.shift d).g_sq]
  apply congrArg (fun u : ℂ ↦ u^2 / (Fintype.card d.L : ℂ))
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  have hY : m^2 • (e ∘ S.l Y) = 0 := by rw [h]; exact comp_kill hy _
  change _ = T (S.t d z) S.f _
  rw [← h, ← S.rep, S.G.term_eval _ _ _ _ d.dvd _ _ hY (S.kill d z),
    T,S.chi,f,t,map_add,S.l.apply_symm_apply,map_nsmul,add_comm _ ((p.val*m) • S.l Y),
    ← Finset.prod_mul_distrib]
  rfl

lemma arith (int : W.Integral p) : (S.shift d).Arith := by
  intro m _ b hb
  refine ⟨d.num m b,int d m b hb,fun σ Y h ↦ ?_⟩
  rw [d.galois hb]
  have hy : m^2 • (σ • b) = 0 := map_kill hb (S.base.act σ).toAddMonoidHom
  exact S.eval_num d hy h

lemma claim : Claim W.A S.i := by
  filter_upwards [S.base.neighbor,W.eventually_integral,eventually_large 4]
    with p hn int hp L hL hs
  have hfin : (L : Set _).Finite := (fin _ p.2.pos W.A).subset (fun _ h ↦ hL _ h)
  let : Fintype L := hfin.fintype
  obtain ⟨a,a0,size⟩ := column p hp
  let d : W.Input p :=
    { a := a, a0 := a0, size := size, L := L, kill := fun z ↦ hL _ z.property, stable := hs }
  obtain ⟨u,hu,im⟩ := hn (S.shift d) (S.arith d int)
  let f := (LinearMap.proj 0).comp ((S.l.toLinearMap.comp u).comp S.l.symm.toLinearMap)
  have eq X : e (f X) = S.base.exp (u (S.l.symm X)) 0 := rfl
  refine ⟨f, ?_, ?_⟩
  · intro X h
    rw [eq,(S.base.mem.mp (hu _ ?_))]
    · rfl
    · change e ∘ S.l _ = 0
      rw [S.l.apply_symm_apply]
      exact funext h
  · have hz (z : (S.shift d).Z) :
        (S.shift d).δ z 0 = W.A.mapPts S.i (show d.L from z).val := S.fst d z
    apply Subset.antisymm
    · rintro _ ⟨X,h,rfl⟩
      have hX : p.val • S.base.exp (S.l.symm X) = 0 := by
        change p.val • (e ∘ S.l _) = 0
        rw [S.l.apply_symm_apply]
        exact funext h
      obtain ⟨z,hz'⟩ := im.le (mem_image_of_mem _ hX)
      exact ⟨_,(show d.L from z).property, (hz z).symm.trans (congrFun hz' 0)⟩
    · rintro _ ⟨z,h,rfl⟩
      obtain ⟨Y,hY,eqY⟩ := im.ge (mem_range_self (show d.L from ⟨z,h⟩))
      refine ⟨S.l Y,fun _ ↦ congrFun hY _, (eq _).trans ?_⟩
      rw [S.l.symm_apply_apply]
      exact (congrFun eqY 0).trans (hz _)

end Space
end Param

open CategoryTheory

lemma Claim.iso {A B : AV ℚ} {i} (h : Claim A i) (e : A.toGS ≅ B.toGS) : Claim B i := by
  filter_upwards [h] with p hp L hL hs
  obtain ⟨f,hf,im⟩ := hp (L.map (e.inv.onPts Ω))
    (by rintro _ ⟨z,hz,rfl⟩; exact map_kill (hL _ hz) _)
    (by rintro σ _ ⟨z,hz,rfl⟩; exact ⟨_,hs σ _ hz,e.inv.onPts_smul σ _⟩)
  let l : (J → B.LieOver ℂ) →ₗ[ℂ] (J → A.LieOver ℂ) :=
    LinearMap.pi (fun j ↦ (e.inv.lieOver ℂ).comp (LinearMap.proj j))
  let g := (e.hom.lieOver ℂ).comp (f.comp l)
  have eq X : B.expOver ℂ (g X) = e.hom.onPts ℂ (A.expOver ℂ (f (l X))) :=
    (e.hom.onPts_expOver _).symm
  have eq' X j : A.expOver ℂ (l X j) = e.inv.onPts ℂ (B.expOver ℂ (X j)) :=
    (e.inv.onPts_expOver _).symm
  have recovery z : e.hom.onPts ℂ (A.mapPts i (e.inv.onPts Ω z)) = B.mapPts i z := by
    rw [← e.inv.onPts_mapPts]
    unfold GS.NatHom.onPts
    rw [← GS.comp_app,e.inv_hom_id]
    rfl
  refine ⟨g,fun X hX ↦ ?_,Subset.antisymm ?_ ?_⟩
  · rw [eq,hf _ (fun j ↦ by rw [eq',hX,map_zero]),map_zero]
  · rintro _ ⟨X,hX,rfl⟩
    have hl (j) : p.val • A.expOver ℂ (l X j) = 0 := by rw [eq']; exact map_kill (hX j) _
    obtain ⟨_,⟨z,hz,rfl⟩,eX⟩ := im.le (mem_image_of_mem _ hl)
    exact ⟨z,hz,(recovery z).symm.trans ((congrArg _ eX).trans (eq X).symm)⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨Y,hY,y⟩ := im.ge (mem_image_of_mem _ ⟨z,hz,rfl⟩)
    let X j := e.hom.lieOver ℂ (Y j)
    have : l X = Y := funext fun j ↦ by
      change ((e.inv.lieOver ℂ).comp (e.hom.lieOver ℂ)) (Y j) = _
      rw [← GS.comp_lieOver,e.hom_inv_id]
      rfl
    refine ⟨X,fun j ↦ ?_, (eq X).trans ?_⟩
    · unfold X; rw [← e.hom.onPts_expOver]; exact map_kill (hY j) _
    rw [this]
    exact (congrArg _ y).trans (recovery z)

lemma final_claim (A : AV ℚ) (i : Ω →ₐ[ℚ] ℂ) : Claim A i := by
  obtain ⟨R,_,W,⟨e⟩⟩ := Param.exists_param A
  obtain ⟨S,rfl⟩ := Param.Space.exists_space W i
  exact S.claim.iso e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta
