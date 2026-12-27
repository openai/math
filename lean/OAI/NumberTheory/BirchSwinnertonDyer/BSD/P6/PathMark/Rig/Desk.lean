module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig.Console.Tune
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig.Sheet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Ops

/-!
# Cone-action criterion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig

open Plate Cord Function
open scoped TensorProduct

open ExtQ Console

variable {G : Mesh} {m : ℤ} {b : Beat m}
variable {A B : Cord G} {cap : FMap A B}

structure Desk (S : Sheet b cap) (Z : Cord G) where
  e : FSec Z
  i : FMap A Z
  pr : FMap Z B
  hom_i : A.Hom Z i
  hom_pr : Z.Hom B pr
  inj v : Injective (i v)
  unit v : pr v (e v) = S.e v
  comp v x : pr v (i v x) = cap v x

namespace Desk

variable {S : Sheet b cap} {Z : Cord G} (d : Desk S Z)

lemma splinter (v) : ∃ g : Z v →ₗ[ℚ] A v, g ∘ₗ d.i v = LinearMap.id :=
  LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr (d.inj v))

def r (v) := (d.splinter v).choose

lemma ri (v p) : d.r v (d.i v p) = p :=
  DFunLike.congr_fun (d.splinter v).choose_spec p

lemma span (v p) : d.i v p =
    comb (fun x => d.i v (S.L x v (S.e v))) (fun x => S.c x v p) := by
  conv_lhs => rw [S.total v p]
  simp only [map_sum,map_smul,comb]

def console : Console b Z where
  e := d.e
  L x v := d.i v ∘ₗ S.L x v ∘ₗ d.pr v
  blocked v z := (d.pr v).baseChange ℂ z = 0
  hush h x := by
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp,
      LinearMap.comp_apply,LinearMap.comp_apply,h,map_zero,map_zero]
  c v x := S.c x v ∘ₗ d.r v
  hom x := d.hom_i.comp ((S.hom x).comp (d.hom_pr.twist _))
  dual v x y := by simp [unit,ri,S.dual]
  leading v x y z h := by
    simp only [LinearMap.comp_apply,ri,comp,unit]
    exact S.leading v h
  image v y p := by
    simp only [LinearMap.comp_apply,ri,unit]
    exact d.span ..

lemma V (v x) : d.console.V v x = d.i v (S.V v x) := by
  simp [console,Console.V,unit,Sheet.V]

lemma spanned (v z) (h : z ∈ Set.range (d.i v)) :
    z = comb (d.console.V v) (fun x => d.console.c v x z) := by
  obtain ⟨p,rfl⟩ := h
  simp only [comb,Console.V,console,LinearMap.comp_apply,ri,unit]
  exact d.span ..

lemma moves {v} (f : Module.End ℚ (Z v))
    {fa fb} (h : S.Steps v fa fb)
    (p : ∀ z, f (d.i v z) = d.i v (fa z))
    (q : ∀ z, d.pr v (f z) = fb (d.pr v z))
    (r : ∀ z, f z - z ∈ Set.range (d.i v)) :
    d.console.Moves v (f - LinearMap.id) := by
  refine ⟨?_,fun z => d.spanned _ _ (r z)⟩
  intro y z
  simp only [console,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
    p,h y,q,map_sub]

@[elab_as_elim] private theorem match_pair {H K L : Type}
    [AddCommGroup H] [Module ℚ H] [AddCommGroup K] [Module ℚ K]
    [AddCommGroup L] [Module ℚ L]
    {P : ℂ ⊗[ℚ] H → ℂ ⊗[ℚ] K → Prop} (f : H →ₗ[ℚ] L) (g : K →ₗ[ℚ] L)
    (x y) (h : f.baseChange ℂ x = g.baseChange ℂ y)
    (init : ∀ x y, f x = g y → P (emb ℂ x) (emb ℂ y))
    (add : ∀ x y x' y', P x y → P x' y' → P (x+x') (y+y'))
    (smul : ∀ (a : ℂ) x y, P x y → P (a • x) (a • y)) :
    P x y := by
  let e := TensorProduct.prodRight ℚ ℂ ℂ H K
  have e0 (p) : e (emb ℂ p) = (emb ℂ p.1,emb ℂ p.2) :=
    TensorProduct.prodRight_tmul ..
  let u := f.coprod (-g)
  have formula z : u.baseChange ℂ z =
      f.baseChange ℂ (e z).1 - g.baseChange ℂ (e z).2 := by
    induction z using induction_emb with
    | emb p => simp [u,e0,sub_eq_add_neg]
    | add a b ha hb => simp only [map_add,ha,hb,Prod.fst_add,Prod.snd_add]; abel
    | smul a x hx => simp [hx,smul_sub]
  let i := u.ker.subtype.baseChange ℂ
  have : e.symm (x,y) ∈ i.range := by
    unfold i
    rw [BC.range_bc_subtype,BC.bc_ker,LinearMap.mem_ker,formula]
    simp [h]
  obtain ⟨t,ht⟩ := this
  suffices ∀ z, P (e (i z)).1 (e (i z)).2 by simpa [ht] using this t
  intro z
  induction z using induction_emb with
  | emb a =>
    unfold i
    rw [baseChange_emb,e0]
    apply init
    apply sub_eq_zero.mp
    rw [sub_eq_add_neg]
    exact a.property
  | add a b ha hb => rw [map_add,map_add]; exact add _ _ _ _ ha hb
  | smul a x hx => rw [map_smul,map_smul]; exact smul _ _ _ hx

variable {P T U W : Cord G} {ι : FMap W U} {π : FMap U (Cord.unit G)}

/-- The only mixed-info condition. -/
def Trills (roof : FMap Z T) (j : FMap W T)
    (test : FForm W P) (k : ℚ) (f : Act P Z) : Prop :=
  ∀ v z y, roof v z = j v y →
    ∃ z', z - z' ∈ Set.range (d.i v) ∧ d.pr v z' = 0 ∧
      ∀ p, f v z' p = (k * test v y p) • d.i v (S.V v b.star)

variable {d} {roof : FMap Z T} {j : FMap W T}
    {test : FForm W P} {k : ℚ} {f : Act P Z}

private lemma trills_C (h : d.Trills roof j test k f)
    (v z y) (hzy : (roof v).baseChange ℂ z = (j v).baseChange ℂ y) :
    ∃ a : b.X → ℂ,
      (d.pr v).baseChange ℂ (z - comb (d.console.VC v) a) = 0 ∧
      ∀ p, ext₂ ℂ (f v) (z - comb (d.console.VC v) a) p =
        (k * aug ℂ (ext₂ ℂ (test v) y p)) • d.console.VC v b.star := by
  refine match_pair _ _ z y hzy ?_ ?_ ?_
  · intro z y e
    obtain ⟨z',r,pr,ff⟩ := h v z y e
    let a : b.X → ℂ := fun x => d.console.c v x (z - z')
    have span : emb ℂ (z - z') = comb (d.console.VC v) a := by
      conv_lhs => rw [d.spanned v _ r]
      simp only [comb,a,VC,map_sum,map_smul,Rat.cast_smul_eq_qsmul]
    refine ⟨a,?_⟩
    rw [← span,map_sub (emb ℂ),sub_sub_cancel]
    constructor
    · simp [pr]
    · intro p
      induction p using induction_emb with
      | emb p =>
        rw [ext₂_emb,ext₂_emb,ff,aug_emb,VC,V,map_smul,← Rat.cast_mul,Rat.cast_smul_eq_qsmul]
      | add a b ha hb => rw [map_add,map_add,map_add,ha,hb,mul_add,add_smul]
      | smul r x hx =>
        rw [map_smul,map_smul,map_smul,hx,smul_eq_mul,mul_left_comm _ r,mul_smul r]
  · rintro z y z' y' ⟨a,k,p⟩ ⟨b,l,q⟩
    refine ⟨a+b,?_⟩
    rw [show comb (d.console.VC v) (a+b) = comb (d.console.VC v) a + comb (d.console.VC v) b by
      simp only [comb,Pi.add_apply,add_smul,Finset.sum_add_distrib]]
    rw [add_sub_add_comm]
    constructor
    · rw [map_add,k,l,add_zero]
    · intro r
      simp only [map_add,LinearMap.add_apply,p,q,mul_add,add_smul]
  · rintro r z y ⟨a,k,p⟩
    refine ⟨r • a,?_⟩
    rw [show comb (d.console.VC v) (r • a) = r • comb (d.console.VC v) a by
      simp only [comb,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]]
    rw [← smul_sub]
    constructor
    · rw [map_smul,k,smul_zero]
    · intro t
      simp only [map_smul,LinearMap.smul_apply,p,smul_eq_mul]
      rw [mul_left_comm _ r,mul_smul r]

theorem audible {u : FMap U T} (s : Split ι π) {μ : Dimple P}
    (hom : Z.Hom T roof) (hu : U.Hom T u)
    (e : ∀ v, roof v (d.e v) = u v (s.sec v))
    (tr : d.Trills roof (fun v => u v ∘ₗ ι v) test k f)
    (mv : ∀ v p, d.console.Moves v ((f v).flip p))
    (assoc : ∀ v z p r, f v z (μ v p r) = f v (f v z p) r)
    (pair : Z.Pair P Z f)
    (sep : ∀ v, ∃ g : G.E v v, Injective (χ g)) :
    Audible b μ (s.hue test k) := by
  suffices d.console.Sound μ (s.hue test k) f by exact this.audible sep
  refine ⟨mv,assoc,pair,?_⟩
  intro v w g
  have h : (roof w).baseChange ℂ (d.console.diff g) =
      (u w ∘ₗ ι w).baseChange ℂ (s.block g) := by
    unfold diff
    rw [map_sub,hom.comm,LinearMap.baseChange_comp,LinearMap.comp_apply,s.left,
      map_sub,hu.comm]
    change T.fly g ((roof v).baseChange ℂ (emb ℂ (d.e v))) -
      (roof w).baseChange ℂ (emb ℂ (d.e w)) = _
    simp only [baseChange_emb,e]
  obtain ⟨a,h₁,h₂⟩ := trills_C tr w _ _ h
  exact ⟨a,h₁,fun p => h₂ _⟩

end Desk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Rig
