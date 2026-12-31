module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Ladder.Intertwine

/-!
# Uniqueness for simple highest modules
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open Function
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {s : Set H} {c : H → H} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Ladder
variable {L : Ladder s c V} {x m : H} {v : V}

variable {W : Type} [AddCommGroup W] [Module ℂ W] {M : Ladder s c W} {w : W}

def prod (L : Ladder s c V) (M : Ladder s c W) : Ladder s c (V × W) where
  ht x := (L.ht x).prodMap (M.ht x)
  up a := (L.up a).prodMap (M.up a)
  dn a := (L.dn a).prodMap (M.dn a)
  ht_up x a z := Prod.ext (L.ht_up x a z.1) (M.ht_up x a z.2)
  ht_dn x a z := Prod.ext (L.ht_dn x a z.1) (M.ht_dn x a z.2)
  diag a z := Prod.ext (L.diag a z.1) (M.diag a z.2)
  off ne z := Prod.ext (L.off ne z.1) (M.off ne z.2)

theorem High.prod (hv : L.High m v) (hw : M.High m w) :
    (L.prod M).High m (v,w) where
  wt x := Prod.ext (hv.wt x) (hw.wt x)
  up a := Prod.ext (hv.up a) (hw.up a)


theorem Respects.bijective {f : V →ₗ[ℂ] W} (r : L.Respects M f)
    (sL : L.Simple) (sM : M.Simple) (nz : f v ≠ 0) : Bijective f := by
  constructor
  · rw [← LinearMap.ker_eq_bot]
    refine (sL _ (r.comap (S := ⊥) ⟨by simp,by simp,by simp⟩)).resolve_right ?_
    intro e
    exact nz (show v ∈ (⊥ : Submodule ℂ W).comap f from e.symm ▸ Submodule.mem_top)
  · rw [← LinearMap.range_eq_top,← Submodule.map_top]
    refine (sM _ (r.map (S := ⊤) ⟨by simp,by simp,by simp⟩)).resolve_left ?_
    intro e
    exact nz (show f v ∈ (⊥ : Submodule ℂ W) from e ▸ ⟨v,Submodule.mem_top,rfl⟩)

theorem unique (hx : Strict s x) (sL : L.Simple) (sM : M.Simple)
    (hv : L.High m v) (hw : M.High m w) (nz : v ≠ 0) (nz' : w ≠ 0) :
    ∃ e : V ≃ₗ[ℂ] W, L.Respects M e ∧ e v = w := by
  let S := (L.prod M).down {(v,w)}
  have z : (v,w) ∈ S := (L.prod M).mem_down rfl
  have st := (hv.prod hw).stable
  have r : M.Respects (L.prod M) (LinearMap.inr ℂ V W) :=
    ⟨fun x y => Prod.ext (map_zero (L.ht x)).symm rfl,
     fun a y => Prod.ext (map_zero (L.up a)).symm rfl,
     fun a y => Prod.ext (map_zero (L.dn a)).symm rfl⟩
  have ker : S.comap (LinearMap.inr ℂ V W) = ⊥ := by
    refine (sM _ (r.comap st)).resolve_right ?_
    intro e
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp ((hv.prod hw).wt.top hx (r.weight hw.wt)
      (show w ∈ S.comap (LinearMap.inr ℂ V W) from e.symm ▸ Submodule.mem_top))
    have : a • v = 0 := congrArg Prod.fst eq
    obtain rfl := (smul_eq_zero.mp this).resolve_right nz
    rw [zero_smul] at eq
    exact nz' (congrArg Prod.snd eq.symm)
  let f := LinearMap.fst ℂ V W
  have rf : (L.prod M).Respects L f := ⟨by intros; rfl,by intros; rfl,by intros; rfl⟩
  have bi : Bijective (f ∘ₗ S.subtype) := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨⟨u,y⟩,h⟩ (e : u = 0)
      subst u
      have : y ∈ S.comap (LinearMap.inr ℂ V W) := h
      rw [ker] at this
      exact Subtype.ext (Prod.ext rfl this)
    · have : S.map f = ⊤ :=
        (sL _ (rf.map st)).resolve_left fun e =>
          nz (show v ∈ (⊥ : Submodule ℂ V) from e ▸ ⟨_,z,rfl⟩)
      intro u
      obtain ⟨p,hp,h⟩ := (show u ∈ S.map f from this.symm ▸ Submodule.mem_top)
      exact ⟨⟨p,hp⟩,h⟩
  let g := LinearEquiv.ofBijective _ bi
  let F := LinearMap.snd ℂ V W ∘ₗ S.subtype ∘ₗ g.symm.toLinearMap
  have mem (u : V) : (u,F u) ∈ S := by
    rw [show (u,F u) = (g.symm u).1 from Prod.ext (g.apply_symm_apply u).symm rfl]
    exact (g.symm u).2
  have val {u y} (h : (u,y) ∈ S) : F u = y :=
    congrArg (fun t : S => t.1.2) (g.symm_apply_apply ⟨_,h⟩)
  have resp : L.Respects M F :=
    ⟨fun x u => val (st.ht x (mem u)),
      fun a u => val (st.up a (mem u)),fun a u => val (st.dn a (mem u))⟩
  have ne : F v ≠ 0 := by rwa [val z]
  exact ⟨LinearEquiv.ofBijective F (resp.bijective sL sM ne),resp,val z⟩

variable {H' : Type} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
  {s' : Set H'} {c' : H' → H'}

/-- A simple-generator change of variables. -/
structure Key (s : Set H) (c : H → H) (s' : Set H') (c' : H' → H') where
  d : H ≃ₗ[ℝ] H'
  root : s ≃ s'
  root_d (a) (y : H) : ⟪(root a:H'),d y⟫ = ⟪(a:H),y⟫
  coroot (a : s) : d (c a) = c' (root a)

namespace Key
variable (k : Key s c s' c') {L' : Ladder s' c' V}

def pull (L' : Ladder s' c' V) : Ladder s c V where
  ht x := L'.ht (k.d x)
  up a := L'.up (k.root a)
  dn a := L'.dn (k.root a)
  ht_up x a v := by rw [L'.ht_up,k.root_d]
  ht_dn x a v := by rw [L'.ht_dn,k.root_d]
  diag a v := by rw [L'.diag,k.coroot]
  off ne := L'.off (k.root.injective.ne ne)

theorem simple (h : L'.Simple) : (k.pull L').Simple := by
  intro S st
  apply h
  constructor
  · intro x; obtain ⟨x,rfl⟩ := k.d.surjective x; exact st.ht x
  · intro a; obtain ⟨a,rfl⟩ := k.root.surjective a; exact st.up a
  · intro a; obtain ⟨a,rfl⟩ := k.root.surjective a; exact st.dn a

end Key
end Ladder
end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
