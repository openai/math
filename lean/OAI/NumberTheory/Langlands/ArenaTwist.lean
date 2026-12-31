module

public import OAI.NumberTheory.Langlands.Arena.Basic
public import OAI.NumberTheory.Langlands.PTensor.FiniteSlice
public import OAI.NumberTheory.Langlands.PTensor.Monoidal

/-!
# Graded spaces with coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.CGrade

open PTensor

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  (g : CGrade V) (h : CGrade W)

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

variable (E)

/-- Tensor in degree zero from the left. -/
def twist : CGrade (E ⊗π[ℂ] V) where
  height := g.height
  scale t := map (.id _ _) (g.scale t)
  generates P closed homog add x := by
    induction x with
    | closed => exact closed
    | add => exact add _ _ ‹_› ‹_›
    | tmul a v =>
      induction v using g.induction with
      | homog i v h1 h2 hv =>
        refine homog i _ h1 h2 fun t => ?_
        simp [hv t]
      | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy

variable {g h E} {i : ℤ}

lemma Homog.twist {v} (hv : g.Homog i v) (a : E) :
    (g.twist E).Homog i (a ⊗πₜ[ℂ] v) := by
  intro t; simp [CGrade.twist, hv t]

lemma scale_twist (t) :
    (g.twist E).scale t = map (.id _ _) (g.scale t) := rfl

lemma pres_tmul (a : E) :
    g.Pres (g.twist E) (tmul ℂ a) := fun _ _ hv => hv.twist a

lemma proj_twist (i) :
    (g.twist E).proj i = map (.id _ _) (g.proj i) := by
  ext a v
  simp [(pres_tmul (g := g) a).proj]

@[elab_as_elim]
lemma Homog.twist_induction {P : E ⊗π[ℂ] V → Prop}
    {x} (hx : (g.twist E).Homog i x)
    (closed : IsClosed {x | P x})
    (tmul : ∀ a v, g.Homog i v → P (a ⊗πₜ[ℂ] v))
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  rw [← hx.proj_self,proj_twist]
  clear hx
  induction x with
  | closed => exact closed.preimage (map _ _).continuous
  | tmul => rw [map_tmul]; exact tmul _ _ (g.homog_proj _ _)
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy

lemma Pres.twist {σ : ℂ →+* ℂ} [RingHomIsometric σ]
    {f : V →SL[σ] W} (hf : g.Pres h f)
    (u : E →SL[σ] F) :
    (g.twist E).Pres (h.twist F) (map u f) := by
  intro i x hx
  refine hx.twist_induction (((h.twist F).isClosed i).preimage (map u f).continuous)
    (fun a v hv => ?_) (fun x y hx hy => ?_)
  · rw [map_tmul]; exact (hf hv).twist _
  · rw [map_add]; exact hx.add hy

section
variable [CompleteSpace V]

lemma pres_leftSlice (l : E →L[ℂ] ℂ) :
    (g.twist E).Pres g (leftSlice l) := by
  refine pres_of_eq fun t x => ?_
  rw [scale_twist,leftSlice_map]; rfl

lemma homog_twist_iff [FiniteDimensional ℂ E] {x} :
    (g.twist E).Homog i x ↔ ∀ l, g.Homog i (leftSlice l x) := by
  refine ⟨fun hx l => pres_leftSlice l hx, fun hx t => leftSlice_ext fun l => ?_⟩
  rw [map_smul, ← (pres_leftSlice (g := g) l).eq,hx l]

end
variable (g E)

/-- Identification with a tensor product of degree components. -/
def twistPiece (i : ℤ) :
    (E ⊗π[ℂ] g.piece i) ≃L[ℂ] (g.twist E).piece i := by
  let f := map (ContinuousLinearMap.id ℂ E) (Submodule.subtypeL (g.piece i))
  have hmem (x) : (g.twist E).Homog i (f x) := by
    induction x with
    | closed => exact ((g.twist E).isClosed i).preimage f.continuous
    | tmul a v =>
      simp only [f,map_tmul]
      exact Homog.twist (g := g) v.prop a
    | add _ _ hx hy => rw [map_add]; exact hx.add hy
  let r := map (ContinuousLinearMap.id ℂ E) (g.coord i)
  refine ContinuousLinearEquiv.equivOfInverse' (f.codRestrict _ hmem)
    (r.comp (Submodule.subtypeL _)) ?_ ?_
  · refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
    have he : f.comp r = (g.twist E).proj i := by
      rw [proj_twist]; ext; simp [f,r]
    exact (DFunLike.congr_fun he x.val).trans
      (Homog.proj_self (g := g.twist E) (i := i) x.prop)
  · change r.comp f = _
    ext a v
    have : g.coord i v.val = v := Subtype.ext (Homog.proj_self (g := g) v.prop)
    simp [r,f,this]

lemma twistPiece_val (x) :
    (g.twistPiece E i x : E ⊗π[ℂ] V) = map (.id _ _) (Submodule.subtypeL _) x := rfl

lemma twistPiece_symm (x) :
    (g.twistPiece E i).symm x = map (.id _ _) (g.coord i) x.val := rfl

end OAI.NumberTheory.Langlands.CGrade

namespace OAI.NumberTheory.Langlands.Arena

open PTensor

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

variable (A : Arena)

/-- Product combined with a coefficient pairing. -/
def prodTwist (f : E →L[ℂ] F →L[ℂ] G) :
    E ⊗π[ℂ] A →L[ℂ] F ⊗π[ℂ] A →L[ℂ] G ⊗π[ℂ] A :=
  zip f A.mul

variable (f : E →L[ℂ] F →L[ℂ] G)

@[simp] lemma prodTwist_tmul (a x b y) :
    A.prodTwist f (a ⊗πₜ[ℂ] x) (b ⊗πₜ[ℂ] y) =
      f a b ⊗πₜ[ℂ] (x*y) :=
  zip_tmul_tmul ..

lemma prodTwist_homog {i j x y}
    (hx : (A.gr.twist E).Homog i x) (hy : (A.gr.twist F).Homog j y) :
    (A.gr.twist G).Homog (i+j) (A.prodTwist f x y) := by
  refine hx.twist_induction (((A.gr.twist G).isClosed _).preimage (by fun_prop))
    (fun a x hx => ?_) (fun _ _ h k => ?_)
  · refine hy.twist_induction (((A.gr.twist G).isClosed _).preimage (by fun_prop))
      (fun b y hy => ?_) (fun _ _ h k => ?_)
    · rw [prodTwist_tmul]; exact (A.homog_mul hx hy).twist _
    · rw [map_add]; exact h.add k
  · rw [map_add, add_apply]; exact h.add k

lemma prodTwist_natural
    {E' F' G' : Type}
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [NormedAddCommGroup F'] [NormedSpace ℂ F']
    [NormedAddCommGroup G'] [NormedSpace ℂ G']
    (f' : E' →L[ℂ] F' →L[ℂ] G')
    {σ : ℂ →+* ℂ} [RingHomIsometric σ]
    {A' : Arena} (s : SHom σ A A')
    (u : E →SL[σ] E') (v : F →SL[σ] F') (w : G →SL[σ] G')
    (h : ∀ a b, w (f a b) = f' (u a) (v b)) (x y) :
    map w s.L (A.prodTwist f x y) =
      A'.prodTwist f' (map u s.L x) (map v s.L y) := by
  induction x with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ hx hy => simp [hx,hy]
  | tmul a x =>
    induction y with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ hx hy => simp [hx,hy]
    | tmul b y => simp [h]

end OAI.NumberTheory.Langlands.Arena
