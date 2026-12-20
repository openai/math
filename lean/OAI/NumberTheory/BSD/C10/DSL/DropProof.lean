module
public import OAI.NumberTheory.BSD.C10.DSL.Covariance
import OAI.NumberTheory.BSD.C10.DSL.Spectator
import OAI.NumberTheory.BSD.C10.DSL.Amalgamation
import OAI.NumberTheory.BSD.C10.DSL.Compare
import OAI.NumberTheory.BSD.C10.DSL.Decompose
import OAI.NumberTheory.BSD.C10.DSL.Floor
import OAI.NumberTheory.BSD.C10.DSL.Omission
import OAI.NumberTheory.BSD.C09.Quaternion.Calculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Function
open scoped Matrix.Norms.Frobenius OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10.Compare

variable {p q r : PConfig}
variable {e : Engine} {E F : e.P.External}

/-- Functions bounded in their drop by a locally Lipschitz potential on
covariance space. -/
def Controlled (f : Realization p → ℝ) : Prop :=
  ∃ L : QHerm p.A → ℝ, LocallyLipschitz L ∧
    ∀ ⦃u v : Realization p⦄, u ≤ v → f u - f v ≤ L u.cov - L v.cov

def Falls (f : Realization p → ℝ) : Prop :=
  ∀ ⦃u v : Realization p⦄, u ≤ v → f v ≤ f u

theorem mul_lip (c : ℝ) : LocallyLipschitz (fun x => x * c) :=
  ((ContinuousLinearMap.mul ℝ ℝ).flip c).lipschitzWith.locallyLipschitz

namespace Controlled
variable {f g i j : Realization p → ℝ}

theorem exact_bound (L : QHerm p.A → ℝ) (h : LocallyLipschitz L)
    (e : ∀ u, f u = L u.cov) : Controlled f :=
  ⟨L,h,fun u v _ => by rw [e, e]⟩

/-- Control transfers across a grading identity with decreasing outputs. -/
theorem grade (hf : Controlled f) (hg : Controlled g) (hi : Falls i) (hj : Falls j)
    (e : ∀ u, i u + j u = f u + g u) : Controlled i ∧ Controlled j := by
  obtain ⟨F,hF,bF⟩ := hf
  obtain ⟨G,hG,bG⟩ := hg
  have both {u v} (h : u ≤ v) : (i u - i v) + (j u - j v) ≤
      F u.cov + G u.cov - (F v.cov + G v.cov) := by
    rw [sub_add_sub_comm, e, e, add_sub_add_comm, add_sub_add_comm (F _)]
    exact add_le_add (bF h) (bG h)
  exact ⟨⟨_,hF.add hG,fun _ _ h =>
    (le_add_of_nonneg_right (sub_nonneg.mpr (hj h))).trans (both h)⟩,
    ⟨_,hF.add hG,fun _ _ h =>
    (le_add_of_nonneg_left (sub_nonneg.mpr (hi h))).trans (both h)⟩⟩

theorem scale (hf : Controlled f) {c : ℝ} (hc : 0 ≤ c) (e : ∀ u, i u = f u * c) :
    Controlled i := by
  obtain ⟨L,hL,b⟩ := hf
  refine ⟨fun x => L x * c, (mul_lip c).comp hL, fun u v h => ?_⟩
  rw [e, e, ← sub_mul, ← sub_mul]
  exact mul_le_mul_of_nonneg_right (b h) hc

end Controlled

section Monotonicity
variable [FormulaLaws] [EliminationLaws] [e.Good] [e.N.CenterBasic]

theorem rho_sep (q r : PConfig) (t : Formula e p.cfg E) (i : p.cfg.Hom q.cfg)
    {j : q.cfg.Hom r.cfg} (h : j.Separated) :
    rho (p := p) t ⟨r, i.trans j⟩ = rho t ⟨q, i⟩ := by
  obtain ⟨z,b,rfl⟩ := h.exists_block
  dsimp only [rho]
  rw [div_eq_div_iff (e.sec_pos r).ne' (e.sec_pos q).ne', e.len_eval_block b, e.sec_block b,
    mul_right_comm, mul_assoc]

theorem rho_face (q r : PConfig) (t : Formula e p.cfg E) (i : p.cfg.Hom q.cfg)
    {s} (f : Face q.cfg r.cfg s) :
    rho (p := p) t ⟨r, i.trans f.toHom⟩ ≤ rho t ⟨q, i⟩ := by
  have he : IsEmpty s.Vert := ⟨fun v => r.pure.false (f.rest.ord.emb v.1)⟩
  have hd := f.pd_res_down r.floor_pd
  rw [f.down_floor q r] at hd
  obtain ⟨x,hx⟩ := e.exists_bijective q f he hd
  have h := (len_mono (t.eval_le_pull i f x)).trans (e.len_pull_le f x _)
  rw [Obj.Hom.ker_eq_bot.mpr hx.injective, Obj.Cut.len_bot, zero_mul, add_zero] at h
  dsimp only [rho]
  rw [div_le_div_iff₀ (e.sec_pos r) (e.sec_pos q), (Obj.Hom.vol_eq hx).trans (TensorVol.vol_tens ..),
    mul_comm (e.sec q.cfg).lim.vol, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (e.sec_pos q).le

theorem rho_falls (t : Formula e p.cfg E) : Falls (rho (p := p) t) := by
  rintro ⟨q,i⟩ ⟨r,k⟩ h
  change ∃ j, i.trans j = k at h
  obtain ⟨j,rfl⟩ := h
  let z := r.ofHom j.extras.toHom
  exact (rho_face z r t (i.trans (q.cfg.pushHom _ _)) j.extras).trans_eq
    (rho_sep q z t i (q.cfg.pushHom_separated ..))

end Monotonicity

variable {A : Idx} {c d : Cfg} {s : Pack palette}

section Overlay

/-- Identify anchors and add all groups. -/
def total (c : Cfg) (i : A ≃ c.A) : Face (PConfig.blank A).cfg c c.toPack where
  toHom := c.ofBlank A i.toEmbedding
  surj := i.surjective
  rest := c.toPack.id
  auxPartition := c.allFace.auxPartition
  ordPartition := c.allFace.ordPartition

theorem total_composite (f : Face c d s) {i : A ≃ c.A} {j : A ≃ d.A}
    (h : ∀ a, f.anc (i a) = j a) :
    (total c i).Composite f (total d j) f.pack f.rest := by
  refine ⟨?_, rfl, rfl⟩
  ext x
  · exact Empty.elim x
  · exact Empty.elim x
  · exact h x

/-- Normalized rank after overlaying c with a blank realization. -/
def n (i : A ≃ c.A) (t : Formula e c E) : Realization (PConfig.blank A) → ℝ :=
  rho (t.exitMap (total c i) (.full e.a c.toPack))

/-- Predicted section volume factor of such an overlay. -/
def weight (e : Engine) (c : Cfg) (i : A ≃ c.A) (X : QHerm A) : ℝ :=
  e.N.mixedV c.bg ((total c i).res X)

theorem weight_lip (e : Engine) [e.N.SpreadBase] (c : Cfg) (i : A ≃ c.A) :
    LocallyLipschitz (weight e c i) := by
  have h : LocallyLipschitz (total c i).res :=
    (LocallyLipschitz.const _).sub (QHerm.congCLM _).lipschitzWith.locallyLipschitz
  exact (e.N.mixedV_lipschitz _).comp h

theorem n_eq [FormulaLaws] [e.Coherent]
    {i : A ≃ c.A} (u : Realization (PConfig.blank A))
    {f : Face u.q.cfg d c.toPack} {g}
    (sq : (total c i).Sq f u.hom g) (t : Formula e c E) :
    n i t u = len (t.eval g).lim / (e.sec u.q.cfg).lim.vol := by
  unfold n rho
  rw [Formula.eval_exitMap sq]
  exact congrArg (· / (e.sec u.q.cfg).lim.vol) (Obj.Hom.len_map_of_injective
    (e.exitRLim_injective f _ (e.full_lim_inj _) _) _)

theorem vol_eq [EliminationLaws] (e : Engine) [e.Good] [e.N.CenterBasic]
    {i : A ≃ c.A} (u : Realization (PConfig.blank A))
    {f : Face u.q.cfg d c.toPack} {g} (sq : (total c i).Sq f u.hom g) :
    (e.sec d).lim.vol = (e.sec u.q.cfg).lim.vol * weight e c i u.cov := by
  rw [e.sec_elim u.q f, sq.res]
  rfl

theorem control_bot [FormulaLaws] [e.Coherent] (i : A ≃ c.A) :
    Controlled (n i (⊥ : Formula e c E)) := by
  refine .exact_bound _ (.const 0) fun u => ?_
  obtain ⟨_,_,_,sq⟩ := (total c i).exists_push u.hom
  rw [n_eq u sq]
  simp

theorem control_cyl [FormulaLaws] [e.Coherent]
    {i : A ≃ c.A} {t : Formula e c E}
    (h : Controlled (n i t)) (F : e.P.External) :
    Controlled (n i (t.cyl F)) := by
  refine h.scale F.lim.vol_nonneg fun u => ?_
  obtain ⟨_,_,_,sq⟩ := (total c i).exists_push u.hom
  simp only [n_eq u sq, Formula.eval_cyl, extproj, Obj.Cut.len_incR, div_mul_eq_mul_div]

variable [FormulaLaws] [EliminationLaws] [e.Good] [e.N.CenterBasic]

theorem n_top (i : A ≃ c.A) (u : Realization (PConfig.blank A)) :
    n i (⊤ : Formula e c E) u = weight e c i u.cov * E.lim.vol := by
  obtain ⟨_,_,_,sq⟩ := (total c i).exists_push u.hom
  rw [n_eq u sq, Formula.eval_top]
  dsimp only [extproj]
  rw [Obj.len_top, TensorVol.vol_tens, vol_eq e u sq, mul_assoc,
    mul_div_cancel_left₀ _ (e.sec_pos u.q).ne']

theorem control_top [e.N.SpreadBase] (i : A ≃ c.A) :
    Controlled (n i (⊤ : Formula e c E)) :=
  .exact_bound _ ((mul_lip _).comp (weight_lip e c i)) (n_top i)

theorem n_falls (i : A ≃ c.A) (t : Formula e c E) : Falls (n i t) :=
  rho_falls _

theorem control_lattice {i : A ≃ c.A} {t v : Formula e c E}
    (ht : Controlled (n i t)) (hv : Controlled (n i v)) :
    Controlled (n i (t ⊓ v)) ∧ Controlled (n i (t ⊔ v)) := by
  refine ht.grade hv (n_falls _ _) (n_falls _ _) fun u => ?_
  obtain ⟨_,_,_,sq⟩ := (total c i).exists_push u.hom
  simp only [n_eq u sq, Formula.eval_inf, Formula.eval_sup, extproj, ← add_div, len_val]

theorem control_arrow (f : E ⟶ₓ F) {i : A ≃ c.A}
    {t : Formula e c E} {v : Formula e c F}
    (ht : Controlled (n i t)) (hv : Controlled (n i v)) :
    Controlled (n i (t ⊓ v.comap f)) ∧ Controlled (n i (t.map f ⊔ v)) := by
  refine ht.grade hv (n_falls _ _) (n_falls _ _) fun u => ?_
  obtain ⟨_,_,_,sq⟩ := (total c i).exists_push u.hom
  simp only [n_eq u sq, Formula.eval_inf, Formula.eval_sup, Formula.eval_comap, Formula.eval_map,
    extproj, ← add_div, Obj.Hom.len_grade]

theorem control_exit (f : Face c d s) {i : A ≃ c.A} {j : A ≃ d.A}
    (h : ∀ a, f.anc (i a) = j a) (x : Exit s)
    {t : Formula e d E} {v : Formula e c (E ⊗ₓ e.out x)}
    (ht : Controlled (n j t)) (hv : Controlled (n i v)) :
    Controlled (n j (t ⊓ v.exitComap f x)) ∧ Controlled (n i (t.exitMap f x ⊔ v)) := by
  refine ht.grade hv (n_falls _ _) (n_falls _ _) fun u => ?_
  have l := total_composite f h
  obtain ⟨_,g,_,sq⟩ := (total d j).exists_push u.hom
  obtain ⟨_,_,_,l'⟩ := g.decompose l.partitioned
  obtain ⟨_,sq₁,sq₂⟩ := sq.decompose l l'
  simp only [n_eq u sq, n_eq u sq₁, Formula.eval_inf, Formula.eval_sup,
    Formula.eval_exitComap sq₂, Formula.eval_exitMap sq₂, extproj, ← add_div, Obj.Hom.len_grade]

theorem controlled [e.N.SpreadBase] (t : Formula e c E) (i : A ≃ c.A) :
    Controlled (n i t) := by
  induction t using Formula.inductionOn with
  | top => exact control_top i
  | bot => exact control_bot i
  | inf _ _ _ _ h g => exact (control_lattice (h i) (g i)).1
  | sup _ _ _ _ h g => exact (control_lattice (h i) (g i)).2
  | cyl _ _ _ _ h => exact control_cyl (h i) _
  | map _ _ _ f _ h =>
    simpa only [sup_bot_eq] using (control_arrow f (h i) (control_bot i)).2
  | comap _ _ _ f _ h =>
    simpa only [top_inf_eq] using (control_arrow f (control_top i) (h i)).1
  | exitMap _ _ _ _ f x _ h =>
    let k := Equiv.ofBijective f.anc ⟨f.anc.injective,f.surj⟩
    simpa only [sup_bot_eq] using
      (control_exit f (fun _ => rfl) x (h (i.trans k)) (control_bot i)).2
  | exitComap _ _ _ _ f x _ h =>
    let k := Equiv.ofBijective f.anc ⟨f.anc.injective,f.surj⟩
    simpa only [top_inf_eq] using
      (control_exit f (fun _ => k.apply_symm_apply _) x (control_top i) (h (i.trans k.symm))).1

theorem weight_falls (e : Engine) [e.Good] [e.N.CenterBasic] (c : Cfg) (i : A ≃ c.A) :
    Falls (fun u => weight e c i (Realization.cov (p := .blank A) u)) := by
  intro u v h
  have g := n_falls i (⊤ : Formula e c (e.sec u.q.cfg)) h
  rw [n_top, n_top] at g
  exact le_of_mul_le_mul_right g (e.sec_pos u.q)

end Overlay

section Omit

theorem lip_down (s : AuxList A) : LocallyLipschitzOn {X | X.PD} s.down := by
  intro X (h : X.PD)
  have hp : (X⁻¹ + s.D⁻¹.cong s.R).PD :=
    h.inv.add_nonneg (QHerm.cong_nonneg s.pack.D_pd.inv.nonneg _)
  have hd : ContDiffAt ℝ 1 s.down X :=
    (hp.contDiffAt_inv.comp X (h.contDiffAt_inv.add contDiffAt_const)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (QHerm.isOpen_pd.mem_nhds h) fun _ h => s.down_eq_inv h)
  rw [QHerm.isOpen_pd.nhdsWithin_eq h]
  exact hd.exists_lipschitzOnWith

def pre (p : PConfig) : QHerm p.A → QHerm p.A :=
  (total p.cfg (Equiv.refl _)).auxList.down

theorem lip_pre {L : QHerm p.A → ℝ} (h : LocallyLipschitz L) :
    LocallyLipschitzOn {X | X.PD} (L ∘ pre p) :=
  locallyLipschitzOn_iff_restrict.mpr (h.comp (lip_down _).restrict)

/-- Omission of permanent groups. -/
def Omits (u : Realization p) (v : Realization (.blank p.A)) : Prop :=
  ∃ f, (total p.cfg (Equiv.refl _)).Sq f v.hom u.hom

theorem omits (u : Realization p) : ∃ v, Omits u v := by
  obtain ⟨_,f,i,sq⟩ := (total p.cfg (Equiv.refl _)).exists_pull u.hom
  exact ⟨⟨u.q.ofHom f.toHom,i⟩, f, sq⟩

namespace Omits

variable {u u' : Realization p} {v v' : Realization (.blank p.A)}

theorem cov (s : Omits u v) : pre p u.cov = v.cov := by
  obtain ⟨_,sq⟩ := s
  exact (sq.down_floor v.q u.q).symm

theorem mono (s : Omits u v) (s' : Omits u' v') (h : u ≤ u') : v ≤ v' := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨_,sq⟩ := s
  obtain ⟨_,sq'⟩ := s'
  rw [← hj] at sq'
  obtain ⟨i,_,hi⟩ := sq.triangle_right sq'
  exact ⟨i,hi⟩

variable [EliminationLaws]

theorem pos (e : Engine) [e.Good] [e.N.CenterBasic] (s : Omits u v) :
    0 < weight e p.cfg (Equiv.refl _) v.cov := by
  obtain ⟨_,sq⟩ := s
  apply pos_of_mul_pos_right _ (e.sec_pos v.q).le
  rw [← vol_eq e v sq]
  exact e.sec_pos _

theorem n_spec [FormulaLaws] [e.Good] [e.N.CenterBasic]
    (s : Omits u v) (t : Formula e p.cfg E) :
    n (Equiv.refl _) t v = weight e p.cfg (Equiv.refl _) v.cov * rho t u := by
  obtain ⟨_,sq⟩ := s
  rw [n_eq v sq, rho, ← mul_div_assoc,
    div_eq_div_iff (e.sec_pos _).ne' (e.sec_pos _).ne', vol_eq e v sq]
  rw [mul_comm (weight ..), mul_assoc, mul_comm (weight ..)]

end Omits
end Omit

theorem drop [FormulaLaws] [EliminationLaws] [e.Good] [e.N.CenterBasic] [e.N.SpreadBase]
    (p : PConfig) (t : Formula e p.cfg E) :
    ∃ W L, Drop (p := p) (rho t) W L := by
  obtain ⟨L,hL,b⟩ := controlled t (Equiv.refl _)
  refine ⟨weight e p.cfg (Equiv.refl _) ∘ pre p, L ∘ pre p, ?_,
    (lip_pre (weight_lip e p.cfg _)).continuousOn, lip_pre hL, fun h => rho_falls t h, ?_⟩
  · intro u
    obtain ⟨v,s⟩ := omits u
    rw [comp_apply, s.cov]
    exact s.pos e
  · intro u u' h
    obtain ⟨v,s⟩ := omits u
    obtain ⟨v',s'⟩ := omits u'
    have hv := s.mono s' h
    rw [comp_apply, comp_apply, comp_apply, s.cov, s'.cov, mul_sub]
    refine le_trans ?_ (b hv)
    rw [s.n_spec, s'.n_spec]
    apply sub_le_sub_left
    exact mul_le_mul_of_nonneg_right (weight_falls e _ _ hv)
      (div_nonneg (Obj.Cut.len_nonneg _) (Obj.vol_nonneg _))

end OAI.NumberTheory.BSD.C10.Compare

namespace OAI.NumberTheory.BSD.C10

public theorem covarianceLaws [FormulaLaws] [EliminationLaws] : CovarianceLaws where
  model := Compare.model _ _
  rank_cov p _ v t := Compare.rank_cov (Compare.amal p) (Compare.drop p t) v
  rank_locallyLipschitzOn p t :=
    Compare.rank_locallyLipschitzOn (Compare.amal p) (Compare.drop p t) (Compare.model p _)
  rank_antitone p t :=
    Compare.rank_antitone (Compare.amal p) (Compare.drop p t) (Compare.model p _)

end OAI.NumberTheory.BSD.C10
