module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.Polar
public import OAI.AlgebraicGeometry.ZilberPink.Pink.EllipticNeighborhood

/-!
# Torification. If rich, silver, polarized, a torus through a
real translate and through the center. This torus is mixed:
it contains the scalar one-parameter group from the diagonal;
besides this it has a compact-type isometry subgroup.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set PositiveForms QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp

lemma Torus.mix {G A : QGrp} (h : G.Torus) (a : A.Hom G) (ha : A.SplitTorus)
    (S : G.QSub) (k : S.group.CompactType)
    (w : ∀ x, ∃ y, (a y)⁻¹ * x ∈ S.inside)
    (fin : (range a ∩ SetLike.coe S.inside).Finite) : G.MixedTorus := by
  let f := a.merge S.inc (fun x y => h.comm _ _)
  have fs : Function.Surjective f := by
    intro x
    obtain ⟨y,hy⟩ := w x
    obtain ⟨z,hz⟩ := (S.mem_iff _).mp hy
    use both y z
    rw [Hom.merge_apply, fst_both,snd_both,hz,mul_inv_cancel_left]
  refine ⟨h,_,_,a.im.inc,S.component.inc,ha.map a.toIm a.surj_toIm,
    h.sub _ S.conn_component,?_,a.im.injective,S.component.injective,?_,?_⟩
  · let i := S.component.inc.into S (fun x => S.component_le (S.component.inc_mem x))
    exact k.of_inj i (fun _ _ e => S.component.injective (congrArg S.inc.hom e))
  · intro x
    have hc : (⊤ : G.QSub).Conn := h.connected
    obtain ⟨p,hp,rfl⟩ := (f.mem_push _ x).mp
      ((f.push_pull_component fs hc).ge (show x ∈ (⊤ : G.QSub).inside from x.property))
    let g := S.inc.comp (snd (G := A))
    have hl : g.push (f.pull ⊤).component ≤ S.component :=
      (QSub.le_component (g.conn_push (QSub.conn_component _))).mpr
        ((g.push_le ..).mpr fun _ _ => (g.mem_pull ..).mpr (S.inc_mem _))
    obtain ⟨z,hz⟩ := (S.component.mem_iff (g p)).mp
      (hl ((g.mem_push ..).mpr ⟨p,hp,rfl⟩))
    exact ⟨a.toIm (fst p),z,by rw [hz,a.inc_toIm,Hom.merge_apply]; rfl⟩
  · rw [QSub.range,QSub.range]
    exact fin.subset (inter_subset_inter (fun x => (a.mem_im x).mp) S.component_le)

end QGrp

variable {G H : QGrp} {h : Hodge G} {B : G.Mat} {j : ℤ}

namespace PositiveForms.Paired

lemma mul {n : Type} [Fintype n] {M A A' : Matrix n n ℂ}
    (h : Paired M A) (k : Paired M A') : Paired M (A*A') := by
  rw [Paired,transpose_mul,mul_assoc _ Aᵀ, ← mul_assoc _ A,
    mul_assoc _ (_ * M), h, k]

lemma inv {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} {g : GL n ℂ}
    (h : Paired M g.val) : Paired M g⁻¹.val := by
  unfold Paired
  nth_rw 1 [← h]
  rw [mul_assoc,mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one,
    ← mul_assoc, ← transpose_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,transpose_one,one_mul]

end PositiveForms.Paired

namespace Hodge

def Alto.weightLine (a : h.Alto j) : gm.Hom G :=
  ofCochar (h.hom.comp ((MonoidHom.id _).prod (.id _)))
    (h.regular.comp (regular_id.prodMk regular_id)) (by
      intro σ t
      apply Subtype.ext
      apply Units.ext
      change G.mat (h (_, _)) = twist σ (G.mat (h (t,t)))
      rw [a,a,twist_smul,twist_complex,map_zpow₀,twist_one]
      rfl)

namespace Polar

variable (p : h.Polar j B)
include p

/-- Group preserving B. -/
def guard : G.QSub where
  sub := G.sub ⊓
    { carrier := {g | Paired B g.val}
      one_mem' := by change Paired B 1; simp [Paired]
      mul_mem' := fun hx hy => Paired.mul hx hy
      inv_mem' := fun hx => Paired.inv hx }
  closed := G.closed.inf (((regular_units_val.matrix_transpose.mul regular_const).mul
    regular_units_val).zClosed_eq regular_const)
  rational := G.rational.inf (by
    intro σ hσ g hg
    have e := Paired.galois hg σ
    rw [p.felt.rat σ hσ] at e
    exact e)
  le := inf_le_left

lemma mem_guard (x) : x ∈ p.guard.inside ↔ Paired B (G.mat x) :=
  ⟨fun h => h.2, fun h => ⟨x.property,h⟩⟩

lemma cap_finite :
    (range p.alto.weightLine ∩ SetLike.coe p.guard.inside).Finite := by
  have u : ({1,-1} : Set G.Mat).Finite := by simp
  refine (u.preimage G.embedding_mat.injective.injOn).subset ?_
  rintro _ ⟨⟨z,rfl⟩,hz⟩
  replace hz := (p.mem_guard _).mp hz
  let a := ((QGrp.scalar z : ℂ) ^ (-j))
  have e : G.mat (p.alto.weightLine z) = a • 1 := p.alto (QGrp.scalar z)
  rw [mem_preimage,e]
  rw [Paired,e,transpose_smul,transpose_one,smul_mul_assoc,one_mul,
    mul_smul_comm,mul_one,smul_smul] at hz
  by_cases hb : B = 0
  · left
    apply p.felt.unit.mul_left_cancel
    rw [hb,zero_mul,zero_mul]
  have ae := smul_left_injective ℂ hb (hz.trans (one_smul ℂ B).symm)
  rcases (mul_self_eq_one_iff ..).mp ae with h|h <;> simp [h]

variable (s : h.PureWeights)
include s

omit p in
lemma weightLine_mem (a : h.Alto j) (z) : a.weightLine z ∈ G.core.inside :=
  G.core_inside ▸ s.diag _

variable (r : h.Rich)
include r

lemma split_weight (x : G) : ∃ z, (p.alto.weightLine z)⁻¹ * x ∈ p.guard.inside := by
  let f := p.alto.weightLine.merge p.guard.inc (fun z y =>
    G.commute_core (weightLine_mem s p.alto z) _)
  have l : h.mumfordTate ≤ f.im := by
    rw [pigment_le]
    intro t
    obtain ⟨z,w,rfl⟩ := split_arc t
    obtain ⟨y,hy⟩ := (p.guard.mem_iff _).mp ((p.mem_guard _).mpr (p.arc w))
    rw [f.mem_im,map_mul]
    refine ⟨both (QGrp.scalar.symm z) y,?_⟩
    rw [Hom.merge_apply,fst_both,snd_both,hy]
    rfl
  rw [r] at l
  obtain ⟨q,rfl⟩ := (f.mem_im x).mp (l x.property)
  exact ⟨fst q,by rw [Hom.merge_apply,inv_mul_cancel_left]; exact p.guard.inc_mem _⟩

lemma guard_normal : p.guard.inside.Normal := by
  constructor
  intro g hg x
  obtain ⟨z,hz⟩ := p.split_weight s r x
  let b := (p.alto.weightLine z)⁻¹ * x
  have e : b*g*b⁻¹ = x*g*x⁻¹ := by
    calc b*g*b⁻¹
      _ = (p.alto.weightLine z)⁻¹ * (x*g*x⁻¹) * p.alto.weightLine z := by unfold b; group
      _ = _ := by rw [(G.commute_core (weightLine_mem s p.alto z) _).inv_left.eq,
        inv_mul_cancel_right]
  rw [← e]
  exact mul_mem (mul_mem hz hg) (inv_mem hz)

omit s r p in
lemma unitary {y} (hy : y ∈ G.pts ℝ) (hb : Paired B (G.mat y))
    (c : Commute y (h iDel)) :
    (G.mat y)ᴴ * (B * h.J) * G.mat y = B * h.J := by
  have e : twist cc (G.mat y) = G.mat y := congrArg G.mat (G.real_iff.mp hy)
  have w : h.J * G.mat y = G.mat y * h.J :=
    congrArg (fun x => G.mat x) c.symm.eq
  rw [herm_real e,mul_assoc,mul_assoc,w, ← mul_assoc B,
    ← mul_assoc, ← mul_assoc,hb]

lemma compact (f : H.Hom G) (hf : Function.Injective f)
    (b : ∀ x, f x ∈ p.guard.inside) {g : G} (hg : g ∈ G.pts ℝ)
    (c : ∀ x, Commute (f x) (g * h iDel * g⁻¹)) :
    H.CompactType := by
  have z : IsClosed (SetLike.coe (H.pts ℝ)) := by
    have e : SetLike.coe (H.pts ℝ) = {x | H.gal cc x = x} := Set.ext fun x => H.real_iff
    rw [e]; exact isClosed_eq (Boundary.gal_cc_cont H) continuous_id
  have k := G.closedEmbedding_std.isProperMap.isCompact_preimage (PositiveForms.compact p.felt.pos)
  have pc : Continuous (MulAut.conj g) := (continuous_const.mul continuous_id').mul continuous_const
  refine ((f.closedEmbedding hf).isProperMap.isCompact_preimage
    (k.image pc)).of_isClosed_subset z ?_
  intro x hx
  let y := g⁻¹ * f x * g⁻¹⁻¹
  refine ⟨y,?_,by change g * (g⁻¹ * _ * _) * g⁻¹ = _; group⟩
  have yr : y ∈ G.pts ℝ :=
    mul_mem (mul_mem (inv_mem hg) (f.mem_pts hx)) (inv_mem (inv_mem hg))
  refine unitary yr ((p.mem_guard _).mp ((p.guard_normal s r).conj_mem _ (b x) _)) ?_
  simpa [y,mul_assoc] using (c x).map (MulAut.conj g⁻¹)

lemma mixed_torus :
    ∃ T : G.QSub, T.group.MixedTorus ∧ G.core ≤ T := by
  obtain ⟨T,ht,le,g,hg,m⟩ := s.may
  let a := p.alto.weightLine.into T (fun z => le (weightLine_mem s p.alto z))
  let S := T.inc.pull p.guard
  refine ⟨T, Torus.mix ht a split_gm S ?_ ?_ ?_, le⟩
  · refine p.compact s r (T.inc.comp S.inc) (T.injective.comp S.injective)
      (fun x => (T.inc.mem_pull ..).mp (S.inc_mem x)) (warm_le _ hg) (fun x => ?_)
    obtain ⟨y,e⟩ := (T.mem_iff _).mp (m iDel)
    rw [← e]
    exact (Torus.comm ht (S.inc x) y).map T.inc.hom
  · intro x
    obtain ⟨z,hz⟩ := p.split_weight s r (T.inc x)
    refine ⟨z,(T.inc.mem_pull ..).mpr ?_⟩
    rw [map_mul,map_inv]; exact hz
  · refine (p.cap_finite.preimage T.injective.injOn).subset ?_
    rintro _ ⟨⟨z,rfl⟩,hz⟩
    exact ⟨⟨z,rfl⟩,(T.inc.mem_pull ..).mp hz⟩

end Polar

lemma coreMixed {f : G.Hom H} (s : h.PureWeights) (r : h.Rich)
    {k : Hodge H} (e : ∀ t, k t = f (h t)) {B : H.Mat} (p : k.Polar j B) :
    f.CoreMixed := by
  let l := h.map f.toIm
  have m : l.Polar j B := by
    have eq (t) : f.im.group.mat (l t) = H.mat (k t) := by rw [e]; rfl
    refine ⟨fun z => (eq _).trans (p.alto z), fun z => ?_, ?_⟩
    · rw [eq]
      exact p.arc _
    · rw [J,eq]
      exact p.felt
  obtain ⟨T,ht,le⟩ := m.mixed_torus (s.push f.toIm (fun _ => rfl) f.surj_toIm)
    (r.push f.toIm l (fun _ => rfl) f.surj_toIm)
  let i := (f.toIm.comp G.core.inc).into T (fun z =>
    le ((f.toIm.push_core_le f.surj_toIm) ((Hom.mem_im ..).mpr ⟨z,rfl⟩)))
  exact ⟨T.group,i,f.im.inc.comp T.inc,ht,fun _ => rfl⟩
