module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Fixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.WorldTransport

/-!
## Visibility through the cut

We descend strict mask stability to binary labels, obtaining a uniform fraction
of base entropy after imposing the target subspace on lattice points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Probe Stone RAb P3.Mask P3.Vol

variable {R : Realization} {U V : R.sat.C}

variable {Z : R.W.arch.Space} {i : ℝ} (hr : PathStable Z)

local notation "K" => ZMod 2

private theorem label_split {D E F : R.Rect} (h : Box.Split i D E F)
    {x : R.q.up.W ℤ U} (hx : (R.labels D ℤ).part x) :
    ∃ y, (R.labels E ℤ).part y ∧ (R.labels F ℤ).part (x-y) := by
  obtain ⟨z,rfl⟩ := (Subobject.part_apply ..).mp hx
  let M := ModuleCat.of ℤ ℤ
  have e := congrArg (· ≫ R.embed D M) (h.add_proj (R.labelDiagram M))
  simp only [Box.inc,Preadditive.add_comp,Category.assoc,Category.id_comp,
    labelDiagram_embed] at e
  let l := h.proj (R.labelDiagram M) z
  let r := h.symm.proj (R.labelDiagram M) z
  have ex : R.embed D M z = R.embed E M l + R.embed F M r :=
    congrArg (fun f => f z) e.symm
  refine ⟨_, (R.labels E ℤ).arrow_part l, ?_⟩
  change (R.labels F ℤ).part (R.embed D M z - R.embed E M l)
  rw [ex,add_sub_cancel_left]
  exact (R.labels F ℤ).arrow_part _

include hr

theorem strictZ {l : Lens R .base} (b : l.d.c.Basic) (m : l.Tint U) (k : m.Bit)
    (y : R.B.up.L U ℤ) (hy : (screen Z).read y) :
    ∃ z, ((screen Z).group R.q.up ℤ).part z ∧
      (R.labels l.high ℤ).part (R.q.up.cls (m.x*y) - z) := by
  have ra := m.read.mono (R.field_mono (l.inlet_le.trans l.split.right))
  have ry := hy.mono (screen_le hr)
  have hp : (R.labels .base ℤ).part (R.q.up.cls (m.x*y)) :=
    (Privacy.cls_group_iff (R.q_le_field _) _).mpr
      fun u v h => congrArg₂ (· * ·) (ra u v h) (ry u v h)
  obtain ⟨z,hz,he⟩ := label_split l.split hp
  refine ⟨z,?_,he⟩
  rw [←ambient_round hr zero_lt_one,Part.preimage_apply]
  apply Part.le_add_l
  obtain ⟨yy,hyy,ey⟩ := Reads.iff_exists.mp ((screen_iff hr _).mp hy)
  have hc : l.Cut (R.q.up.Rcls (R.B.up.toRL m.x * R.B.up.toRL y)) (R.q.up.Wι z) := by
    have eq : R.B.up.toRL m.x * R.B.up.toRL y = R.B.up.toRL (m.x*y) := by ext; simp
    rw [eq,←Privacy.Wι_cls]
    refine ⟨Privacy.Wι_le _ _ hz,?_⟩
    rw [← PreAb.Hom.app_sub]
    exact Privacy.Wι_le _ _ he
  have h := (m.represents_real (𝟙 U) _ _ ey (R.q.up.Wι z))
  have r (x : R.B.up.RL U) : R.B.up.Rpull (𝟙 U) x = x := by ext; simp
  rw [Lens.Tint.product,r] at h
  rw [← h.mp hc]
  exact Part.mem_image _ (hr (.mask b k) le_rfl _ hyy)

attribute [local instance] infinite_places

theorem maskStable (v : Place ℚ) :
    R.MaskStable i ((screen Z).group R.q.up K) v := by
  unfold MaskStable
  intro F t t' h0 h1 h2 U x y hx hy
  let j (n : K) : ℤ := n.val
  obtain ⟨w,hne⟩ := exists_ne v
  let l : Lens R .base := {
    d := ⟨i,R.ref,by simpa using R.b_pos,.atBase hne.symm⟩
    here := rfl
    v := t/R.b
    u := t'/R.b
    pos := div_pos h0 R.b_pos
    lt := (div_lt_div_iff_of_pos_right R.b_pos).mpr h1
    lt_one := (div_lt_one R.b_pos).mpr h2
  }
  have e (t : ℝ) : R.field (l.d.high .base (t/R.b)) = F t := by
    simp [l, Desk.high, Compass.high, Compass.atBase, Box.single,
      F, mul_div_cancel₀ _ R.b_pos.ne', field]
  have bit (u) : x.map j u = 0 ∨ x.map j u = 1 := by
    dsimp [j]
    have := ZMod.val_lt (x u)
    omega
  let m : l.Tint U := {
    x := x.map j
    small := fun u => by rcases bit u with h|h <;> simp [h]
    read := by unfold Lens.inlet; rw [e]; exact hx.map _
  }
  rw [Privacy.cls_group_iff (quiet_le _)] at hy
  obtain ⟨z,hz,he⟩ := strictZ hr ⟨_,_,hne.symm,rfl⟩ m bit _ (hy.map j)
  have hmem :
      (((screen Z).group R.q.up ℤ) ⊔ (F t).group R.q.up ℤ).part
        (R.q.up.cls (m.x * y.map j)) := by
    rw [←e t,Subobject.part_sup,← add_sub_cancel z (R.q.up.cls _)]
    exact Part.mem_add hz he
  let φ := (Int.castRingHom K).toAddMonoidHom
  have surj : Function.Surjective φ := fun n => ⟨n.val,by simp [φ]⟩
  have hp := Part.mem_image (R.q.up.push φ) hmem
  rw [← Subobject.part_push,Subobject.push_sup,Privacy.group_push surj,
    Privacy.group_push surj,Privacy.push_cls] at hp
  have ep : (m.x * y.map j).map φ = x * y := by ext; simp [m,φ,j]
  rwa [ep] at hp

variable (hf : P3.Support.Fixed R.axis R.archAction.spacePerm ∅ Z)
include hf

theorem invariant : R.InvariantOver ∅ ((screen Z).group R.q.up K) := by
  intro g hg
  let a := (R.upAction ℤ).act g
  let b := R.upArchAction.act g
  let c := R.archAction.reiso g
  have cz : c.space Z = Z := hf g hg
  have az : a.sub ((screen Z).group R.q.up ℤ) = (screen Z).group R.q.up ℤ := by
    have e : c.conj b (forgetBox R .base) = forgetBox R .base := R.conj_archEmbed g .base
    have eq := ambient_round hr zero_lt_one
    rw [Privacy.Rball_zero,Part.add_bot] at eq
    apply Subobject.part_injective
    rw [a.sub_part,←eq,a.part_preimage b,conj_Wι]
    unfold ambient
    rw [c.part_image, e,← c.part_space,cz]
  let φ := (Int.castRingHom K).toAddMonoidHom
  have surj : Function.Surjective φ := fun n => ⟨n.val,by simp [φ]⟩
  rw [← Privacy.group_push surj,a.sub_push,az,upAction_push]

open scoped ENNReal

theorem visibility [R.World] :
    ∀ X : (R.q.W ℤ).Part, ENNReal.ofReal (1-Z.dim) * h X ⊥ ≤
      h (R.q.transfer X) ((screen Z).group R.q.up ℤ).part := by
  obtain ⟨v,w,e⟩ := exists_pair_ne (Place ℚ)
  obtain ⟨u,hu⟩ := ((Set.finite_singleton v).insert w).exists_notMem
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hu
  obtain ⟨D,r,qD,_dle,g,W,h⟩ := Transport.visibility (0 : ℝ) _
    (Privacy.group_mono (screen_le hr)) (invariant hr hf)
    e (Ne.symm hu.2) (Ne.symm hu.1) (maskStable hr v) (maskStable hr w) (maskStable hr u)
  have : D = screen Z := le_antisymm
    ((Privacy.group_le_group (quiet_le _)).mp g.le)
    ((Privacy.group_le_group qD).mp g.ge)
  subst D
  rw [← W.unique (width hr)]
  exact h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
