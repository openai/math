module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Windows
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone

/-!
# Bridge diagrams

Scale algebra for the TP lower bound.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Studio DC Function

variable {R T : Type} [Ring R] [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
  {F : Fabric R T} {a : Dust F} {K : Set T} {t : T}

namespace Dust

namespace Good

variable (g : a.Good K)

include g

lemma bridge_reg : a.bridge.Reg K :=
  g.reg g.toOK.elig_axle (g.cloud _) inf_le_left

lemma X_reg : a.X.Reg K :=
  g.reg (g.cloud _) (g.cloud _) g.toOK.nested

lemma rx_reg : a.rx.Reg K :=
  g.reg g.toOK.elig_axle (g.cloud _) g.toOK.axle_le

lemma residue_reg (p) : (a.residue p).Reg K :=
  g.reg (g.toOK.elig_zone _) g.root (g.le (g.toOK.elig_zone _))

lemma noise_reg (p) : (a.noise p).Reg K :=
  let hs := g.sup (g.cloud topCut) (g.toOK.elig_zone p)
  g.reg hs g.root (g.le hs)

lemma fog_reg (r) : (a.fog r).Reg K :=
  g.reg (g.cloud r) g.root (g.le (g.cloud _))

end Good

section
omit [AddCommGroup T] [IsOrderedAddMonoid T]

namespace OK

variable (h : a.OK)

/-- Map bridge to archimedean window. Always surjective on slots. -/
def pass : a.bridge.A ⟶d a.X.A :=
  Sub.push h.axle_le le_rfl

lemma pass_vertical :
    a.rx.Vertical a.bridge a.X (Sub.push le_rfl h.nested) h.pass :=
  F.biteVertical h.axle_le h.nested

lemma pass_goes : a.bridge.Goes a.X h.pass :=
  h.pass_vertical.right

lemma pass_cut (x : a.post.A) :
    h.pass.f ((a.axle.cut (a.b topCut)).f x) = ((a.b 1).cut (a.b topCut)).f x := rfl

variable {p : ℕ}

/-- Map bridge to finite window. Injective on ambient, stalks, and good slots. -/
def chroma (hp : 1 < p) : a.bridge.A ⟶d (a.residue p).A :=
  Sub.push (h.axle_zone hp) (h.b_le _)

lemma chroma_goes (hp : 1 < p) : a.bridge.Goes (a.residue p) (h.chroma hp) :=
  F.bitePush _ _

lemma chroma_inj (hp : 1 < p) : Injective (h.chroma hp).f := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨y,rfl⟩ := a.axle.cut_surj (a.b topCut) x
  intro e
  have k := (Sub.cut_zero (a.zone p) a.parent ⟨_,h.b_le _ y.2⟩).mp e
  apply (Sub.cut_zero _ _ _).mpr
  rw [h.axle_eq hp]
  exact ⟨y.2,k⟩

lemma chroma_vertical (hp : 1 < p) :
    a.bridge.Vertical (a.residue p) (a.noise p) (h.chroma hp)
      (Sub.push le_sup_right le_rfl) where
  left := h.chroma_goes hp
  right := F.bitePush _ _
  ses t := {
    inj := fun _ _ e => Subtype.ext (h.chroma_inj hp (Subtype.ext_iff.mp e))
    surj := by
      rintro ⟨_,x,hx,rfl⟩
      exact ⟨⟨_,x,hx,rfl⟩,rfl⟩
    ex := by
      intro x
      constructor
      · rcases x with ⟨_,x,xt,rfl⟩
        intro e
        have z : x.val ∈ (F.w t ⊓ (a.b topCut ⊔ a.zone p)).space := by
          refine ⟨xt, (Sub.cut_zero _ _ x).mp ?_⟩
          exact Subtype.ext_iff.mp e
        rw [h.split (h.cloud _) (h.elig_zone _), Sub.sup_space] at z
        obtain ⟨y,hy,u,hu,f⟩ := Submodule.mem_sup.mp z
        refine ⟨⟨_, ⟨y,hy.2⟩,hy.1,rfl⟩,Subtype.ext ?_⟩
        change ((a.zone p).cut a.parent).f ⟨y,h.b_le _ hy.2⟩ = ((a.zone p).cut a.parent).f x
        symm
        rw [← sub_eq_zero, ← map_sub, Sub.cut_zero]
        change x.val - y ∈ _
        rw [← f, add_sub_cancel_left]
        exact hu.2
      · rintro ⟨⟨_,x,xt,rfl⟩,rfl⟩
        exact Subtype.ext ((Sub.cut_zero (a.b topCut ⊔ a.zone p) a.parent
          ⟨_,h.b_le _ x.2⟩).mpr (le_sup_left (a := a.b topCut) (b := a.zone p) x.2))
  }

end OK
end

section
omit [AddCommGroup T] [IsOrderedAddMonoid T]
variable (a)

/-- Include post back into parent fabric. -/
def prior : a.post.A ⟶d F.A :=
  (a.b topCut).incl

lemma prior_goes : a.post.Goes F a.prior :=
  F.pieceIncl _

/-- Project post to bridge. -/
def gate : a.post.A ⟶d a.bridge.A :=
  a.axle.cut _

lemma gate_goes : a.post.Goes a.bridge a.gate :=
  F.biteCut _ _

lemma gate_surj : Surjective a.gate.f :=
  Sub.cut_surj _ _

lemma gate_w_surj (t) : Surjective (a.gate_goes.atW t).f :=
  F.biteCut_surj _ _ t

variable {a} (h : a.OK)

lemma OK.gate_vertical :
    (F.piece a.axle).Vertical a.post a.bridge
      (Sub.inclusion (h.axle_le.trans h.nested)) a.gate :=
  F.pieceVertical _

lemma OK.weft_top (v : (F.w t).cx) :
    v ∈ (h.weft t).b topCut ↔ ∃ y, (a.prior_goes.atW t).f y = v :=
  ⟨fun hv => ⟨⟨⟨_, hv⟩, v.2⟩, rfl⟩, by rintro ⟨y,rfl⟩; exact y.val.2⟩

lemma OK.w_π_post (y : (a.post.w t).cx) :
    (h.wWin t).π ⟨(a.prior_goes.atW t).f y, (h.weft_top _).mpr ⟨_,rfl⟩⟩ =
    (h.pass_goes.atW t).f ((a.gate_goes.atW t).f y) := rfl

end

omit [IsOrderedAddMonoid T] in
lemma gate_slot_surj (a : Dust F) (K t) : Surjective (a.gate_goes.map K t).f :=
  a.gate_goes.map_surj K (a.gate_w_surj _)

lemma OK.ball_top (h : a.OK) (v : F.slot K t) :
    v ∈ (h.ball K t).b topCut ↔ ∃ y, (a.prior_goes.map K t).f y = v :=
  h.mem_ball_piece

namespace Good

variable (g : a.Good K)

include g

lemma π_post (y : a.post.slot K t) :
    (g.win t).π ⟨(a.prior_goes.map K t).f y, (g.toOK.ball_top _).mpr ⟨_,rfl⟩⟩ =
    (g.toOK.pass_goes.map K t).f ((a.gate_goes.map K t).f y) := by
  obtain ⟨x,rfl⟩ := a.post.rf_surj _ _ y
  exact g.win_π_rf ⟨(a.prior_goes.atW t).f x, (g.toOK.weft_top _).mpr ⟨_,rfl⟩⟩

lemma pass_epi (t i) (hv : (a.rx.slot K t).Van (i+1)) :
    Surjective ((g.toOK.pass_goes.map K t).H i) := by
  intro x
  exact ((g.toOK.pass_vertical.short g.X_reg t).exact_H_δ _ _ rfl x).mp (hv.elim _ _)

lemma chroma_mono {p} (hp : 1 < p) (t i) (hv : ((a.noise p).slot K t).Van (i-1)) :
    Injective (((g.toOK.chroma_goes hp).map K t).H i) := by
  rw [injective_iff_map_eq_zero]
  intro x e
  obtain ⟨y,rfl⟩ := (((g.toOK.chroma_vertical hp).short (g.noise_reg p) t).exact_δ_H
    (i-1) i (sub_add_cancel ..) x).mp e
  rw [hv.elim y 0, map_zero]

end Good

end Dust
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
