module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier
public import OAI.NumberTheory.Langlands.ProtoSaturation

/-! Integral arrows and saturated models in an atelier. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

namespace Atelier

open scoped Ac

variable {G : Ac} [Abel G] {J : Type} (S : Atelier G J) (j : J)
  {X Y Z W : G} (x : S.M X) (y : S.M Y) (z : S.M Z) (w : S.M W)
  {f : Mor X Y} {g : Mor Y Z} {e : IsoA X Y}

def Iso (e : IsoA X Y) : Prop :=
  S.Good j x y e.hom ∧ S.Good j y x e.inv

theorem plus_top : S.d j (S.plus x y) ⊤ = S.d j x ⊤ + S.d j y ⊤ := by
  apply EReal.coe_eq_coe_iff.mp
  rw [EReal.coe_add]
  exact (S.proto j).d_plus_top _ _

theorem graph_le (f : Mor X Y) :
    S.d j (S.plus x y) f.graph ≤ S.d j x ⊤ :=
  EReal.coe_le_coe_iff.mp ((S.proto j).d_graph_le x y f)

theorem good_aid : S.Good j x x (aid X) := (S.proto j).intg_aid _

theorem iso_refl : S.Iso j x x (.refl X) := ⟨S.good_aid .., S.good_aid ..⟩

theorem good_zero : S.Good j x y 0 := (S.proto j).intg_zero _ _

theorem good_inl : S.Good j x (S.plus x y) bip.inl := (S.proto j).intg_inl _ _

theorem good_inr : S.Good j y (S.plus x y) bip.inr := (S.proto j).intg_inr _ _

theorem good_fst : S.Good j (S.plus x y) x bip.fst := (S.proto j).intg_fst _ _

theorem good_snd : S.Good j (S.plus x y) y bip.snd := (S.proto j).intg_snd _ _

variable {S j x y z w}

namespace Good
variable (hf : S.Good j x y f)
include hf

theorem intg : (S.proto j).Intg x y f := hf

theorem graph : S.d j (S.plus x y) f.graph = S.d j x ⊤ :=
  EReal.coe_eq_coe_iff.mp hf.intg.graph

theorem graph_push (U : Sb X) :
    S.d j (S.plus x y) ((bip.lift (aid X) f).push U) = S.d j x U :=
  EReal.coe_eq_coe_iff.mp (hf.intg.graph_push U)

theorem seq (hg : S.Good j y z g) : S.Good j x z (f ≫ₐ g) :=
  hf.intg.seq hg.intg

theorem add {k} (hk : S.Good j x y k) : S.Good j x y (f + k) := hf.intg.add hk.intg

theorem neg : S.Good j x y (-f) := hf.intg.neg

theorem sub {k} (hk : S.Good j x y k) : S.Good j x y (f - k) := hf.intg.sub hk.intg

theorem lift {k} (hk : S.Good j x z k) :
    S.Good j x (S.plus y z) (bip.lift f k) := hf.intg.lift hk.intg

theorem desc {k} (hk : S.Good j z y k) :
    S.Good j (S.plus x z) y (bip.desc f k) := hf.intg.desc hk.intg

theorem map {k} (hk : S.Good j z w k) :
    S.Good j (S.plus x z) (S.plus y w) (bip.map f k) := hf.intg.map hk.intg

theorem det (U : Sb X) (V : Sb Y) :
    S.d j x U + S.d j y V ≤ S.d j y (f.push U ⊔ V) + S.d j x (U ⊓ f.pull V) := by
  apply EReal.coe_le_coe_iff.mp
  simp only [EReal.coe_add]
  exact hf.intg.det U V

theorem push (U : Sb X) :
    S.d j x U ≤ S.d j y (f.push U) + S.d j x (U ⊓ f.ker) := by
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_add]
  exact hf.intg.push U

theorem total :
    S.d j x ⊤ ≤ S.d j y f.range + S.d j x f.ker := by
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_add]
  exact hf.intg.total

theorem mono (hm : f.Monic) (U : Sb X) : S.d j x U ≤ S.d j y (f.push U) :=
  EReal.coe_le_coe_iff.mp (hf.intg.le_push_monic hm U)

theorem range (hm : f.Monic) : S.d j x ⊤ ≤ S.d j y f.range :=
  EReal.coe_le_coe_iff.mp (hf.intg.total_le_range hm)

end Good

theorem Good.iso (h : S.Good j x y e.hom) (d : S.d j y ⊤ ≤ S.d j x ⊤) :
    S.Iso j x y e :=
  h.intg.respects (EReal.coe_le_coe_iff.mpr d)

namespace Iso
variable (h : S.Iso j x y e)
include h

theorem proto : (S.proto j).Respects x y e := h

theorem hom : S.Good j x y e.hom := h.1
theorem inv : S.Good j y x e.inv := h.2
theorem symm : S.Iso j y x e.symm := ⟨h.inv, h.hom⟩

theorem trans {e' : IsoA Y Z} (h' : S.Iso j y z e') : S.Iso j x z (e.trans e') :=
  ⟨h.hom.seq h'.hom, h'.inv.seq h.inv⟩

theorem d (U : Sb X) : S.d j y (e.hom.push U) = S.d j x U :=
  EReal.coe_eq_coe_iff.mp (h.proto.d U)

theorem total : S.d j y ⊤ = S.d j x ⊤ := EReal.coe_eq_coe_iff.mp h.proto.total

theorem sub : S.Sub j x y e.hom :=
  ⟨h.hom, e.hom_monic, by rw [e.hom_epic.range, h.total]⟩

theorem qu : S.Qu j x y e.hom :=
  ⟨h.hom, e.hom_epic, by rw [e.hom_monic.ker, S.d_bot, zero_add, h.total]⟩

end Iso

theorem Iso.all (h : S.Iso S.tr x y e) (j : J) : S.Iso j x y e :=
  ⟨h.hom.all j, h.inv.all j⟩

theorem strict_total :
    (S.proto j).Strict x y f ↔
      S.Good j x y f ∧ S.d j x ⊤ = S.d j y f.range + S.d j x f.ker := by
  constructor
  · intro h
    refine ⟨h.intg, EReal.coe_eq_coe_iff.mp ?_⟩
    rw [EReal.coe_add]
    exact h.total
  · rintro ⟨h,k⟩
    exact ⟨h, ((congrArg _ k).trans (EReal.coe_add ..))⟩

theorem sub_strict (hm : f.Monic) :
    S.Sub j x y f ↔ (S.proto j).Strict x y f := by
  rw [strict_total, hm.ker, S.d_bot, add_zero]
  exact ⟨fun h => ⟨h.good,h.degree.symm⟩, fun h => ⟨h.1,hm,h.2.symm⟩⟩

theorem qu_strict (he : f.Epic) :
    S.Qu j x y f ↔ (S.proto j).Strict x y f := by
  rw [strict_total, he.range, add_comm]
  exact ⟨fun h => ⟨h.good,h.degree⟩, fun h => ⟨h.1,he,h.2⟩⟩

namespace Sub
variable (h : S.Sub j x y f)
include h

theorem strict : (S.proto j).Strict x y f := (sub_strict h.monic).mp h

theorem push (U : Sb X) : S.d j y (f.push U) = S.d j x U :=
  EReal.coe_eq_coe_iff.mp (h.strict.push_all h.monic U)

theorem seq (k : S.Sub j y z g) : S.Sub j x z (f ≫ₐ g) :=
  (sub_strict (h.monic.seq k.monic)).mpr (h.strict.seq_mono k.strict k.monic)

theorem lift {k} (hk : S.Good j z y (k ≫ₐ f)) : S.Good j z x k :=
  h.strict.lift h.monic hk

theorem of_seq {k} (hk : S.Sub j z y (k ≫ₐ f)) : S.Sub j z x k where
  good := h.lift hk.good
  monic := hk.monic.of_seq
  degree := by rw [← h.push, ← Mor.range_seq, hk.degree]

end Sub

namespace Qu
variable (h : S.Qu j x y f)
include h

theorem strict : (S.proto j).Strict x y f := (qu_strict h.epic).mp h

theorem pull (V : Sb Y) :
    S.d j x (f.pull V) = S.d j x f.ker + S.d j y V := by
  rw [add_comm]
  apply EReal.coe_eq_coe_iff.mp
  rw [EReal.coe_add]
  exact h.strict.pull_all h.epic V

theorem seq (k : S.Qu j y z g) : S.Qu j x z (f ≫ₐ g) :=
  (qu_strict (h.epic.seq k.epic)).mpr (h.strict.seq_epi k.strict h.epic)

theorem desc (hg : S.Good j x z (f ≫ₐ g)) : S.Good j y z g :=
  h.strict.desc h.epic hg

theorem of_seq (hg : S.Qu j x z (f ≫ₐ g)) : S.Qu j y z g where
  good := h.desc hg.good
  epic := hg.epic.of_seq
  degree := by
    have := hg.degree
    rw [h.degree, Mor.ker_seq, h.pull, add_assoc] at this
    exact add_left_cancel this

end Qu

theorem Short.total (h : S.Short j x y z f g) :
    S.d j y ⊤ = S.d j x ⊤ + S.d j z ⊤ := by
  rw [h.qu.degree, ← h.exact.range, h.sub.degree]

theorem sub_mono (hm : f.Monic) :
    S.Sub j x y f ↔ (S.proto j).Sat y x (.mono f hm) := by
  rw [sub_strict hm, ProtoAdd.sat_mono]

theorem qu_epi (he : f.Epic) :
    S.Qu j x y f ↔ (S.proto j).Sat x y (.epi f he) := by
  rw [qu_strict he, ProtoAdd.sat_epi]

theorem sub_span (S : Atelier G J) (j) (y : S.M Y) (hm : f.Monic) :
    S.Sub j (S.span y (.mono f hm)) y f :=
  (sub_mono hm).mpr (S.sat_span ..)

theorem qu_span (S : Atelier G J) (j) (x : S.M X) (he : f.Epic) :
    S.Qu j x (S.span x (.epi f he)) f :=
  (qu_epi he).mpr (S.sat_span ..)

theorem sat_all {q : Sq X Y} (h : (S.proto S.tr).Sat x y q) (j : J) :
    (S.proto j).Sat x y q := by
  have i : S.Iso S.tr (S.span x q) y (.refl Y) :=
    (S.sat_span _ _ _).unique h
  have r : (S.proto j).Sat (S.span x q) y (.refl Y) :=
    ((S.proto j).sat_iso _ _ (.refl Y)).mpr (i.all j)
  rw [← q.seq_refl]
  exact (S.sat_span _ _ _).seq r

theorem Sub.all (h : S.Sub S.tr x y f) (j : J) : S.Sub j x y f :=
  (sub_mono h.monic).mpr (sat_all ((sub_mono _).mp h) j)

theorem Qu.all (h : S.Qu S.tr x y f) (j : J) : S.Qu j x y f :=
  (qu_epi h.epic).mpr (sat_all ((qu_epi _).mp h) j)

theorem Short.all (h : S.Short S.tr x y z f g) (j : J) : S.Short j x y z f g :=
  ⟨h.sub.all j, h.qu.all j, h.exact⟩

end Atelier
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
