module
public import OAI.NumberTheory.EllipticRank.Arrow.Repeat
public import OAI.NumberTheory.RankCircuits.HX.DimPi
public import OAI.NumberTheory.RankCircuits.HX.Factor
public import OAI.NumberTheory.EllipticRank.Arrow.Hall
public import OAI.NumberTheory.RankCircuits.HX.DescPi

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
set_option synthInstance.maxSize 4096

open HX Obj
attribute [local implicit_reducible] Knobs.prod

variable (z : Performance) [z.Airy] (m : FQ.Mill z.input)

/-- Unpadding the hall (pad projection): whole, of width dimension.
See `solos_bijective`: hall is exactly product of booth over pad. -/
@[implicit_reducible] def booth : m.C.Obj :=
  ((z.hall m).num.image (z.pick 0)).obj

instance : (z.booth m).Whole where
  den := rfl
  le U := by
    change U ≤ (z.hall m).num.image (z.pick 0)
    intro s x hx
    refine Zone.mem_image.mpr ⟨_, Whole.le (z.hall m) _ (Zone.act_mem_image (z.poke 0) hx), ?_⟩
    rw [← act_comp,pick_poke,act_id]

theorem ht_booth : m.ht (z.booth m).num = 0 :=
  le_antisymm ((m.ht_isWeight.image_le ..).trans_eq (z.ht_hall m)) (m.ht_isWeight.nonneg _)

set_option allowUnsafeReducibility true
attribute [local reducible] Knobs.pi FQ.Input.reg FQ.Input.tuple padWire rawWire

theorem inverse_exists :
    ∃ g, (Knobs.tuple z.pick).comp g = Knobs.id _ ∧
      g.comp (Knobs.tuple z.pick) = Knobs.id _ := by
  std_named [P := z.p, hp := z.input.packs (fun _ : z.Pad => z.rawWire)]

  obtain ⟨_,rfl⟩ := hp
  refine ⟨(P.pack P.shard).symm.toLinearMap,?_⟩
  simp only [FQ.Input.want_self]
  exact ⟨rfl,rfl⟩

abbrev solo (j : z.Pad) : z.hall m ⟶ₕ z.booth m := (z.hall m).byMap _ (z.pick j)
abbrev returnTo (j : z.Pad) : z.booth m ⟶ₕ z.hall m := (z.booth m).byMap _ (z.poke j)

@[simp] theorem solo_return (j) {s} (x : (z.booth m).El s) :
    z.solo m j (z.returnTo m j x) = x := by
  unfold solo returnTo; rw [← Hom.comp_apply, ← byMap_comp,pick_poke]
  exact Hom.id_apply x

@[legal] theorem legal_solo : Legal (z.solo m) := by unfold solo; legal
@[legal] theorem legal_returnTo : Legal (z.returnTo m) := by unfold returnTo; legal

theorem solos_bijective : (Hom.pi (z.solo m)).Bijective := by
  obtain ⟨g,hg,gh⟩ := z.inverse_exists
  have e : (z.hall m).byMap (Πₕ _ : z.Pad, z.booth m) (Knobs.tuple z.pick) =
      Hom.pi (z.solo m) :=
    Descends.hom_tuple fun i => (z.hall m).descends (z.booth m) (z.pick i)
  rw [← e]
  refine Hom.bijective_of_inverse ((Πₕ _ : z.Pad, z.booth m).byMap (z.hall m) g) ?_ ?_
  · intro x; rw [← Hom.comp_apply, ← byMap_comp, gh]; exact Hom.id_apply x
  · intro x; rw [← Hom.comp_apply, ← byMap_comp, hg]; exact Hom.id_apply x

theorem dims_booth : z.G.res z.pad * (z.booth m).dim = (z.hall m).dim := by
  rw [(z.solos_bijective m).dim_eq, HX.Obj.dim_pi (fun _ : z.Pad => z.booth m), Scale.sum_const, card_pad]

theorem pad_pos_res : 0 < z.G.res z.pad := by rtrop

theorem dim_booth : (z.booth m).dim = z.G.res z.width := by
  apply mul_left_cancel₀ z.pad_pos_res.ne'
  rw [dims_booth,dim_hall,volume_eq,Scale.res_mul (by trop) (by trop)]

theorem solo_epi (j) : (z.solo m j).Surjective := fun _ _ => ⟨_,z.solo_return m j _⟩

theorem return_mono (j) : (z.returnTo m j).Injective := by
  intro s x y h
  have := congrArg (fun x => z.solo m j x) h
  simpa using this

end OAI.NumberTheory.EllipticRank.Casting.Performance
