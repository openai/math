module

public import OAI.NumberTheory.Langlands.AFExact
public import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Action of additive functors on subobjects

`F.sub` acts on subobjects via images, even if `F` isn't exact.

* It always preserves order, products, graph and inequalities `f.push S ≤ T`.
* A right exact functor preserves ranges, pushforward and sum.
* A left exact functor preserves kernels, pullback and intersection.
* Faithfulness implies reflection of order.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {D : Ac} [Abel D] {E : Ac} [Abel E]
variable {F G : AF C D} {H : AF D E}
variable {X Y Z W : C}

namespace bip

theorem ker_lift (f : Mor X Y) (g : Mor X Z) :
    (lift f g).ker = f.ker ⊓ g.ker := Sb.ext (by simp)

theorem range_desc (f : Mor X Z) (g : Mor Y Z) :
    (desc f g).range = f.range ⊔ g.range := by
  refine Sb.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨p, rfl⟩
    exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, (desc_apply ..).symm⟩
  · rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    exact ⟨pair x y, by simp⟩

theorem ker_map (f : Mor X Y) (g : Mor Z W) :
    (map f g).ker = f.ker.prod g.ker := Sb.ext (by simp)

theorem range_map (f : Mor X Y) (g : Mor Z W) :
    (map f g).range = f.range.prod g.range := by
  refine Sb.ext fun p => ⟨?_, ?_⟩
  · rintro ⟨q, rfl⟩
    rw [Sb.mem_prod, map_apply, fst_pair, snd_pair]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨z, hz⟩⟩
    exact ⟨pair x z, by simp [hx, hz]⟩

theorem monic_map {f : Mor X Y} {g : Mor Z W} (hf : f.Monic) (hg : g.Monic) :
    (map f g).Monic := by
  intro p q h
  rw [map_apply, map_apply, pair_inj] at h
  exact el_ext (hf h.1) (hg h.2)

theorem epic_map {f : Mor X Y} {g : Mor Z W} (hf : f.Epic) (hg : g.Epic) :
    (map f g).Epic := by
  intro p
  obtain ⟨x, hx⟩ := hf (fst.act p)
  obtain ⟨z, hz⟩ := hg (snd.act p)
  exact ⟨pair x z, by simp [hx, hz]⟩

theorem exact_map {X' Y' Z' : C} {f : Mor X Y} {g : Mor Y Z} {f' : Mor X' Y'} {g' : Mor Y' Z'}
    (h : ExactA f g) (h' : ExactA f' g') : ExactA (map f f') (map g g') := by
  rw [ExactA.iff_range, range_map, ker_map, h.range, h'.range]

theorem range_graph (f : Mor X Y) : (lift (aid X) f).range = f.graph := by
  refine Sb.ext fun p => ⟨?_, fun h => ⟨fst.act p, ?_⟩⟩
  · rintro ⟨x, rfl⟩; simp
  · rw [lift_apply, Mor.aid_apply, Mor.mem_graph.mp h, pair_eta]

theorem monic_graph (f : Mor X Y) : (lift (aid X) f).Monic := by
  intro x y h
  simpa using congrArg fst.act h

end bip

namespace AF

theorem mem_sub {S : Sb X} {x} :
    x ∈ F.sub S ↔ ∃ a, F.map S.incl a = x := .rfl

@[simp] theorem id_sub (S : Sb X) : (AF.id C).sub S = S := S.range_incl

section

variable (F)

theorem map_range_le_sub {f : Mor X Y} {T : Sb Y} (h : f.range ≤ T) :
    (F.map f).range ≤ F.sub T := by
  rw [← T.lift_incl f h, map_seq]
  exact Mor.range_seq_le ..

theorem sub_mono : Monotone (F.sub (X := X)) :=
  fun S _ h => F.map_range_le_sub (S.range_incl.le.trans h)

theorem map_sends {f : Mor X Y} {S T} (h : f.Sends S T) :
    (F.map f).Sends (F.sub S) (F.sub T) := by
  rw [Mor.sends_iff_push, sub, ← Mor.range_seq, ← map_seq]
  apply F.map_range_le_sub
  rw [Mor.range_seq, Sb.range_incl]
  exact Mor.sends_iff_push.mp h

theorem push_sub_le (f : Mor X Y) (S : Sb X) :
    (F.map f).push (F.sub S) ≤ F.sub (f.push S) :=
  Mor.sends_iff_push.mp (F.map_sends (Mor.sends_iff_push.mpr le_rfl))

theorem sub_pull_le (f : Mor X Y) (T : Sb Y) :
    F.sub (f.pull T) ≤ (F.map f).pull (F.sub T) :=
  Mor.sends_iff_pull.mp (F.map_sends (Mor.sends_iff_pull.mpr le_rfl))

theorem sub_le_ker {f : Mor X Y} {S : Sb X} (h : S ≤ f.ker) :
    F.sub S ≤ (F.map f).ker := by
  rw [sub, Mor.range_le_ker_iff, ← map_seq, Mor.le_ker_iff.mp h, map_zero]

theorem sub_le_ker_proj (S : Sb X) :
    F.sub S ≤ (F.map S.proj).ker := F.sub_le_ker S.ker_proj.ge

@[simp] theorem sub_bot : F.sub (⊥ : Sb X) = ⊥ := by
  have := F.sub_le_ker (f := aid X) bot_le
  simpa using this

@[simp] theorem sub_top : F.sub (⊤ : Sb X) = ⊤ := by
  have := F.map_range_le_sub (f := aid X) le_top
  simpa using this

theorem sub_range_of_monic {f : Mor X Y} (hf : f.Monic) :
    F.sub f.range = (F.map f).range := by
  have hmono : f.factor.Monic := Mor.Monic.of_seq (g := f.range.incl) (by rwa [f.factor_incl])
  have he := (F.map_isIso (hmono.isIso f.factor_epic)).epic
  rw [sub, ← he.range_seq, ← map_seq, f.factor_incl]

theorem sub_push_of_monic {f : Mor X Y} (hf : f.Monic) (S : Sb X) :
    F.sub (f.push S) = (F.map f).push (F.sub S) := by
  change _ = (F.map f).push (F.map S.incl).range
  rw [← Mor.range_seq, ← map_seq,
    ← F.sub_range_of_monic (S.incl_monic.seq hf), Mor.range_seq, Sb.range_incl]

theorem seq_sub_le (H : AF D E) (S : Sb X) :
    (F.seq H).sub S ≤ H.sub (F.sub S) :=
  H.map_range_le_sub le_rfl

theorem sub_prod (S : Sb X) (T : Sb Y) :
    (F.bipIso X Y).hom.push (F.sub (S.prod T)) = (F.sub S).prod (F.sub T) := by
  have hr : (bip.map S.incl T.incl).range = S.prod T := by simp [bip.range_map]
  rw [← hr, F.sub_range_of_monic (bip.monic_map S.incl_monic T.incl_monic),
    ← Mor.range_seq, F.bipIso_natural, (F.bipIso _ _).hom_epic.range_seq, bip.range_map]
  rfl

theorem sub_graph (f : Mor X Y) :
    (F.bipIso X Y).hom.push (F.sub f.graph) = (F.map f).graph := by
  rw [← bip.range_graph, F.sub_range_of_monic (bip.monic_graph f),
    ← Mor.range_seq, F.bipIso_lift, map_aid, bip.range_graph]

end

namespace Faithful

theorem sends_iff (h : F.Faithful) {f : Mor X Y} {S T} :
    (F.map f).Sends (F.sub S) (F.sub T) ↔ f.Sends S T := by
  refine ⟨fun he => ?_, F.map_sends⟩

  have h' : (S.incl ≫ₐ f) ≫ₐ T.proj = 0 := by
    apply h
    rw [map_seq, map_seq, map_zero, ← Mor.range_le_ker_iff, Mor.range_seq]
    exact (Mor.sends_iff_push.mp he).trans (F.sub_le_ker_proj T)
  rw [← Mor.range_le_ker_iff, Mor.range_seq, Sb.range_incl, Sb.ker_proj] at h'
  exact Mor.sends_iff_push.mpr h'

theorem sub_le_sub (h : F.Faithful) {S T : Sb X} :
    F.sub S ≤ F.sub T ↔ S ≤ T := by
  simpa [Mor.sends_aid_iff] using h.sends_iff (f := aid X) (S := S) (T := T)

theorem sub_injective (h : F.Faithful) : Function.Injective (F.sub (X := X)) :=
  fun _ _ he => le_antisymm (h.sub_le_sub.mp he.le) (h.sub_le_sub.mp he.ge)

theorem sub_inj (h : F.Faithful) {S T : Sb X} : F.sub S = F.sub T ↔ S = T :=
  h.sub_injective.eq_iff

end Faithful

namespace RightExact

theorem sub_range (h : F.RightExact) (f : Mor X Y) :
    F.sub f.range = (F.map f).range := by
  rw [sub, ← (h.map_epic f.factor_epic).range_seq, ← map_seq, f.factor_incl]

theorem sub_push (h : F.RightExact) (f : Mor X Y) (S : Sb X) :
    F.sub (f.push S) = (F.map f).push (F.sub S) := by
  change _ = (F.map f).push (F.map S.incl).range
  rw [← Mor.range_seq, ← map_seq, ← h.sub_range, Mor.range_seq, Sb.range_incl]

theorem sub_sup (h : F.RightExact) (S T : Sb X) :
    F.sub (S ⊔ T) = F.sub S ⊔ F.sub T := by
  have hr : (bip.desc S.incl T.incl).range = S ⊔ T := by simp [bip.range_desc]
  rw [← hr, h.sub_range,
    ← (F.bipIso _ _).inv_epic.range_seq, bipIso_desc, bip.range_desc]
  rfl

theorem seq_sub (h : H.RightExact) (F : AF C D) (S : Sb X) :
    (F.seq H).sub S = H.sub (F.sub S) :=
  (h.sub_range _).symm

theorem sub_eq_ker_proj (h : F.RightExact) (S : Sb X) :
    F.sub S = (F.map S.proj).ker :=
  (h S.short.exact S.proj_epic).1.range

end RightExact

namespace LeftExact

theorem sub_ker (h : F.LeftExact) (f : Mor X Y) :
    F.sub f.ker = (F.map f).ker :=
  (h f.exact_ker f.ker.incl_monic).1.range

theorem sub_eq_ker_proj (h : F.LeftExact) (S : Sb X) :
    F.sub S = (F.map S.proj).ker :=
  (h S.short.exact S.incl_monic).1.range

theorem sub_pull (h : F.LeftExact) (f : Mor X Y) (T : Sb Y) :
    F.sub (f.pull T) = (F.map f).pull (F.sub T) := by
  rw [h.sub_eq_ker_proj T, ← Mor.ker_seq, ← map_seq, ← h.sub_ker, Mor.ker_seq, Sb.ker_proj]

theorem sub_inf (h : F.LeftExact) (S T : Sb X) :
    F.sub (S ⊓ T) = F.sub S ⊓ F.sub T := by
  have hr : (bip.lift S.proj T.proj).ker = S ⊓ T := by simp [bip.ker_lift]
  rw [← hr, h.sub_ker, ← (F.bipIso _ _).hom_monic.ker_seq,
    bipIso_lift, bip.ker_lift, h.sub_eq_ker_proj, h.sub_eq_ker_proj T]

theorem seq_sub (h : F.LeftExact) (H : AF D E) (S : Sb X) :
    (F.seq H).sub S = H.sub (F.sub S) :=
  (H.sub_range_of_monic (h.map_monic S.incl_monic)).symm

end LeftExact

namespace Exact

theorem sub_range (h : F.Exact) (f : Mor X Y) :
    F.sub f.range = (F.map f).range :=
  h.rightExact.sub_range f

theorem sub_push (h : F.Exact) (f : Mor X Y) (S : Sb X) :
    F.sub (f.push S) = (F.map f).push (F.sub S) :=
  h.rightExact.sub_push f S

theorem sub_sup (h : F.Exact) (S T : Sb X) :
    F.sub (S ⊔ T) = F.sub S ⊔ F.sub T :=
  h.rightExact.sub_sup S T

theorem sub_eq_ker_proj (h : F.Exact) (S : Sb X) :
    F.sub S = (F.map S.proj).ker :=
  h.rightExact.sub_eq_ker_proj S

theorem sub_ker (h : F.Exact) (f : Mor X Y) :
    F.sub f.ker = (F.map f).ker :=
  h.leftExact.sub_ker f

theorem sub_pull (h : F.Exact) (f : Mor X Y) (T : Sb Y) :
    F.sub (f.pull T) = (F.map f).pull (F.sub T) :=
  h.leftExact.sub_pull f T

theorem sub_inf (h : F.Exact) (S T : Sb X) :
    F.sub (S ⊓ T) = F.sub S ⊓ F.sub T :=
  h.leftExact.sub_inf S T

theorem seq_sub (h : F.Exact) (H : AF D E) (S : Sb X) :
    (F.seq H).sub S = H.sub (F.sub S) :=
  h.leftExact.seq_sub H S

end Exact

/-! ### Comparison maps -/

/-- Canonical epi from image of the object to object of the image. -/
def objComp (F : AF C D) (S : Sb X) : Mor (F S.obj) (F.sub S).obj := (F.map S.incl).factor

@[simp] theorem objComp_incl (F : AF C D) (S : Sb X) :
    F.objComp S ≫ₐ (F.sub S).incl = F.map S.incl :=
  (F.map S.incl).factor_incl

theorem objComp_epic (F : AF C D) (S : Sb X) : (F.objComp S).Epic :=
  (F.map S.incl).factor_epic

theorem objComp_natural (F : AF C D) {f : Mor X Y} {S T} (h : f.Sends S T) :
    F.map h.restrict ≫ₐ F.objComp T = F.objComp S ≫ₐ (F.map_sends h).restrict := by
  apply (F.sub T).incl_monic.cancel.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, objComp_incl, Mor.Sends.restrict_incl,
    ← Mor.seq_assoc (F.objComp S), objComp_incl, ← map_seq, h.restrict_incl, map_seq]

theorem LeftExact.objComp_isIso (h : F.LeftExact) (S : Sb X) : (F.objComp S).IsIso := by
  refine Mor.Monic.isIso ?_ (F.objComp_epic S)
  apply Mor.Monic.of_seq (g := (F.sub S).incl)
  rw [objComp_incl]
  exact h.map_monic S.incl_monic

/-- Canonical map from quotient of the image to image of the quotient. -/
def quotComp (F : AF C D) (S : Sb X) : Mor (F.sub S).quot (F S.quot) :=
  (F.sub S).desc _ (F.sub_le_ker_proj S)

@[simp] theorem proj_quotComp (F : AF C D) (S : Sb X) :
    (F.sub S).proj ≫ₐ F.quotComp S = F.map S.proj := Sb.proj_desc ..

theorem quotComp_natural (F : AF C D) {f : Mor X Y} {S T} (h : f.Sends S T) :
    F.quotComp S ≫ₐ F.map h.onQuot = (F.map_sends h).onQuot ≫ₐ F.quotComp T := by
  apply (F.sub S).proj_epic.cancel.mp
  rw [← Mor.seq_assoc, proj_quotComp, ← map_seq, h.proj_onQuot,
    ← Mor.seq_assoc, Mor.Sends.proj_onQuot, Mor.seq_assoc, proj_quotComp, map_seq]

theorem quotComp_monic_of_eq (F : AF C D) (S : Sb X) (e : F.sub S = (F.map S.proj).ker) :
    (F.quotComp S).Monic := by
  rw [Mor.monic_iff_ker]
  apply (F.sub S).proj_epic.pull_injective
  rw [← Mor.ker_seq, proj_quotComp, Mor.pull_bot, Sb.ker_proj]
  exact e.symm

theorem LeftExact.quotComp_monic (h : F.LeftExact) (S : Sb X) : (F.quotComp S).Monic :=
  F.quotComp_monic_of_eq S (h.sub_eq_ker_proj S)

theorem RightExact.quotComp_isIso (h : F.RightExact) (S : Sb X) : (F.quotComp S).IsIso := by
  apply (F.quotComp_monic_of_eq S (h.sub_eq_ker_proj S)).isIso
  apply Mor.Epic.of_seq (f := (F.sub S).proj)
  rw [proj_quotComp]
  exact h.map_epic S.proj_epic

end AF

theorem AT.sends_sub (α : AT F G) (S : Sb X) : (α.app X).Sends (F.sub S) (G.sub S) := by
  rw [Mor.sends_iff_push, AF.sub, ← Mor.range_seq, α.natural]
  exact Mor.range_seq_le ..

theorem AT.push_sub (α : AT F G) (S : Sb X) (he : (α.app S.obj).Epic) :
    (α.app X).push (F.sub S) = G.sub S := by
  rw [AF.sub, ← Mor.range_seq, α.natural]
  exact he.range_seq _

theorem AI.push_sub (α : AI F G) (S : Sb X) :
    (α.app X).hom.push (F.sub S) = G.sub S :=
  α.hom.push_sub S (α.app _).hom_epic

theorem AI.pull_sub (α : AI F G) (S : Sb X) :
    (α.app X).hom.pull (G.sub S) = F.sub S := by
  rw [← α.push_sub, (α.app X).hom_monic.pull_push]

end OAI.NumberTheory.Langlands
