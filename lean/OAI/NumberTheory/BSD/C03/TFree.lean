module

public import OAI.NumberTheory.BSD.C03.Core
public import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Torsion and saturation

In any Stage, a cut with torsion-free quotient can be detected from `gap`: any
subobject with zero gap to the cut actually lies in it.

In an arithmetic category we moreover have maximal torsion subobjects. This
gives the saturation operation `A.close`, leaving lengths unchanged.

-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

namespace TF

variable {C : Stage} {X Y Z : C.Obj} {U V : X.Cut}

theorem iso (h : TF X) (e : X ≅ₒ Y) : TF Y :=
  h.of_injective e.symm.hom e.symm.bijective.1

theorem subsingleton (h : TF X) (he : X.vol = 0) : Subsingleton X := by
  have e (x : X) : x = 0 := Cut.mem_bot.mp (h ⊤ he ▸ Cut.mem_top)
  exact ⟨fun x y => (e x).trans (e y).symm⟩

theorem of_subsingleton (h : Subsingleton X) : TF X :=
  fun _ _ => bot_unique fun x _ => Cut.mem_bot.mpr (h.elim x 0)

theorem hom_zero (h : TF Y) (f : X ⟶ₒ Y) (he : X.vol = 0) : f = 0 :=
  Hom.ext fun _ => h.zero_of_mem f ⊤ he Cut.mem_top

theorem le_of_gap (h : TF U.quot) (hg : gap V U = 0) : V ≤ U := by
  have hz := h (U.proj.map V) (by rw [Cut.len_proj_map, hg])
  rwa [← le_bot_iff, Hom.gc, Hom.comap_bot, Cut.ker_proj] at hz

theorem le_of_gap_le (h : TF U.quot) (hg : gap V U ≤ 0) : V ≤ U :=
  h.le_of_gap (le_antisymm hg (gap_nonneg ..))

theorem le_iff_gap (h : TF U.quot) : V ≤ U ↔ gap V U = 0 :=
  ⟨gap_of_le, h.le_of_gap⟩

theorem le_of_len_zero (h : TF U.quot) (he : len V = 0) : V ≤ U := by
  apply h.le_of_gap_le
  rw [gap_eq, sub_nonpos, he]
  exact Cut.len_nonneg _

theorem eq_of_len (h : TF U.quot) (hle : U ≤ V) (he : len U = len V) : U = V :=
  le_antisymm hle (h.le_of_gap (by rw [gap_of_ge hle, he, sub_self]))

theorem quot_of_gap (h : ∀ V, gap V U = 0 → V ≤ U) : TF U.quot := by
  intro W hw
  have he := Hom.map_comap_of_surjective U.proj_surjective W
  have hg := h (U.proj.comap W) (by rw [← Cut.len_proj_map, he, hw])
  rw [← he, ← le_bot_iff, Hom.gc, Hom.comap_bot, Cut.ker_proj]
  exact hg

theorem quot_top (X : C.Obj) : TF (⊤ : X.Cut).quot :=
  quot_of_gap fun _ _ => le_top

theorem quot_bot (h : TF X) : TF (⊥ : X.Cut).quot :=
  quot_of_gap fun V hg => (h V (by simpa [gap_eq] using hg)).le

theorem quot_bot_iff : TF (⊥ : X.Cut).quot ↔ TF X :=
  ⟨fun h _ hu => le_bot_iff.mp (h.le_of_len_zero hu), quot_bot⟩

theorem quot_inf (h : TF U.quot) (k : TF V.quot) : TF (U ⊓ V).quot :=
  quot_of_gap fun W hg =>
    le_inf (h.le_of_gap_le ((gap_anti_right W inf_le_left).trans_eq hg))
      (k.le_of_gap_le ((gap_anti_right W inf_le_right).trans_eq hg))

theorem quot_comap (h : TF U.quot) (f : Y ⟶ₒ X) : TF (f.comap U).quot := by
  refine quot_of_gap fun V hg => ?_
  rw [← Hom.gc]
  exact h.le_of_gap ((f.gap_map V U).trans hg)

theorem quot_ker (h : TF X) (f : Y ⟶ₒ X) : TF f.ker.quot :=
  h.quot_bot.quot_comap f

theorem quot_range (h : TF Z) {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}
    (he : f.Exact g) : TF f.range.quot :=
  he.range.symm ▸ h.quot_ker g

theorem quot_map (h : TF U.quot) (f : X ⟶ₒ Y)
    (hr : TF f.range.quot) (hk : f.ker ≤ U) : TF (f.map U).quot := by
  refine quot_of_gap fun V hg => ?_
  have hv : V ≤ f.range :=
    hr.le_of_gap_le ((gap_anti_right V (f.map_le_range U)).trans_eq hg)
  have he : f.map (f.comap V) = V := by rw [Hom.map_comap, inf_eq_right.mpr hv]
  rw [← he]
  apply f.map_mono
  apply h.le_of_gap
  rwa [← he, Hom.gap_map, Hom.comap_map, sup_eq_right.mpr hk] at hg

theorem quot_map_iff {f : X ⟶ₒ Y} (hr : TF f.range.quot) (hk : f.ker ≤ U) :
    TF (f.map U).quot ↔ TF U.quot := by
  refine ⟨fun h => ?_, fun h => h.quot_map f hr hk⟩
  simpa only [Hom.comap_map, sup_eq_right.mpr hk] using h.quot_comap f

theorem quot_map_injective (h : TF U.quot) {f : X ⟶ₒ Y} (hf : Injective f)
    (hr : TF f.range.quot) : TF (f.map U).quot :=
  h.quot_map f hr (by rw [Hom.ker_eq_bot.mpr hf]; exact bot_le)

theorem quot_incl_map (h : TF U.quot) {W : U.sub.Cut} (hw : TF W.quot) :
    TF (U.incl.map W).quot :=
  hw.quot_map_injective U.incl_injective (by rwa [Cut.range_incl])

theorem quot_range_of_surjective {f : X ⟶ₒ Y} (hf : Surjective f) :
    TF f.range.quot := by
  rw [Hom.range_eq_top.mpr hf]
  exact quot_top _

theorem quot_proj_map (h : TF V.quot) (huv : U ≤ V) : TF (U.proj.map V).quot :=
  h.quot_map _ (quot_range_of_surjective U.proj_surjective) (by rwa [Cut.ker_proj])

theorem quot_comap_iff {f : Y ⟶ₒ X} (hf : Surjective f) :
    TF (f.comap U).quot ↔ TF U.quot := by
  rw [← quot_map_iff (quot_range_of_surjective hf) (f.ker_le_comap U),
      Hom.map_comap_of_surjective hf]

theorem of_lexact {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} (h : f.LExact g)
    (hx : TF X) (hz : TF Z) : TF Y := by
  have hb := hx.quot_bot.quot_map_injective h.injective (hz.quot_range h.exact)
  rwa [Hom.map_bot, quot_bot_iff] at hb

theorem of_sub_quot (h : TF U.sub) (k : TF U.quot) : TF X :=
  of_lexact U.short.lexact h k

theorem quot_prod {W : Y.Cut} (h : TF U.quot) (k : TF W.quot) :
    TF (U.prod W).quot := by
  have he : U.prod W = (X.fst Y).comap U ⊓ (X.snd Y).comap W := Cut.ext fun _ => Iff.rfl
  rw [he]
  exact (h.quot_comap _).quot_inf (k.quot_comap _)

theorem quot_pi {ι : Type} [Finite ι] {Z : ι → C.Obj} {U : ∀ i, (Z i).Cut}
    (h : ∀ i, TF (U i).quot) : TF (Cut.pi U).quot := by
  refine quot_of_gap fun W hg x hx => Cut.mem_pi.mpr fun i => ?_
  have le : Cut.pi U ≤ (Obj.eval Z i).comap (U i) :=
    fun _ ha => Cut.mem_pi.mp ha i
  exact ((h i).quot_comap (Obj.eval Z i)).le_of_gap_le
    ((gap_anti_right W le).trans_eq hg) hx

end TF

namespace AC

variable (A : AC) {X Y : A.C.Obj}

def torsion (X : A.C.Obj) : X.Cut := (A.exists_torsion X).choose

@[simp] theorem len_torsion (X : A.C.Obj) : len (A.torsion X) = 0 :=
  (A.exists_torsion X).choose_spec.1

theorem free_quot_torsion (X : A.C.Obj) : TF (A.torsion X).quot :=
  (A.exists_torsion X).choose_spec.2

variable {U V : X.Cut}

theorem le_torsion : U ≤ A.torsion X ↔ len U = 0 :=
  ⟨fun h => le_antisymm ((len_mono h).trans_eq (A.len_torsion X)) U.len_nonneg,
   (A.free_quot_torsion X).le_of_len_zero⟩

@[simp] theorem torsion_eq_top : A.torsion X = ⊤ ↔ X.vol = 0 := by
  rw [← top_le_iff, le_torsion, len_top]

@[simp] theorem torsion_eq_bot : A.torsion X = ⊥ ↔ TF X := by
  refine ⟨fun e => ?_, fun h => h _ (A.len_torsion X)⟩
  rw [← TF.quot_bot_iff, ← e]
  exact A.free_quot_torsion X

theorem map_torsion_le (f : X ⟶ₒ Y) :
    f.map (A.torsion X) ≤ A.torsion Y :=
  A.le_torsion.mpr <| le_antisymm ((f.len_map_le _).trans_eq (A.len_torsion X))
    (Cut.len_nonneg _)

/-- Saturation of an arithmetic subobject. -/
def close (U : X.Cut) : X.Cut := U.proj.comap (A.torsion U.quot)

theorem free_quot_close (U : X.Cut) : TF (A.close U).quot :=
  (A.free_quot_torsion _).quot_comap _

theorem le_close_iff : V ≤ A.close U ↔ gap V U = 0 := by
  rw [close, ← Hom.gc, le_torsion, Cut.len_proj_map]

theorem le_close (U : X.Cut) : U ≤ A.close U :=
  A.le_close_iff.mpr (gap_self U)

theorem gap_close_self (U : X.Cut) : gap (A.close U) U = 0 :=
  A.le_close_iff.mp le_rfl

@[simp] theorem len_close (U : X.Cut) : len (A.close U) = len U := by
  have e := A.gap_close_self U
  rwa [gap_of_ge (A.le_close U), sub_eq_zero] at e

@[simp] theorem gap_close_left (U V : X.Cut) : gap (A.close U) V = gap U V := by
  have h := gap_triangle (A.close U) U V
  rw [gap_close_self, zero_add] at h
  exact le_antisymm h (gap_mono_left (A.le_close U) V)

@[simp] theorem gap_close_right (U V : X.Cut) : gap V (A.close U) = gap V U := by
  have h := gap_triangle V (A.close U) U
  rw [gap_close_self, add_zero] at h
  exact le_antisymm (gap_anti_right V (A.le_close U)) h

theorem close_le_iff (h : TF V.quot) : A.close U ≤ V ↔ U ≤ V := by
  rw [h.le_iff_gap, gap_close_left, ← h.le_iff_gap]

@[simp] theorem close_eq_self_iff : A.close U = U ↔ TF U.quot :=
  ⟨fun e => by rw [← e]; exact A.free_quot_close U,
   fun h => le_antisymm ((A.close_le_iff h).mpr le_rfl) (A.le_close U)⟩

@[simp] theorem close_close (U : X.Cut) : A.close (A.close U) = A.close U :=
  A.close_eq_self_iff.mpr (A.free_quot_close _)

@[gcongr] theorem close_mono : Monotone (A.close (X := X)) :=
  fun _ V h => (A.close_le_iff (A.free_quot_close V)).mpr (h.trans (A.le_close V))

@[simp] theorem close_top : A.close (⊤ : X.Cut) = ⊤ := top_unique (A.le_close _)

@[simp] theorem close_bot : A.close (⊥ : X.Cut) = A.torsion X := by
  apply le_antisymm
  · rw [le_torsion, len_close, Cut.len_bot]
  · rw [le_close_iff]
    simp [gap_eq]

theorem close_inf (U V : X.Cut) : A.close (U ⊓ V) = A.close U ⊓ A.close V := by
  apply le_antisymm (le_inf (A.close_mono inf_le_left) (A.close_mono inf_le_right))
  rw [le_close_iff]
  refine le_antisymm ?_ (gap_nonneg ..)
  simpa using gap_inf_le (A.close U) (A.close V) U V

theorem close_comap (f : Y ⟶ₒ X) (U : X.Cut) :
    A.close (f.comap U) = f.comap (A.close U) := by
  have he (V : Y.Cut) : V ≤ A.close (f.comap U) ↔ V ≤ f.comap (A.close U) := by
    rw [le_close_iff, ← Hom.gc, le_close_iff, Hom.gap_map]
  exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)

end AC
end OAI.NumberTheory.BSD
