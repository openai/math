module

public import OAI.NumberTheory.BSD.C03.Core
import OAI.NumberTheory.BSD.Cat.Arrow.Rank

/-!
# Degree calculus

Subsidiary lemmas on degrees of cuts (`AC.dlen`). Note that these can be
negative and are not in general monotone (but they are monotone on cuts
of any fixed length).

-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC

variable (A : AC) {X Y Z : A.C.Obj}

@[simp] theorem degree_sub (U : X.Cut) : A.degree U.sub = A.dlen U := rfl

@[simp] theorem degree_quot (U : X.Cut) :
    A.degree U.quot = A.degree X - A.dlen U :=
  eq_sub_of_add_eq' (A.degree_seq U)

theorem dlen_range {f : X ⟶ₒ Y} (hf : Injective f) : A.dlen f.range = A.degree X := by
  symm
  refine A.degree_iso ⟨f.restrict _ le_rfl, ?_, ?_⟩
  · exact fun _ _ h => hf (by simpa using congrArg f.range.incl h)
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := Hom.mem_range.mp hy
    exact ⟨x, rfl⟩

@[simp] theorem dlen_top : A.dlen (⊤ : X.Cut) = A.degree X := by
  simpa only [Hom.range_eq_top.mpr (show Surjective X.id from surjective_id)] using
    A.dlen_range (show Injective X.id from injective_id)

theorem dlen_range_add_ker (f : X ⟶ₒ Y) :
    A.dlen f.range + A.dlen f.ker = A.degree X := by
  let g := f.descend f.ker le_rfl
  have eq (x : X) : g (f.ker.proj x) = f x := f.descend_proj ..
  have hg : Injective g := by
    intro x y h
    obtain ⟨x,rfl⟩ := f.ker.proj_surjective x
    obtain ⟨y,rfl⟩ := f.ker.proj_surjective y
    rwa [Cut.proj_eq_proj, Hom.mem_ker, map_sub, sub_eq_zero, ← eq, ← eq]
  have he : f.range = g.range := by
    ext y
    simp only [Hom.mem_range]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_, eq x⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := f.ker.proj_surjective x
      exact ⟨_, (eq x).symm⟩
  rw [he, A.dlen_range hg, A.degree_quot, sub_add_cancel]

@[simp] theorem dlen_bot : A.dlen (⊥ : X.Cut) = 0 := by
  have h := A.dlen_range_add_ker X.id
  rw [A.dlen_range (show Injective X.id from injective_id),
      Hom.ker_eq_bot.mpr (show Injective X.id from injective_id)] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem degree_short {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} (h : f.Short g) :
    A.degree X + A.degree Z = A.degree Y := by
  have he : f.range = g.ker := h.2.1
  rw [add_comm, ← A.dlen_range h.1, he, ← A.dlen_top, ← Hom.range_eq_top.mpr h.2.2]
  exact A.dlen_range_add_ker g

theorem dlen_map_of_injective {f : X ⟶ₒ Y} (hf : Injective f) (U : X.Cut) :
    A.dlen (f.map U) = A.dlen U := by
  have he : f.map U = (f.comp U.incl).range := by
    rw [← Hom.map_top, Hom.comp_map, Hom.map_top, Cut.range_incl]
  rw [he]
  exact A.dlen_range (f := f.comp U.incl) (hf.comp U.incl_injective)

@[simp] theorem dlen_incl_map (U : X.Cut) (V : U.sub.Cut) :
    A.dlen (U.incl.map V) = A.dlen V :=
  A.dlen_map_of_injective U.incl_injective V

@[simp] theorem dlen_iso_map (e : X ≅ₒ Y) (U : X.Cut) :
    A.dlen (e.hom.map U) = A.dlen U :=
  A.dlen_map_of_injective e.bijective.1 U

theorem dlen_rank (f : X ⟶ₒ Y) (U : X.Cut) :
    A.dlen (f.map U) + A.dlen (U ⊓ f.ker) = A.dlen U := by
  have h := A.dlen_range_add_ker (f.comp U.incl)
  rw [← A.dlen_incl_map U, ← Hom.comap_bot, Hom.comp_comap, Hom.map_comap,
      ← Hom.map_top, Hom.comp_map] at h
  simpa using h

theorem dlen_map (f : X ⟶ₒ Y) (U : X.Cut) :
    A.dlen (f.map U) = A.dlen U - A.dlen (U ⊓ f.ker) :=
  eq_sub_of_add_eq (A.dlen_rank f U)

theorem dlen_comap (f : X ⟶ₒ Y) (V : Y.Cut) :
    A.dlen (f.comap V) = A.dlen (f.range ⊓ V) + A.dlen f.ker := by
  have le : f.ker ≤ f.comap V := f.comap_mono bot_le
  have h := A.dlen_rank f (f.comap V)
  rwa [Hom.map_comap, inf_eq_right.mpr le, eq_comm] at h

theorem dlen_comap_of_surjective {f : X ⟶ₒ Y} (hf : Surjective f) (V : Y.Cut) :
    A.dlen (f.comap V) = A.dlen V + A.dlen f.ker := by
  rw [A.dlen_comap, Hom.range_eq_top.mpr hf, top_inf_eq]

@[simp] theorem dlen_iso_comap (e : X ≅ₒ Y) (V : Y.Cut) :
    A.dlen (e.hom.comap V) = A.dlen V := by
  rw [A.dlen_comap_of_surjective e.bijective.2,
      Hom.ker_eq_bot.mpr e.bijective.1, dlen_bot, add_zero]

@[simp] theorem dlen_incl_comap (U V : X.Cut) :
    A.dlen (U.incl.comap V) = A.dlen (U ⊓ V) := by simp [dlen_comap]

@[simp] theorem dlen_proj_map (U V : X.Cut) :
    A.dlen (U.proj.map V) = A.dlen V - A.dlen (V ⊓ U) := by simp [dlen_map]

@[simp] theorem dlen_proj_comap (U : X.Cut) (V : U.quot.Cut) :
    A.dlen (U.proj.comap V) = A.dlen V + A.dlen U := by simp [dlen_comap]

theorem degree_interval (U V : X.Cut) :
    A.degree (U.interval V) = A.dlen V - A.dlen (V ⊓ U) :=
  A.dlen_proj_map U V

theorem degree_interval_of_le {U V : X.Cut} (h : U ≤ V) :
    A.degree (U.interval V) = A.dlen V - A.dlen U := by
  rw [degree_interval, inf_eq_right.mpr h]

theorem dlen_mod (U V : X.Cut) :
    A.dlen (U ⊔ V) + A.dlen (U ⊓ V) = A.dlen U + A.dlen V := by
  have h := A.dlen_proj_comap U (U.proj.map V)
  rw [Hom.comap_map, Cut.ker_proj, dlen_proj_map, inf_comm] at h
  rw [h, add_right_comm, sub_add_cancel, add_comm]

@[simp] theorem dlen_prod (U : X.Cut) (V : Y.Cut) :
    A.dlen (U.prod V) = A.dlen U + A.dlen V := by
  have he : U.prod V ⊓ (X.fst Y).ker = (X.inr Y).map V := by
    ext ⟨x,y⟩
    rw [Cut.mem_inf, Cut.mem_prod, Hom.mem_ker, Hom.mem_map]
    constructor
    · rintro ⟨⟨_,hy⟩,hx⟩
      change x = 0 at hx
      subst x
      exact ⟨y,hy,rfl⟩
    · rintro ⟨y',hy',he⟩
      rw [← he]
      exact ⟨⟨U.zero_mem,hy'⟩,rfl⟩
  rw [← A.dlen_rank (X.fst Y), he, fst_map_prod,
      A.dlen_map_of_injective inr_injective]

@[simp] theorem degree_prod (X Y : A.C.Obj) :
    A.degree (X ×ₒ Y) = A.degree X + A.degree Y := by
  simpa using A.dlen_prod (⊤ : X.Cut) (⊤ : Y.Cut)

-- Proof as in SF.Stage.Obj.Cut.len_pi.
theorem dlen_pi {ι : Type} [Fintype ι] {B : ι → A.C.Obj} (U : ∀ i, (B i).Cut) :
    A.dlen (Cut.pi U) = ∑ i, A.dlen (U i) := by
  classical
  suffices ∀ s : Finset ι, A.dlen (Cut.pi fun i => if i ∈ s then U i else ⊥) =
      ∑ i ∈ s, A.dlen (U i) by
    simpa using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [← A.dlen_rank (eval B i), Cut.eval_map_pi, ite_eq_left (Finset.mem_insert_self ..),
        Finset.sum_insert hi, ← ih]
    congr 2
    ext x
    simp only [Cut.mem_inf, Cut.mem_pi, Hom.mem_ker, Obj.eval_apply]
    constructor
    · rintro ⟨h,e⟩ j
      rcases eq_or_ne j i with rfl | hj
      · simp [e]
      · simpa [hj] using h j
    · intro h
      have e : x i = 0 := by simpa [hi] using h i
      refine ⟨fun j => ?_, e⟩
      rcases eq_or_ne j i with rfl | hj
      · simp [e]
      · simpa [hj] using h j

theorem degree_pi {ι : Type} [Fintype ι] (B : ι → A.C.Obj) :
    A.degree (A.C.pi B) = ∑ i, A.degree (B i) := by
  simpa using A.dlen_pi (fun i => (⊤ : (B i).Cut))

@[simp] theorem dlen_graphOn (f : X ⟶ₒ Y) (U : X.Cut) :
    A.dlen (f.graphOn U) = A.dlen U := by
  have he : f.graphOn U = (X.id.prod f).map U := by
    ext ⟨x,y⟩
    rw [Hom.mem_graphOn, Hom.mem_map]
    exact ⟨fun ⟨hx,h⟩ => ⟨x,hx,Prod.ext rfl h⟩, by rintro ⟨x,hx,e⟩; rw [← e]; exact ⟨hx,rfl⟩⟩
  rw [he]
  exact A.dlen_map_of_injective (fun _ _ h => congrArg Prod.fst h) U

@[simp] theorem dlen_graph (f : X ⟶ₒ Y) : A.dlen f.graph = A.degree X := by
  simpa [Hom.graphOn] using A.dlen_graphOn f ⊤

/-! ## Strictness -/

theorem degree_zero (h : Subsingleton X) : A.degree X = 0 := by
  have he : (⊤ : X.Cut) = ⊥ := bot_unique fun x _ => Cut.mem_bot.mpr (h.elim x 0)
  rw [← A.dlen_top, he, A.dlen_bot]

theorem degree_nonneg (h : X.vol = 0) : 0 ≤ A.degree X := by
  by_cases e : Subsingleton X
  · exact le_of_eq (A.degree_zero e).symm
  · exact (A.degree_pos h e).le

theorem subsingleton_of_degree (h : X.vol = 0) (hd : A.degree X ≤ 0) : Subsingleton X :=
  by_contra fun e => not_lt.mpr hd (A.degree_pos h e)

theorem degree_zero_iff (h : X.vol = 0) : A.degree X = 0 ↔ Subsingleton X :=
  ⟨fun hd => A.subsingleton_of_degree h hd.le, A.degree_zero⟩

variable {U V : X.Cut}

theorem dlen_nonneg (h : len U = 0) : 0 ≤ A.dlen U :=
  A.degree_nonneg (U.vol_sub.trans h)

theorem dlen_pos (h : len U = 0) (hne : U ≠ ⊥) : 0 < A.dlen U := by
  apply A.degree_pos (U.vol_sub.trans h)
  intro e
  apply hne
  exact bot_unique fun x hx => Cut.mem_bot.mpr (congrArg U.incl (e.elim ⟨x,hx⟩ 0))

theorem bot_of_dlen (h : len U = 0) (hd : A.dlen U ≤ 0) : U = ⊥ :=
  by_contra fun e => not_lt.mpr hd (A.dlen_pos h e)

theorem dlen_zero_iff (h : len U = 0) : A.dlen U = 0 ↔ U = ⊥ :=
  ⟨fun hd => A.bot_of_dlen h hd.le, fun e => e.symm ▸ A.dlen_bot⟩

theorem dlen_lt (h : U < V) (he : len U = len V) : A.dlen U < A.dlen V := by
  rw [← sub_pos, ← degree_interval_of_le A h.le]
  apply A.dlen_pos (U := U.proj.map V)
  · rw [Cut.len_proj_map, gap, inf_eq_right.mpr h.le, he, sub_self]
  · intro e
    apply h.not_ge
    rw [← U.ker_proj]
    exact Hom.map_le.mp e.le

theorem dlen_le (h : U ≤ V) (he : len U = len V) : A.dlen U ≤ A.dlen V := by
  obtain rfl|h := h.eq_or_lt
  · exact le_rfl
  · exact (A.dlen_lt h he).le

theorem eq_of_dlen (h : U ≤ V) (he : len U = len V) (hd : A.dlen V ≤ A.dlen U) :
    U = V :=
  by_contra fun e => not_lt.mpr hd (A.dlen_lt (h.lt_of_ne e) he)

theorem dlen_le_degree (he : len U = X.vol) : A.dlen U ≤ A.degree X :=
  (A.dlen_le le_top he).trans_eq A.dlen_top

theorem top_of_dlen (he : len U = X.vol) (hd : A.degree X ≤ A.dlen U) : U = ⊤ :=
  A.eq_of_dlen le_top he (A.dlen_top.trans_le hd)

theorem dlen_strictMono (h : X.vol = 0) : StrictMono (A.dlen (X := X)) := by
  have he (U : X.Cut) : len U = 0 :=
    le_antisymm (U.len_le_vol.trans_eq h) U.len_nonneg
  exact fun U V huv => A.dlen_lt huv ((he U).trans (he V).symm)

theorem dlen_mono (h : X.vol = 0) : Monotone (A.dlen (X := X)) :=
  (A.dlen_strictMono h).monotone

variable {f : X ⟶ₒ Y}

theorem degree_le_of_injective (hf : Injective f) (h : X.vol = Y.vol) :
    A.degree X ≤ A.degree Y := by
  rw [← A.dlen_range hf]
  exact A.dlen_le_degree ((Hom.rk_of_injective hf).trans h)

theorem surjective_of_degree (hf : Injective f) (h : X.vol = Y.vol)
    (hd : A.degree Y ≤ A.degree X) : Surjective f :=
  Hom.range_eq_top.mp <| A.top_of_dlen ((Hom.rk_of_injective hf).trans h)
    (hd.trans_eq (A.dlen_range hf).symm)

theorem degree_le_of_surjective (hf : Surjective f) (h : X.vol = Y.vol) :
    A.degree Y ≤ A.degree X := by
  rw [← A.dlen_range_add_ker f, Hom.range_eq_top.mpr hf, dlen_top]
  apply le_add_of_nonneg_right
  apply A.dlen_nonneg
  rw [Hom.len_ker_eq_sub, Hom.rk_of_surjective hf, h, sub_self]

theorem injective_of_degree (hf : Surjective f) (h : X.vol = Y.vol)
    (hd : A.degree X ≤ A.degree Y) : Injective f := by
  rw [← A.dlen_range_add_ker f, Hom.range_eq_top.mpr hf, dlen_top] at hd
  apply Hom.ker_eq_bot.mp
  apply A.bot_of_dlen _ (by simpa using hd)
  rw [Hom.len_ker_eq_sub, Hom.rk_of_surjective hf, h, sub_self]

theorem dlen_map_le (h : len (f.map U) = len U) : A.dlen (f.map U) ≤ A.dlen U := by
  rw [A.dlen_map]
  apply sub_le_self
  apply A.dlen_nonneg
  have e := f.rank U
  rw [h] at e
  exact add_left_cancel (e.trans (add_zero _).symm)

theorem dlen_map_le_of_torsion (f : X ⟶ₒ Y) (h : len U = 0) :
    A.dlen (f.map U) ≤ A.dlen U :=
  A.dlen_map_le <| le_antisymm (f.len_map_le U) (h.trans_le (Cut.len_nonneg _))

end OAI.NumberTheory.BSD.AC
