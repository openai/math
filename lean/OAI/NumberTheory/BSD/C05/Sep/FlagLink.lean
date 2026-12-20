module

public import OAI.NumberTheory.BSD.C05.Sep.FlagPi
public import OAI.NumberTheory.BSD.Cat.Mat.Link
public import OAI.NumberTheory.BSD.Cat.LinkCoherence
public import OAI.NumberTheory.BSD.Cat.Scale

/-!
# Flag transport through additive functors

* `l.relFlag x y` if all cuts transport. General (even non-exact)
  additive functor.
* `l.mapF x` the transported flag, if one exists (in particular if `x`
  is simple, or the functor is scaling and right exact).
* `l.cut_mapF`, `l.rel_mapF`, `l.rel_mapF_simple`.
* `F.mapF` for the functor itself, compatible with root link.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open HeckeWeil.AR

lemma Simple.cut_push_mono {X Y : Type*} [Flags X] [Flags Y] [CutTheory X] [CutTheory Y]
    {x : X} (hs : Simple x) {f : Obj X → Obj Y}
    (hm : Monotone f) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥) (t : ℝ) :
    cut (push f x : Y) t = f (cut x t) := by
  refine congrFun (cut_assemble (X := Y) (show IsFil (f ∘ cut x) from ?_)) t
  have h := isFil_cut x
  obtain ⟨l,hl⟩ := hs.top_mem
  obtain ⟨r,hr⟩ := hs.bot_mem
  refine isFil_bounded (X := Y) _ (hm.comp_antitone h.anti) ?_ l r ?_ ?_
  · intro a
    exact (hs.finite.continuousOn f _ (Set.mem_range_self a)).comp (h.left a)
      (fun _ _ => Set.mem_range_self _)
  · intro a ha
    rw [Function.comp_apply, top_unique (hl.ge.trans (h.anti ha)), ht]
  · intro a ha
    rw [Function.comp_apply, bot_unique ((h.anti ha.le).trans hr.le), hb]

namespace Stage.AddFun
open Obj Function
open scoped unitInterval
local notation "cutF" => HeckeWeil.AR.cut

variable {C D E : Stage} [C.Full] [D.Full] [E.Full]
variable {X Y : C.Obj} {X' Y' : D.Obj}
variable {F : AddFun C D} {l : F.Link X X'} {m : F.Link Y Y'}
variable {x y : X.Flt} {x' y' : X'.Flt}
variable {u : Y.Flt} {u' : Y'.Flt}

/-- If a flag transporting along the additive functor exists, this is the one. -/
def mapF (F : AddFun C D) : X.Flt → (F.obj X).Flt := pushF F.cut

namespace Link

/-- If a flag transporting along the link exists, this is the one. -/
def mapF (l : F.Link X X') : X.Flt → X'.Flt := pushF l.cut

/-- Flags related on all cuts. -/
def relFlag (l : F.Link X X') (x : X.Flt) (x' : X'.Flt) : Prop :=
  ∀ t, l.relCut (cutF x t) (cutF x' t)

namespace relFlag

@[xfer] lemma cut (h : l.relFlag x x') (t : ℝ) : l.relCut (cutF x t) (cutF x' t) := h t

lemma eq (h : l.relFlag x x') : l.mapF x = x' :=
  (congrArg (assemble X'.Flt) (funext h)).trans (assemble_cut x')

lemma unique (h : l.relFlag x x') (k : l.relFlag x y') : x' = y' := h.eq.symm.trans k.eq

lemma congr_eq (h : l.relFlag x x') (k : l.relFlag y y') (e : x = y) : x' = y' := by
  rw [← h.eq, ← k.eq, e]

lemma le (h : l.relFlag x x') (k : l.relFlag y y') (e : x ≤ y) : x' ≤ y' :=
  le_iff_cut.mpr fun t => (h t).le (k t) (le_iff_cut.mp e t)

lemma le_iff [F.Faithful] (h : l.relFlag x x') (k : l.relFlag y y') :
    x' ≤ y' ↔ x ≤ y := by
  rw [le_iff_cut, le_iff_cut]
  exact forall_congr' fun t => (h t).le_iff (k t)

lemma eq_iff [F.Faithful] (h : l.relFlag x x') (k : l.relFlag y y') :
    x' = y' ↔ x = y := by
  rw [le_antisymm_iff, h.le_iff k, k.le_iff h, ← le_antisymm_iff]

lemma range_cut (h : l.relFlag x x') :
    Set.range (cutF x') = l.cut '' Set.range (cutF x) := by
  rw [← Set.range_comp]
  exact congrArg Set.range (funext h).symm

lemma simple (h : l.relFlag x x') (hs : Simple x) : Simple x' := by
  rw [Simple, h.range_cut]
  exact hs.finite.image _

lemma simple_iff [F.Faithful] (h : l.relFlag x x') : Simple x' ↔ Simple x := by
  rw [Simple, Simple, h.range_cut]
  exact Set.finite_image_iff l.injective_cut.injOn

end relFlag

variable (l) in
lemma rel_mapF_simple (hs : Simple x) : l.relFlag x (l.mapF x) := fun t =>
  (hs.cut_push_mono (Y := X'.Flt) l.cut_mono l.cut_top l.cut_bot t).symm

variable (l) in
@[xfer] lemma rel_zero_flag : l.relFlag 0 0 := by
  intro t; rw [cut_zero, cut_zero]
  split_ifs
  · exact l.rel_top
  · exact l.rel_bot

@[xfer] lemma relFlag.shift (h : l.relFlag x x') (s : ℝ) :
    l.relFlag (shift x s) (shift x' s) := by
  intro t; rw [cut_shift, cut_shift]; exact h _

variable (l) in
@[xfer] lemma rel_anchor (s : ℝ) : l.relFlag (anchor s) (anchor s) :=
  l.rel_zero_flag.shift s

@[xfer] lemma relFlag.dil (h : l.relFlag x x') (s : ℝ) :
    l.relFlag (dil s x) (dil s x') := by
  rcases le_or_gt s 0 with hs|hs
  · rw [dil_nonpos hs, dil_nonpos hs]
    exact l.rel_zero_flag
  · intro t; rw [cut_dil hs, cut_dil hs]; exact h _

lemma relFlag.inCap (h : l.relFlag x x') {a b : ℝ} (hcap : InCap a b x) :
    InCap a b x' :=
  ⟨(l.rel_anchor a).le h hcap.1, h.le (l.rel_anchor b) hcap.2⟩

lemma relFlag.inCap_iff [F.Faithful] (h : l.relFlag x x') {a b : ℝ} :
    InCap a b x' ↔ InCap a b x :=
  and_congr ((l.rel_anchor a).le_iff h) (h.le_iff (l.rel_anchor b))

@[xfer] lemma relFlag.clip (h : l.relFlag x x') (a b : ℝ) :
    l.relFlag (clip x a b) (clip x' a b) := by
  intro t
  simp only [HeckeWeil.AR.clip, HeckeWeil.AR.cut_sup, HeckeWeil.AR.cut_inf, cut_anchor]
  split_ifs <;> simp only [sup_top_eq, sup_bot_eq, inf_top_eq, inf_bot_eq] <;>
    first | exact l.rel_top | exact l.rel_bot | exact h t

@[xfer] lemma relCut.ind {U : X.Cut} {U' : X'.Cut} (h : l.relCut U U') :
    l.relFlag (ind U) (ind U') := by
  intro t; rw [cut_ind, cut_ind]
  split_ifs
  · exact l.rel_top
  · exact h
  · exact l.rel_bot

variable (l) in
lemma mapF_ind (U : X.Cut) : l.mapF (ind U) = ind (l.cut U) :=
  (l.rel_cut U).ind.eq

variable (l) in
lemma mapF_anchor (s : ℝ) : l.mapF (anchor s) = anchor s :=
  (l.rel_anchor s).eq

variable (l) in
@[simp] lemma mapF_zero : l.mapF 0 = 0 := l.rel_zero_flag.eq

@[xfer] lemma relFlag.prod (hx : l.relFlag x x') (hu : m.relFlag u u') :
    (l.prod m).relFlag (x.prod u) (x'.prod u') := by
  intro t; rw [Flt.cut_prod, Flt.cut_prod]; exact (hx t).prod (hu t)

variable {ι : Type} [Finite ι] {A : ι → C.Obj} {A' : ι → D.Obj}
variable {s : ∀ i, F.Link (A i) (A' i)}

@[xfer] lemma rel_pi_flag {x : ∀ i, (A i).Flt} {x' : ∀ i, (A' i).Flt}
    (h : ∀ i, (s i).relFlag (x i) (x' i)) :
    (pi s).relFlag (Flt.pi x) (Flt.pi x') := by
  intro t; rw [Flt.cut_pi, Flt.cut_pi]
  exact rel_pi_cut (fun i => h i t)

@[xfer] lemma relFlag.copies (h : l.relFlag x x') (ι : Type) [Finite ι] :
    (l.copies ι).relFlag (x.copies ι) (x'.copies ι) :=
  rel_pi_flag fun _ => h

variable {e : X ≅ₒ Y} {e' : X' ≅ₒ Y'} {f : X ⟶ₒ Y} {f' : X' ⟶ₒ Y'}

@[xfer] lemma relIso.mapF (he : l.relIso m e e') (hx : l.relFlag x x') :
    m.relFlag (e.mapF x) (e'.mapF x') := by
  intro t; rw [Iso.cut_mapF, Iso.cut_mapF]
  exact he.hom.map_of_injective e.injective (hx t)

lemma relIso.mapF_iff (he : l.relIso m e e') :
    m.relFlag (e.mapF x) (e'.mapF x') ↔ l.relFlag x x' :=
  ⟨fun h => by simpa using he.symm.mapF h, he.mapF⟩

@[xfer] lemma relHom.mapF [F.RExact] (h : l.relHom m f f') (hx : l.relFlag x x')
    (hf : Surjective f) :
    m.relFlag (f.mapF x) (f'.mapF x') := by
  intro t; rw [Hom.cut_mapF hf, Hom.cut_mapF (h.surjective hf)]
  exact h.map (hx t)

@[xfer] lemma relHom.comapF [F.LExact] (h : l.relHom m f f') (hu : m.relFlag u u')
    (hf : Injective f) :
    l.relFlag (f.comapF u) (f'.comapF u') := by
  intro t; rw [Hom.cut_comapF hf, Hom.cut_comapF (h.injective hf)]
  exact h.comap (hu t)

@[xfer] lemma relFlag.sup [F.RExact] (h : l.relFlag x x') (k : l.relFlag y y') :
    l.relFlag (x ⊔ y) (x' ⊔ y') := by
  intro t; rw [HeckeWeil.AR.cut_sup, HeckeWeil.AR.cut_sup]
  exact (h t).sup (k t)

@[xfer] lemma relFlag.inf [F.LExact] (h : l.relFlag x x') (k : l.relFlag y y') :
    l.relFlag (x ⊓ y) (x' ⊓ y') := by
  intro t; rw [HeckeWeil.AR.cut_inf, HeckeWeil.AR.cut_inf]
  exact (h t).inf (k t)

lemma id_relFlag (x : X.Flt) : (id X).relFlag x x := fun _ => id_rel_cut _

@[simp] lemma id_mapF (x : X.Flt) : (id X).mapF x = x := (id_relFlag x).eq

variable {G : AddFun D E} {X'' : E.Obj}

lemma relFlag.trans [CompCut G F] {x'' : X''.Flt} {k : G.Link X' X''}
    (hl : l.relFlag x x') (hk : k.relFlag x' x'') :
    (k.comp l).relFlag x x'' := fun t => (hl t).trans (hk t)

lemma relFlag.comp_mapF [CompCut G F] (k : G.Link X' X'') (hl : l.relFlag x x') :
    (k.comp l).mapF x = k.mapF x' := by
  apply congrArg (assemble X''.Flt)
  funext t
  rw [comp_cut, (hl t).eq]

@[simp] lemma pull_mapF (l : F.Link X X') {K : AddFun C D} (e : K.NatIso F) (x : X.Flt) :
    (l.pull e).mapF x = l.mapF x := by
  rw [mapF, mapF, show (l.pull e).cut = l.cut from funext (l.pull_cut e)]

lemma relFlag.pull (hl : l.relFlag x x') {K : AddFun C D} (e : K.NatIso F) :
    (l.pull e).relFlag x x' := fun t => (hl t).pull e

lemma relFlag.change (hl : l.relFlag x x') (l' : F.Link X Y') :
    l'.relFlag x ((l.change l').mapF x') := by
  simpa only [Iso.mapF_refl] using (l.rel_change l').mapF hl

lemma relFlag.relink (hl : l.relFlag x x') (e : X' ≅ₒ Y') :
    (l.relink e).relFlag x (e.mapF x') := by
  simpa using hl.change (l.relink e)

/-! ### Scaling and right exact -/

section
variable (l) [F.RExact] [F.Scaling]

lemma rel_mapF (x : X.Flt) : l.relFlag x (l.mapF x) := by
  obtain ⟨_,h⟩ := l.exists_embed
  exact fun t => (h.toPush.cut_push (X := X.Flt) (Y := X'.Flt) x t).symm

@[simp] lemma cut_mapF (x : X.Flt) (t : ℝ) : cutF (l.mapF x) t = l.cut (cutF x t) :=
  (l.rel_mapF x t).eq.symm

lemma relFlag_iff : l.relFlag x x' ↔ l.mapF x = x' :=
  ⟨relFlag.eq, fun h => h ▸ l.rel_mapF x⟩

lemma mapF_mono : Monotone l.mapF := fun _ _ => (l.rel_mapF _).le (l.rel_mapF _)

lemma mapF_le_mapF [F.Faithful] : l.mapF x ≤ l.mapF y ↔ x ≤ y :=
  (l.rel_mapF x).le_iff (l.rel_mapF y)

lemma mapF_injective [F.Faithful] : Injective l.mapF :=
  fun _ _ => ((l.rel_mapF _).eq_iff (l.rel_mapF _)).mp

lemma comp_mapF [CompCut G F] (k : G.Link X' X'') (x : X.Flt) :
    (k.comp l).mapF x = k.mapF (l.mapF x) :=
  (l.rel_mapF x).comp_mapF k

lemma change_mapF (l' : F.Link X Y') (x : X.Flt) :
    (l.change l').mapF (l.mapF x) = l'.mapF x :=
  ((l.rel_mapF x).change l').eq.symm

lemma relink_mapF (e : X' ≅ₒ Y') (x : X.Flt) :
    (l.relink e).mapF x = e.mapF (l.mapF x) :=
  ((l.rel_mapF x).relink e).eq

@[fun_prop] lemma continuous_mapF : Continuous l.mapF := by
  obtain ⟨_,h⟩ := l.exists_embed
  exact h.toPush.continuous_push (X := X.Flt) (Y := X'.Flt)

lemma simple_mapF (hx : Simple x) : Simple (l.mapF x) :=
  (l.rel_mapF x).simple hx

lemma inCap_mapF {a b : ℝ} (hx : InCap a b x) : InCap a b (l.mapF x) :=
  (l.rel_mapF x).inCap hx

lemma mapF_shift (x : X.Flt) (s : ℝ) :
    l.mapF (shift x s) = shift (l.mapF x) s := by
  obtain ⟨_,h⟩ := l.exists_embed
  exact h.toPush.push_shift (X := X.Flt) (Y := X'.Flt) x s

lemma mapF_dil (s : ℝ) (x : X.Flt) :
    l.mapF (dil s x) = dil s (l.mapF x) := by
  obtain ⟨_,h⟩ := l.exists_embed
  exact h.toPush.push_dil (X := X.Flt) (Y := X'.Flt) s x

lemma mapF_clip (x : X.Flt) (a b : ℝ) :
    l.mapF (clip x a b) = clip (l.mapF x) a b := by
  obtain ⟨_,h⟩ := l.exists_embed
  exact h.toPush.push_clip (X := X.Flt) (Y := X'.Flt) x a b

lemma mapF_cadd (x y : X.Flt) :
    l.mapF (cadd x y) = cadd (l.mapF x) (l.mapF y) := by
  obtain ⟨_,h⟩ := l.exists_embed
  exact h.push_cadd (X := X.Flt) (Y := X'.Flt) x y

variable {l} in
@[xfer] lemma relFlag.cadd (h : l.relFlag x x') (k : l.relFlag y y') :
    l.relFlag (cadd x y) (cadd x' y') := by
  rw [relFlag_iff, mapF_cadd, h.eq, k.eq]

lemma mapF_chord (x y : X.Flt) (t : I) :
    l.mapF (chord x y t) = chord (l.mapF x) (l.mapF y) t := by
  obtain ⟨_,h⟩ := l.exists_embed
  exact h.push_chord (X := X.Flt) (Y := X'.Flt) x y t

variable {l} in
@[xfer] lemma relFlag.chord (h : l.relFlag x x') (k : l.relFlag y y') (t : I) :
    l.relFlag (chord x y t) (chord x' y' t) := by
  rw [relFlag_iff, mapF_chord, h.eq, k.eq]

lemma mapF_inf (x y : X.Flt) :
    l.mapF (x ⊓ y) = l.mapF x ⊓ l.mapF y := by
  obtain ⟨_,h⟩ := l.exists_embed
  exact h.push_inf (X := X.Flt) (Y := X'.Flt) x y

lemma mapF_sup (x y : X.Flt) :
    l.mapF (x ⊔ y) = l.mapF x ⊔ l.mapF y := by
  obtain ⟨_,h⟩ := l.exists_embed
  exact h.push_sup (X := X.Flt) (Y := X'.Flt) x y

lemma mapF_prod (m : F.Link Y Y') (x : X.Flt) (u : Y.Flt) :
    (l.prod m).mapF (x.prod u) = (l.mapF x).prod (m.mapF u) :=
  ((l.rel_mapF x).prod (m.rel_mapF u)).eq

lemma mapF_pi (s : ∀ i, F.Link (A i) (A' i)) (x : ∀ i, (A i).Flt) :
    (pi s).mapF (Flt.pi x) = Flt.pi (fun i => (s i).mapF (x i)) :=
  (rel_pi_flag fun i => (s i).rel_mapF (x i)).eq

lemma mapF_copies (ι : Type) [Finite ι] (x : X.Flt) :
    (l.copies ι).mapF (x.copies ι) = (l.mapF x).copies ι :=
  ((l.rel_mapF x).copies ι).eq

lemma mapF_mapF (m : F.Link Y Y') (hf : Surjective f) (x : X.Flt) :
    m.mapF (f.mapF x) = (l.map m f).mapF (l.mapF x) :=
  ((l.rel_map m f).mapF (l.rel_mapF x) hf).eq

lemma mapF_comapF (m : F.Link Y Y') (hf : Injective f) (u : Y.Flt) :
    l.mapF (f.comapF u) = (l.map m f).comapF (m.mapF u) := by
  have := F.exact_of_scaling
  exact ((l.rel_map m f).comapF (m.rel_mapF u) hf).eq

end

section
variable [F.RExact] {c : ℝ}

lemma len_mapF_of_scales (l : F.Link X X') (hc : F.Scales c) (x : X.Flt) :
    len (l.mapF x) = c * len x :=
  (l.embed_of_scales hc).toGrade.len_push (X := X.Flt) (Y := X'.Flt) x

lemma relFlag.len_of_scales (h : l.relFlag x x') (hc : F.Scales c) :
    len x' = c * len x := by
  rw [← h.eq, len_mapF_of_scales _ hc]

lemma gap_mapF_of_scales (l : F.Link X X') (hc : F.Scales c) (x y : X.Flt) :
    gap (l.mapF x) (l.mapF y) = c * gap x y :=
  (l.embed_of_scales hc).gap_push (X := X.Flt) (Y := X'.Flt) x y

lemma relFlag.gap_of_scales (h : l.relFlag x x') (k : l.relFlag y y') (hc : F.Scales c) :
    gap x' y' = c * gap x y := by
  rw [← h.eq, ← k.eq, gap_mapF_of_scales _ hc]

lemma pair_mapF_of_scales (l : F.Link X X') (hc : F.Scales c) (x y : X.Flt) :
    pair (l.mapF x) (l.mapF y) = c * pair x y :=
  (l.embed_of_scales hc).pair_push (X := X.Flt) (Y := X'.Flt) x y

lemma relFlag.pair_of_scales (h : l.relFlag x x') (k : l.relFlag y y') (hc : F.Scales c) :
    pair x' y' = c * pair x y := by
  rw [← h.eq, ← k.eq, pair_mapF_of_scales _ hc]

lemma size_mapF_sq_of_scales (l : F.Link X X') (hc : F.Scales c) (x : X.Flt) :
    size (l.mapF x) ^ 2 = c * size x ^ 2 :=
  (l.embed_of_scales hc).toGrade.size_push_sq (X := X.Flt) (Y := X'.Flt) x

lemma relFlag.size_sq_of_scales (h : l.relFlag x x') (hc : F.Scales c) :
    size x' ^ 2 = c * size x ^ 2 := by
  rw [← h.eq, size_mapF_sq_of_scales _ hc]

lemma dist_mapF_sq_of_scales (l : F.Link X X') (hc : F.Scales c) (x y : X.Flt) :
    dist (l.mapF x) (l.mapF y) ^ 2 = c * dist x y ^ 2 :=
  (l.embed_of_scales hc).dist_push_sq (X := X.Flt) (Y := X'.Flt) x y

lemma relFlag.dist_sq_of_scales (h : l.relFlag x x') (k : l.relFlag y y') (hc : F.Scales c) :
    dist x' y' ^ 2 = c * dist x y ^ 2 := by
  rw [← h.eq, ← k.eq, dist_mapF_sq_of_scales _ hc]

lemma lipschitz_mapF (l : F.Link X X') (hc : F.Scales c) :
    LipschitzWith (Real.sqrt c).toNNReal l.mapF :=
  (l.embed_of_scales hc).toPush.lipschitz_push (X := X.Flt) (Y := X'.Flt)

variable [F.Vol]

@[simp] lemma len_mapF (l : F.Link X X') (x : X.Flt) :
    len (l.mapF x) = len x := by
  simpa only [one_mul] using l.len_mapF_of_scales F.scales_one x

lemma relFlag.len (h : l.relFlag x x') :
    len x' = len x := by
  rw [← h.eq, len_mapF]

@[simp] lemma gap_mapF (l : F.Link X X') (x y : X.Flt) :
    gap (l.mapF x) (l.mapF y) = gap x y := by
  simpa only [one_mul] using l.gap_mapF_of_scales F.scales_one x y

lemma relFlag.gap (h : l.relFlag x x') (k : l.relFlag y y') :
    gap x' y' = gap x y := by
  rw [← h.eq, ← k.eq, gap_mapF]

@[simp] lemma pair_mapF (l : F.Link X X') (x y : X.Flt) :
    pair (l.mapF x) (l.mapF y) = pair x y := by
  simpa only [one_mul] using l.pair_mapF_of_scales F.scales_one x y

lemma relFlag.pair (h : l.relFlag x x') (k : l.relFlag y y') :
    pair x' y' = pair x y := by
  rw [← h.eq, ← k.eq, pair_mapF]

@[simp] lemma size_mapF (l : F.Link X X') (x : X.Flt) :
    size (l.mapF x) = size x := by
  apply (sq_eq_sq₀ (size_nonneg _) (size_nonneg _)).mp
  simpa only [one_mul] using l.size_mapF_sq_of_scales F.scales_one x

lemma relFlag.size (h : l.relFlag x x') :
    size x' = size x := by
  rw [← h.eq, size_mapF]

@[simp] lemma dist_mapF (l : F.Link X X') (x y : X.Flt) :
    dist (l.mapF x) (l.mapF y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simpa only [one_mul] using l.dist_mapF_sq_of_scales F.scales_one x y

lemma relFlag.dist (h : l.relFlag x x') (k : l.relFlag y y') :
    dist x' y' = dist x y := by
  rw [← h.eq, ← k.eq, dist_mapF]

lemma isometry_mapF (l : F.Link X X') : Isometry l.mapF :=
  Isometry.of_dist_eq l.dist_mapF

end
end Link

variable (F)

@[simp] lemma root_mapF (x : X.Flt) : (F.root X).mapF x = F.mapF x := by
  rw [Link.mapF, AddFun.mapF, show (F.root X).cut = F.cut from funext (F.root_cut)]

lemma rel_mapF_simple (hx : Simple x) :
    (F.root X).relFlag x (F.mapF x) := by
  simpa using (F.root X).rel_mapF_simple hx

@[simp] lemma mapF_zero : F.mapF (0 : X.Flt) = 0 := by
  rw [← root_mapF, Link.mapF_zero]

@[simp] lemma id_mapF (x : X.Flt) : (id C).mapF x = x := by
  rw [← root_mapF]; exact Link.id_mapF x

section
variable [F.RExact] [F.Scaling]

lemma rel_mapF (x : X.Flt) : (F.root X).relFlag x (F.mapF x) := by
  simpa using (F.root X).rel_mapF x

@[simp] lemma cut_mapF (x : X.Flt) (t : ℝ) :
    cutF (F.mapF x) t = F.cut (cutF x t) :=
  (F.rel_mapF x t).root_eq.symm

lemma comp_mapF (G : AddFun D E) [CompCut G F] (x : X.Flt) :
    (G.comp F).mapF x = G.mapF (F.mapF x) := by
  rw [← root_mapF, root_comp, Link.comp_mapF, root_mapF, root_mapF]

variable {F} in
lemma Link.mapF_eq (l : F.Link X X') (x : X.Flt) :
    l.mapF x = l.iso.mapF (F.mapF x) := by
  rw [← (F.root X).change_mapF l, root_change, root_mapF]

@[fun_prop] lemma continuous_mapF : Continuous (F.mapF (X := X)) := by
  rw [← show (F.root X).mapF = F.mapF from funext F.root_mapF]
  exact (F.root X).continuous_mapF

lemma mapF_mono : Monotone (F.mapF (X := X)) := by
  rw [← show (F.root X).mapF = F.mapF from funext F.root_mapF]
  exact (F.root X).mapF_mono

lemma simple_mapF (hx : Simple x) : Simple (F.mapF x) :=
  (F.rel_mapF x).simple hx

lemma inCap_mapF {a b : ℝ} (hx : InCap a b x) : InCap a b (F.mapF x) :=
  (F.rel_mapF x).inCap hx

lemma mapF_mapF {f : X ⟶ₒ Y} (hf : Surjective f) (x : X.Flt) :
    F.mapF (f.mapF x) = (F.map f).mapF (F.mapF x) := by
  simpa using (F.root X).mapF_mapF (F.root Y) hf x

lemma mapF_comapF {f : X ⟶ₒ Y} (hf : Injective f) (u : Y.Flt) :
    F.mapF (f.comapF u) = (F.map f).comapF (F.mapF u) := by
  simpa using (F.root X).mapF_comapF (F.root Y) hf u

variable {F} in
lemma NatIso.app_mapF {G : AddFun C D} (e : F.NatIso G) (x : X.Flt) :
    (e.app X).mapF (F.mapF x) = G.mapF x := by
  have h := ((G.root X).pull e).mapF_eq x
  rw [Link.pull_mapF, root_mapF] at h
  exact h.symm

end

@[simp] lemma dist_mapF [F.RExact] [F.Vol] (x y : X.Flt) :
    dist (F.mapF x) (F.mapF y) = dist x y :=
  (F.rel_mapF x).dist (F.rel_mapF y)

namespace Square.Compat
variable {A B : Stage} [A.Full] [B.Full]
variable {L : AddFun A C} {R : AddFun B D} {T : AddFun A B} {S : AddFun C D}
variable {sq : Square L R T S} [CompCut R T] [CompCut S L]
variable {a : A.Obj} {b : B.Obj} {c : C.Obj} {d : D.Obj}
variable {ll : L.Link a c} {r : R.Link b d} {t : T.Link a b} {s : S.Link c d}
variable {xa : a.Flt} {xb : b.Flt} {xc : c.Flt} {xd : d.Flt}

lemma relFlag (h : sq.Compat ll r t s) (hl : ll.relFlag xa xc) (ht : t.relFlag xa xb) :
    r.relFlag xb xd ↔ s.relFlag xc xd :=
  forall_congr' fun _ => h.relCut (hl _) (ht _)

lemma mapF_eq (h : sq.Compat ll r t s) (hl : ll.relFlag xa xc) (ht : t.relFlag xa xb) :
    r.mapF xb = s.mapF xc := by
  apply congrArg (assemble d.Flt)
  funext u
  rw [← (hl u).eq, ← (ht u).eq, h.cut]

lemma mapF [L.RExact] [L.Scaling] [T.RExact] [T.Scaling] (h : sq.Compat ll r t s)
    (xa : a.Flt) :
    r.mapF (t.mapF xa) = s.mapF (ll.mapF xa) :=
  h.mapF_eq (ll.rel_mapF xa) (t.rel_mapF xa)

end Square.Compat
end Stage.AddFun
end OAI.NumberTheory.ShaFiniteness
