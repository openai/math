module
public import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Places

/-!
# Tensors, shorter durations and isomorphisms
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Ob Arr

namespace Place

variable {W : Coh} {v : W.Place} {h : ℝ} {A B C D : W.C.Ob} {X Y : W.G.Cut}
  {f g : W.G.Arr} {f' g' : W.C.Arr}

variable [W.Strict]

/-! ### Shorter durations -/

theorem Specializes.red (s : v.Specializes h A B f f') (e : v.Extended)
    {k : ℝ} (p : 0 ≤ k) (le : k ≤ h) :
    v.Specializes k A B f (v.redArr k f') := by
  refine ⟨p, s.left, s.right, s.on, ?_, ?_⟩
  · simpa only [v.red_red_of_le p le] using v.redArr_on k s.on'
  · rwₒ [← (e.dom_graph s.left s.right s.on).down_spec p le, s.graph, down, red_plus]
    have a : v.Live f'.src := by wt
    have b : v.Live f'.tgt := by wt
    rw [← s.on'.src, ← s.on'.tgt]
    exact v.map_reduce_graph k a b

theorem Specializes.down (s : v.Specializes h A B f f') {k} (t : v.Specializes k A B f g')
    (e : v.Extended) (le : k ≤ h) :
    g' ⊚ v.down h k A = v.down h k B ⊚ f' := by
  rw [t.unique (s.red e t.nonneg le)]
  exact v.redArr_reduce k s.on'

/-! ### Tensors -/

section
variable {S : Sheet} [S.Tensor] [S.Rectangle] {A B : S.Ob} {q : S.Arr}

private lemma graph_r (hq : q :ₒ A ⟶ B) (Z : S.Ob) :
    (q * Z.id).graph = (A.plusMul B Z).map (q.graph * Z.full) := by
  rwₒ [graph, graph, ← im_id Z, ← im_mul, ← im_comp, plusMul_pair, src_mul,
    src_id, Ob.id_mul]

private lemma graph_l (hq : q :ₒ A ⟶ B) (Z : S.Ob) :
    (Z.id * q).graph = (Z.mulPlus A B).map (Z.full * q.graph) := by
  rwₒ [graph, graph, ← im_id Z, ← im_mul, ← im_comp, mulPlus_pair, src_mul,
    src_id, Ob.id_mul]
end

private theorem red_plusMul (v : W.Place) (h : ℝ)
    (a : W.Bundle A) (b : W.Bundle B) (c : W.Bundle C) :
    v.redArr h (A.plusMul B C) = (v.red h A).plusMul (v.red h B) (v.red h C) := by
  rwₒ [plusMul, redArr_pair, ← redArr_mul_redArr, ← redArr_mul_redArr,
    redArr_fst, redArr_snd, redArr_id]
  rfl

private theorem red_mulPlus (v : W.Place) (h : ℝ)
    (c : W.Bundle C) (a : W.Bundle A) (b : W.Bundle B) :
    v.redArr h (C.mulPlus A B) = (v.red h C).mulPlus (v.red h A) (v.red h B) := by
  rwₒ [mulPlus, redArr_pair, ← redArr_mul_redArr, ← redArr_mul_redArr,
    redArr_fst, redArr_snd, redArr_id]
  rfl

private theorem eta_plusMul (A B C : W.C.Ob) :
    W.η.arr (A.plusMul B C) = (W.η.ob A).plusMul (W.η.ob B) (W.η.ob C) := by
  rwₒ [plusMul, W.η.arr_pairT, W.η.arr_mulT, W.η.arr_mulT, W.η.arr_fstT,
    W.η.arr_sndT, W.η.arr_idT]
  rfl

private theorem eta_mulPlus (A B C : W.C.Ob) :
    W.η.arr (A.mulPlus B C) = (W.η.ob A).mulPlus (W.η.ob B) (W.η.ob C) := by
  rwₒ [mulPlus, W.η.arr_pairT, W.η.arr_mulT, W.η.arr_mulT, W.η.arr_fstT,
    W.η.arr_sndT, W.η.arr_idT]
  rfl

namespace Specializes

attribute [local wt] red_mul_red

theorem mul_red_id (s : v.Specializes h A B f f') (e : v.Extended) (c : W.Bundle C) :
    v.Specializes h (A * C) (B * C) (f * (W.η.ob C).id) (f' * (v.red h C).id) := by
  refine ⟨s.nonneg, by wt, by wt, by wt, by wt, ?_⟩
  have d := e.dom_graph s.left s.right s.on
  rw [graph_r s.on, graph_r s.on', ← eta_plusMul,
    (d.mul (c.dom_full v)).spec_map_of_mono s.nonneg (by wt) (plusMul_on ..),
    d.spec_mul_red_full s.nonneg c, s.graph, red_plusMul _ _ s.left s.right c]
  rw [red_plusMul _ _ s.left s.right c]
  exact mono_plusMul ..

theorem red_id_mul (s : v.Specializes h A B f f') (e : v.Extended) (c : W.Bundle C) :
    v.Specializes h (C * A) (C * B) ((W.η.ob C).id * f) ((v.red h C).id * f') := by
  refine ⟨s.nonneg, by wt, by wt, by wt, by wt, ?_⟩
  have d := e.dom_graph s.left s.right s.on
  rw [graph_l s.on, graph_l s.on', ← eta_mulPlus,
    ((c.dom_full v).mul d).spec_map_of_mono s.nonneg (by wt) (mulPlus_on ..),
    d.spec_red_full_mul s.nonneg c, s.graph, red_mulPlus _ _ c s.left s.right]
  rw [red_mulPlus _ _ c s.left s.right]
  exact mono_mulPlus ..

theorem mul (s : v.Specializes h A B f f') (t : v.Specializes h C D g g')
    (e : v.Extended) :
    v.Specializes h (A * C) (B * D) (f * g) (f' * g') := by
  have u := (s.mul_red_id e t.right).comp (t.red_id_mul e s.left) e
  rwₒ [← comp_mul_comp, comp_id, id_comp, ← comp_mul_comp, comp_id, id_comp] at u
  exact u

theorem mul_arr (s : v.Specializes h A B f f') (e : v.Extended)
    (c : W.Bundle C) (d : W.Bundle D) (hg : g' :ₒ C ⟶ D) :
    v.Specializes h (A * C) (B * D) (f * W.η.arr g') (f' * g') := by
  have u := s.mul (v.specializes_arr s.nonneg c d hg) e
  rw [(v.killed_red s.nonneg _).mul_redArr_eq (v.killed_red s.nonneg _) s.on'] at u
  exact u

theorem arr_mul (s : v.Specializes h A B f f') (e : v.Extended)
    (c : W.Bundle C) (d : W.Bundle D) (hg : g' :ₒ C ⟶ D) :
    v.Specializes h (C * A) (D * B) (W.η.arr g' * f) (g' * f') := by
  have u := (v.specializes_arr s.nonneg c d hg).mul s e
  rw [(v.killed_red s.nonneg _).redArr_mul_eq (v.killed_red s.nonneg _) s.on'] at u
  exact u

theorem mul_id (s : v.Specializes h A B f f') (e : v.Extended) (c : W.Bundle C) :
    v.Specializes h (A * C) (B * C) (f * (W.η.ob C).id) (f' * C.id) := by
  simpa only [W.η.arr_idT] using s.mul_arr e c c (g' := C.id) (by wt)

theorem id_mul (s : v.Specializes h A B f f') (e : v.Extended) (c : W.Bundle C) :
    v.Specializes h (C * A) (C * B) ((W.η.ob C).id * f) (C.id * f') := by
  simpa only [W.η.arr_idT] using s.arr_mul e c c (g' := C.id) (by wt)

theorem shift (s : v.Specializes h A B f f') (e : v.Extended)
    (w : W.Place) (t : ℝ) :
    v.Specializes h (w.shift t A) (w.shift t B) f (w.shiftArr t f') := by
  simpa only [eta_line, id_one, one_mul, Place.shift, shiftArr] using
    s.id_mul e (w.bundle_line t)

end Specializes

omit [W.Strict]

@[simp, wt] theorem src_winShadow (v : W.Place) (l u A B f) :
    (v.winShadow l u A B f).src = v.win l u A := by
  unfold winShadow win; wt

@[simp, wt] theorem tgt_winShadow (v : W.Place) (l u A B f) :
    (v.winShadow l u A B f).tgt = v.win l u B := by
  unfold winShadow win; wt

end Place

variable {ι : Sort*} {W : Coh} {vs : ι → W.Place}
    {A B C D : W.C.Ob} {f g : W.G.Arr}

/-! ### Specializing isomorphisms -/

attribute [wt_fwd] SpecIso.left SpecIso.right SpecIso.on SpecIso.iso

theorem SpecIso.of_specializes (a : W.Bundle A) (b : W.Bundle B)
    (hf : f :ₒ W.η.ob A ⟶ W.η.ob B) (hi : f.Iso)
    (spec : ∀ (i : ι) {h}, 0 ≤ h → ∃ g, (vs i).Specializes h A B f g ∧ g.Iso) :
    W.SpecIso vs A B f := by
  refine ⟨a,b,hf,hi,?_,?_⟩
  · intro i h p
    obtain ⟨_,s,_⟩ := spec i p
    exact s.specializable
  · intro i h p
    obtain ⟨_,s,t⟩ := spec i p
    rwa [s.shadow]

theorem SpecIso.reindex (s : W.SpecIso vs A B f) {κ : Sort*} (k : κ → ι) :
    W.SpecIso (vs ∘ k) A B f :=
  ⟨s.left, s.right, s.on, s.iso, fun j => s.specializable (k j), fun j => s.shadow_iso (k j)⟩

variable [W.Strict]

theorem Integral.specializes (s : W.Integral A B f) (v : W.Place) {h} (p : 0 ≤ h) :
    v.Specializes h A B f (v.redArr h (W.lift A B f)) := by
  have t := v.specializes_arr p s.left s.right (W.lift_on A B f)
  rw [s.eta_lift] at t
  exact t

theorem Isom.specIso (s : W.Isom A B f) (vs : ι → W.Place) : W.SpecIso vs A B f :=
  .of_specializes s.left s.right s.on s.iso fun i _ p =>
    ⟨_, s.specializes (vs i) p, (vs i).iso_redArr _ s.iso_lift⟩

theorem specIso_eta (vs : ι → W.Place) (a : W.Bundle A)
    {q} (hq : q :ₒ A ⟶ B) (i : q.Iso) :
    W.SpecIso vs A B (W.η.arr q) :=
  (W.isom_eta a hq i).specIso vs

theorem specIso_id (vs : ι → W.Place) (a : W.Bundle A) :
    W.SpecIso vs A A (W.η.ob A).id :=
  (W.isom_id a).specIso vs

namespace SpecIso

theorem comp (t : W.SpecIso vs B C g) (s : W.SpecIso vs A B f)
    (e : ∀ i, (vs i).Extended) :
    W.SpecIso vs A C (g ⊚ f) := by
  apply of_specializes s.left t.right (by wt) (t.iso.comp s.iso (by wt))
  exact fun i _ p => ⟨_, (t.specializes i p).comp (s.specializes i p) (e i),
    (t.shadow_iso i p).comp (s.shadow_iso i p) (by wt)⟩

theorem inv (s : W.SpecIso vs A B f) (e : ∀ i, (vs i).Extended) :
    W.SpecIso vs B A f.inv := by
  apply of_specializes s.right s.left (by wt) s.iso.inv
  exact fun i _ p => ⟨_, (s.specializes i p).inv (e i) s.iso (s.shadow_iso i p),
    (s.shadow_iso i p).inv⟩

theorem plus (s : W.SpecIso vs A B f) (t : W.SpecIso vs C D g)
    (e : ∀ i, (vs i).Extended) :
    W.SpecIso vs (A ⊞ C) (B ⊞ D) (f ⊞ g) := by
  apply of_specializes (by wt) (by wt) (by wt) (s.iso.plus t.iso)
  exact fun i _ p => ⟨_, (s.specializes i p).plus (t.specializes i p) (e i),
    (s.shadow_iso i p).plus (t.shadow_iso i p)⟩

theorem mul (s : W.SpecIso vs A B f) (t : W.SpecIso vs C D g)
    (e : ∀ i, (vs i).Extended) :
    W.SpecIso vs (A * C) (B * D) (f * g) := by
  apply of_specializes (by wt) (by wt) (by wt) (s.iso.mul t.iso)
  exact fun i _ p => ⟨_, (s.specializes i p).mul (t.specializes i p) (e i),
    (s.shadow_iso i p).mul (t.shadow_iso i p)⟩

theorem spec_map (s : W.SpecIso vs A B f) (i : ι) (e : (vs i).Extended)
    {h} (p : 0 ≤ h) {X : W.G.Cut} (hx : X ≤ (W.η.ob A).full) :
    (vs i).spec h B (f.map X) =
      ((vs i).shadow h A B f).map ((vs i).spec h A X) :=
  (s.specializes i p).spec_map_of_mono e (s.shadow_iso i p).mono hx

theorem spec_comap (s : W.SpecIso vs A B f) (i : ι) (e : (vs i).Extended)
    {h} (p : 0 ≤ h) {Y : W.G.Cut} (hy : Y ≤ (W.η.ob B).full) :
    (vs i).spec h A (f.comap Y) =
      ((vs i).shadow h A B f).comap ((vs i).spec h B Y) :=
  (s.specializes i p).spec_comap_of_epi e (s.shadow_iso i p).epi hy

theorem shadow_comp (t : W.SpecIso vs B C g) (s : W.SpecIso vs A B f)
    (i : ι) (e : (vs i).Extended) {h} (p : 0 ≤ h) :
    (vs i).shadow h A C (g ⊚ f) =
      (vs i).shadow h B C g ⊚ (vs i).shadow h A B f :=
  ((t.specializes i p).comp (s.specializes i p) e).shadow

theorem shadow_inv (s : W.SpecIso vs A B f)
    (i : ι) (e : (vs i).Extended) {h} (p : 0 ≤ h) :
    (vs i).shadow h B A f.inv = ((vs i).shadow h A B f).inv :=
  ((s.specializes i p).inv e s.iso (s.shadow_iso i p)).shadow

theorem shadow_mul (s : W.SpecIso vs A B f) (t : W.SpecIso vs C D g)
    (i : ι) (e : (vs i).Extended) {h} (p : 0 ≤ h) :
    (vs i).shadow h (A * C) (B * D) (f * g) =
      (vs i).shadow h A B f * (vs i).shadow h C D g :=
  ((s.specializes i p).mul (t.specializes i p) e).shadow

end SpecIso

/-! ### Transport through strict extensions -/

variable {V : Coh} [V.Strict] {v : W.Place} {w : V.Place} {F : W.Map V} {h : ℝ}

theorem Place.Specializes.push {f'} (s : v.Specializes h A B f f')
    (m : F.SpecPlaces v w) :
    w.Specializes h (F.c.ob A) (F.c.ob B) (F.g.arr f) (F.c.arr f') := by
  refine ⟨s.nonneg, F.bundle s.left, F.bundle s.right, ?_, ?_, ?_⟩
  · rw [F.eta_ob, F.eta_ob]
    wt
  · rw [← m.red, ← m.red]
    wt
  · rw [← F.c.ob_plusT, ← F.g.cut_graphT, ← F.c.cut_graphT,
      ← m.spec s.nonneg (m.left.dom_graph s.left s.right s.on).toHost, s.graph]

theorem SpecIso.push (s : W.SpecIso vs A B f)
    {ws : ι → V.Place} (m : ∀ i, F.SpecPlaces (vs i) (ws i)) :
    V.SpecIso ws (F.c.ob A) (F.c.ob B) (F.g.arr f) := by
  apply of_specializes (F.bundle s.left) (F.bundle s.right) _ (F.g.iso_arrT s.iso)
  · exact fun i _ p => ⟨_, (s.specializes i p).push (m i),
      F.c.iso_arrT (s.shadow_iso i p)⟩
  · rw [F.eta_ob, F.eta_ob]
    wt

end OAI.NumberTheory.BSD.RADCOM.Coh
