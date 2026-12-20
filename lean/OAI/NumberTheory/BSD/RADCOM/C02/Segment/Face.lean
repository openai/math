module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Hall
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Expand
public import OAI.NumberTheory.HeckeWeil.AR.WBT

/-!
# Windows for Hall algebra

`Face` represents a point by one subspace at each level n, via an
approximating sequence in a window expanding with n. This enables
testing identities on concrete subspaces without repeated continuity
or truncation arguments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Hall

open OAI.NumberTheory.HeckeWeil AR G

open OAI.NumberTheory.BSD.RADCOM.C02

open SlotsLA Filter
open scoped Topology

variable (H : Hall) {i j k : Slots}

abbrev pack (k i : Slots) := H.rows.stack k i
abbrev perm (e : i ≃ j) := H.rows.perm i j e
abbrev mix (g : i.GLQ) := H.rows.mix i g

lemma cont_perm (e : i ≃ j) : Continuous (H.perm e) :=
  (isometry_iff_dist_eq.mpr (H.dist_perm _ _ e)).continuous

lemma cont_mix (g : i.GLQ) : Continuous (H.mix g) :=
  (isometry_iff_dist_eq.mpr (H.dist_mix _ g)).continuous

lemma cont_pack (k i : Slots) : Continuous (H.pack k i) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h : Continuous (fun y => dist (H.pack k i y) (H.pack k i x) ^ 2) := by
    simp_rw [pack, H.dist_stack]
    fun_prop
  simpa [Real.sqrt_sq] using (h.tendsto x).sqrt

abbrev side (n : ℕ) : ℝ := n + 1

lemma side_ok (n) : -side n < side n :=
  neg_lt_self (by unfold side; positivity)

/-- One concrete cover. -/
structure Pane (n : ℕ) where
  V : Type 1
  [grp : AddCommGroup V]
  [vec : Module ℚ V]
  cv : H.rows.Cover (fun _ => anchor (-side n)) (fun _ => anchor (side n)) V

attribute [instance] Pane.grp Pane.vec

@[no_expose] def pane (n : ℕ) : H.Pane n :=
  Classical.choice (by
    obtain ⟨V, g, m, ⟨d⟩⟩ := H.win (side_ok n)
    exact ⟨⟨V, d⟩⟩)

abbrev V (n : ℕ) := (H.pane n).V

abbrev Shapes (i : Slots) := (n : ℕ) → Submodule ℚ (i → H.V n)

/-- Representation by subspaces. -/
def Face (x : H.Pt i) (B : H.Shapes i) : Prop :=
  ∃ y : ℕ → H.Pt i, Tendsto y atTop (𝓝 x) ∧
    ∀ n, (H.pane n).cv.rel (y n) (B n)

lemma exists_face (x : H.Pt i) : ∃ B, H.Face x B := by
  have h (n) := inCap_clip x (side_ok n).le
  choose B hB using fun n => (H.pane n).cv.total _ (h n).1 (h n).2
  exact ⟨B, _, (bt_tight x).tendsto_clip.comp (tendsto_atTop_add_const_right _ _
    tendsto_natCast_atTop_atTop), hB⟩

@[no_expose] def shape (x : H.Pt i) := (H.exists_face x).choose

lemma faces (x : H.Pt i) : H.Face x (H.shape x) :=
  (H.exists_face x).choose_spec

namespace Face

variable {H} {x y : H.Pt i} {B D : H.Shapes i}

lemma eq (hx : H.Face x B) (hy : H.Face y D) (h : ∀ n, B n = D n) : x = y := by
  obtain ⟨a, ha, ha'⟩ := hx
  obtain ⟨b, hb, hb'⟩ := hy
  exact tendsto_nhds_unique (ha.congr fun n => (H.pane n).cv.uniq
    ((h n) ▸ ha' n) (hb' n)) hb

lemma ext (hx : H.Face x B) (hy : H.Face y D)
    (h : ∀ n u, u ∈ B n ↔ u ∈ D n) : x = y :=
  hx.eq hy fun n => Submodule.ext (h n)

lemma inf (hx : H.Face x B) (hy : H.Face y D) :
    H.Face (x ⊓ y) (fun n => B n ⊓ D n) :=
  let ⟨_, ha, ha'⟩ := hx
  let ⟨_, hb, hb'⟩ := hy
  ⟨_, ha.inf_nhds hb, fun n => (H.pane n).cv.inf (ha' n) (hb' n)⟩

lemma sup (hx : H.Face x B) (hy : H.Face y D) :
    H.Face (x ⊔ y) (fun n => B n ⊔ D n) :=
  let ⟨_, ha, ha'⟩ := hx
  let ⟨_, hb, hb'⟩ := hy
  ⟨_, ha.sup_nhds hb, fun n => (H.pane n).cv.sup (ha' n) (hb' n)⟩

lemma pack (k i : Slots) {x : k → H.Pt i} {B : k → H.Shapes i}
    (hx : ∀ a, H.Face (x a) (B a)) :
    H.Face (H.pack k i x) (fun n => striped _ (fun a => B a n)) := by
  choose y h h' using hx
  exact ⟨_, ((H.cont_pack k i).tendsto x).comp
    (tendsto_pi_nhds.mpr h), fun n => (H.pane n).cv.stack k i (fun a => h' a n)⟩

lemma rep (k : Slots) (hx : H.Face x B) :
    H.Face (H.rep k x) (fun n => striped _ (fun _ => B n)) :=
  pack _ _ fun _ => hx

lemma perm_map (e : i ≃ j) (hx : H.Face x B) :
    H.Face (H.perm e x) (fun n => (B n).map (relabel _ e).toLinearMap) :=
  let ⟨_, ha, ha'⟩ := hx
  ⟨_, ((H.cont_perm e).tendsto x).comp ha, fun n => (H.pane n).cv.perm _ _ e (ha' n)⟩

lemma perm (e : i ≃ j) (hx : H.Face x B) :
    H.Face (H.perm e x) (fun n => (B n).comap (relabel _ e.symm).toLinearMap) := by
  have he (n) : (relabel (H.V n) e).symm = relabel _ e.symm := by
    apply LinearEquiv.ext
    intro x
    apply (relabel _ e).injective
    rw [LinearEquiv.apply_symm_apply]
    funext k; simp
  have h := hx.perm_map e
  simp_rw [Submodule.map_equiv_eq_comap_symm, he] at h
  exact h

lemma mix_map (g : i.GLQ) (hx : H.Face x B) :
    H.Face (H.mix g x) (fun n => (B n).map (expand _ g.toLinearMap)) :=
  let ⟨_, ha, ha'⟩ := hx
  ⟨_, ((H.cont_mix g).tendsto x).comp ha, fun n => (H.pane n).cv.mix _ g (ha' n)⟩

lemma mix (g : i.GLQ) (hx : H.Face x B) :
    H.Face (H.mix g x) (fun n => (B n).comap (expand _ g.symm.toLinearMap)) := by
  refine (show (fun n => (B n).map (expand _ g.toLinearMap)) =
    (fun n => (B n).comap (expand _ g.symm.toLinearMap)) from ?_) ▸ hx.mix_map g
  funext n
  refine Submodule.ext fun v => ⟨?_, fun h => ⟨_, h, expand_apply_symm ..⟩⟩
  rintro ⟨u, h, rfl⟩
  simpa using h

end Face

lemma pack_inf (k i : Slots) (x y : k → H.Pt i) :
    H.pack k i (fun a => x a ⊓ y a) = H.pack k i x ⊓ H.pack k i y := by
  apply (Face.pack _ _ (fun a => (H.faces _).inf (H.faces _))).ext
    ((Face.pack _ _ (fun a => H.faces _)).inf (Face.pack _ _ (fun a => H.faces _)))
  intros
  simp only [mem_striped, Submodule.mem_inf, forall_and]

lemma pack_sup (k i : Slots) (x y : k → H.Pt i) :
    H.pack k i (fun a => x a ⊔ y a) = H.pack k i x ⊔ H.pack k i y := by
  apply (Face.pack _ _ (fun a => (H.faces _).sup (H.faces _))).ext
    ((Face.pack _ _ (fun a => H.faces _)).sup (Face.pack _ _ (fun a => H.faces _)))
  intro n u
  simp only [mem_striped, Submodule.mem_sup]
  constructor
  · intro h
    choose v hv w hw eq using h
    refine ⟨fun ij => v ij.1 ij.2, hv, fun ij => w ij.1 ij.2, hw, ?_⟩
    funext ij
    exact congrFun (eq ij.1) ij.2
  · rintro ⟨v, hv, w, hw, rfl⟩
    exact fun a => ⟨_, hv a, _, hw a, rfl⟩

lemma pack_le (k i : Slots) {x y : k → H.Pt i} (h : ∀ a, x a ≤ y a) :
    H.pack k i x ≤ H.pack k i y := by
  rw [← inf_eq_left, ← pack_inf]
  simp only [inf_eq_left.mpr (h _)]

lemma pack_anchor (k i : Slots) (s : ℝ) :
    H.pack k i (fun _ => anchor s) = anchor s := by
  obtain ⟨V, g, m, ⟨d⟩⟩ := H.win (lt_add_one s)
  refine d.uniq ?_ (d.bot _)
  have hb : striped V (fun _ : k => (⊥ : Submodule ℚ (i → V))) = ⊥ := by
    apply le_bot_iff.mp
    intro u hu
    simp only [mem_striped, Submodule.mem_bot] at hu ⊢
    funext ij
    exact congrFun (hu ij.1) ij.2
  exact hb ▸ d.stack k i (fun _ => d.bot _)

lemma pack_cap (k i : Slots) {a b : ℝ} {x : k → H.Pt i} (h : ∀ c, InCap a b (x c)) :
    InCap a b (H.pack k i x) :=
  ⟨(H.pack_anchor k i a) ▸ H.pack_le k i (fun c => (h c).1),
    (H.pack_anchor k i b) ▸ H.pack_le k i (fun c => (h c).2)⟩

variable {H}

/-- Single-input structural map between slot spaces. -/
structure RowMap (f : H.Pt i → H.Pt j) : Prop where
  inf (x y) : f (x ⊓ y) = f x ⊓ f y
  sup (x y) : f (x ⊔ y) = f x ⊔ f y
  dist_eq (x y) : dist (f x) (f y) = dist x y
  shift_eq (x s) : f (shift x s) = shift (f x) s
  anchor_eq (s) : f (anchor s) = anchor s

namespace RowMap

variable {f : H.Pt i → H.Pt j} (hf : RowMap f)

include hf

lemma comp {g : H.Pt k → H.Pt i} (hg : RowMap g) : RowMap (fun x => f (g x)) where
  inf x y := by rw [hg.inf, hf.inf]
  sup x y := by rw [hg.sup, hf.sup]
  dist_eq x y := by rw [hf.dist_eq, hg.dist_eq]
  shift_eq x s := by rw [hg.shift_eq, hf.shift_eq]
  anchor_eq s := by rw [hg.anchor_eq, hf.anchor_eq]

lemma mono : Monotone f := by
  intro x y h
  rw [← inf_eq_left, ← hf.inf, inf_eq_left.mpr h]

lemma cap {x} {a b} (h : InCap a b x) : InCap a b (f x) :=
  ⟨(hf.anchor_eq a) ▸ hf.mono h.1, (hf.anchor_eq b) ▸ hf.mono h.2⟩

lemma capped {x} (h : Capped x) : Capped (f x) := by
  unfold Capped at *
  obtain ⟨a, b, h⟩ := h
  exact ⟨a, b, hf.cap h⟩

lemma zero : f 0 = 0 := by simpa using hf.anchor_eq 0

lemma len_eq (x) : len (f x) = len x := by
  have h := dist_sq_shift (f x) (f 0) 1
  rw [← hf.shift_eq, hf.dist_eq, hf.dist_eq, dist_sq_shift, hf.zero, len_zero, len_zero,
    H.rate_one, H.rate_one] at h
  linarith

lemma call_eq (x y s) : call (f x) (f y) s = call x y s := by
  simp only [call, gap, ← hf.shift_eq, ← hf.inf, hf.len_eq]

lemma chord_eq (x y t) : f (chord x y t) = chord (f x) (f y) t :=
  (isometry_iff_dist_eq.mpr hf.dist_eq).map_chord ..

lemma sup_nonempty {α : Type*} (s : Finset α) (hs : s.Nonempty) (x : α → H.Pt i) :
    f (s.sup' hs x) = s.sup' hs (fun a => f (x a)) :=
  map_finset_sup' (⟨f, hf.sup⟩ : SupHom ..) hs x

end RowMap

variable (H)

lemma repRow (k : Slots) : RowMap (H.rep k (i := i)) where
  inf x y := H.pack_inf k i (fun _ => x) (fun _ => y)
  sup x y := H.pack_sup k i (fun _ => x) (fun _ => y)
  dist_eq x y := by
    have h := H.dist_stack k i (fun _ => x) (fun _ => y)
    simp at h
    exact h
  shift_eq x s := H.stack_shift k i (fun _ => x) s
  anchor_eq := H.pack_anchor k i

lemma permRow (e : i ≃ j) : RowMap (H.perm e) where
  inf x y :=
    (((H.faces x).inf (H.faces y)).perm e).eq
      (((H.faces x).perm e).inf ((H.faces y).perm e)) (fun _ => rfl)
  sup x y :=
    (((H.faces x).sup (H.faces y)).perm_map e).eq
      (((H.faces x).perm_map e).sup ((H.faces y).perm_map e)) (fun _ => Submodule.map_sup ..)
  dist_eq := H.dist_perm _ _ e
  shift_eq := H.perm_shift _ _ e
  anchor_eq s := by
    obtain ⟨V, g, m, ⟨d⟩⟩ := H.win (lt_add_one s)
    apply d.uniq _ (d.bot _)
    simpa using d.perm _ _ e (d.bot _)

lemma mixRow (g : i.GLQ) : RowMap (H.mix g) where
  inf x y :=
    (((H.faces x).inf (H.faces y)).mix g).eq
      (((H.faces x).mix g).inf ((H.faces y).mix g)) (fun _ => rfl)
  sup x y :=
    (((H.faces x).sup (H.faces y)).mix_map g).eq
      (((H.faces x).mix_map g).sup ((H.faces y).mix_map g)) (fun _ => Submodule.map_sup ..)
  dist_eq := H.dist_mix _ g
  shift_eq := H.mix_shift _ g
  anchor_eq s := by
    obtain ⟨V, grp, m, ⟨d⟩⟩ := H.win (lt_add_one s)
    apply d.uniq _ (d.bot _)
    simpa using d.mix _ g (d.bot _)

lemma mix_refl (x : H.Pt i) : H.mix (LinearEquiv.refl ..) x = x := by
  apply ((H.faces _).mix _).ext (H.faces _)
  intros
  simp

lemma mix_trans (g h : i.GLQ) (x) :
    H.mix (g.trans h) x = H.mix h (H.mix g x) := by
  apply ((H.faces _).mix _).ext (((H.faces _).mix _).mix _)
  intro n u
  change expand _ (g.symm.toLinearMap.comp h.symm.toLinearMap) u ∈ H.shape x n ↔ _
  rw [expand_comp]
  rfl

lemma mix_symm (g : i.GLQ) (x) : H.mix g.symm (H.mix g x) = x := by
  rw [← mix_trans, LinearEquiv.self_trans_symm, mix_refl]

lemma mix_relabel (e : i ≃ i) (x : H.Pt i) :
    H.mix (relabel ℚ e) x = H.perm e x :=
  ((H.faces _).mix_map _).eq ((H.faces _).perm_map _) (fun _ => by rw [expand_relabel])

lemma perm_symm (e : i ≃ j) (x) : H.perm e.symm (H.perm e x) = x := by
  apply (((H.faces _).perm _).perm _).ext (H.faces _)
  intro n u
  change (fun i => u (e.symm (e i))) ∈ H.shape x n ↔ _
  simp

end OAI.NumberTheory.BSD.RADCOM.Sep.Hall
