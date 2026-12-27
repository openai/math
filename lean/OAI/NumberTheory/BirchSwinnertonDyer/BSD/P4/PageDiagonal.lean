module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BetaSense
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Inscription
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.SoundG.Repr
import OAI.NumberTheory.BirchSwinnertonDyer.Sections


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.XY.Peel
open _root_.CategoryTheory CategoryTheory Limits

variable {ι : Type*} [DecidableEq ι]
variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
variable {A B X Y : C}

def delta (B : C) (i j : ι) : B ⟶ B := if i = j then 𝟙 _ else 0

lemma delta_naturality (f : X ⟶ Y) (i j : ι) :
    delta X i j ≫ f = f ≫ delta Y i j := by
  unfold delta; split <;> simp

lemma map_delta (F : C ⥤ D) [F.Additive] (B : C) (i j : ι) :
    F.map (delta B i j) = delta _ i j := by
  unfold delta; split <;> simp

/-- Correct through `Y`, on vectors zero through `X`. -/
def Advances (R : ι → (A ⟶ B)) (H : ι → (B ⟶ A)) (u : B ⟶ X) (v : B ⟶ Y) :=
  ∀ i j, ∃ g, (delta B i j - H i ≫ R j) ≫ v = u ≫ g

lemma Advances.map {R : ι → (A ⟶ B)} {H : ι → (B ⟶ A)} {u : B ⟶ X} {v : B ⟶ Y}
    (F : C ⥤ D) [F.Additive] (h : Advances R H u v) :
    Advances (fun i => F.map (R i)) (fun i => F.map (H i)) (F.map u) (F.map v) := by
  intro i j
  obtain ⟨g,e⟩ := h i j
  refine ⟨F.map g, ?_⟩
  rw [← F.map_comp, ← map_delta, ← F.map_sub, ← F.map_comp, e, F.map_comp]

variable (R : ι → (A ⟶ B))

def Solves (T : ι → (B ⟶ A)) (u : B ⟶ X) :=
  ∀ i j, (delta B i j - T i ≫ R j) ≫ u = 0

variable [Fintype ι]

omit [DecidableEq ι] in
/-- Multiplier for one step. -/
def factor (H : ι → (B ⟶ A)) : A ⟶ A := 𝟙 _ - ∑ j, R j ≫ H j

omit [DecidableEq ι] in
/-- Update all columns from a partial solution, using the same multiplier. -/
def step (H T : ι → (B ⟶ A)) (i : ι) : B ⟶ A :=
  T i ≫ factor R H + H i

lemma sum_pre (f : ι → (X ⟶ Y)) (i : ι) : (∑ j, delta X i j ≫ f j) = f i := by
  rw [Finset.sum_eq_single i] <;> simp +contextual [delta, eq_comm (a := i)]

lemma sum_post (f : ι → (X ⟶ Y)) (j : ι) : (∑ i, f i ≫ delta Y i j) = f j := by
  simp [delta, apply_ite]

lemma step_eq (H T : ι → (B ⟶ A)) (i) :
    step R H T i = T i + ∑ j, (delta B i j - T i ≫ R j) ≫ H j := by
  simp only [Preadditive.sub_comp, Category.assoc, Finset.sum_sub_distrib, sum_pre,
    ← Preadditive.comp_sum, step, factor, Preadditive.comp_sub, Category.comp_id]
  abel

lemma step_error (H T : ι → (B ⟶ A)) (i k) :
    delta B i k - step R H T i ≫ R k =
    ∑ j, (delta B i j - T i ≫ R j) ≫ (delta B j k - H j ≫ R k) := by
  conv_rhs => enter [2, _]; rw [Preadditive.comp_sub, ← Category.assoc]
  rw [Finset.sum_sub_distrib, sum_post (fun j => delta B i j - T i ≫ R j),
    ← Preadditive.sum_comp, step_eq, Preadditive.add_comp]
  abel

variable {R}

theorem Solves.step {T H : ι → (B ⟶ A)} {u : B ⟶ X} {v : B ⟶ Y}
    (hT : Solves R T u) (h : Advances R H u v) :
    Solves R (Peel.step R H T) v := by
  intro i k
  rw [step_error, Preadditive.sum_comp]
  refine Finset.sum_eq_zero ?_
  intro j _
  obtain ⟨g,e⟩ := h j k
  rw [Category.assoc, e, ← Category.assoc, hT i j, zero_comp]

theorem Solves.left_inv {T : ι → (B ⟶ A)} {u : B ⟶ X}
    (hT : Solves R T u) (hu : Mono u)
    (split : ∃ U : ι → (B ⟶ A), ∑ i, R i ≫ U i = 𝟙 _) :
    ∑ i, R i ≫ T i = 𝟙 _ := by
  have ht (i j) : T i ≫ R j = delta B i j := by
    refine Eq.symm (sub_eq_zero.mp ?_)
    rw [← cancel_mono u, hT i j, zero_comp]
  obtain ⟨U,hU⟩ := split
  have eq (i) : T i = U i := by
    rw [← Category.comp_id (T i), ← hU, Preadditive.comp_sum]
    simp_rw [← Category.assoc, ht, sum_pre]
  exact funext eq ▸ hU

end BSD.P4.XY.Peel

/-!
## Lower triangular prism row

Over a unary light scroll, the integral row giving Betti conversion on
a pane respects shrinking the duration. Over *short* durations we
also have an incoming column; together inverse matrices.
-/

namespace BSD.P4.Bead.Scroll.Run
open _root_.CategoryTheory CategoryTheory SharedCat Coord P2

variable {C : Context} {S : Scroll C}
variable (n : S.Run) (V : Primary) (q : ℝ)

private lemma gate_mem (k : S.W.Probe) {x y : Wrd Unit} {f : WOp x y}
    (h : f.Single ((Gate.arch () n.t).key k.i)) :
    ∀ l ∈ f.keys, WKey.InArch {()} l := by
  have hp : WKey.InArch {()} ((Gate.arch () n.t).key k.i) :=
    Or.inr ⟨(), Set.mem_singleton _, _, rfl⟩
  intro l hl
  rcases h l hl with rfl | rfl | rfl
  · exact WKey.inArch_glob
  · exact hp
  · exact hp.rev

private lemma showsRow (i : V.obj.ι) (k : S.W.Probe) :
    S.W.station.Shows k (WKey.InArch {()}) (Sat.ofNat (n.row V q i))
      (fun g => line (V.stamp k.p k.n (Sense.mark g).gal) i) := by
  rw [← funext (n.rowMat k V q i)]
  unfold row Station.eval0; rw [Sat.ofNat_nat]
  exact (n.rowHas V q i).shows k (n.gate_mem k ((n.rowWorks V q i).single k.i))

private lemma accuratePin (k : S.W.Probe) :
    k.sense.Accurate (WKey.InArch {()}) (k.cuts S.W.dial [n.z]) (fun _ => True) := by
  rw [← n.cuts]
  exact WX.archAccurate (W := S.W) (r := ()) n.t k

theorem row_shrink (i) (m : S.Run) (le : m.j ≤ n.j) :
    n.row V q i ≫ QSlot.shrink (S.room 1) (z_mono le) =
      QSlot.shrink (S.room (plus V q)) (z_mono le) ≫ m.row V q i := by
  have r : S.W.station.Restr [n.z] [m.z] :=
    S.W.station.restr_of_le (by simpa using z_mono le)
  have x := (m.rowHas V q i).src
  have y := (m.rowHas V q i).tgt
  have e : (Sat.ofNat (n.row V q i)).descend (x.restr r) (y.restr r) =
      Sat.ofNat (m.row V q i) :=
    Station.ext_shows x y fun k =>
      ((n.showsRow V q i k).descend x y r).compared (m.showsRow V q i k)
        (m.accuratePin k) (fun _ _ => rfl)
  have h := Sat.res_descend_nat (x.restr r) (y.restr r) (Sat.ofNat (n.row V q i))
  erw [e, Sat.nat_ofNat, Sat.nat_ofNat] at h
  exact h.symm

lemma iris_shrink (i) (m : S.Run) (le : m.j ≤ n.j) :
    n.iris V q i ≫ QSlot.shrink (S.room 1) (z_mono le) = m.iris V q i := by
  unfold iris
  rw [Category.assoc, n.row_shrink V q i m le, ← Category.assoc]
  exact congrArg (· ≫ m.row V q i) (QSlot.π_res ..)

abbrev ShortPane : Prop :=
  Bound.Poly S.b.u (fun i => n.t.val i / Real.exp q)

abbrev column (i : V.obj.ι) : (n.paneTray 1).slot ⟶ (n.paneTray (plus V q)).slot :=
  n.col V (fun _ => q) i

lemma rows_columns (h : n.ShortPane q) :
    ∑ i, n.row V q i ≫ n.column V q i = 𝟙 _ :=
  n.row_col V (fun _ => q) (.const ..) (n.paneSolid (plus V q)) h

private lemma showsCol (i : V.obj.ι) (h : n.ShortPane q) (k : S.W.Probe) :
    S.W.station.Shows k (WKey.InArch {()}) (Sat.ofNat (n.column V q i))
      (fun g => bar (V.stamp k.p k.n (Sense.mark g).gal⁻¹) i) := by
  rw [← funext (n.colMat k V (fun _ => q) i)]
  unfold column col Station.eval0; rw [Sat.ofNat_nat]
  exact (n.colHas V (fun _ => q) (.const ..) h i).shows k
    (n.gate_mem k ((S.W.works_prismCol S.light V () (.const ..) n.t h i).single k.i))

private lemma line_bar {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type} [Ring R]
    {A B : Matrix ι ι R} (h : A * B = 1) (i j : ι) :
    line A j * bar B i = if i = j then 1 else 0 := by
  ext ⟨⟩ ⟨⟩
  change (A * B) j i = _
  rw [h, Matrix.one_apply]
  by_cases e : i = j
  · subst j; simp
  · simp [e, Ne.symm e]

theorem column_row (h : n.ShortPane q) (i j) :
    n.column V q i ≫ n.row V q j = if i = j then 𝟙 _ else 0 := by
  have y := (n.rowHas V q j).tgt
  apply Function.LeftInverse.injective Sat.nat_ofNat
  rw [Sat.ofNat_comp]
  refine Station.ext_shows y y fun k => ?_
  have d (σ) : line (V.stamp k.p k.n σ) j * bar (V.stamp k.p k.n σ⁻¹) i =
      if i = j then 1 else 0 :=
    line_bar (by simpa only [inv_inv] using V.stamp_inv k.p k.n σ⁻¹) i j
  have a := n.accuratePin k
  have hc := (n.showsCol V q i h k).comp (n.showsRow V q j k)
  by_cases e : i = j
  · rw [ite_eq_left e, Sat.ofNat_id]
    exact (hc.relax _).compared (.id y) a (fun _ _ => (d _).trans (ite_eq_left e))
  · have z : Sat.ofNat (0 : (n.paneTray 1).slot ⟶ (n.paneTray 1).slot) = 0 :=
      map_zero (Sat.naturalSat _ _)
    rw [ite_eq_right e, z]
    exact (hc.relax _).compared_zero a (fun _ _ => (d _).trans (ite_eq_right e))

variable {P : Width} {h : ℝ}

lemma readPrimary_crop (s : Spec) (hp : eaves C s (plus V s.lo) ≤ P)
    (he : P infinity = h) (m : S.Run) (le : m.j ≤ n.j) (i) :
    n.readPrimary s V i hp he ≫ n.crop m h = m.readPrimary s V i hp he := by
  have r := (n.rel_readPrimary s V i hp he).comp (n.paneRep_crop m he le)
  have e := congrArg (fun f => (Γmap f).app (S.twist P)) (n.iris_shrink V s.lo i m le)
  rw [Γmap_comp, NatTrans.comp_app] at e
  exact r.send.symm.trans ((congrArg ((S.pageRep (primaryBook C s V) hp).send (m.paneRep he))
    e).trans (m.rel_readPrimary s V i hp he).send)

end BSD.P4.Bead.Scroll.Run

namespace BSD.P4.Bead
open _root_.CategoryTheory CategoryTheory Scroll Log

lemma expand_crop {C : Context} (B : Bead C) (V : Primary)
    {P : Width} (hp : B.roof V ≤ P) {h : ℝ} (he : P infinity = h)
    {j k : ℕ} (le : k ≤ j) (i) :
    B.expand V i P h j ≫ B.paneCrop h j k = B.expand V i P h k := by
  let n := (master C).days j
  let m := (master C).days k
  have r := n.readPrimary_crop V B.toSpec hp he m (fun _ => le) i
  refine Eq.trans (congrArg (· ≫ _) (n.readPrimary_raw B.toSpec V i hp he B.x).symm) ?_
  exact Eq.trans (congrArg (VP.eval B.x).map r) (m.readPrimary_raw B.toSpec V i hp he B.x)

end BSD.P4.Bead

/-!
## Diagonal correction in a scroll

Pane section arrows. A pane here can have arbitrary duration within
the budget, so itself needn't admit tame inverse Betti conversion.
But its unit-duration diagonal blocks do; use exact sequences to
split off each such block.
-/

namespace BSD.P4.Bead.Scroll.Run
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 XY.Peel

variable {C : Context} {S : Scroll C}
variable {n m k : S.Run}
variable (V : Primary) (q : ℝ) (w : Wrd Unit)

abbrev layer (n : S.Run) (w : Wrd Unit) (d : S.W.T) :=
  (Γ (n.paneTray w).slot).obj d

lemma layer_sound (n : S.Run) (d : S.W.T) :
    ((n.paneTray w).box d).Sound :=
  (S.W.loose_ord _).soundG_of_length (S.valid w) (S.pin_forest n.H)
    (by change 1 = Nat.card Unit; simp)

lemma layer_represented (n : S.Run) (d : S.W.T) :
    (reps S.W.vp).essImage (n.layer w d) :=
  (n.layer_sound w d).repr

variable (d : S.W.T)

/-- Crop a layer. -/
abbrev layerHead (l : k.j ≤ n.j) : n.layer w d ⟶ k.layer w d :=
  (Γmap (QSlot.shrink (S.room w) (z_mono l))).app d

@[reassoc]
lemma layerHead_head (lk : k.j ≤ m.j) (lm : m.j ≤ n.j) :
    layerHead w d lm ≫ layerHead w d lk = layerHead w d (lk.trans lm) := by
  have e : QSlot.shrink (S.room w) (z_mono lm) ≫ QSlot.shrink (S.room w) (z_mono lk) =
      QSlot.shrink (S.room w) (z_mono (lk.trans lm)) := by
    rw [← cancel_epi (QSlot.π (S.room w) [n.z]),
      ← Category.assoc, QSlot.π_res, QSlot.π_res, QSlot.π_res]
  have r := congrArg (fun f => (Γmap f).app d) e
  rw [Γmap_comp, NatTrans.comp_app] at r
  exact r

section

variable (h : ∀ a, n.j a = m.j a + k.j a)
include h

lemma run_left : m.j ≤ n.j := fun a => by rw [h]; exact Nat.le_add_right ..
lemma run_right : k.j ≤ n.j := fun a => by rw [h]; exact Nat.le_add_left ..

lemma z_add : n.z = m.z + k.z := by
  apply Subtype.ext
  change (LegTwist.unary () n.H.val : S.W.T) = LegTwist.unary () m.H.val + LegTwist.unary () k.H.val
  rw [← map_add]
  apply congrArg
  ext a : 2
  change ((n.j a : ℝ) • Pole.H) = (m.j a : ℝ) • Pole.H + (k.j a : ℝ) • Pole.H
  rw [h, Nat.cast_add, add_smul]

/-- Inclusion of tail. -/
abbrev layerTail : m.layer w (d - k.z.val) ⟶ n.layer w d :=
  (Γmap (QSlot.tailTo (S.room w) m.z k.z n.z (z_add h).le).asNat').app d

lemma layer_ses :
    IsSES (layerTail w d h) (layerHead w d (run_right h)) := by
  have reg := (k.layer_sound w d).blank.regular.head
  have conc := (m.layer_sound w (d - k.z.val)).conc
  have aux (r : Cut S.W.T) (le : k.z ≤ r) (e : r = m.z + k.z) : IsSES
      ((Γmap (QSlot.tailTo (S.room w) m.z k.z r e.le).asNat').app d)
      ((Γmap (QSlot.shrink (S.room w) le)).app d) := by
    subst r
    exact (reg.ses_tail_shrink m.z).ses_Γ conc
  exact aux _ _ (z_add h)

lemma layerTail_split :
    IsSplitMono (layerTail w d h) := by
  have := (layer_ses w d h).mono
  exact Obj.splitMono (m.layer_represented ..) (n.layer_represented ..) _

lemma layerHead_tail :
    layerHead w (d - k.z.val) (run_left h) ≫ layerTail w d h =
      (Γ (n.paneTray w).slot).go (sub_le_self d k.z.prop) := by
  let F := sections S.W.I (Obj S.W.vp)
  have r := congrArg F.map (QSlot.shrink_tailTo (S.room w) (z_mono (run_left h))
    (z_add h).le (d - k.z.val) d (sub_add_cancel ..).le)
  rw [F.map_comp] at r
  exact r

end

lemma layerHead_split (lk : k.j ≤ n.j) :
    IsSplitEpi (layerHead w d lk) := by
  let t : S.Run := ⟨fun a => n.j a - k.j a, n.ctrl.of_le (fun a => by simp)⟩
  have e (a) : n.j a = t.j a + k.j a := (Nat.sub_add_cancel (lk a)).symm
  have := (layer_ses w d e).epi
  exact Obj.splitEpi (k.layer_represented ..) _

abbrev layerRow (n : S.Run) (i : V.obj.ι) : n.layer (plus V q) d ⟶ n.layer 1 d :=
  (Γmap (n.row V q i)).app d

lemma layerRow_head (lk : k.j ≤ n.j) (i) :
    n.layerRow V q d i ≫ layerHead 1 d lk =
      layerHead (plus V q) d lk ≫ k.layerRow V q d i := by
  have r := congrArg (fun f => (Γmap f).app d) (n.row_shrink V q i k lk)
  rw [Γmap_comp, NatTrans.comp_app, Γmap_comp, NatTrans.comp_app] at r
  exact r

lemma layerTail_row (h : ∀ a, n.j a = m.j a + k.j a) (i) :
    layerTail (plus V q) d h ≫ n.layerRow V q d i =
      m.layerRow V q (d - k.z.val) i ≫ layerTail 1 d h := by
  have := layerHead_split (plus V q) (d - k.z.val) (run_left h)
  rw [← cancel_epi (layerHead _ (d - k.z.val) (run_left h))]
  conv_lhs => rw [← Category.assoc, layerHead_tail]
  conv_rhs => rw [← Category.assoc, ← layerRow_head, Category.assoc, layerHead_tail]
  exact (Γmap (n.row V q i)).go_naturality _

abbrev layerColumn (n : S.Run) (i : V.obj.ι) : n.layer 1 d ⟶ n.layer (plus V q) d :=
  (Γmap (n.column V q i)).app d

lemma layerColumn_row (short : n.ShortPane q) (i j) :
    n.layerColumn V q d i ≫ n.layerRow V q d j = delta _ i j := by
  let F := sectionsFunctor S.W.I S.W.T (Obj S.W.vp) ⋙ (evaluation _ _).obj d
  have r := congrArg F.map (n.column_row V q short i j)
  rw [F.map_comp] at r
  exact r.trans (map_delta F (n.paneTray 1).slot i j)

lemma layerRows_columns (short : n.ShortPane q) :
    ∑ i, n.layerRow V q d i ≫ n.layerColumn V q d i = 𝟙 _ := by
  let F := sectionsFunctor S.W.I S.W.T (Obj S.W.vp) ⋙ (evaluation _ _).obj d
  have r := congrArg F.map (n.rows_columns V q short)
  rw [F.map_sum, F.map_id] at r
  simp_rw [F.map_comp] at r
  exact r

private lemma diagonal {ι : Type*} [DecidableEq ι] {D : Type*} [Category* D] [Abelian D]
    {A₁ B₁ A B X : D} (r : ι → (A₁ ⟶ B₁)) (R : ι → (A ⟶ B))
    (a : A₁ ⟶ A) (b : B₁ ⟶ B) (u : B ⟶ X)
    (c : ι → (B₁ ⟶ A₁)) (hc : ∀ i j, c i ≫ r j = delta _ i j)
    (comm : ∀ i, a ≫ R i = r i ≫ b) (ses : IsSES b u) (split : IsSplitMono b) :
    ∃ H : ι → (B ⟶ A), ∀ i j, ∃ g, delta B i j - H i ≫ R j = u ≫ g := by
  obtain ⟨⟨⟨p,hp⟩⟩⟩ := split
  refine ⟨fun i => p ≫ c i ≫ a, fun i j => ?_⟩
  exact ⟨_,(ses.g_desc _ (by
    rw [Preadditive.comp_sub, Category.assoc, Category.assoc, comm,
      ← Category.assoc (c i), hc, ← Category.assoc b p, hp, Category.id_comp,
      delta_naturality, sub_self])).symm⟩

private lemma raised {ι : Type*} [DecidableEq ι] {D : Type*} [Category* D] [Abelian D]
    {A B X A' B' : D} (R : ι → (A ⟶ B)) (R' : ι → (A' ⟶ B'))
    (a : A' ⟶ A) (b : B' ⟶ B) (comm : ∀ i, R' i ≫ b = a ≫ R i) (split : IsSplitEpi a)
    (u : B ⟶ X)
    (one : ∃ H : ι → (B ⟶ A), ∀ i j, ∃ g, delta B i j - H i ≫ R j = u ≫ g) :
    ∃ H, Advances R' H (b ≫ u) b := by
  obtain ⟨⟨⟨s,hs⟩⟩⟩ := split
  obtain ⟨H,h⟩ := one
  refine ⟨fun i => b ≫ H i ≫ s, fun i j => ?_⟩
  obtain ⟨g,hg⟩ := h i j
  refine ⟨g, ?_⟩
  rw [Preadditive.sub_comp, delta_naturality, Category.assoc, comm, Category.assoc,
    Category.assoc, ← Category.assoc s, hs, Category.id_comp,
    ← Preadditive.comp_sub, hg, Category.assoc]

theorem layer_advances (succ : ∀ a, m.j a = k.j a + 1)
    (lm : m.j ≤ n.j) (lk : k.j ≤ n.j) :
    ∃ H, Advances (n.layerRow V q d) H (layerHead 1 d lk) (layerHead 1 d lm) := by
  let s := S.steady 1
  have short : s.ShortPane q := Bound.Poly.const _ ((↑(1 : ℕ) : ℝ) / Real.exp q)
  have h (a) : m.j a = s.j a + k.j a := (succ a).trans (add_comm ..)
  rw [← layerHead_head 1 d (run_right h) lm]
  exact raised (m.layerRow V q d) _ _ _ (layerRow_head V q d lm) (layerHead_split ..) _
    (diagonal _ _ _ _ _ _ (layerColumn_row V q _ short)
      (layerTail_row V q d h) (layer_ses 1 d h) (layerTail_split ..))

variable {P : Width} {h : ℝ} {Y : S.W.vp}

/-- Row conversion on layers, in some gauges at a constant width. -/
def Counts (n : S.Run) (e : P infinity = h) (R : V.obj.ι → (Y ⟶ n.paneVP h)) :=
  ∃ r : RepBy (n.layer (plus V q) (S.twist P)) Y,
    ∀ i, r.Rel (n.paneRep e) (n.layerRow V q (S.twist P) i) (R i)

variable {V q} {e : P infinity = h} {R : V.obj.ι → (Y ⟶ n.paneVP h)}

lemma Counts.pull (f : S.Batch) (hr : n.Counts V q e R) :
    (f.run n).Counts V q e (fun i => f.pull.map (R i)) := by
  obtain ⟨r,h⟩ := hr
  have a := f.step.along_step (n.paneSound (plus V q) P).blank ((f.run n).paneSound _ _).blank
    (f.pane_match _ n P) r
  refine ⟨_, fun i => a.rel (f.pane_along n e) (h i) ?_⟩
  have u := (f.matches_row V q i n).natRel (n.rowHas V q i)
    ((f.run n).rowHas V q i) (f.panes_match n _) (f.panes_match n _)
  exact u.square_skip (step_twist f.step P)

lemma Counts.advances (hr : n.Counts V q e R)
    (succ : ∀ a, m.j a = k.j a + 1)
    (lm : m.j ≤ n.j) (lk : k.j ≤ n.j) :
    ∃ H, Advances R H (n.crop k h) (n.crop m h) := by
  obtain ⟨r,hr⟩ := hr
  obtain ⟨H,hH⟩ := layer_advances V q (S.twist P) succ lm lk
  let b := n.paneRep e
  refine ⟨fun i => b.send r (H i), fun i j => ?_⟩
  obtain ⟨f,hf⟩ := hH i j
  have dn : b.Rel b (delta _ i j) (delta _ i j) := by
    unfold delta; split; exact .id b; exact .zero b b
  have l := (dn.sub ((b.rel_send r (H i)).comp (hr j))).comp (n.paneRep_crop m e lm)
  have r' := (n.paneRep_crop k e lk).comp ((k.paneRep e).rel_send (m.paneRep e) f)
  exact ⟨_, l.send.symm.trans ((congrArg (b.send (m.paneRep e)) hf).trans r'.send)⟩

lemma Counts.split_short (hr : n.Counts V q e R) (short : n.ShortPane q) :
    ∃ U : V.obj.ι → (n.paneVP h ⟶ Y), ∑ i, R i ≫ U i = 𝟙 _ := by
  obtain ⟨r,hr⟩ := hr
  let b := n.paneRep e
  refine ⟨fun i => b.send r (n.layerColumn _ _ _ i), ?_⟩
  have ht := congrArg (r.send r) (layerRows_columns V q (S.twist P) short)
  rw [RepBy.send_id, RepBy.send_sum] at ht
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) ht
  exact ((hr i).comp (b.rel_send r _)).send.symm

open Log

lemma Counts.split_at (hr : n.Counts V q e R) (a : S.α) :
    ∃ U : V.obj.ι → ((n.paneVP h).raw a ⟶ Y.raw a),
      ∑ i, (R i).raw a ≫ U i = 𝟙 _ := by
  have s : ((S.pick a).run n).ShortPane q :=
    Bound.Poly.const _ (n.t.val a / Real.exp q)
  obtain ⟨U,hU⟩ := (hr.pull (S.pick a)).split_short s
  refine ⟨fun i => (U i).raw (), ?_⟩
  have t := congrArg (VP.eval ()).map hU
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_sum] at t
  exact t

end BSD.P4.Bead.Scroll.Run

end OAI.NumberTheory.BirchSwinnertonDyer
