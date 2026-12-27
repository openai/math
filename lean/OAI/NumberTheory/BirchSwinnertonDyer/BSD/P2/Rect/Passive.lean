module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Mirror

/-!
# Passive windows and the dual core

One can enlarge windows of arcs; on axes held fixed, replacing a
passive arc by its representative changes nothing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log Arc
attribute [local instance 2000] Preorder.smallCategory

variable {A R : Type*} [Ring R] {r : Pole} {L : Plot R} {M : Support A R}
variable {I J ι : Type} [Finite I] [Finite J] {b : Budget ι} {d : Stage}

variable {C : Type*} [Category* C]

@[instance_reducible]
def sliceNat {X : Type*} [Preorder X] {F G : Net (J → X) C}
    (a : F ⟶ G) (e : I ↪ J) (s) : slice F e s ⟶ slice G e s :=
  Functor.whiskerLeft _ a


section
omit [Finite I] [Finite J]

theorem puts_congr [Finite I] [Finite J] {X : Type*} {e : I ↪ J} {s t : J → X}
    (h : ∀ j ∉ Set.range e, s j = t j) (x) :
    puts e s x = puts e t x := by
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj; simp
  · simpa [hj] using h j hj

theorem puts_pad [Finite I] [Finite J] {X : Type*} {e : I ↪ J} {j : J}
    (hj : j ∉ Set.range e) (s : J → X) (p x) :
    puts e (put j s p) x = put j (puts e s x) p := by
  funext k
  by_cases hk : k ∈ Set.range e
  · have h : k ≠ j := by rintro rfl; exact hj hk
    rw [put_ne _ _ _ h]
    obtain ⟨i,rfl⟩ := hk; simp
  · by_cases h : k = j
    · simp [h,hj]
    · simp [hk,h]

theorem puts_map [Finite I] [Finite J] {X : Type*} {Y : Type*}
    (f : X → Y) (e : I ↪ J) (s) (x) :
    puts e (fun j => f (s j)) (fun i => f (x i)) =
    fun j => f (puts e s x j) := by
  funext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h; simp
  · simp [h]

end

section

variable [Preadditive C]

abbrev OB {J} (o : J → ℝ) := fun j => optic.zoom (o j)

variable {F G : Net (J → Arc Pole) C} {o p : J → ℝ}

theorem passive
    (a : F ⟶ G) (f : CalLaw (OB o) F) (g : CalLaw (OB p) G) (ag : ArcLaw p G)
    {e : I ↪ J} (ee : ∀ j ∉ Set.range e, p j = o j)
    {s : J → Arc Pole} {t : J → Pole}
    (r : ∀ j ∉ Set.range e, reps (OB o) s j = t j) {x y} (h : x ≤ y) :
    Same (step a (puts_mono e s h)) (step a (puts_mono e (sections t) h)) := by
  apply replace_all (fun u => Same (step a (puts_mono e s h)) (step a (puts_mono e u h))) Same.refl
  intro j u k
  apply k.trans
  by_cases hj : j ∈ Set.range e
  · have hu : ∀ l ∉ Set.range e, put j u (s j) l = put j u (sections t j) l := by
      intro l hl
      have hn : l ≠ j := by rintro rfl; exact hl hj
      simp [hn]
    exact Same.step_congr a (puts_congr hu _) (puts_congr hu _) ..
  let X := puts e u x
  let Y := puts e u y
  let b := lineGo F j (puts_mono e u h) ≫ lineNat a j Y
  have to_b (q) : Same (step a (puts_mono e (put j u q) h)) (b.app q) :=
    Same.step_congr a (puts_pad hj u q _) (puts_pad hj u q _) _
      (put_le j (puts_mono e u h) le_rfl)
  refine (to_b _).trans (Same.trans ?_ (to_b _).symm)
  rw [sections,← r j hj]
  have g₁ := g j Y
  have g₂ := ag j Y
  unfold OB at g₁
  rw [ee j hj] at g₁ g₂
  exact (f j X).natural g₁ g₂ b _

variable {V W : Net (J → Pole) C} {a : F ⟶ G} {b : V ⟶ W}
    {e : I ↪ J} {s : J → Arc Pole} {t : J → Pole}

theorem Bay.slice_step (h : Bay (OB o) (OB p) a b)
    (ee : ∀ j ∉ Set.range e, p j = o j)
    (r : ∀ j ∉ Set.range e, reps (OB o) s j = t j) {x y} (u : x ≤ y) :
    Same (step (secsNat (sliceNat a e s)) u) (step (sliceNat b e t) u) :=
  (passive a h.calL h.calR h.right ee r (sections_mono u)).trans <|
    (Same.step_congr a (puts_map sec e t x) (puts_map sec e t y) _
      (sections_mono (puts_mono e t u))).trans (h.secs.stepped (puts_mono e t u))

theorem passive_secs (a : ArcLaw o F) (c : CalLaw (OB o) F)
    (r : ∀ j ∉ Set.range e, reps (OB o) s j = t j) :
    secsNet (slice F e s) = slice (secsNet F) e t := by
  let v : Bay (OB o) (OB o) (𝟙 F) (𝟙 (secsNet F)) := ⟨⟨a,a,.refl⟩,c,c⟩
  apply Same.functor_eq; intro x y u
  rw [← step_id,← step_id]
  exact v.slice_step (fun _ _ => rfl) r u

theorem Bay.slice (h : Bay (OB o) (OB p) a b) {u v : I → ℝ}
    (l : o ∘ e = u) (k : p ∘ e = v)
    (ee : ∀ j ∉ Set.range e, p j = o j)
    (r : ∀ j ∉ Set.range e, reps (OB o) s j = t j) :
    Bay (OB u) (OB v) (sliceNat a e s) (sliceNat b e t) := by
  subst u; subst v; cases h.secs
  refine ⟨⟨h.left.slice e s,h.right.slice e s,?_⟩,h.calL.slice e s,h.calR.slice e s⟩
  refine .of_stepped (passive_secs h.left h.calL r) (passive_secs h.right h.calR ?_)
    (h.slice_step ee r)
  intro j hj
  unfold reps OB
  rw [ee j hj]
  exact r j hj

end

open Stage

lemma rawMap_congr (W : ScalarCore (d.page A r) L M)
    {D E D' E' : Point A}
    {g : (d.page A r).Good D} {k : (d.page A r).Good E}
    {g' : (d.page A r).Good D'} {k' : (d.page A r).Good E'}
    {u : D ≤ E} {u' : D' ≤ E'} (h : D = D') (e : E = E') :
    Same (W.rawMap g k u) (W.rawMap g' k' u') := by subst h; subst e; rfl

lemma rawWin_expand (W : ScalarCore (d.page A r) L M) (k : J ↪ A) (e : I ↪ J)
    {s t} (h : s ≤ t) :
    Same (sliceNat ((rawWin d W k).go (rowExpand_mono e h)) e (fun _ => r))
      ((rawWin d W (e.trans k)).go h) := by
  have z (s) :
      slice ((rawWin d W k).obj (rowExpand e s)) e (fun _ => r) =
      (rawWin d W (e.trans k)).obj s :=
    Same.functor_eq (fun {x y} u =>
      rawMap_congr W (winKey_trans ..) (winKey_trans ..))
  exact .of_component (z _) (z _) (fun _ =>
    rawMap_congr W (winKey_trans ..) (winKey_trans ..))

namespace WindowLaw
variable {W : ScalarCore (d.page A r) L M}
variable (H : WindowLaw d W)

theorem arc_expand (hr : 0 ≤ mass r) (k : J ↪ A) (e : I ↪ J)
    {s t} (h : s ≤ t) :
    Same (sliceNat ((H.arc k).go (rowExpand_mono e h)) e
      (back (center r) (fun _ => r)))
      ((H.arc (e.trans k)).go h) := by
  apply Bay.unique _ (H.bay (e.trans k) h)
  apply Bay.convert _ (rawWin_expand W k e h)
  have r₀ (s : d.Row I) : (rowExpand e s).val.offset ∘ e = s.val.offset :=
    funext fun i => SeamTuple.offset_extend ..
  have z (s : d.Row I) {j} (hj : j ∉ Set.range e) :
      (rowExpand e s).val.offset j = 0 := SeamTuple.offset_extend_outside _ _ hj
  refine (H.bay k (rowExpand_mono e h)).slice (r₀ s) (r₀ t)
    (fun j hj => (z t hj).trans (z s hj).symm) ?_
  intro j hj
  change obsRep _ _ = r
  rw [z s hj]
  exact obsRep_center hr

end WindowLaw

namespace Mirror
variable {e : Stage} {S : Type*} [Ring S] {K : Plot S} {N : Support A S}
variable {W : Scalar (d.page A r) L M} (m : Mirror d e W K N)

theorem expand (i : I ↪ J) (k : J ↪ A)
    {s t} (h : s ≤ t) {x y} (u : x ≤ y) :
    Same (step ((m.win (i.trans k)).go h) u)
      (step ((m.win k).go (rowExpand_mono i h)) (puts_mono i (fun _ => r) u)) := by
  rw [m.win_step,m.win_step]
  apply Same.map; apply Same.op
  refine ((m.H.arc_expand m.hr k i (m.p.anti h)).symm.stepped (back_anti _ u)).trans ?_
  have v (z) : puts i (back (center r) (fun _ => r)) (back (center r) z) =
      back (center r) (puts i (fun _ => r) z) := puts_map (fun a => obs (center r-a)) ..
  have g (s : e.Row I) : rowExpand i (m.p.reflect s) = m.p.reflect (rowExpand i s) :=
    Subtype.ext (SeamTuple.extend_neg ..)
  refine (Same.step_congr ((m.H.arc k).go (rowExpand_mono i (m.p.anti h))) (v y) (v x) (puts_mono _ _ (back_anti _ u))
    (back_anti _ (puts_mono _ _ u))).trans ?_
  exact (Same.go _ (g t) (g s) ..).stepped _

@[instance_reducible]
def atlas : Local m.supply where
  win := m.win
  obj := m.obj
  expand := m.expand
  vp := m.vp
  obj_vp := m.obj_vp
  split := m.split
  eval := m.eval

@[instance_reducible]
def core : ScalarCore (e.page A r) K N := m.atlas.core

theorem core_win (k : I ↪ A) : rawWin e m.core k = m.win k :=
  m.atlas.core_raw k

theorem core_vp (b : Budget ι) (k : ι → I ↪ A) :
    vpWin e m.core b k = m.vp b k :=
  m.atlas.core_vp b k

theorem core_raw {D} (g : (e.page A r).Good D) :
    m.core.raw g = m.pair.raw.obj (Opposite.op (W.raw (τ_good m.hr m.p g))) := rfl

theorem core_here {D Ω} (g : (e.page A r).On Ω D) :
    m.core.here g = (m.pair.rawOver Ω).obj (Opposite.op (W.here (τ_on m.hr m.p g))) := rfl

theorem core_obj {D Ω} (g : (e.page A r).Fits b Ω D) :
    m.core.obj g = (m.pair.vp b Ω).obj (Opposite.op (W.obj (τ_fits m.hr m.p g))) := rfl

theorem core_key (k : I ↪ A) {s t : e.Row I} (h : s ≤ t) {x y} (u : x ≤ y) :
    Same (m.core.rawMap (e.keyGood r k s x) (e.keyGood r k t y) (winKey_mono k h u))
      (m.pair.raw.map (step ((m.H.arc k).go (m.p.anti h)) (back_anti (center r) u)).op) := by
  rw [← m.win_step]
  exact m.atlas.arrow_win k h u

theorem clear : Clear e m.core where
  vp b k s := by
    rw [m.core_vp,← neg_neg s.val.offset, ← SeamTuple.offset_neg]
    exact ((m.H.vpBay b k (le_refl (m.p.reflect s))).left.dual
      (mass_vcenter m.hr b)).secs.post (m.pair.vp b _)
  softV {I ι _ b} k {s t} h := by
    rw [m.core_vp,← neg_neg s.val.offset, ← neg_neg t.val.offset,
      ← SeamTuple.offset_neg, ← SeamTuple.offset_neg t.val]
    have w := (m.H.vpBay b k (m.p.anti h)).toArch
    have z := mass_vcenter m.hr b
    have g := w.soft_dual (vpWin_split _ _ _) (vcenter r b)
    exact (Arch.softens ⟨w.right.dual z,w.left.dual z,Same.refl⟩ g).post (m.pair.vp b _)

end Mirror

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
