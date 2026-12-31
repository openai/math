module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Pigment
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Segments

/-!
# Grid areas and subdivision detection
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


section Canvas

namespace Box

variable {I : Finset ℕ} {α : Type}
open scoped Classical

def meet (s t : Box I α) : Box I α := Vec.of I (fun i => s i ∩ t i)

lemma meet_on (s t : Box I α) {i} (hi : i ∈ I) :
    s.meet t i = s i ∩ t i := Vec.of_apply hi _

lemma meet_left {s t : Box I α} : s.meet t ≤ s :=
  Vec.le_iff.mpr (fun i hi => by rw [meet_on _ _ hi]; exact Finset.inter_subset_left)

lemma meet_right {s t : Box I α} : s.meet t ≤ t :=
  Vec.le_iff.mpr (fun i hi => by rw [meet_on _ _ hi]; exact Finset.inter_subset_right)

end Box

namespace Pigment

variable {I : Finset ℕ} {i r : ℕ} {α : Type} [PartialOrder α]
  (g : Pigment α)
  [LocallyFiniteOrderBot α] [Inhabited α]
  {s t : Box (I.erase r) α} {p q : Vec (I.erase r) α}
  {hr : r ∈ I}

def art (hr : r ∈ I) (s : Box (I.erase r) α) : Area :=
  (fan hr (g.ink s)).area

def dot (hr : r ∈ I) (p : Vec (I.erase r) α) : Area :=
  (fan hr (g.stamp p)).area

lemma rect_dot : g.art hr (Box.rect p) = g.dot hr p := by rw [art,ink_rect,dot]

lemma art_mono : Monotone (g.art hr) :=
  fun _ _ h => Fan.area_mono (Thinner.fan_le (fun i _ => g.ink_mono h i))

lemma dot_mono : Monotone (g.dot hr) := by
  intro p q h
  rw [← rect_dot,← rect_dot]
  exact g.art_mono (Box.rect_mono h)

lemma art_meet (hs : s.Closed) (ht : t.Closed) :
    g.art hr s ⊓ g.art hr t ≤ g.art hr (s.meet t) := by
  intro F h
  have hl : F ≤ fan hr (g.ink s) := h.1
  have hu : F ≤ fan hr (g.ink t) := h.2
  refine ⟨hl.1,fun x hx i hi => lt_of_lt_of_le (lt_min (hl.2 hx i hi) (hu.2 hx i hi)) ?_⟩
  change min (g.ink s i (x.lag i r)) (g.ink t i (x.lag i r)) ≤
    g.ink (s.meet t) i (x.lag i r)
  have hi : i ∈ I.erase r := hi
  rw [g.ink_on hi, g.ink_on hi, g.ink_on hi, Box.meet_on _ _ hi]
  exact g.total_inter _ _ (hs _ hi) (ht _ hi) _

variable {U V : Area}

lemma art_le (hn : nullZone I ≤ U)
    (each : ∀ p, s.Contains p → g.dot hr p ≤ U) :
    g.art hr s ≤ U := by
  refine Box.subdivide s (fun t => g.art hr t ≤ U) ?_ ?_ ?_
  · intro t _ i hi he
    refine le_trans (Fan.area_le.mpr ?_) hn
    refine ⟨by rfl, Set.eq_empty_of_forall_notMem (fun x hx => ?_)⟩
    have : 0 < g.ink t i _ := Fan.pos hx hi
    simp [g.ink_empty hi he] at this
  · intro t ht p hp hu
    exact (g.art_mono hu.le_rect).trans
      (g.rect_dot.le.trans (each _ (hp.mono ht)))
  · intro t _ i hi x hx y hy n m ih ik
    exact (g.cut_area hi hx hy n m).symm.le.trans (sup_le ih ik)

/-- Grid area (including nullZone). Definition totalized:
no queries unless the root is present. -/
def canvas (I : Finset ℕ) (r : ℕ) (G : Set (Vec (I.erase r) α)) : Area :=
  nullZone I ⊔ ⨆ hr : r ∈ I, ⨆ p ∈ G, g.dot hr p

variable {G H : Set (Vec (I.erase r) α)}

lemma null_canvas : nullZone I ≤ g.canvas I r G := le_sup_left

lemma dot_canvas (hp : p ∈ G) : g.dot hr p ≤ g.canvas I r G := by
  refine le_trans ?_ le_sup_right
  exact le_iSup_of_le hr (le_iSup₂_of_le p hp le_rfl)

lemma canvas_le (hn : nullZone I ≤ U)
    (each : ∀ (hr : r ∈ I), ∀ p ∈ G, g.dot hr p ≤ U) :
    g.canvas I r G ≤ U :=
  sup_le hn (iSup_le fun hr => iSup₂_le (each hr))

lemma canvas_full : g.canvas I r G ≤ Area.full I :=
  g.canvas_le null_face (fun _ _ _ => Fan.area_le_full.mpr le_rfl)

lemma canvas_mono (sub : G ⊆ H) : g.canvas I r G ≤ g.canvas I r H :=
  g.canvas_le g.null_canvas (fun _ _ hp => g.dot_canvas (sub hp))

lemma canvas_inf_le (hn : nullZone I ≤ V)
    (each : ∀ (hr : r ∈ I), ∀ p ∈ G, U ⊓ g.dot hr p ≤ V) :
    U ⊓ g.canvas I r G ≤ V := by
  rw [canvas, inf_sup_left]
  refine sup_le (inf_le_right.trans hn) ?_
  rw [area_dist]
  refine iSup_le fun _ => ?_
  rw [area_dist]
  refine iSup_le fun _ => ?_
  rw [area_dist]
  exact iSup_le fun h => each _ _ h

lemma canvas_box (hs : s.Closed) : g.canvas I r s.corners = g.art hr s := by
  refine le_antisymm (g.canvas_le null_fan ?_)
    (g.art_le g.null_canvas (fun p hp => g.dot_canvas (Box.mem_corners.mpr hp)))
  intro hr p hp
  rw [← rect_dot]
  exact g.art_mono (hs.rect_le (Box.mem_corners.mp hp))

lemma canvas_Iic : g.canvas I r (Set.Iic p) = g.dot hr p :=
  le_antisymm (g.canvas_le null_fan (fun _ _ h => g.dot_mono h)) (g.dot_canvas (show p ≤ p from le_rfl))

lemma canvas_union :
    g.canvas I r (G ∪ H) = g.canvas I r G ⊔ g.canvas I r H :=
  le_antisymm
    (g.canvas_le (g.null_canvas.trans le_sup_left)
      (fun _ _ h => h.elim (fun hp => (g.dot_canvas hp).trans le_sup_left)
        (fun hp => (g.dot_canvas hp).trans le_sup_right)))
    (sup_le (g.canvas_mono Set.subset_union_left) (g.canvas_mono Set.subset_union_right))

lemma canvas_insert :
    g.canvas I r (insert p G) = g.canvas I r G ⊔ g.dot hr p := by
  refine le_antisymm (g.canvas_le (g.null_canvas.trans le_sup_left) ?_)
    (sup_le (g.canvas_mono (Set.subset_insert ..)) (g.dot_canvas (Set.mem_insert ..)))
  rintro _ _ (rfl | h)
  · exact le_sup_right
  · exact (g.dot_canvas h).trans le_sup_left

lemma canvas_inter (lo : IsLowerSet G) (lo' : IsLowerSet H) :
    g.canvas I r G ⊓ g.canvas I r H = g.canvas I r (G ∩ H) := by
  refine le_antisymm (g.canvas_inf_le g.null_canvas ?_)
    (le_inf (g.canvas_mono Set.inter_subset_left) (g.canvas_mono Set.inter_subset_right))
  intro hr p hp
  rw [inf_comm]
  refine g.canvas_inf_le g.null_canvas (fun _ q hq => ?_)
  rw [← rect_dot, ← rect_dot]
  refine (g.art_meet (Box.rect_closed _) (Box.rect_closed _)).trans
    (g.art_le g.null_canvas (fun x hx => g.dot_canvas ⟨lo ?_ hq,lo' ?_ hp⟩))
  · exact Box.rect_contains.mp (hx.mono Box.meet_right)
  · exact Box.rect_contains.mp (hx.mono Box.meet_left)

def skirt (p : Vec (I.erase r) α) (F : Set ℕ) : Set (Vec (I.erase r) α) :=
  {q | q ≤ p ∧ ∃ i ∈ I.erase r, i ∈ F ∧ q i < p i}

lemma canvas_skirt (F : Set ℕ) :
    g.canvas I r (skirt p F) = wall hr (g.stamp p) (g.paper p F) := by
  refine le_antisymm (g.canvas_le wall_null ?_) (wall_le g.null_canvas ?_)
  · rintro _ q ⟨le,i,hi,hf,k⟩
    refine le_trans ?_ (wall_piece hi)
    rw [← g.pred_taper hi hf]
    change g.dot _ q ≤ g.art _ (Box.pred p i)
    rw [← g.canvas_box (Box.pred_closed p i)]
    exact g.dot_canvas (Box.mem_corners.mpr ((Box.pred_contains hi).mpr ⟨le,k⟩))
  · intro i hi
    by_cases hf : i ∈ F
    · rw [← g.pred_taper hi hf]
      refine g.art_le g.null_canvas (fun q hq => g.dot_canvas ?_)
      obtain ⟨le,k⟩ := (Box.pred_contains hi).mp hq
      exact ⟨le,i,hi,hf,k⟩
    exact (taper_null hi (g.paper_not hf)).trans g.null_canvas

end Pigment

/-- Interface between a lower set and an incoming block. -/
def Fringe {N : Finset ℕ} {α : Type} [PartialOrder α] [Inhabited α]
    (G : Set (Vec N α)) (p : Vec N α) (F : Set ℕ) :=
  ∀ q, q ≤ p → (q ∈ G ↔ ∃ i ∈ N, i ∈ F ∧ q i < p i)

lemma Segments.Next.fringe {N : Finset ℕ} {α : Type} [PartialOrder α] [Inhabited α]
    {G H : Set (Vec N α)} {p : Vec N α} (h : Segments.Next H G p) (lo : IsLowerSet H) :
    Fringe G p Set.univ := by
  intro q le
  constructor
  · intro hq
    by_contra! k
    exact h.unless hq (Vec.le_iff.mpr (fun i hi => by
      rcases (Vec.val_le le i).eq_or_lt with e|l
      · exact e.ge
      · exact ((k i hi trivial) l).elim))
  · rintro ⟨i,_,_,k⟩
    exact h.pred (lo le h.mem) (lt_of_le_of_ne le (by rintro rfl; exact k.false))

variable {I : Finset ℕ} {r : ℕ} {α : Type} [PartialOrder α]
  [LocallyFiniteOrderBot α] [Inhabited α]
  {p : Vec (I.erase r) α} {G : Set (Vec (I.erase r) α)} {F : Set ℕ}
  {hr : r ∈ I}

lemma Pigment.fringe_wall (g : Pigment α) (lo : IsLowerSet G) (f : Fringe G p F) :
    g.canvas I r G ⊓ g.dot hr p = wall hr (g.stamp p) (g.paper p F) := by
  have e : G ∩ Set.Iic p = skirt p F := by
    ext q
    exact ⟨fun h => ⟨h.2,(f q h.2).mp h.1⟩,fun h => ⟨(f q h.1).mpr h.2,h.1⟩⟩
  rw [← canvas_Iic,g.canvas_inter lo (isLowerSet_Iic _),e,g.canvas_skirt]

namespace Run

variable {E : Point} {X : Sys E.R Area} {D : Deck} (c : Run X D)

lemma loose_canvas {g : Pigment α} (fi : I ⊆ D.base)
    (short : ∀ p : Vec (I.erase r) α, Tight c.a.h I r (g.stamp p))
    (fin : G.Finite) (lo : IsLowerSet G) :
    Loose X I (g.canvas I r G) := by
  by_cases hr : r ∈ I
  · obtain ⟨s,hs,hsg⟩ := Box.exists_box fin
    have low : IsLowerSet (s.corners : Set (Vec (I.erase r) α)) :=
      fun _ _ le h => Box.mem_corners.mpr (hs.lower (Box.mem_corners.mp h) le)
    refine (Segments.whole lo (fun _ h => Box.mem_corners.mpr (hsg _ h))).back
      s.corners.finite_toSet (fun G => Loose X I (g.canvas I r G)) ?_ ?_
    · rw [g.canvas_box (hr:=hr) hs]
      exact c.loose_fan ..
    · intro H _ p h l
      rw [g.canvas_insert (hr:=hr)] at l
      exact c.loose_step fi (short p) (fun _ _ => g.paper_le _ _ _)
        (g.fringe_wall (h.old.lower low) (h.fringe low)) l
  have e : g.canvas I r G = nullZone I :=
    le_antisymm (g.canvas_le le_rfl (fun h => (hr h).elim)) g.null_canvas
  rw [e]
  exact c.null_loose

include c in
lemma vanish_canvas {g : Pigment α} {x : ambient X I} :
    x ∈ zeroOn X I (g.canvas I r G) ↔
      ∀ (hr : r ∈ I), ∀ p ∈ G, x ∈ c.ky hr (g.stamp p) ⊤ := by
  rw [Pigment.canvas,c.vanish_sup,and_iff_right c.vanish_null]
  by_cases hr : r ∈ I
  · simp only [hr,iSup_true]
    rw [← iSup_subtype'']
    rw [c.vanish_iSup]
    simp [Pigment.dot, Scope.ky_top_zero]
  · simp only [hr,iSup_false, IsEmpty.forall_iff, iff_true]
    exact zeroOn_down bot_le c.vanish_null

end Run

end Canvas

section Hear
namespace Run

variable {E : Point} {X : Sys E.R Area} {D : Deck} (c : Run X D)
  {I : Finset ℕ} {r i : ℕ} {α : Type} [PartialOrder α]
  [LocallyFiniteOrderBot α] [Inhabited α]
  {hr : r ∈ I} {g : Pigment α} {s : Box (I.erase r) α}
  {x : ambient X I}

lemma cut_hear (pay : ∀ t ≤ s, c.a.Good I r (g.ink t))
    (hi : i ∈ I.erase r)
    {a b : α} (ha : a ∈ s i) (hb : b ∈ s i) (ab : ¬ a ≤ b) (ba : ¬ b ≤ a)
    {d : ℝ} (hd : c.toll ≤ d)
    (hl : x ∈ c.ky hr (g.ink (s.cut i a)) (↑(d+c.toll)))
    (hu : x ∈ c.ky hr (g.ink (s.cut i b)) (↑(d+c.toll))) :
    x ∈ c.ky hr (g.ink s) d := by
  classical
  rw [g.cut_update hi] at hl hu
  have pal := (pay _ (s.cut_le i a)).win _ hi
  have pau := (pay _ (s.cut_le i b)).win _ hi
  have pam := (pay _ (((s.cut i a).cut_le i b).trans (s.cut_le i a))).win _ hi
  rw [g.cut_erase hi] at pal pau pam
  rw [Box.cut, Vec.set_self _ hi] at pam
  refine c.crackle.detect hr (pay _ le_rfl) hi ?_ pal pau pam hd ⟨hl,hu⟩
  rw [g.ink_on hi]; exact g.split ha hb ab ba

lemma box_hear (pay : ∀ t ≤ s, c.a.Good I r (g.ink t))
    {d e : ℝ} (hd : c.toll ≤ d) (de : d + s.size * c.toll ≤ e)
    (on_ends : ∀ t ≤ s, ∀ p, t.Contains p → t.Under p →
      x ∈ c.ky hr (g.ink t) e) :
    x ∈ c.ky hr (g.ink s) d := by
  refine Box.subdivide s
    (fun t => ∀ d : ℝ, c.toll ≤ d → d + t.size * c.toll ≤ e →
      x ∈ c.ky hr (g.ink t) d)
    ?_ ?_ ?_ d hd de
  · intro t ht i hi he _ _ _
    exact c.clear.ky_zero (pay t ht).tight hi (g.ink_empty hi he)
  · intro t ht p hp hu _ _ h
    refine c.clear.anti_ky (pay t ht).tight (WithTop.coe_le_coe.mpr ?_)
      (on_ends t ht p hp hu)
    exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) c.nonneg)).trans h
  · intro t ht i hi a ha b hb ab ba il iu d hd de
    have dt : c.toll ≤ d+c.toll := by linarith [c.nonneg]
    have size (a : α) (ha : a ∈ t i) : d+c.toll + (t.cut i a).size * c.toll ≤ e := by
      rw [← Box.size_cut hi ha,Nat.cast_add,Nat.cast_one] at de
      linarith
    exact c.cut_hear (fun _ h => pay _ (h.trans ht)) hi ha hb ab ba hd
      (il _ dt (size a ha)) (iu _ dt (size b hb))

lemma closed_hear (closed : s.Closed)
    (pay : ∀ t ≤ s, c.a.Good I r (g.ink t))
    {d e : ℝ} (hd : c.toll ≤ d) (de : d + s.size * c.toll ≤ e)
    (each : ∀ p, s.Contains p → x ∈ c.ky hr (g.stamp p) e) :
    x ∈ c.ky hr (g.ink s) d := by
  refine c.box_hear pay hd de (fun t ht p hp hu => ?_)
  have con := hp.mono ht
  refine c.clear.thin (pay _ (closed.rect_le con)).tight
    (fun i _ => g.ink_mono hu.le_rect i) ?_
  rw [g.ink_rect]
  exact each p con

lemma simple_hear
    (hw : Tight c.a.h I r (g.ink s)) (closed : s.Closed)
    (tip : ∀ i ∈ I.erase r, (s i).Nonempty → ∃ a ∈ s i, ∀ b ∈ s i, b ≤ a)
    {d : WithTop ℝ}
    (each : ∀ p, s.Contains p → x ∈ c.ky hr (g.stamp p) d) :
    x ∈ c.ky hr (g.ink s) d := by
  by_cases ne : ∀ i ∈ I.erase r, (s i).Nonempty
  · have ax (i : I.erase r) := tip i i.property (ne _ i.property)
    let p : Vec (I.erase r) α := ⟨fun i => (ax i).choose⟩
    have hp : s.Contains p := fun i hi => by
      rw [Vec.val_mem p hi]; exact (ax ⟨i,hi⟩).choose_spec.1
    have hu : s.Under p := fun i hi _ hb => by
      rw [Vec.val_mem p hi]; exact (ax ⟨i,hi⟩).choose_spec.2 _ hb
    rw [hu.le_rect.antisymm (closed.rect_le hp),g.ink_rect]
    exact each p hp
  · push Not at ne
    obtain ⟨i,hi,h⟩ := ne
    exact c.clear.ky_zero hw hi (g.ink_empty hi h)

lemma chain_hear {q : Vec (I.erase r) α} (hi : i ∈ I.erase r)
    (hw : Tight c.a.h I r (g.stamp q))
    (line : ∀ a b, a < q i → b < q i → a ≤ b ∨ b ≤ a)
    {d : WithTop ℝ}
    (each : ∀ p, (Box.pred q i).Contains p → x ∈ c.ky hr (g.stamp p) d) :
    x ∈ c.ky hr (g.ink (Box.pred q i)) d := by
  rw [← g.ink_rect] at hw
  refine c.simple_hear (hw.of (fun _ _ => g.ink_mono Box.pred_le _))
    (Box.pred_closed q i) ?_ each
  intro j hj ne
  rcases eq_or_ne j i with rfl|e
  · obtain ⟨a,ha,maxi⟩ := Finset.exists_maximal ne
    refine ⟨a,ha,fun b hb => ?_⟩
    exact (line a b ((Box.pred_self hi).mp ha) ((Box.pred_self hi).mp hb)).elim
      (fun le => maxi hb le) id
  · rw [Box.pred_ne e]
    exact ⟨_, (Box.mem_rect hj).mpr le_rfl,fun b => (Box.mem_rect hj).mp⟩

end Run

end Hear

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
