module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seek
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Gaze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Basic

/-!
# Edge columns on the Laurent band

A family of prefixes given uniformly at a fee and after upgrading
the dials beyond it, compatible with upgrades narrowing the
width. The resulting Laurentian element reads off every one of
these prefixes.

Apply this to a pupil column. Each such prefix is given by
evaluating it on the corresponding sensor slot.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
open _root_.CategoryTheory CategoryTheory P4 Wide

variable {C : Context}

structure Current (X : Band (Curr C)) (Z : Curr C) (v : Place ℚ) (d : Ceiling) where
  sail {t c k l} : Dial v t c k l → d ≤ c → (Z ⟶ X.B k l)
  flows {t u c c' k l i j}
      (x : Dial v t c k l) (y : Dial v u c' i j)
      (h : d ≤ c) (e : c ≤ c') (w : u ≤ t) :
    sail x h ≫ X.tr (x.start y e) (x.stop y e w) = sail y (h.trans e)

namespace Current

variable {X : Band (Curr C)} {Z : Curr C}
variable {v : Place ℚ} {d : Ceiling} (z : Current X Z v d)

lemma home (v) (d : Ceiling) (l) :
    Dial v (l - (-d v)) d (-d v) l :=
  ⟨(neg_neg _).symm,rfl⟩

def jet : Z ⟶ X.J (-d v) :=
  X.jetLift (fun l => z.sail (home v d l) le_rfl) fun {_ _} h =>
    z.flows (home v d _) (home v d _) le_rfl le_rfl (sub_le_sub_right h _)

lemma jet_home (l : ℝ) :
    z.jet ≫ X.jetπ (-d v) l = z.sail (home v d l) le_rfl :=
  X.jetLift_π ..

lemma up {t c i j} (y : Dial v t c i j) (e : d ≤ c) :
    i ≤ -d v :=
  y.left.trans_le (neg_le_neg (e v))

lemma jet_reads {t c i j} (y : Dial v t c i j) (e : d ≤ c) :
    (z.jet ≫ X.jetInc (up y e)) ≫ X.jetπ i j = z.sail y e := by
  let l := t - d v
  let x := home v d l
  have w : t ≤ l - (- d v) := by simp [l]
  rw [Category.assoc,Band.jetInc_π, ← X.jetπ_tr _ (x.stop y e w),
    ← Category.assoc,← Category.assoc,z.jet_home,Category.assoc,BandData.tr_tr]
  exact z.flows x y le_rfl e w

abbrev laur : Z ⟶ X.L :=
  z.jet ≫ X.jetι (-d v)

lemma depth : (X.depth (-d v)).Factors z.laur := by
  exact Limits.imageSubobject_factors_comp_self ..

lemma depth_of_zero {k : ℝ} (e : z.sail (home v d k) le_rfl = 0) :
    (X.depth k).Factors z.laur := by
  rcases le_total k (-d v) with h|h
  · exact Subobject.factors_of_le _ (X.depth_anti h) z.depth
  have t : z.jet ≫ X.jetπ (-d v) k = 0 := (z.jet_home _).trans e
  let f := (X.jet_exact h).lift _ t
  have hf : f ≫ X.jetInc h = z.jet := (X.jet_exact h).lift_f ..
  rw [laur,← hf,Category.assoc,Band.jetInc_ι]
  exact Limits.imageSubobject_factors_comp_self ..

lemma laur_map {Y : Band (Curr C)} (w : Current Y Z v d) {m : X ⟶ Y} (f : m.Fits 1)
    (e : ∀ l, z.sail (home v d l) le_rfl ≫ m.app (f.refl _) (f.refl l) =
        w.sail (home v d l) le_rfl) :
    z.laur ≫ m.mapL = w.laur := by
  rw [laur,laur,Category.assoc,Band.Hom.jetι_mapL _ (f.refl _),← Category.assoc]
  refine congrArg (· ≫ _) (Y.jet_ext fun l => ?_)
  rw [Category.assoc,Band.Hom.mapJ_π _ _ (f.refl l),← Category.assoc,z.jet_home,w.jet_home,e]

lemma laur_add (y u : Current X Z v d)
    (e : ∀ l, z.sail (home v d l) le_rfl =
        y.sail (home v d l) le_rfl + u.sail (home v d l) le_rfl) :
    z.laur = y.laur + u.laur := by
  rw [laur,laur,laur, ← Preadditive.add_comp]
  refine congrArg (· ≫ _) (X.jet_ext fun l => ?_)
  rw [Preadditive.add_comp,z.jet_home,y.jet_home,u.jet_home,e]

lemma laur_cast (hd : 0 ≤ d) (f : Z ⟶ X.J 0)
    (e : ∀ l, (f ≫ X.jetπ 0 (l - (-d v))) ≫
        X.tr (neg_nonpos.mpr (hd v)) (by simpa using hd v) =
      z.sail (home v d l) le_rfl) :
    z.laur = f ≫ X.jetι 0 := by
  have h : -d v ≤ 0 := neg_nonpos.mpr (hd v)
  rw [laur,← X.jetInc_ι h,← Category.assoc]
  refine congrArg (· ≫ _) (X.jet_ext fun l => ?_)
  have le : l ≤ l - (-d v) := by simpa using hd v
  rw [z.jet_home,Category.assoc,Band.jetInc_π,← X.jetπ_tr 0 le,
    Category.assoc,BandData.tr_tr,← Category.assoc,e]

lemma laur_jump {Y : Band (Curr C)} (f : Z ⟶ Y.J 0)
    {c : Ceiling} (e : d ≤ c)
    {m : Y ⟶ X}
    (jump : ∀ j, ∃ l, ∃ h : m.Allows 0 (-c v), ∃ h' : m.Allows l j,
        (f ≫ Y.jetπ 0 l) ≫ m.app h h' = z.sail (home v c j) e) :
    z.laur = (f ≫ Y.jetι 0) ≫ m.mapL := by
  have up' : -c v ≤ -d v := neg_le_neg (e v)
  obtain ⟨_,h,-⟩ := jump 0
  rw [laur,Category.assoc,Band.Hom.jetι_mapL _ h,← X.jetInc_ι up',
    ← Category.assoc,← Category.assoc]
  refine congrArg (· ≫ _) (X.jet_ext fun j => ?_)
  obtain ⟨l,_,h',t⟩ := jump j
  rw [z.jet_reads (home v c j) e,Category.assoc,Band.Hom.mapJ_π _ _ h',← Category.assoc,t]

end Current

namespace Looks
open Pin P2 SharedCat LegTwist Stars

variable {r : Cabin C} {D : Sheet C} {a b : Spokes} {x y : ℝ} {E E' : Cut Seam}
variable (h : r.Looks D a x y E) (p : Nat.Primes) (n : ℕ)

abbrev arch (a : Spokes) (y : ℝ) := revCut (a.spoke y).seamCut

lemma arch_mem (hy : a.Leaf y) (t) :
    edgeCut (r.dock a) (r.axis y) (arch a y) ∈ r.notes p a (.finite p) t := by
  rw [arch,edgeCut_rev]
  refine List.mem_map.mpr ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem (r.seam_mem a hy)), ?_⟩
  exact STw.ofTT_cut_edgeCut ..

section
include h

lemma arch_channel (t) :
    (r.radio p n).Channel (r.dock a) (r.axis y) (arch a y)
      (r.rhythm p a (.finite p) t) := by
  apply Sense.channel_of _ _ List.mem_cons_self _ (r.anchor p n a t)
  · exact fun e => h.leaf.2 (r.axis_inj (h.face h.leaf.1) h.root e.symm)
  · exact (a.spoke y).compact.transpose
  · exact (r.radio p n).killed (arch_mem p h.leaf t)

lemma aim_channel (t) :
    (r.radio p n).Channel (r.axis x) (r.axis y) E (r.rhythm p a (.finite p) t) := by
  rw [← h.center]
  exact (h.arch_channel p n t).edge_mono h.le

end

variable (A : Primary) (c : ℝ) (f : NNReal)

lemma chord_start (r : Cabin C) (p D a) :
    r.chord p D a 0 = r.bar p D :=
  congrArg _ (r.top_zero ..)

include h in
lemma paid {d : Ceiling} (l : lead p f ≤ d) :
    r.bar p D + (physPin p (r.axis x) f).val ≤ r.chord p D a d := by
  rw [← chord_start r p D a, ← h.center]
  apply r.chord_pay p D a (s := lead p f) _ (by simpa using l)
  exact (congrArg LegTwist.twist (r.plain_toll p a f)).ge

variable {t i j : ℝ} {d : Ceiling} (w : Dial (.finite p) t d i j)

abbrev qSource : Tape.QuerySource (r.micProbe p n) (r.bar p D) (bud D p n) :=
  h.room.tapeW p n

abbrev qTarget (h : r.Covers D a) (w : Dial (.finite p) t d i j) :
    Tape.QueryTarget (r.micProbe p n) A c (r.dock a)
      (r.rhythm p a (.finite p) t) (r.chord p D a d) ((cord D a (A.pitch c) p n).B i j) :=
  h.tapeD (A.pitch c) p n w

lemma aims (l : lead p f ≤ d) :
    Tape.Aims (h.qSource p n) (qTarget p n A c h.toCovers w) (r.axis x) (r.axis y) E f where
  field := h.aim_channel p n t
  paid := h.paid p f l
  root := congrArg r.axis h.center.symm

def stream (v : A.obj.ι → (r.sonde p n).Pupil (r.axis x) (r.axis y) E f) :
    Current (cord D a (A.pitch c) p n) (bud D p n) (.finite p) (lead p f) where
  sail w l := (h.aims p n A c f w l).runAt v
  flows w z l e k :=
    (h.aims p n A c f w l).runAt_go (h.aims p n A c f z (l.trans e))
      (h.sings_tr (A.pitch c) p n w z e (w.stop z e k)) (h.restrict_note p n _ k) v

/-- Evaluation through all widths. -/
def glance :
    (A.obj.ι → (r.sonde p n).Pupil (r.axis x) (r.axis y) E f) →+
      (D.paper p n ⟶ (cord D a (A.pitch c) p n).L) :=
  AddMonoidHom.mk' (fun v => (glow D p n).hom ≫ (h.stream p n A c f v).laur) (by
    intro v w
    rw [← Preadditive.comp_add]
    exact congrArg (_ ≫ ·)
      (Current.laur_add _ _ _ fun _ => (h.aims p n A c f (Current.home ..) le_rfl).runAt_add v w))

lemma glance_factors (v) {d : ℝ}
    (t : ((cord D a (A.pitch c) p n).depth d).Factors (h.stream p n A c f v).laur) :
    ((cord D a (A.pitch c) p n).depth d).Factors (h.glance p n A c f v) := by
  change Subobject.Factors _ (_ ≫ (h.stream p n A c f v).laur)
  rw [← Subobject.factorThru_arrow _ _ t,← Category.assoc]
  exact Subobject.factors_comp_arrow _

lemma glance_depth (v) :
    ((cord D a (A.pitch c) p n).depth (-(f:ℝ))).Factors (h.glance p n A c f v) := by
  apply glance_factors
  simpa [lead] using (h.stream p n A c f v).depth

lemma glance_dark (v) (k : ℕ) (d : ℝ)
    (le : d ≤ (k : ℝ) / (p:ℕ) * Real.log (p:ℕ) - f)
    (hv : ∀ i, v i ∈ Sense.Pupil.darkCone k) :
    ((cord D a (A.pitch c) p n).depth d).Factors (h.glance p n A c f v) := by
  apply glance_factors
  apply Current.depth_of_zero
  let dial := Current.home (.finite p) (lead p f) d
  refine (h.aims p n A c f dial le_rfl).runAt_dark ?_ v hv
  rw [← h.center]
  exact r.flood p n a (by simpa [lead] using le_sub_iff_add_le.mp le)

lemma glance_eq (v) :
    h.glance p n A c f v = (glow D p n).hom ≫ (h.stream p n A c f v).laur :=
  rfl

lemma glance_res (g : r.Looks D b x y E') (l : E' ≤ E) (u : a ≤ b) (v) :
    h.glance p n A c f v ≫ (patch D D a b A c c p n).mapL =
      g.glance p n A c f (Sense.Pupil.see l ∘ v) := by
  rw [glance_eq,glance_eq,Category.assoc]
  have e := h.center.trans g.center.symm
  refine congrArg (_ ≫ ·) (Current.laur_map _ _
    (h.patch_fits A p n g.toCovers le_rfl u e le_rfl) (fun j => ?_))
  let dial := Current.home (.finite p) (lead p f) j
  obtain ⟨m,k⟩ := h.patch_recites A p n g.toCovers le_rfl u e (c := c) dial
  exact (h.aims p n A c f dial le_rfl).runAt_see
    (g.aims p n A c f dial le_rfl) l m k v

lemma lead_nonneg : 0 ≤ lead p f :=
  Finsupp.single_nonneg.mpr f.2

lemma glance_cast (v) :
    h.glance p n A c f ((r.sonde p n).castP _ _ _ _ ∘ v) = h.pipeL p n A c v := by
  have e := h.center
  subst x
  rw [glance_eq,Covers.pipeL,Covers.pipeJet_bud,Category.assoc]
  refine congrArg (_ ≫ ·) (Current.laur_cast _ (lead_nonneg p f) _ fun j => ?_)
  let t := j - -(lead p f (.finite p))
  let w := dial0 (.finite p) t
  let z := Current.home (.finite p) (lead p f) j
  have l := lead_nonneg p f
  exact (h.aims p n A c f z le_rfl).runAt_cast (p := qTarget p n A c h.toCovers w)
    (h.sings_tr (A.pitch c) p n w z l (w.stop z l le_rfl))
    (chord_start ..) (h.trunk p n t) v (h.says_pipeBud p n A c v t)

lemma performs_dial {x y : Wrd Unit} {v : Place ℚ} {u} {o} {k l}
    {h : r.Covers D a} {g : r.Covers D b}
    (w : Dial v t d i j) (z : Dial v u o k l)
    {m e}
    (s : h.Relay g x y p n j l w.cap z.cap m e) :
    (h.tapeD x p n w).Performs (g.tapeD y p n z) e (m.app s.start s.stop) := by
  obtain ⟨_,rfl⟩ := w
  obtain ⟨_,rfl⟩ := z
  exact s.performs

lemma bridge (a b : Spokes) (v) (u : ℝ) :
    ∃ t, a.Buys b v (-(t-0)) u := by
  obtain ⟨t,h⟩ := (a.shiftFee b v).unbdd_below' u
  exact ⟨-t, Aster.Buys.shift (by rw [sub_zero,neg_neg]; exact h)⟩

-- Same elementary check as Stars.single_le on a singleton vertex.
include h in
lemma leaf_edge : Aster.single y ≤ a := by
  refine ⟨Finset.singleton_subset_iff.mpr h.leaf.1, ?_⟩
  intro φ q
  constructor
  · simp [Aster.single, q.1 y h.leaf.1]
  · simp [Aster.Leaf,Aster.single]

variable (k : r.Covers D (.single y)) (d' : ℝ)
variable (move : (Aster.single y).CanSwitch a d' c)

include h k move in
lemma patch_sail
    (w : Dial (.finite p) t d i j)
    (hi : (a.spoke y).cost A ≤ d) (u : ℝ)
    (pay : (Aster.single y).Buys a (.finite p) (-(u-0)) (-(j-i))) :
    k.Relay h.toCovers (A.pitch d') (A.pitch c) p n u j (dial0 (.finite p) u).cap w.cap
      (patch D D (.single y) a A d' c p n)
      (WAtom.tran A (r.dock a) (r.axis y) c d' (arch a y) true
        (Pole.uniform ((a.spoke y).cost A))).op := by
  have ne : (Aster.single y : Spokes).root ≠ a.root := h.leaf.2
  have s := k.relay_move h.toCovers A p n u j (dial0 (.finite p) u).cap w.cap
    le_rfl h.leaf_edge ne move le_rfl (by rw [Aster.cost_move _ ne]; exact hi) pay
  rw [Aster.cost_move _ ne,Aster.connector_move ne] at s
  exact s

include move in
lemma glance_sail
    (wind : Sense.Wind (r.axis x) (r.axis y) E (A.obj.localRep p) c d' f) (v) :
    h.glance p n A c f ((r.sonde p n).sail wind v) =
      k.pipeL p n A d' v ≫ (patch D D (.single y) a A d' c p n).mapL := by
  have e := h.center
  subst x
  rw [glance_eq,Covers.pipeL,Covers.pipeJet_bud,Category.assoc,Category.assoc]
  let d := lead p f ⊔ (a.spoke y).cost A
  have l : lead p f ≤ d := le_sup_left
  refine congrArg (_ ≫ ·) (Current.laur_jump _ _ l (fun j => ?_))
  let w := Current.home (.finite p) d j
  obtain ⟨u,pay⟩ := bridge (.single y) a (.finite p) (-(j - -d (.finite p)))
  have s := h.patch_sail p n A c k d' move w le_sup_right u pay
  refine ⟨u,s.start,s.stop,?_⟩
  let z := dial0 (.finite p) u
  have ok := h.valid.spoke y
  refine (h.aims p n A c f w l).runAt_sail
    (p := qTarget p n A d' k z)
    wind (show arch a y ≤ E from h.le) (ok.forward (move.spoke h.leaf.2))
    (ok.pays_transpose A) (h.arch_channel p n _).edge
    ?_ (chord_start r p D (.single y))
    (k.trunk p n u) (r.anchor p n (.single y) u)
    v ?_
  · exact performs_dial p n z w s
  · exact k.says_pipeBud p n A d' v u

end Looks
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
