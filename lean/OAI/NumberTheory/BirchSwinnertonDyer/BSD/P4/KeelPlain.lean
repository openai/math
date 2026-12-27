module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Keel.Voyage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Focus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.PrismPressure

/-!
# Untwisted raw operations

Read the four Atlantic operations at finite precision (for smooth
arrows just their usual replay). The Reading calculus immediately
gives the laws.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Pond
open _root_.CategoryTheory CategoryTheory P3.Stars Slice

variable {ι M : Type} [DecidableEq ι] {p : Aster ι Unit → Prop} {W : M → Window}
  {C D I : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {X : I → Pond p W C} {Y : Pond p W D}

/-- Law transfer along a jointly detecting family of arrow relations. -/
structure Transfer (X : I → Pond p W C) (Y : Pond p W D) where
  rel (i : I) {a b} : ((X i).obj a ⟶ (X i).obj b) → (Y.obj a ⟶ Y.obj b) → Prop
  detect {a b} {x y : Y.obj a ⟶ Y.obj b} :
    (∀ i, ∃ f, rel i f x ∧ rel i f y) → x = y
  id {i a} : rel i (𝟙 _) (𝟙 (Y.obj a))
  zero {i a b} : rel i 0 (0 : Y.obj a ⟶ Y.obj b)
  comp {i a b c f g} {x : Y.obj a ⟶ Y.obj b} {y : Y.obj b ⟶ Y.obj c} :
    rel i f x → rel i g y → rel i (f ≫ g) (x ≫ y)
  sub {i a b f g} {x y : Y.obj a ⟶ Y.obj b} :
    rel i f x → rel i g y → rel i (f - g) (x - y)
  arr {i a b} (h : a ≤ b) : rel i ((X i).arr h) (Y.arr h)
  cut {i} {a : Test p} {s} : IsSector a.face s → rel i ((X i).cut a s) (Y.cut a s)
  inv {i} {a b : Test p} {s} (h : a.Clip b s) : rel i ((X i).inv h) (Y.inv h)
  rm {i} (m) {a b : Test p} {j r} (h : a.Cover b j r (W m)) :
    rel i ((X i).remove m h) (Y.remove m h)

namespace Transfer
variable (T : Transfer X Y)

private lemma via {i : I} {a b f g} {x y : Y.obj a ⟶ Y.obj b}
    (u : T.rel i f x) (v : T.rel i g y) (e : f = g) :
    ∃ h, T.rel i h x ∧ T.rel i h y := ⟨_,u,e.symm ▸ v⟩

include T
lemma laws (l : ∀ i, (X i).Laws) : Y.Laws where
  arr_refl a := T.detect fun i => T.via (T.arr _) T.id ((l i).arr_refl a)
  arr_trans h k := T.detect fun i =>
    T.via (T.arr _) (T.comp (T.arr _) (T.arr _)) ((l i).arr_trans h k)
  cut_empty a := T.detect fun i => T.via (T.cut .empty) T.zero ((l i).cut_empty a)
  cut_univ a := T.detect fun i => T.via (T.cut .univ) T.id ((l i).cut_univ a)
  cut_inter h k := T.detect fun i =>
    T.via (T.cut (h.inter k)) (T.comp (T.cut h) (T.cut k)) ((l i).cut_inter h k)
  cut_compl h := T.detect fun i => T.via (T.cut h.compl) (T.sub T.id (T.cut h)) ((l i).cut_compl h)
  support h k := T.detect fun i => T.via (T.cut h) T.zero ((l i).support h k)
  arr_cut h _ k := T.detect fun i => T.via
    (T.comp (T.arr _) (T.cut (k.mono h.1))) (T.comp (T.cut k) (T.arr _)) ((l i).arr_cut h k)
  arr_inv h := T.detect fun i =>
    T.via (T.comp (T.arr _) (T.inv _)) (T.cut h.sector) ((l i).arr_inv h)
  inv_arr h := T.detect fun i =>
    T.via (T.comp (T.inv _) (T.arr _)) (T.cut h.sector') ((l i).inv_arr h)
  section_remove m _ _ _ _ h := T.detect fun i =>
    T.via (T.comp (T.arr _) (T.rm _ _)) T.id ((l i).section_remove m h)
  remove_arr m _ _ _ _ _ _ h k f g := T.detect fun i => T.via
    (T.comp (T.rm _ _) (T.arr _)) (T.comp (T.arr _) (T.rm _ _)) ((l i).remove_arr m h k f g)
  remove_cut m _ _ _ _ h _ k := T.detect fun i => T.via
    (T.comp (T.rm _ _) (T.cut k)) (T.comp (T.cut (k.mono h.le.1)) (T.rm _ _)) ((l i).remove_cut m h k)
  remove_comm m n _ _ _ _ _ _ _ _ h k f g := T.detect fun i => T.via
    (T.comp (T.rm _ _) (T.rm _ _)) (T.comp (T.rm _ _) (T.rm _ _)) ((l i).remove_comm m n h k f g)

end Transfer
end BSD.P4.Pond

namespace BSD.P4.Keel.Voyage
open _root_.CategoryTheory CategoryTheory Limits Common P3 Raw Stars

variable {C : Context} {p : Voyage C} {n : Node}
  {a b : p.Deck} {j d : ℝ}

abbrev blade (p : Voyage C) (M : FAb) {a b : p.Deck} {j d : ℝ}
    (_ : a.Cover b j d p.P.F) :=
  p.D.cast (p.star b) (p.star a) (p.branch j d) M

namespace Room
variable (r : p.Room n) (M : FAb)

include r

lemma lands_cut (a : p.Deck) (s) :
    (p.gem a).Lands (p.gem a) (p.ether.cut a s) n :=
  fun _ g => ((p.valid a).prism_strict (r.shortAt a g) s).refl _

lemma lands_inv {s} (h : a.Clip b s) :
    (p.gem b).Lands (p.gem a) (p.ether.inv h) n :=
  fun _ g => ((p.valid a).unclip_strict (p.valid b) (p.clip h) (r.shortAt a g)).refl _

lemma readyBlade (h : a.Cover b j d p.P.F) : n.panel.Ready (p.blade M h) := by
  intro v _ w
  have ne : v ≠ p.toll := fun e => r.free _ (e ▸ w)
  exact Sheet.replay_allowB M ((p.pluck_at h ne).refl _)

/-- Raw recurrence pond before local coefficient twists. -/
@[instance_reducible]
def plain : Pond p.tests p.W (Curr C) where
  obj a := (p.D.V (r.cell a)).obj M
  arr {a b} h := (move (a := r.cell a) (b := r.cell b)
    (le_refl p.D) le_rfl (p.mono h)).app M
  cut a s := (p.gem a).release (p.gem a) M (p.ether.cut a s) (n := n) (r.lands_cut a s)
  inv {a b} _ h := (p.gem b).release (p.gem a) M (p.ether.inv h) (n := n) (r.lands_inv h)
  remove _ _ _ _ _ h := n.panel.map _ (r.readyBlade M h)

lemma read_cut (a : p.Deck) (s) :
    (p.gem a).Reading (p.gem a) M (p.ether.cut a s) (n := n) ((r.plain M).cut a s) :=
  (p.gem a).read_release (p.gem a) M (p.ether.cut a s) (r.lands_cut a s)

def transfer : Pond.Transfer (fun _ : Unit => p.ether) (r.plain M) where
  rel _ {a b} f x := (p.gem a).Reading (p.gem b) M f (n := n) x
  detect k := by
    obtain ⟨_,u,v⟩ := k ()
    exact u.eq v rfl
  id := Pearl.read_id _ M
  zero := Pearl.read_zero _ _ M
  comp u v := u.comp v
  sub u v := u.sub v
  cut _ := r.read_cut M _ _
  inv {_ a b} _ h := (p.gem b).read_release (p.gem a) M (p.ether.inv h) (r.lands_inv h)
  rm _ a b _ _ h := (p.gem b).read_smooth (p.gem a) M (p.pluck h) (p.pluck_lifts h) (r.readyBlade M h)
  arr {_ a b} h := by
    simp only [plain,move_app]
    rw [Panel.congr_map (Sheet.replay_srcShift ..).symm]
    exact (p.gem a).read_smooth (p.gem b) M (p.slide h) (p.slide_lifts h) _

lemma plain_laws : (r.plain M).Laws :=
  (r.transfer M).laws (fun _ => p.ether_laws)

lemma read_inv {s} (h : a.Clip b s) :
    (p.gem b).Reading (p.gem a) M (p.ether.inv h) (n := n) ((r.plain M).inv h) :=
  (r.transfer M).inv (i := ()) h

lemma read_rm (h : a.Cover b j d p.P.F) :
    (p.gem b).Reading (p.gem a) M (p.ether.remove () h) (n := n)
      ((r.plain M).remove () h) :=
  (r.transfer M).rm (i := ()) () h

/-! ## Threading branch removal -/

variable {M} {N : FAb} {n' : Node} (t : p.Room n')

@[reassoc]
lemma rm_jump (M : FAb) (e : n ≤ n') (h : a.Cover b j d p.P.F) :
    (r.plain M).remove () h ≫ (p.gem a).j M e =
      (p.gem b).j M e ≫ (t.plain M).remove () h :=
  (r.read_rm M h).jump e (t.read_rm M h)

abbrev act (a : p.Deck) (f : Paint → (M ⟶ N)) :
    (r.plain M).obj a ⟶ (r.plain N).obj a :=
  p.D.act (r.cell a) f

variable {f : Paint → (M ⟶ N)}

@[reassoc] lemma act_jump (e : n ≤ n') (hf : n.Label a.face f) :
    r.act a f ≫ (p.gem a).j N e = (p.gem a).j M e ≫ t.act a f := by
  have k := Sheet.act_move (a := r.cell a) (b := (r.cell a).up e)
    (le_refl p.D) e le_rfl hf
  rw [move_up] at k
  exact k

@[reassoc] lemma rm_act (h : a.Cover b j d p.P.F) (hf : n.Label a.face f) :
    (r.plain M).remove () h ≫ r.act a f =
      r.act b f ≫ (r.plain N).remove () h := by
  obtain ⟨v,e⟩ := exists_laur n
  let u := p.laur v
  rw [← cancel_mono ((p.gem a).j N e),Category.assoc,r.act_jump u e hf,
    r.rm_jump_assoc u,Category.assoc,r.rm_jump u,
    r.act_jump_assoc u e (hf.mono le_rfl h.le.1)]
  exact congrArg ((p.gem b).j M e ≫ ·)
    (Sheet.castL_act (u.cell b) (u.cell a) (p.applies h).fits (hf.mono e le_rfl))

end Room
end BSD.P4.Keel.Voyage

/-! ## Thin walls -/

namespace BSD.P4.Keel
open _root_.CategoryTheory CategoryTheory Limits Common P3 Raw Stars Sound Topology Time

variable {C : Context}

namespace Pearl

variable (X Y : Pearl C) (M : FAb) {I : Type} {l : Filter I} [l.NeBot]

private lemma mute {n : Node} {f : I → (X.atl ⟶ Y.atl)}
    {x : I → (X.sec M n ⟶ Y.sec M n)}
    (hx : ∀ i, X.Reading Y M (f i) (x i)) (fade : Atlantic.Fades l f)
    {Z : Curr C} (a : Z ⟶ X.sec M n) (b : Z ⟶ Y.sec M n)
    (step : ∀ᶠ i in l, a ≫ x i = b) : b = 0 := by
  obtain ⟨v,e⟩ := exists_laur n
  rw [← cancel_mono (Y.j M e), ← cancel_mono (Y.spark M v).inv, zero_comp, zero_comp]
  let g := testGauge (view C M) (rank_ok C M)
  refine g.mute (test_covers ..) (fade.place v)
    (a ≫ X.j M e ≫ (X.spark M v).inv) _ ?_
  filter_upwards [step] with i k
  erw [← (X.lightshow Y M v (f i)).unique (g.plays _ _), Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, ← k, Category.assoc a (x i), hx i v e,
    Category.assoc a, Category.assoc (X.j M e)]

end Pearl

namespace Voyage.Room

variable {p : Voyage C} {n : Node} (r : p.Room n)

lemma plain_free (M : FAb) (a : p.Deck) : ((r.plain_laws M).toLaws.proj a).Free := by
  intro Z i hi j hj ne z f h
  refine (p.gem a).mute (p.gem a) M (n := n)
    (fun ε => r.read_cut M a (slab i j z ε)) ((p.valid a).prism_fades hi hj ne z) f f ?_
  filter_upwards [self_mem_nhdsWithin] with ε pos
  exact h ε pos

variable {a : p.Deck} {M N : FAb} {s : Set (ℝ → ℝ)}

@[reassoc] lemma cut_act {f : Paint → (M ⟶ N)} (hf : n.Label a.face f)
    (hs : IsSector a.face s) :
    (r.plain M).cut a s ≫ r.act a f = r.act a f ≫ (r.plain N).cut a s :=
  (r.plain_laws M).toLaws.cut_natural (r.plain_laws N).toLaws (r.plain_free N a)
    (r.act a f)
    (fun b h => ⟨r.act b f, Sheet.act_move (a := r.cell a) (b := r.cell b)
      (le_refl p.D) le_rfl (p.mono h.le) hf⟩) hs

end Voyage.Room
end BSD.P4.Keel

end OAI.NumberTheory.BirchSwinnertonDyer
