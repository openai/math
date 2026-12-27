module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Transmission
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Passes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.SectionMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Uniform

/-!
# Authoring wide maps

Build a move of actual systems by maps at all poles (with fee).
Actually high poles suffice via SectionMap; the formulas descend
to low as well. Use this for root renormalization.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Raw.Cabin
open P2 P4 Wide

variable {C : Context} {b : Cabin C} {D E : Sheet C} {a a' : Spokes}

namespace Covers
variable (h : b.Covers D a) (h' : b.Covers E a')

lemma ext_send (M : FAb) {Y : Wide (Place ℚ) (Curr C)} (f g : D.wide a M ⟶ Y)
    (eq : ∀ p, h.send M p ≫ f.mapTotal = h.send M p ≫ g.mapTotal) :
    f = g := by
  apply Hom.ext_onE
  intro p q hp hq hf hg
  rw [← cancel_mono (Y.intoTotal hq),Hom.onE_intoTotal,Hom.onE_intoTotal,
    ← cancel_epi (h.imageE M hp).hom,imageE_total_assoc,imageE_total_assoc,eq]

/-- Recipe at all poles. -/
lemma author (M N : FAb) (t : Fee (Place ℚ))
    (u : ∀ {p q}, t.pay p ≤ q → (b.val M (b.upper D a p) ⟶ b.val N (b.upper E a' q)))
    (w : ∀ {p q r s} (i : p ≤ r) (j : q ≤ s) (k : t.pay p ≤ q) (l : t.pay r ≤ s),
      b.res M (b.upper_mono _ _ i) ≫ u l =
        u k ≫ b.res N (b.upper_mono _ _ j)) :
    ∃ f : D.wide a M ⟶ E.wide a' N, f.Fits t ∧ ∀ {p q} (l : t.pay p ≤ q),
      h.send M p ≫ f.mapTotal = u l ≫ h'.send N q := by
  let m : SectionMap (D.wide a M) (E.wide a' N) t :=
    { app := fun hp hq l => (h.imageE M hp).inv ≫ u l ≫ (h'.imageE N hq).hom
      natural := by
        intro p q r s hp hq i j k l
        rw [← cancel_epi (h.imageE M hp).hom, imageE_inc_assoc,Iso.hom_inv_id_assoc,
          Category.assoc,Iso.hom_inv_id_assoc,Category.assoc,imageE_inc,← Category.assoc,w i j k l,
          Category.assoc] }
  refine ⟨m.hom,m.fits,?_⟩
  intro p q k
  obtain ⟨r,hr,i⟩ := (D.wide a M).exists_high_ge p
  obtain ⟨s,hs,e⟩ := (E.wide a' N).exists_high_ge (q ⊔ t.pay r)
  obtain ⟨j,l⟩ := sup_le_iff.mp e
  have he :
      m.hom.onE hr hs (m.fits.allows l) =
        (h.imageE M hr).inv ≫ u l ≫ (h'.imageE N hs).hom := m.onE hr hs l
  rw [h.send_eq_assoc M hr i, ← Hom.onE_intoTotal _ hr hs (m.fits.allows l), he,
      Category.assoc,Iso.hom_inv_id_assoc,Category.assoc,imageE_total,
      ← Category.assoc,w i j k l,Category.assoc,res_sendImpl _ _ j]

lemma author_free (M N : FAb)
    (u : ∀ p, b.val M (b.upper D a p) ⟶ b.val N (b.upper E a' p))
    (w : ∀ {p q} (i : p ≤ q), b.res M (b.upper_mono _ _ i) ≫ u q =
        u p ≫ b.res N (b.upper_mono _ _ i)) :
    ∃ f : D.wide a M ⟶ E.wide a' N, f.Fits 1 ∧
      ∀ p, h.send M p ≫ f.mapTotal = u p ≫ h'.send N p := by
  obtain ⟨f,hf,e⟩ := h.author h' M N 1
    (fun {p _} l => u p ≫ b.res N (b.upper_mono _ _ (by simpa using l))) (by
      intro p q r s i j k l
      rw [← Category.assoc,w i,Category.assoc,Category.assoc,
        Folio.Sends.res_comp,Folio.Sends.res_comp])
  exact ⟨f,hf,fun p => by rw [e (q := p) (by simp),Category.assoc,res_sendImpl _ _ le_rfl]⟩

lemma author_le (M : FAb) (t : Fee (Place ℚ))
    (le : ∀ {p q}, t.pay p ≤ q → b.upper D a p ≤ b.upper E a' q) :
    ∃ f : D.wide a M ⟶ E.wide a' M, f.Fits t ∧ ∀ {p q} (l : t.pay p ≤ q),
      h.send M p ≫ f.mapTotal = b.res M (le l) ≫ h'.send M q :=
  h.author h' M M t _ (fun _ _ _ _ => by rw [Folio.Sends.res_comp,Folio.Sends.res_comp])

end Covers
end BSD.P3.Raw.Cabin

namespace BSD.P3.Raw.RootLift
open Cabin P2 P4 Wide

variable {C : Context} {b : Cabin C} {D E : Sheet C} {a : Spokes} {g : Ceiling}
  (k : RootLift D E a g)

include k

lemma upper (hr : a.root ∈ b.range) (q) :
    b.upper E a q = b.upper D a (q+g) := by
  rw [Cabin.upper,Cabin.upper,Cabin.top,Cabin.top,
      b.rect_add D hr k.root (fun i n => (k.off i n).symm),← rise_apply,map_add]
  congr 1
  abel

omit k in
private lemma pay_shift (p g : Ceiling) : (Fee.shift g).pay p = p + g := by
  ext; simp

lemma renormalize (ha : Valid C a) (M) :
    (D.shift E a a M).Fits (Fee.shift (-g)) ∧
      ∃ f : E.wide a M ⟶ D.wide a M, f.Fits (Fee.shift g) ∧
        D.shift E a a M ≫ f = 𝟙 _ ∧ f ≫ D.shift E a a M = 𝟙 _ := by
  obtain ⟨b,h,j⟩ := ((eventually_covers D ha).and (eventually_covers E ha)).exists
  have l : ∀ {p q}, (Fee.shift (-g)).pay p ≤ q → b.upper D a p ≤ b.upper E a q := by
    intro p q
    rw [pay_shift,k.upper h.root,upper_le,← sub_eq_add_neg,sub_le_iff_le_add]
    exact id
  have r : ∀ {p q}, (Fee.shift g).pay q ≤ p → b.upper E a q ≤ b.upper D a p := by
    intro p q
    rw [pay_shift,k.upper h.root,upper_le]
    exact id
  obtain ⟨f,hf,ef⟩ := h.author_le j M _ l
  obtain ⟨z,hz,ez⟩ := j.author_le h M _ r
  have e : D.shift E a a M = f := by
    apply h.ext_send
    intro p
    rw [ef le_rfl,h.send_shiftImpl j M k.le le_rfl (l le_rfl).1]
  rw [e]
  refine ⟨hf,z,hz, h.ext_send _ _ _ (fun p => ?_), j.ext_send _ _ _ (fun q => ?_)⟩
  · rw [Hom.mapTotal_comp,Hom.mapTotal_id,Category.comp_id,← Category.assoc,ef le_rfl,
        Category.assoc,ez (q := p) (by simp),Folio.Sends.res_comp_assoc,
        Folio.Sends.res_self,Category.id_comp]
  · rw [Hom.mapTotal_comp,Hom.mapTotal_id,Category.comp_id,← Category.assoc,ez le_rfl,
        Category.assoc,ef (q := q) (by simp),Folio.Sends.res_comp_assoc,
        Folio.Sends.res_self,Category.id_comp]

lemma rise_iso (ha : Valid C a) (M) : IsIso (D.shift E a a M) :=
  let ⟨f,_,u,v⟩ := (k.renormalize ha M).2; ⟨f,u,v⟩

lemma rise_inv_fits (ha : Valid C a) (M) [IsIso (D.shift E a a M)] :
    (inv (D.shift E a a M)).Fits (Fee.shift g) := by
  obtain ⟨f,hf,u,_⟩ := (k.renormalize ha M).2
  rwa [IsIso.inv_eq_of_hom_inv_id u]

end BSD.P3.Raw.RootLift

/-! Sheet increase induction. -/

namespace BSD.P3.Raw.Sheet
open P2 P4

variable {C : Context} {D E F : Sheet C} {i : ℝ} {p q : Pole}

/-- Change a single pole. -/
structure Press (i : ℝ) (p : Pole) (D E : Sheet C) : Prop where
  live : i ∈ C.model.axes
  pos : 0 ≤ p
  eqn : E i = D i + p
  off : ∀ j, j ≠ i → E j = D j

namespace Press

lemma le (h : Press i p D E) : D ≤ E := by
  intro j
  obtain rfl|ne := eq_or_ne j i
  · rw [h.eqn]; exact le_add_of_nonneg_right h.pos
  · exact (h.off j ne).symm.le

lemma exists_dest (D : Sheet C) (hi : i ∈ C.model.axes) (hp : 0 ≤ p) :
    ∃ E, Press i p D E := by
  have w := (D.pos i).trans_le
    (Pole.strictMono_width.monotone (le_add_of_nonneg_right hp))
  exact ⟨D.update hi w, hi,hp,by simp, fun _ ne => by simp [ne]⟩

lemma zero_eq (h : Press i 0 D E) : E = D :=
  Sheet.ext (fun j => if e : j = i then e ▸ by rw [h.eqn,add_zero] else h.off j e)

lemma cmp (h : Press i p D E) (k : Press i q D F) (w : p ≤ q) :
    Press i (q-p) E F :=
  ⟨h.live,sub_nonneg.mpr w,by rw [k.eqn,h.eqn]; abel,
    fun j ne => by rw [k.off j ne,h.off j ne]⟩

end Press

lemma increase_induction (P : ∀ D E : Sheet C, D ≤ E → Prop)
    (same : ∀ D, P D D le_rfl)
    (trans : ∀ {D E F} {h k}, P D E h → P E F k → P D F (le_trans h k))
    (l : D ≤ E)
    (single : ∀ i, D i ≠ E i → ∀ {G H} (h : Press i (E i - D i) G H), P G H h.le) :
    P D E l := by
  let s := {i | D i ≠ E i}
  have sub : s ⊆ D.box.live ∪ E.box.live := by
    intro i ne
    by_cases e : D i = C.R.ref
    · exact Or.inr fun he => ne (e.trans he.symm)
    · exact Or.inl e
  have hs := (D.box.finite_live.union E.box.finite_live).subset sub
  have live : s ⊆ C.model.axes := sub.trans (Set.union_subset D.live E.live)
  suffices ∀ (t : Finset ℝ), ↑t ⊆ s →
      ∃ G : Sheet C, (∀ i, G i = if i ∈ t then E i else D i) ∧
        ∃ h, P D G h by
    obtain ⟨G,g,h,hg⟩ := this hs.toFinset (by simp)
    have e : G = E := Sheet.ext fun i => by
      rw [g]
      simp [s]
    subst G; exact hg
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ => ⟨D,fun i => by simp, le_rfl, same D⟩
  | @insert i t n ih =>
    intro sub
    obtain ⟨G,g,h,hg⟩ := ih (fun _ m => sub (Finset.mem_insert_of_mem m))
    have hi := sub (Finset.mem_insert_self i t)
    obtain ⟨H,k⟩ := Press.exists_dest G (live hi) (sub_nonneg.mpr (l i))
    refine ⟨H,fun j => ?_,le_trans h k.le,trans hg (single i hi k)⟩
    obtain rfl|ne := eq_or_ne j i
    · simp [k.eqn,g,n]
    · simp [k.off j ne,g,ne]

/-! Active-axis pin increase. -/

variable {a : Spokes} (ha : Valid C a) (M : FAb)

private lemma replay_iso (f : D.source a ⟶ E.source a) [IsIso f] : IsIso (replay M f) :=
  ⟨replay M (inv f), by rw [replay_replay,IsIso.hom_inv_id,replay_id],
    by rw [replay_replay,IsIso.inv_hom_id,replay_id]⟩

lemma Press.reset (leaf : a.Leaf i) (v) (t : ℝ)
    (h : Press i (t • Pole.atBase v) D E) :
    (D.ribbon a).Reset (E.ribbon a) v := by
  have li : i ∈ (D.ribbon a).leaves := Finset.mem_erase.mpr ⟨leaf.2,leaf.1⟩
  refine ⟨rfl,rfl,fun j hj => (h.off _ (ne_of_mem_of_not_mem li hj).symm).symm,?_⟩
  intro j
  change E j = D j + ((E j).width - (D j).width) • Pole.atBase v
  obtain rfl|ne := eq_or_ne j i
  · simp [h.eqn]
  · simp [h.off j ne]

include ha

lemma chain_same (l : D ≤ E) (m : E ≤ F) :
    D.shift E a a M ≫ E.shift F a a M = D.shift F a a M :=
  Pass.shift_shift ⟨l,le_rfl,ha,ha⟩ ⟨m,le_rfl,ha,ha⟩ M

private lemma iso_trans (l : D ≤ E) (m : E ≤ F)
    (h : IsIso (D.shift E a a M)) (k : IsIso (E.shift F a a M)) :
    IsIso (D.shift F a a M) := by
  rw [← chain_same ha M l m]; infer_instance

private lemma iso_leaf (leaf : a.Leaf i) (v) (t : ℝ)
    (h : Press i (t • Pole.atBase v) D E) :
    IsIso (D.shift E a a M) := by
  have : IsIso (D.srcShift E a a) := (h.reset leaf v t).isIso (D.valid ha) (E.valid ha)
  rw [← replay_srcShift]
  exact replay_iso M _

lemma Press.iso_uniform (hi : i ∈ a.face) (g : Cabin.Ceiling)
    (h : Press i (Pole.uniform g) D E) :
    IsIso (D.shift E a a M) := by
  classical
  have hp : 0 ≤ g := Pole.uniform_le.mp (by rw [Pole.uniform_zero]; exact h.pos)
  obtain rfl|ne := eq_or_ne i a.root
  · exact RootLift.rise_iso (g := g) ⟨hp,h.eqn,fun j n => (h.off j n).symm⟩ ha M
  have pos (v) := smul_nonneg (hp v) (Pole.atBase_nonneg v)
  suffices ∀ (s : Finset _) {D E : Sheet C}, Press i (∑ v ∈ s, g v • Pole.atBase v) D E →
      IsIso (D.shift E a a M) from this g.support h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    intro G H k
    rw [k.zero_eq,shift_refl _ ha]
    infer_instance
  | @insert v s n ih =>
    rw [Finset.sum_insert n]
    intro G H k
    obtain ⟨K,z⟩ := Press.exists_dest G h.live (pos v)
    have y : Press i (∑ w ∈ s, g w • Pole.atBase w) K H := by
      have le := Finset.sum_nonneg (s := s) (fun v _ => pos v)
      simpa using z.cmp k (le_add_of_nonneg_right le)
    exact iso_trans ha M z.le y.le (iso_leaf ha M ⟨hi,ne⟩ _ _ z) (ih y)

lemma Press.pin_more (hi : i ∈ a.face) (h : Press i p D E) (hp : p.IsPin) :
    ∃ F q, Press i q E F ∧ q.IsPin ∧ IsIso (D.shift F a a M) := by
  have b := Pole.le_uniform_baseMax hp
  obtain ⟨F,z⟩ := Press.exists_dest D h.live (h.pos.trans b)
  exact ⟨F, _, h.cmp z b,(Pole.isPin_uniform _).sub hp,
    z.iso_uniform ha M hi _⟩

lemma Press.active_mono (hi : i ∈ a.face) (h : Press i p D E) (hp : p.IsPin) :
    Mono (D.shift E a a M) := by
  obtain ⟨F,_,k,_,iso⟩ := h.pin_more ha M hi hp
  exact mono_of_mono_fac (chain_same ha M h.le k.le)

lemma Press.active (hi : i ∈ a.face) (h : Press i p D E) (hp : p.IsPin) :
    IsIso (D.shift E a a M) := by
  obtain ⟨F,_,k,hq,iso⟩ := h.pin_more ha M hi hp
  have := k.active_mono ha M hi hq
  have e := chain_same ha M h.le k.le
  refine ⟨E.shift F a a M ≫ inv (D.shift F a a M), ?_, ?_⟩
  · rw [← Category.assoc,e,IsIso.hom_inv_id]
  · rw [← cancel_mono (E.shift F a a M),Category.id_comp,Category.assoc,
      e,Category.assoc,IsIso.inv_hom_id,Category.comp_id]

end BSD.P3.Raw.Sheet

namespace BSD.P3.Raw

lemma Inflate.iso {C : P4.Context} {D E : Sheet C} {a : Spokes}
    (h : Inflate D E a) (ha : Valid C a) (M) :
    IsIso (D.shift E a a M) := by
  apply Sheet.increase_induction (fun D E _ => IsIso (D.shift E a a M)) _ _ h.le
  · intro i ne _ _ p
    exact p.active ha M (by_contra fun n => ne (h.off i n)) (h.pin i)
  · intro D
    rw [Sheet.shift_refl _ ha]
    infer_instance
  · intro _ _ _ x y
    exact Sheet.iso_trans ha M x y

end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
