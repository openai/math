module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Cascade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RibbonDawn

/-!
# Lighting critical stars

Cross-readout from a long stop: recover each leaf modulo rectangle,
subtract and recover the remainder in rectangle. Verify the identity
on singleton activations (which generate together with rectangle).

From a short stop: lift already on the rectangle.

This proves the cost criterion for fully critical stars, thus
frame tameness. We also keep a strict joint lifting property:
to lift a map out of high sections, it suffices to lift it out of
each singleton activation (and rectangle), with uniform costs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Cascade

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Studio Log

variable {C : Context} (L : Lite C)

namespace Halo

variable {X : Ribbon} {s : Stop} (p : Halo C X s)

/-- Singleton to whole. -/
abbrev insert (i : Mark X) := (p.leaf i).act p.long.high
abbrev first := p.base.act p.long.high
abbrev read := s.read p.long.high
abbrev Field := B C X s.clip

lemma zero {M} (f : E C X s.b ⟶ M)
    (hi : ∀ i, p.insert i ≫ f = 0)
    (hn : IsEmpty (Mark X) → p.first ≫ f = 0) :
    f = 0 := by
  have w t : (p.to t).act p.long.high = glint C X t s.b :=
    (p.to t).restrict.res_onE (p.to t).src.valid p.valid _ _ le_rfl
  apply p.crit.glint p.valid p.long.high
  · rw [← w]
    rcases isEmpty_or_nonempty (Mark X) with e|⟨⟨i⟩⟩
    · exact hn e
    rw [← (p.single i).add.act_comp (p.leaf i),Category.assoc,hi,Limits.comp_zero]
  · intro x hx
    rw [← w]
    exact hi ⟨x,hx⟩

def portions : B C X s.clip ⟶ E C X s.b :=
  ∑ i, p.part L i ≫ p.insert i

include p in
lemma base_eligible : Eligible ((nil X).wide C) s .long :=
  ⟨p.long.bump,p.base.high p.long.high,p.base.low p.long.start⟩

def rest : B C X s.clip ⟶ E C (nil X) s.b :=
  (𝟙 _ - p.portions L ≫ p.read) ≫ p.base.take p.base_eligible

def recover : B C X s.clip ⟶ E C X s.b :=
  p.rest L ≫ p.first + p.portions L


lemma residue {M} (f : E C X s.b ⟶ M) (kill : p.first ≫ f = 0) :
    (p.read ≫ p.portions L - 𝟙 _) ≫ f = 0 := by
  apply p.zero
  · intro i
    rw [← Category.assoc,Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      portions, Preadditive.comp_sum]
    rw [Finset.sum_eq_single i]
    · obtain ⟨z,hz⟩ := (p.reads L i).diag
      erw [← Category.assoc _ (p.part L i), show p.insert i ≫ p.read = p.start.emit i from rfl,
        sub_eq_iff_eq_add.mp hz, Preadditive.add_comp,Category.id_comp, add_sub_cancel_right]
      simp only [Category.assoc]
      erw [← Category.assoc (p.start.root i),(p.single i).add.act_comp, kill, Limits.comp_zero]
    · intro j _ ne
      erw [← Category.assoc, (p.reads L j).off i (p.debt i) ne.symm, Limits.zero_comp]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · intro _
    simp [portions, kill]


lemma id : p.read ≫ p.recover L = 𝟙 _ := by
  have e := p.residue L (𝟙 _ - p.read ≫ p.base.take p.base_eligible ≫ p.first)
    (by rw [Preadditive.comp_sub,Category.comp_id,← Category.assoc,← Category.assoc]
        rw [Category.assoc p.first _ (p.base.take _), p.base.retract, Category.id_comp, sub_self])
  simp only [recover,rest,Preadditive.comp_add,Preadditive.sub_comp,Preadditive.comp_sub,
    Category.id_comp,Category.comp_id,Category.assoc] at e ⊢
  exact sub_eq_zero.mp (by rw [← e]; abel)


end Halo

variable {I : Type} {u : I → ℝ} {s : I → Set ℝ} {X : I → Ribbon}

namespace Kit
variable (x : Kit C u s X) {b : I → Stop} (mb : Stop.Small u b)
variable (h : ∀ k, Halo C (X k) (b k))

include x mb

local notation "ΣM" => (Σ k, Mark (X k))

lemma portions {Y : I → Raw C.R.A} {f : ∀ k, E C (X k) (b k).b ⟶ Y k}
    (hs : Cheap C (u ∘ Sigma.fst) (s ∘ Sigma.fst)
      (fun j : ΣM => (h j.1).insert j.2 ≫ f j.1)) :
    Cheap C u s (fun k => (h k).portions L ≫ f k) := by
  simp only [Halo.portions,Preadditive.sum_comp,Category.assoc]
  exact Cheap.sum (mark_card x.toCtrl).moderate
    (((x.reindex Sigma.fst).parts (mb.comp _) (fun j : ΣM => h j.1) L Sigma.snd).comp hs)

lemma show_leaf {c : I → Clip} (mc : Clip.Small u c) (hc : ∀ k, (c k).Fits (b k).b) :
    Cheap C u s (fun k => (h k).portions L ≫ (c k).read (h k).long.high (hc k)) :=
  x.portions L mb h
    ((x.reindex Sigma.fst).emits (sparse_one _) _ (mb.b.comp _) (mc.comp _) _ _)

lemma rest : Cheap C u s (fun k => (h k).rest L) :=
  ((x.idB mb.clip).sub (x.show_leaf L mb h mb.clip (fun _ => le_rfl))).comp
    (x.takes sparse_nil _ mb _)


lemma signal {c} (mc : Clip.Small u c) (hc : ∀ k, (c k).Fits (b k).b) :
    Cheap C u s (fun k => (h k).recover L ≫ (c k).read (h k).long.high (hc k)) := by
  simp only [Halo.recover,Preadditive.add_comp,Category.assoc]
  exact ((x.rest L mb h).comp (x.emits sparse_nil _ mb.b mc _ _)).add (x.show_leaf L mb h mc hc)

lemma quick {c} (mc : Clip.Small u c) (t : ∀ k, Ticket ((X k).wide C) (b k) .short (c k))
    (g : ∀ k, Gem C (X k)) :
    ∃ r, Cheap C u s r ∧ ∀ k, Studio.Cross (t k) (r k) := by
  have a k := (g k).base
  obtain ⟨w,hw,e⟩ := ((x.smaller a).ready sparse_nil).undo (d:=.short) mb (fun k =>
    ⟨(t k).bump, (a k).high (t k).high, (a k).high (t k).start⟩)
  refine ⟨_, ((cheapEq (x.idB mb.clip) (fun k => ((a k).clip _).symm)).comp hw).comp
    (x.emits sparse_nil a mb.b mc (fun k => (t k).high) (fun k => (t k).fits)),
    fun k => ⟨_, ?_, Category.assoc _ ((a k).act (t k).high) _⟩⟩
  show _ ≫ _ = 𝟙 _
  rw [Category.assoc,(a k).emit,Category.assoc,← Category.assoc (w k),
    show w k ≫ _ = 𝟙 _ from e k, Category.id_comp, eqToHom_trans,eqToHom_refl]

end Kit

include L in
theorem running (x : Ctrl C u X) (g : ∀ k, Gem C (X k)) : Running C u X where
  band mc := x.good_B mc.small.v mc.small.k mc.small.l
  cross := by
    intro b c d mb mc t
    cases d
    · exact (Kit.ofCtrl x).quick mb.small mc.small t g
    · have h k : Halo C _ _ := ⟨g k,(t k).toEligible⟩
      exact ⟨_, (Kit.ofCtrl x).signal L mb.small h mc.small (fun k => (t k).fits),
        fun k => ⟨_,(h k).id L,rfl⟩⟩

namespace Kit
variable (x : Kit C u s X) (g : ∀ k, Gem C (X k))

include x g L

theorem lit : Ready C u s X :=
  ⟨x.toCtrl,x.axes,Studio.frame_tame x.toCtrl (fun _ _ z => running L z (fun _ => g _))⟩


end Kit

/-- Costed lifting. -/
def Via (u : I → ℝ) (s : I → Set ℝ) {C : Context}
    {A B T : I → Raw C.R.A}
    (π : ∀ k, T k ⟶ B k) (f : ∀ k, A k ⟶ B k) : Prop :=
  ∃ g, Cheap C u s g ∧ ∀ k, g k ≫ π k = f k

namespace Via

variable {A A' B T : I → Raw C.R.A}
variable {π : ∀ k, T k ⟶ B k} {f f' : ∀ k, A k ⟶ B k}

lemma add (h : Via u s π f) (h' : Via u s π f') :
    Via u s π (fun k => f k + f' k) := by
  obtain ⟨g,hg,e⟩ := h
  obtain ⟨t,ht,d⟩ := h'
  exact ⟨_,hg.add ht,fun k => by rw [Preadditive.add_comp,e,d]⟩

lemma pre (h : Via u s π f) {e : ∀ k, A' k ⟶ A k} (he : Cheap C u s e) :
    Via u s π (fun k => e k ≫ f k) := by
  obtain ⟨g,hg,d⟩ := h
  exact ⟨_,he.comp hg,fun k => by rw [Category.assoc,d]⟩

lemma sum {J : I → Type} [∀ k, Fintype (J k)] {e : ∀ k, J k → _}
    (c : Moderate u (fun k => Fintype.card (J k)))
    (h : Via (u ∘ Sigma.fst) (s ∘ Sigma.fst) (fun k : Sigma J => π k.1)
      (fun k => e k.1 k.2)) :
    Via u s π (fun k => ∑ i, (e k i : A k ⟶ B k)) := by
  obtain ⟨g,hg,d⟩ := h
  refine ⟨_,Cheap.sum (f:=fun k i => g ⟨k,i⟩) c hg,fun k => ?_⟩
  rw [Preadditive.sum_comp]
  exact Finset.sum_congr rfl (fun i _ => d ⟨k,i⟩)

lemma congr (h : Via u s π f) (e : ∀ k, f k = f' k) :
    Via u s π f' :=
  funext e ▸ h

end Via

include L in
private lemma split (x : Kit C u s X) {b : I → Stop} (m : Stop.Small u b)
    (h : ∀ k, Halo C (X k) (b k))
    {B T : I → Raw C.R.A} {π : ∀ k, T k ⟶ B k}
    {f : ∀ k, E C (X k) (b k).b ⟶ B k}
    (hf : Via u s π (fun k => (h k).first ≫ f k))
    (hi : Via (u ∘ Sigma.fst) (s ∘ Sigma.fst) (fun j : (Σ k, Mark (X k)) => π j.1)
      (fun j => (h j.1).insert j.2 ≫ f j.1)) :
    Via u s π f := by
  have ready : Cheap C (u ∘ Sigma.fst) (s ∘ Sigma.fst) (fun j : (Σ k, Mark (X k)) =>
      (h j.1).part L j.2) :=
    Kit.parts (I:=Σ k, Mark (X k)) (X:=fun j => X j.1) (b:=fun j => b j.1)
      (x.reindex Sigma.fst) (m.comp Sigma.fst) (fun j => h j.1) L Sigma.snd
  have z := hi.pre ready
  have w : Via u s π (fun k => (h k).recover L ≫ f k) := by
    simp only [Halo.recover,Halo.portions,Preadditive.add_comp,
      Preadditive.sum_comp,Category.assoc]
    exact (hf.pre (x.rest L m h)).add
      (.sum (mark_card x.toCtrl).moderate
        z)
  have r : Cheap C u s (fun k => (h k).read) :=
    (x.lit L (fun k => (h k).toGem)).read m.b m.clip (fun k => (h k).long.high) (fun _ => le_rfl)
  exact (w.pre r).congr fun k => by rw [← Category.assoc,(h k).id L,Category.id_comp]

include L in
/-- It suffices to produce lifts on (at most) one-leaf inputs. -/
theorem Kit.suffices_single (x : Kit C u s X)
    (g : ∀ k, Gem C (X k)) {a : I → Height} (ma : Safe u a)
    (ha : ∀ k, High C (X k) (a k)) {B T : I → Raw C.R.A} {π : ∀ k, T k ⟶ B k}
    {f : ∀ k, E C (X k) (a k) ⟶ B k}
    (hf : Via u s π (fun k => (g k).base.act (ha k) ≫ f k))
    (hi : Via (u ∘ Sigma.fst) (s ∘ Sigma.fst) (fun j : (Σ k, Mark (X k)) => π j.1)
      (fun j => ((g j.1).leaf j.2).act (ha j.1) ≫ f j.1)) :
    Via u s π f := by
  have h k : Halo C (X k) (desk ((X k).wide C) (a k)) :=
    ⟨g k,aisle_eligible _ (ha k)⟩
  have m := desk_small (Y:=run C X) x.toCtrl.floor.moderate ma
  exact split L x m h hf hi

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Cascade
