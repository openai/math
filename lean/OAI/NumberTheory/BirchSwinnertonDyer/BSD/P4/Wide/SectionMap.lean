module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Category

/-!
## Constructing morphisms on high sections only

Maps of high sections satisfying simple naturality laws for increases
induce maps of wide systems. Their action on bands is forced by the
read square.
-/

@[expose] public section
noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Wide

variable {V : Type} {C : Type u} [Category.{v} C] [Preadditive C]

structure SectionMap (X Y : Wide V C) (f : Fee V) where
  app {a b} (ha : X.High a) (hb : Y.High b) (h : f.pay a ≤ b) : X.E a ⟶ Y.E b
  natural {a b a' b'} (ha : X.High a) (hb : Y.High b) (aa : a ≤ a') (bb : b ≤ b')
      (h : f.pay a ≤ b) (h' : f.pay a' ≤ b') :
    X.inc ha aa ≫ app (ha.mono aa) (hb.mono bb) h' = app ha hb h ≫ Y.inc hb bb

variable {v : V} {k k' l l' h : ℝ}
variable {a b : Pole V}

theorem le_depth_sup (ha : h ≤ -a v) (hb : h ≤ -b v) :
    h ≤ -(a ⊔ b) v := by
  rw [Finsupp.sup_apply, neg_sup]
  exact le_inf ha hb

variable [Nontrivial V]

section
variable (X : Wide V C) {Z : C}

theorem band_ext (p q : (X.band v).B k l ⟶ Z)
    (h : ∀ a (ha : X.High a) (hk : k ≤ -a v),
      X.read v l ha hk ≫ p = X.read v l ha hk ≫ q) : p = q :=
  let ⟨_,ha,hk,_⟩ := X.exists_epi_read v k l
  (cancel_epi _).mp (h _ ha hk.le)

/-- Universal property for bands. -/
theorem band_desc
    (p : ∀ a, X.High a → k ≤ -a v → (X.E a ⟶ Z))
    (nat : ∀ a b (ha : X.High a) (ab : a ≤ b) (kb : k ≤ -b v),
      X.inc ha ab ≫ p b (ha.mono ab) kb = p a ha (kb.trans (neg_le_neg (ab v))))
    (zero : ∀ a ha ka, l ≤ -a v → p a ha ka = 0) :
    ∃ q : (X.band v).B k l ⟶ Z, ∀ a ha ka, X.read v l ha ka ≫ q = p a ha ka := by
  rcases le_total l k with hl|hl
  · exact ⟨0, fun _ _ ka ↦ by rw [zero _ _ _ (hl.trans ka)]; simp⟩

  -- Enlarge away from v until at a bump.
  have step : ∀ a (ha : X.High a) (ka : k ≤ -a v),
      ∃ q : (X.band v).B k l ⟶ Z, X.read v l ha ka ≫ q = p a ha ka := by
    intro a ha ka
    obtain ⟨b,ab,hb⟩ := X.anchor_high a v l
    have hk := hb.mono (anchor.anti hl)
    have kb := (anchor.depth b v k).le
    have hz : X.inc hb (anchor.anti hl) ≫ p _ hk kb = 0 := by
      rw [nat]
      exact zero _ _ _ (anchor.depth ..).le
    obtain ⟨q,hq⟩ := (X.anchor_ses hl hb).cokernel _ hz
    exact ⟨q, by simpa [nat] using X.inc ha (anchor.le ab ka) ≫= hq⟩

  obtain ⟨a,ha,ka,he⟩ := X.exists_epi_read v k l
  obtain ⟨q,hq⟩ := step a ha ka.le
  refine ⟨q, fun b hb kb ↦ ?_⟩
  obtain ⟨q',hq'⟩ := step (a ⊔ b) (ha.mono le_sup_left) (le_depth_sup ka.le kb)
  have : q = q' := by
    rw [← cancel_epi (X.read v l ha ka.le),hq]
    simpa [nat] using X.inc ha le_sup_left ≫= hq'.symm
  subst q'
  simpa [nat] using X.inc hb le_sup_right ≫= hq'

end

namespace SectionMap

variable {X Y : Wide V C} {f : Fee V}

theorem target (hk : k' ≤ -(f v (a v))) :
    ∃ b, Y.High b ∧ f.pay a ≤ b ∧ k' ≤ -b v := by
  obtain ⟨b,hb,h,e⟩ := Y.raise_away (f.pay a) v
  exact ⟨_,hb,h,by rw [e]; exact hk⟩

variable (m : SectionMap X Y f)

def eval (l' : ℝ) (ha : X.High a) (hk : k' ≤ -(f v (a v))) :
    X.E a ⟶ (Y.band v).B k' l' :=
  let h := target (Y:=Y) hk
  m.app ha h.choose_spec.1 h.choose_spec.2.1 ≫ Y.read v l' h.choose_spec.1 h.choose_spec.2.2

omit [Nontrivial V] in
@[reassoc] theorem app_inc (ha : X.High a) (hb : Y.High b) (h : f.pay a ≤ b)
    {b'} (bb : b ≤ b') :
    m.app ha hb h ≫ Y.inc hb bb = m.app ha (hb.mono bb) (h.trans bb) := by
  simpa using (m.natural ha hb le_rfl bb h (h.trans bb)).symm

omit [Nontrivial V] in
@[reassoc] theorem inc_app (ha : X.High a) (hb : Y.High b) {a'} (aa : a ≤ a')
    (h : f.pay a' ≤ b) :
    X.inc ha aa ≫ m.app (ha.mono aa) hb h = m.app ha hb ((Fee.pay_mono le_rfl aa).trans h) := by
  simpa using m.natural ha hb aa le_rfl ((Fee.pay_mono le_rfl aa).trans h) h

theorem eval_eq (ha : X.High a) (hk : k' ≤ -(f v (a v)))
    (hb : Y.High b) (h : f.pay a ≤ b) (kb : k' ≤ -b v) :
    m.eval l' ha hk = m.app ha hb h ≫ Y.read v l' hb kb := by
  suffices ∀ c (hc : Y.High c) (h' : f.pay a ≤ c) (kc : k' ≤ -c v),
    m.app ha hc h' ≫ Y.read v l' hc kc = m.app ha hb h ≫ Y.read v l' hb kb from this _ _ _ _
  intro c hc h' kc
  rw [← Y.inc_read hc le_sup_left v l' (le_depth_sup kc kb),
      ← Y.inc_read hb le_sup_right v l' (le_depth_sup kc kb),
      app_inc_assoc, app_inc_assoc]

theorem inc_eval (ha : X.High a) (ab : a ≤ b) (hk : k' ≤ -(f v (b v))) :
    X.inc ha ab ≫ m.eval l' (ha.mono ab) hk =
      m.eval l' ha (hk.trans (neg_le_neg ((f v).mono (ab v)))) := by
  obtain ⟨_,hc,h,kc⟩ := target (Y:=Y) hk
  rw [m.eval_eq _ _ hc h kc, inc_app_assoc]
  exact (m.eval_eq ..).symm

theorem eval_zero (ha : X.High a) (hk : k' ≤ -(f v (a v))) (hl : l' ≤ -(f v (a v))) :
    m.eval l' ha hk = 0 := by
  obtain ⟨_,hb,h,kb⟩ := target (Y:=Y) (sup_le hk hl)
  rw [m.eval_eq _ _ hb h (le_sup_left.trans kb),
      Y.short_read _ _ _ (le_sup_right.trans kb)]
  simp

theorem eval_tr (ha : X.High a) (hk : k' ≤ -(f v (a v))) {i j} (ai : i ≤ k') (aj : j ≤ l') :
    m.eval l' ha hk ≫ (Y.band v).tr ai aj = m.eval j ha (ai.trans hk) := by
  obtain ⟨_,hb,h,kb⟩ := target (Y:=Y) hk
  rw [m.eval_eq _ _ hb h kb, m.eval_eq _ _ hb h (ai.trans kb)]
  simp

omit [Nontrivial V] in
theorem price (hk : k' ≤ (f v).edge k) (ha : k ≤ -a v) :
    k' ≤ -(f v (a v)) :=
  hk.trans (by simpa using (f v).edge_mono ha)

section
variable (hk : k' ≤ (f v).edge k) (hl : l' ≤ (f v).edge l)

include hl in
theorem has_entry :
    ∃ q : (X.band v).B k l ⟶ (Y.band v).B k' l',
      ∀ a ha ka, X.read v l ha ka ≫ q = m.eval l' ha (price hk (a:=a) ka) :=
  X.band_desc (fun _ ha ka ↦ m.eval l' ha (price hk ka))
    (fun _ _ _ _ _ ↦ m.inc_eval ..)
    (fun _ _ _ la ↦ m.eval_zero _ _ (price hl la))

def entry : (X.band v).B k l ⟶ (Y.band v).B k' l' :=
  (m.has_entry hk hl).choose

@[reassoc]
theorem read_entry (ha : X.High a) (ka : k ≤ -a v) :
    X.read v l ha ka ≫ m.entry hk hl = m.eval l' ha (price hk ka) :=
  (m.has_entry hk hl).choose_spec _ _ _

end

def localRep (v : V) : Band.Rep (X.band v) (Y.band v) :=
  Band.Rep.ofToll (f v) m.entry
    (fun _ _ _ _ ↦ X.band_ext _ _ fun _ _ _ ↦ by simp [read_entry])
    (fun _ _ _ _ ↦ X.band_ext _ _ fun _ _ _ ↦ by
      rw [read_entry_assoc,m.eval_tr,m.read_entry])

theorem local_fits (v : V) : (m.localRep v).hom.Fits (f v) := fun _ ↦
  (m.localRep v).allows le_rfl

theorem intertwines (ha : X.High a) (hb : Y.High b) (h : f.pay a ≤ b) :
    Intertwines (fun v ↦ (m.localRep v).hom) ha hb (m.app ha hb h) := by
  have hk : ∀ v, -b v ≤ (f v).edge (-a v) := fun v ↦ by simpa using neg_le_neg (h v)
  refine ⟨fun v ↦ (m.local_fits v).allows (hk v), fun v l' ↦ ?_⟩
  obtain ⟨l,hl⟩ := (f v).edge_high l'
  refine ⟨_,(m.local_fits v).allows hl,?_⟩
  rw [(m.localRep v).hom_app (hk v) hl]
  exact (m.read_entry (hk v) hl ha le_rfl).trans (m.eval_eq _ _ hb h le_rfl)

/-- The map induced by a natural transformation on high sections. -/
def hom : X ⟶ Y where
  localMap v := (m.localRep v).hom
  fee := ⟨f,m.local_fits⟩
  preserves {a} ha :=
    let ⟨_,hb,h⟩ := Y.exists_high_ge (f.pay a); ⟨_,hb,_,m.intertwines ha hb h⟩

theorem fits : m.hom.Fits f := m.local_fits

@[reassoc]
theorem onE (ha : X.High a) (hb : Y.High b) (h : f.pay a ≤ b) :
    m.hom.onE ha hb (m.fits.allows h) = m.app ha hb h :=
  (m.hom.intertwines ..).unique (m.intertwines ..)

end SectionMap
end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
