module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.BandCat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Inc

/-! ## Morphisms of wide systems

A morphism is given by its band maps. We require that

* some fee works simultaneously on all bands, and
* high sections are preserved: for each high source pole, some
  high target pole is allowed at all places and a section map
  intertwines band reads there.

It follows that one may use any high target pole which is allowed
at all places. The section maps are unique.
-/

@[expose] public section
noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Wide

variable {V : Type} {C : Type u} [Category.{v} C] [Preadditive C]
variable {X Y Z : Wide V C}
variable {a b c : Pole V}

/-- The germ of a map of high sections. -/
structure Intertwines (m : ∀ v, X.band v ⟶ Y.band v)
    (ha : X.High a) (hb : Y.High b) (e : X.E a ⟶ Y.E b) : Prop where
  allows (v) : (m v).Allows (-a v) (-b v)
  test (v) (l' : ℝ) : ∃ (l : ℝ) (hl : (m v).Allows l l'),
    X.read v l ha le_rfl ≫ (m v).app (allows v) hl = e ≫ Y.read v l' hb le_rfl

structure Hom (X Y : Wide V C) where
  localMap : ∀ v, X.band v ⟶ Y.band v
  fee : ∃ f : Fee V, ∀ v, (localMap v).Fits (f v)
  preserves {a : Pole V} (ha : X.High a) :
    ∃ (b : Pole V) (hb : Y.High b) (e : X.E a ⟶ Y.E b), Intertwines localMap ha hb e

instance : Quiver (Wide V C) := ⟨Hom⟩

-- Simp bridges to band notation for wide endpoints.
@[reassoc (attr := simp)]
theorem local_app_tr {B : Band C} {v : V} (m : B ⟶ X.band v)
    {k l k' l' i j : ℝ} (a : m.Allows k k') (b : m.Allows l l')
    (ai : i ≤ k') (aj : j ≤ l') :
    m.app a b ≫ (X.localData v).tr ai aj = m.app (a.mono le_rfl ai) (b.mono le_rfl aj) :=
  m.app_tr a b ai aj

@[reassoc (attr := simp)]
theorem local_tr_app {B : Band C} {v : V} (m : X.band v ⟶ B)
    {k l k' l' i j : ℝ} (ai : i ≤ k) (aj : j ≤ l) (a : m.Allows i k') (b : m.Allows j l') :
    (X.localData v).tr ai aj ≫ m.app a b = m.app (a.mono ai le_rfl) (b.mono aj le_rfl) :=
  m.tr_app ai aj a b

namespace Intertwines

variable {m : ∀ v, X.band v ⟶ Y.band v} {e : X.E a ⟶ Y.E b}
variable {ha : X.High a} {hb : Y.High b}

open Band.Hom

@[reassoc]
theorem square (h : Intertwines m ha hb e) (v : V) {l l'}
    (hl : (m v).Allows l l') :
    X.read v l ha le_rfl ≫ (m v).app (h.allows v) hl = e ≫ Y.read v l' hb le_rfl := by
  obtain ⟨i,hi,r⟩ := h.test v l'
  rw [← r]
  rcases le_total i l with a|a
  · rw [← tr_app _ le_rfl a _ hi, Data.read_tr_assoc]
  · rw [← tr_app _ le_rfl a _ hl, Data.read_tr_assoc]

@[reassoc]
theorem square' (h : Intertwines m ha hb e) (v : V) {k k' l l'}
    (hk : k ≤ -a v) (hk' : k' ≤ -b v) (ak : (m v).Allows k k') (al : (m v).Allows l l') :
    X.read v l ha hk ≫ (m v).app ak al = e ≫ Y.read v l' hb hk' := by
  rw [← X.read_tr v ha le_rfl hk (le_refl l), Category.assoc, tr_app (m v)]
  simpa using (h.square v al) =≫ (Y.band v).tr hk' le_rfl

theorem unique [Nonempty V] (h : Intertwines m ha hb e)
    {e'} (h' : Intertwines m ha hb e') : e = e' := by
  let v : V := Classical.arbitrary _
  refine Y.read_ext hb v _ _ fun l' ↦ ?_
  obtain ⟨_,hl⟩ := (m v).high l'
  exact (h.square v hl).symm.trans (h'.square v hl)

theorem pre (h : Intertwines m ha hb e) (hc : X.High c) (ca : c ≤ a) :
    Intertwines m hc hb (X.inc hc ca ≫ e) where
  allows v := (h.allows v).mono (neg_le_neg (ca v)) le_rfl
  test v l' := by
    obtain ⟨_,hl,he⟩ := h.test v l'
    refine ⟨_,hl,?_⟩
    rw [← tr_app _ (neg_le_neg (ca v)) le_rfl (h.allows v) hl,
      Data.read_tr_assoc, Category.assoc, ← he, Data.inc_read_assoc]

theorem post (h : Intertwines m ha hb e) (bc : b ≤ c) :
    Intertwines m ha (hb.mono bc) (e ≫ Y.inc hb bc) where
  allows v := (h.allows v).mono le_rfl (neg_le_neg (bc v))
  test v l' := by
    obtain ⟨_,hl⟩ := (m v).high l'
    refine ⟨_,hl,?_⟩
    rw [Category.assoc, Data.inc_read]
    apply h.square'

theorem of_post (bc : b ≤ c)
    (h : Intertwines m ha (hb.mono bc) (e ≫ Y.inc hb bc))
    (allows : ∀ v, (m v).Allows (-a v) (-b v)) :
    Intertwines m ha hb e where
  allows := allows
  test v l' := by
    obtain ⟨_,hl,he⟩ := h.test v l'
    refine ⟨_,hl,?_⟩
    apply Band.Rep.via_low (Y.band v) (neg_le_neg (bc v))
    simpa using he

theorem trim (h : Intertwines m ha hb e)
    (hc : Y.High c) (cb : c ≤ b) (allows : ∀ v, (m v).Allows (-a v) (-c v)) :
    ∃ f, Intertwines m ha hc f := by
  have hz : ∀ v, e ≫ Y.read v (-c v) hb le_rfl = 0 := by
    intro v
    rw [← h.square v (allows v), app_zero_of _ _ _ (allows v)]
    simp
  obtain ⟨f,rfl⟩ := Y.inc_kernel hc cb e hz
  exact ⟨_, of_post _ h allows⟩

theorem adjust (h : Intertwines m ha hb e)
    (hc : Y.High c) (allows : ∀ v, (m v).Allows (-a v) (-c v)) :
    ∃ f, Intertwines m ha hc f :=
  (h.post le_sup_left).trim hc le_sup_right allows

end Intertwines

namespace Hom

variable (m n : X ⟶ Y)

@[ext] theorem ext (h : ∀ v, m.localMap v = n.localMap v) : m = n := by
  cases m; cases n
  cases funext h
  rfl

def Allows (a b : Pole V) : Prop := ∀ v, (m.localMap v).Allows (-a v) (-b v)

def Fits (f : Fee V) : Prop := ∀ v, (m.localMap v).Fits (f v)

theorem fits : ∃ f, m.Fits f := m.fee

variable {m n}

theorem Allows.mono (h : m.Allows a b) {a' b'} (aa : a' ≤ a) (bb : b ≤ b') :
    m.Allows a' b' := fun v ↦ (h v).mono (neg_le_neg (aa v)) (neg_le_neg (bb v))

theorem Fits.mono {f g} (h : m.Fits f) (hfg : f ≤ g) : m.Fits g :=
  fun v ↦ (h v).mono (hfg v)

theorem Fits.inf {f g} (hf : m.Fits f) (hg : m.Fits g) : m.Fits (f ⊓ g) :=
  fun v ↦ (hf v).inf (hg v)

theorem Fits.pay {f} (h : m.Fits f) (a) : m.Allows a (f.pay a) :=
  fun v ↦ (h v).allows (by simp)

theorem Fits.allows {f} (h : m.Fits f) (bigger : f.pay a ≤ b) : m.Allows a b :=
  (h.pay a).mono le_rfl bigger

theorem Fits.refl (h : m.Fits 1) (a) : m.Allows a a :=
  h.allows (by simp)

theorem Fits.le (h : m.Fits 1) (hab : a ≤ b) : m.Allows a b :=
  (h.refl a).mono le_rfl hab

variable (m n)

theorem both : ∃ f, m.Fits f ∧ n.Fits f :=
  let ⟨_,a⟩ := m.fits; let ⟨_,b⟩ := n.fits
  ⟨_,a.mono le_sup_left, b.mono le_sup_right⟩

theorem both_high [Nonempty V] (a : Pole V) :
    ∃ b, Y.High b ∧ m.Allows a b ∧ n.Allows a b :=
  let ⟨f,p,q⟩ := m.both n
  let ⟨_,hb,h⟩ := Y.exists_high_ge (f.pay a)
  ⟨_,hb,p.allows h,q.allows h⟩

theorem exists_action (ha : X.High a) (hb : Y.High b) (h : m.Allows a b) :
    ∃ e, Intertwines m.localMap ha hb e :=
  let ⟨_,_,_,he⟩ := m.preserves ha; he.adjust hb h

def onE (ha : X.High a) (hb : Y.High b) (h : m.Allows a b) : X.E a ⟶ Y.E b :=
  (m.exists_action ha hb h).choose

theorem intertwines (ha : X.High a) (hb : Y.High b) (h : m.Allows a b) :
    Intertwines m.localMap ha hb (m.onE ha hb h) :=
  (m.exists_action ha hb h).choose_spec

@[reassoc]
theorem read_app (ha : X.High a) (hb : Y.High b) (h : m.Allows a b)
    (v : V) {l l'} (hl : (m.localMap v).Allows l l') :
    X.read v l ha le_rfl ≫ (m.localMap v).app (h v) hl =
      m.onE ha hb h ≫ Y.read v l' hb le_rfl :=
  (m.intertwines ha hb h).square v hl

@[reassoc]
theorem read_app' (ha : X.High a) (hb : Y.High b) (h : m.Allows a b)
    (v : V) {k k' l l'} (a₁ : k ≤ -a v) (b₁ : k' ≤ -b v)
    (hk : (m.localMap v).Allows k k') (hl : (m.localMap v).Allows l l') :
    X.read v l ha a₁ ≫ (m.localMap v).app hk hl =
      m.onE ha hb h ≫ Y.read v l' hb b₁ :=
  (m.intertwines ha hb h).square' v _ _ _ _

@[reassoc]
theorem congr_onE {m n : X ⟶ Y} (e : m = n) (ha : X.High a) (hb : Y.High b) (h : m.Allows a b) :
    m.onE ha hb h = n.onE ha hb (e ▸ h) := by subst n; rfl

@[reassoc (attr := simp)]
theorem inc_onE [Nonempty V] (ha : X.High a) (ab : a ≤ b) (hc : Y.High c)
    (h : m.Allows b c) :
    X.inc ha ab ≫ m.onE (ha.mono ab) hc h = m.onE ha hc (h.mono ab le_rfl) :=
  ((m.intertwines _ _ _).pre ..).unique (m.intertwines ..)

@[reassoc (attr := simp)]
theorem onE_inc [Nonempty V] (ha : X.High a) (hb : Y.High b) (h : m.Allows a b) (bc : b ≤ c) :
    m.onE ha hb h ≫ Y.inc hb bc = m.onE ha (hb.mono bc) (h.mono le_rfl bc) :=
  ((m.intertwines _ _ _).post ..).unique (m.intertwines ..)

/-- Tested equality on sections implies actual equality. One may
choose an arbitrarily large source pole before testing equality. -/
theorem ext_E [Nontrivial V]
    (h : ∀ a, ∃ (c b : Pole V) (_ : a ≤ c) (hc : X.High c) (hb : Y.High b)
      (hm : m.Allows c b) (hn : n.Allows c b),
      m.onE hc hb hm = n.onE hc hb hn) :
    m = n := by
  refine ext _ _ fun v ↦ Band.Hom.ext _ _ fun k l ↦ ?_
  obtain ⟨f,p,q⟩ := (m.localMap v).both (n.localMap v)
  obtain ⟨j,hj⟩ := f.edge_high l
  obtain ⟨a,ha,rfl,he⟩ := X.exists_epi_read v k j
  obtain ⟨c,b,ac,hc,hb,u,w,h⟩ := h a
  have ma := u.mono ac le_rfl
  have na := w.mono ac le_rfl
  refine ⟨_,_,ma v,p.allows hj,na v,q.allows hj,?_⟩
  rw [← cancel_epi (X.read v j ha le_rfl), m.read_app ha hb ma, n.read_app ha hb na,
    ← m.inc_onE ha ac hb u, ← n.inc_onE ha ac hb w, h]

theorem ext_local [Nontrivial V] (v : V) (hv : m.localMap v = n.localMap v) : m = n := by
  refine ext_E _ _ fun c ↦ ?_
  obtain ⟨a,ha,ac⟩ := X.exists_high_ge c
  obtain ⟨b,hb,u,w⟩ := m.both_high n a
  refine ⟨a,b,ac,ha,hb,u,w,Y.read_ext hb v _ _ fun l ↦ ?_⟩
  obtain ⟨j,hj⟩ := (m.localMap v).high l
  rw [← m.read_app ha hb u v hj, Band.Hom.congr_app hv]
  exact n.read_app ha hb w v _

theorem ext_onE [Nontrivial V]
    (h : ∀ a b (ha : X.High a) (hb : Y.High b) (hm : m.Allows a b) (hn : n.Allows a b),
      m.onE ha hb hm = n.onE ha hb hn) :
    m = n :=
  ext_E m n fun c ↦
    let ⟨a,ha,ac⟩ := X.exists_high_ge c
    let ⟨_,hb,u,v⟩ := m.both_high n a
    ⟨a,_,ac,ha,hb,u,v,h ..⟩

end Hom
end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
