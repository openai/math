module

public import OAI.NumberTheory.BSD.C10.Stage.Pieces
public import OAI.NumberTheory.BSD.C10.Stage.Floor

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open Function
open scoped Quaternion Matrix

/-! ## Cover lemmas -/

namespace Config.Cover

section
variable {P : Palette} {I : Type} {C : I → Config P} {D E : Config P}
  {f : ∀ i, (C i).Hom D}

lemma pure (h : Cover f) (hp : ∀ i, (C i).Pure) : D.Pure := by
  constructor
  intro x
  obtain ⟨i, y, rfl⟩ := h.ord.cover x
  exact (hp i).false y

lemma separated_of_trans (h : Cover f) {a : D.Hom E}
    (ha : ∀ i, ((f i).trans a).Separated) : a.Separated where
  aux j r x hxr := by
    obtain ⟨i, r, rfl⟩ := h.anc.cover r
    obtain ⟨k,hk⟩ := (ha i).aux j r x hxr
    exact ⟨(f i).aux.emb k,hk⟩
  ord j r x hxr := by
    obtain ⟨i, r, rfl⟩ := h.anc.cover r
    obtain ⟨k,hk⟩ := (ha i).ord j r x hxr
    exact ⟨(f i).ord.emb k,hk⟩

end

variable {I : Type} [Fintype I] {C C' : I → Cfg} {D E : Cfg}
  {f : ∀ i, (C i).Hom D} {g : ∀ i, (C' i).Hom E}

lemma pd_precision (h : Cover f) (hp : ∀ i, (C i).precision.PD) :
    D.precision.PD :=
  Pieces.pd (fun i => (h.separated i).precision_mul_qpush) h.anc hp

lemma split (h : Cover f) (h' : Cover g)
    {a : D.Hom E} {b : ∀ i, (C i).Hom (C' i)}
    (e : ∀ i, (f i).trans a = (b i).trans (g i))
    (hs : ∀ i, (b i).Split) :
    a.Split := by
  choose L hL hL' using hs
  have p := h'.anc.apart.pieces_joinMat (fun i => (f i).anc) L
  refine ⟨_, (p.mul (.of_qpush (fun i => congrArg Hom.anc (e i)))).eq .one h.anc hL, ?_⟩
  have d : Pieces (fun i => (f i).anc) (fun i => (f i).aux.emb)
      D.R (fun i => (C i).R) := fun i => (f i).R_mul_qpush
  have d' : Pieces (fun i => (g i).anc) (fun i => (g i).aux.emb)
      E.R (fun i => (C' i).R) := fun i => (g i).R_mul_qpush
  exact (p.mul d').eq (d.mul
    ((Pieces.of_qpush (fun i => congrArg (fun z => z.aux.emb) (e i))).adj
      h'.aux.apart h.aux)) h'.aux hL'

end Config.Cover

namespace PConfig

section cover
variable {I : Type} {p p' : I → PConfig} {q r : PConfig}

abbrev Cover (f : ∀ i, (p i).Emb q) :=
  Config.Cover (fun i => (f i).hom)

lemma pieces_floor (f : ∀ i, (p i).Emb q) :
    Pieces (fun i => (f i).anc) (fun i => (f i).anc)
      q.floor.m (fun i => (p i).floor.m) :=
  fun i => (f i).floor_mul_qpush

namespace Cover

variable {f : ∀ i, (p i).Emb q}

def glueEmb (h : Cover f) (g : ∀ i, (p i).Emb r)
    (hg : Config.Apart (fun i => (g i).hom)) : q.Emb r :=
  ⟨h.glue hg, h.separated_of_trans (fun i => by rw [h.trans_glue]; exact (g i).sep)⟩

@[simp] lemma trans_glueEmb (h : Cover f) (g : ∀ i, (p i).Emb r)
    (hg : Config.Apart (fun i => (g i).hom)) (i) :
    (f i).trans (h.glueEmb g hg) = g i :=
  Emb.ext (h.trans_glue hg i)

lemma emb_ext (h : Cover f) {a b : q.Emb r}
    (e : ∀ i, (f i).trans a = (f i).trans b) : a = b :=
  Emb.ext (h.hom_ext fun i => congrArg Emb.hom (e i))

variable {g : ∀ i, (p' i).Emb r}

lemma pieces_cov (h : Cover f) (h' : Cover g)
    {w : q.View r} {v : ∀ i, (p i).View (p' i)}
    (e : ∀ i, (f i).hom.trans w.hom = (v i).hom.trans (g i).hom) :
    Pieces (fun i => (f i).anc) (fun i => (f i).anc)
      w.cov.m (fun i => (v i).cov.m) :=
  (pieces_floor g).submatrix h'.anc.apart h.anc
    (fun i => congrArg Config.Hom.anc (e i))
    (fun i => congrArg Config.Hom.anc (e i))

variable [Fintype I]

lemma ok (h : Cover f) {X : QHerm q.A} {x : ∀ i, QHerm (p i).A}
    (hp : Pieces (fun i => (f i).anc) (fun i => (f i).anc)
      X.m (fun i => (x i).m))
    (hx : ∀ i, (p i).OK (x i)) :
    q.OK X :=
  Pieces.pd (x := fun i => x i - (p i).floor)
    (X := X - q.floor) (hp.sub (pieces_floor f)) h.anc hx

def glueView (h : Cover f) (h' : Cover g)
    (v : ∀ i, (p i).View (p' i)) : q.View r where
  hom := h.glue (h'.apart.pre (fun i => (v i).hom))
  split := h.split h' (h.trans_glue _) (fun i => (v i).split)

@[simp] lemma trans_glueView (h : Cover f) (h' : Cover g)
    (v : ∀ i, (p i).View (p' i)) (i) :
    (f i).hom.trans (h.glueView h' v).hom = (v i).hom.trans (g i).hom :=
  h.trans_glue (h'.apart.pre (fun i => (v i).hom)) i

end Cover
end cover

/-! ## Heterogeneous sums -/

section sigma

variable (I : Idx) (p : I → PConfig)

@[implicit_reducible] def sigma : PConfig where
  cfg := Config.sigma I (fun i => (p i).cfg)
  pure := (Config.cover_inc ..).pure (fun i => (p i).pure)
  good := (Config.cover_inc ..).pd_precision (fun i => (p i).good)

def inc (i : I) : (p i).Emb (sigma I p) :=
  ⟨Config.inc I (fun j => (p j).cfg) i, (Config.cover_inc ..).separated i⟩

lemma cover_inc : Cover (inc I p) := Config.cover_inc ..

lemma sigma_cfg :
    (sigma I p).cfg = Config.sigma I (fun i => (p i).cfg) := rfl

@[simp] lemma inc_hom (i : I) :
    (inc I p i).hom = Config.inc I (fun j => (p j).cfg) i := rfl

@[simp] lemma inc_anc (i : I) :
    (inc I p i).anc = Embedding.sigmaMk (β := fun i => (p i).A) i := rfl

end sigma

variable {I J K : Idx}

/-- Extension along an injection. -/
def sigInj (I J : Idx) (p : J → PConfig) (a : I ↪ J) :
    (sigma I (fun i => p (a i))).Emb (sigma J p) :=
  (cover_inc _ _).glueEmb (fun i => inc J p (a i))
    ((cover_inc J p).apart.reindex a)

lemma inc_sigInj (p : J → PConfig) (a : I ↪ J) (i) :
    (inc I (fun i => p (a i)) i).trans (sigInj I J p a) = inc J p (a i) :=
  (cover_inc _ _).trans_glueEmb _ _ i

lemma sigInj_trans (p : K → PConfig) (a : I ↪ J) (b : J ↪ K) :
    (sigInj I J (fun j => p (b j)) a).trans (sigInj J K p b) = sigInj I K p (a.trans b) :=
  (cover_inc _ _).emb_ext fun i => by
    rw [← Emb.trans_assoc, inc_sigInj (fun j => p (b j)) a, inc_sigInj p b]
    exact (inc_sigInj p (a.trans b) i).symm

lemma sigInj_refl (p : I → PConfig) :
    sigInj I I p (.refl I) = Emb.id (sigma I p) :=
  (cover_inc _ _).emb_ext fun i => inc_sigInj p _ i

/-! ## Powers -/

variable (p : PConfig)

@[implicit_reducible] def pow (I : Idx) : PConfig where
  cfg := p.cfg.pow I
  pure := (p.cfg.cover_single I).pure (fun _ => p.pure)
  good := (p.cfg.cover_single I).pd_precision (fun _ => p.good)

lemma pow_cfg : (p.pow I).cfg = p.cfg.pow I := rfl

def single (I : Idx) (i : I) : p.Emb (p.pow I) :=
  ⟨p.cfg.single I i, p.cfg.single_separated i⟩

lemma cover_single (I : Idx) : Cover (p.single I) :=
  p.cfg.cover_single I

def inj (I J : Idx) (a : I ↪ J) : (p.pow I).Emb (p.pow J) :=
  ⟨p.cfg.inj I J a, p.cfg.inj_separated a⟩

@[simp] lemma single_hom (i : I) :
    (p.single I i).hom = p.cfg.single I i := rfl

@[simp] lemma single_anc (i : I) :
    (p.single I i).anc = Embedding.sectR i p.A := rfl

@[simp] lemma inj_hom (a : I ↪ J) :
    (p.inj I J a).hom = p.cfg.inj I J a := rfl

@[simp] lemma inj_anc (a : I ↪ J) :
    (p.inj I J a).anc = a.prodMap (.refl p.A) := rfl

@[simp] lemma single_inj (a : I ↪ J) (i : I) :
    (p.single I i).trans (p.inj I J a) = p.single J (a i) := rfl

@[simp] lemma inj_trans (a : I ↪ J) (b : J ↪ K) :
    (p.inj I J a).trans (p.inj J K b) = p.inj I K (a.trans b) := rfl

@[simp] lemma inj_refl :
    p.inj I I (Embedding.refl I) = Emb.id (p.pow I) := rfl

lemma pow_floor (I : Idx) :
    (p.pow I).floor = blockHerm (fun _ : I => p.floor) :=
  QHerm.ext ((pieces_floor (p.single I)).unique
    (pieces_blockHerm (fun _ : I => p.floor)) (p.cover_single I).anc)

lemma pow_ok {x : I → QHerm p.A} (hx : ∀ i, p.OK (x i)) :
    (p.pow I).OK (blockHerm x) :=
  (p.cover_single I).ok (pieces_blockHerm x) hx

variable {p} {q r : PConfig}

namespace Emb

def pow (f : p.Emb q) (I : Idx) : (p.pow I).Emb (q.pow I) where
  hom := f.hom.pow I
  sep := f.sep.pow I

@[simp] lemma pow_hom (f : p.Emb q) :
    (f.pow I).hom = f.hom.pow I := rfl

@[simp] lemma pow_anc (f : p.Emb q) :
    (f.pow I).anc = (Embedding.refl I).prodMap f.anc := rfl

@[simp] lemma pow_trans (f : p.Emb q) (g : q.Emb r) :
    (f.pow I).trans (g.pow I) = (f.trans g).pow I := rfl

@[simp] lemma id_pow (p : PConfig) :
    (id p).pow I = id (p.pow I) := rfl

@[simp] lemma single_pow (f : p.Emb q) (i : I) :
    (p.single I i).trans (f.pow I) = f.trans (q.single I i) := rfl

lemma inj_pow (f : p.Emb q) (a : I ↪ J) :
    (p.inj I J a).trans (f.pow J) = (f.pow I).trans (q.inj I J a) := rfl

end Emb

namespace View

def pow (f : p.View q) (I : Idx) : (p.pow I).View (q.pow I) where
  hom := f.hom.pow I
  split := (p.cover_single I).split (q.cover_single I)
    (Config.single_trans_pow f.hom) (fun _ => f.split)

@[simp] lemma pow_hom (f : p.View q) :
    (f.pow I).hom = f.hom.pow I := rfl

@[simp] lemma pow_anc (f : p.View q) :
    (f.pow I).anc = (Embedding.refl I).prodMap f.anc := rfl

@[simp] lemma pow_trans (f : p.View q) (g : q.View r) :
    (f.pow I).trans (g.pow I) = (f.trans g).pow I := rfl

@[simp] lemma id_pow (p : PConfig) :
    (id p).pow I = id (p.pow I) := rfl

@[simp] lemma single_pow (f : p.View q) (i : I) :
    (p.single I i).view.trans (f.pow I) = f.trans (q.single I i).view := rfl

lemma inj_pow (f : p.View q) (a : I ↪ J) :
    (p.inj I J a).view.trans (f.pow J) = (f.pow I).trans (q.inj I J a).view := rfl

lemma pow_cov (v : p.View q) (I : Idx) :
    (v.pow I).cov = blockHerm (fun _ : I => v.cov) :=
  QHerm.ext (((p.cover_single I).pieces_cov (q.cover_single I)
    (w := v.pow I) (v := fun _ => v) (Config.single_trans_pow v.hom)).unique
      (pieces_blockHerm _) (p.cover_single I).anc)

end View

@[simp] lemma Emb.pow_view (f : p.Emb q) :
    (f.pow I).view = f.view.pow I := rfl

/-! ## Merging hidden models -/

namespace Model

section
variable (I : Idx) {X : I → QHerm p.A} (m : ∀ i, p.Model (X i))

@[implicit_reducible] def merge :
    (p.pow I).Model (blockHerm X) where
  q := sigma I (fun i => (m i).q)
  view := (p.cover_single I).glueView (cover_inc I (fun i => (m i).q))
    (fun i => (m i).view)
  cov := by
    have h := p.cover_single I
    have h' := cover_inc I (fun i => (m i).q)
    apply QHerm.ext
    refine (h.pieces_cov h' (h.trans_glueView h' (fun i => (m i).view))).eq
      (pieces_blockHerm X) h.anc ?_
    exact fun i => congrArg QHerm.m (m i).cov

lemma merge_q : (merge I m).q = sigma I (fun i => (m i).q) := rfl

lemma single_merge_view (i : I) :
    (p.cfg.single I i).trans (merge I m).view.hom =
      (m i).view.hom.trans (inc I (fun i => (m i).q) i).hom :=
  (p.cover_single I).trans_glueView (cover_inc I _) _ i

end

lemma inj_merge_view {X : J → QHerm p.A} (m : ∀ j, p.Model (X j)) (a : I ↪ J) :
    (p.cfg.inj I J a).trans (merge J m).view.hom =
      (merge I (fun i => m (a i))).view.hom.trans
        (sigInj I J (fun j => (m j).q) a).hom := by
  refine (p.cfg.cover_single I).hom_ext fun i => ?_
  rw [← Config.Hom.trans_assoc, Config.single_inj, single_merge_view]
  conv_rhs =>
    rw [← Config.Hom.trans_assoc, single_merge_view, Config.Hom.trans_assoc]
  exact congrArg ((m (a i)).view.hom.trans ·) (congrArg Emb.hom
    (inc_sigInj (fun j => (m j).q) a i).symm)

end Model

end PConfig
end OAI.NumberTheory.BSD.C10
